const std = @import("std");
const ast_mod = @import("../core/ast.zig");
const renamer_mod = @import("../renamer/renamer.zig");
const infer_mod = @import("../typechecker/infer.zig");
const htype_mod = @import("../typechecker/htype.zig");
const env_mod = @import("../typechecker/env.zig");
const Known = @import("../naming/known.zig");
const naming_mod = @import("../naming/unique.zig");
const primop_mod = @import("../grin/primop.zig");
const class_env_mod = @import("../typechecker/class_env.zig");
const solver_mod = @import("../typechecker/solver.zig");
const Name = ast_mod.Name;
const SourceSpan = ast_mod.SourceSpan;
const SourcePos = ast_mod.SourcePos;
const diag_mod = @import("../diagnostics/diagnostic.zig");
const DiagnosticCollector = diag_mod.DiagnosticCollector;
const match_check = @import("match_check.zig");
const simplify = @import("simplify.zig");

pub const DesugarCtx = struct {
    alloc: std.mem.Allocator,
    types: *infer_mod.ModuleTypes,
    diags: *DiagnosticCollector,
    /// Used to generate fresh unique values for synthetic binders (lambda
    /// parameters created by the pattern-match compiler, constructor field
    /// binders, etc.). Each synthetic binder must get a globally unique ID so
    /// that the GRIN translator can distinguish them in its `var_map`.
    u_supply: *naming_mod.UniqueSupply,

    /// Maps `(class_unique, head_type_base_name)` → dictionary `Name`.
    /// Populated by `desugarInstanceDecl`, queried by `buildDictExpr`
    /// when translating `DictEvidence.instance` to a Core variable reference.
    dict_names: DictNameMap = .empty,

    /// Evidence map built from solved constraints. Keyed by
    /// `(var_unique, class_name_unique)` → list of `DictEvidence` pointers.
    /// Multiple constraints for the same variable can arise from multiple
    /// class constraints (e.g., `(Eq a, Ord a) =>`).
    evidence_map: EvidenceMap = .empty,

    /// Maps (class_unique, tyvar_unique) → dictionary parameter Name for the
    /// current function.  Populated by `desugarInstanceDecl` and the FunBind
    /// path; consumed by `buildDictExpr` (.param case) and `wrapWithDictLambdas`.
    ///
    /// The compound key avoids collisions when the same class appears in
    /// multiple constraints with different type variables, e.g.
    /// `(Show a, Show b) =>` where both constraints share the `Show` class
    /// unique but differ in the Rigid type variable they range over.
    dict_param_names: std.AutoHashMapUnmanaged(DictParamKey, Name) = .{},

    /// The `True` constructor name, extracted from the renamed module's
    /// `data Bool` declaration. Used by guard desugaring to build
    /// `case cond of { True -> rhs ; _ -> fallback }`.
    /// Falls back to `Known.Con.True` if no `data Bool` is in scope.
    true_name: Name = Known.Con.True,

    /// Constructor signature environment for pattern-match
    /// exhaustiveness/redundancy warnings (#378). Built per module by
    /// `desugarModule`; null in unit tests that bypass it (checks are
    /// then skipped).
    sig_env: ?*const match_check.SigEnv = null,

    /// Compound key for `dict_param_names`.
    pub const DictParamKey = struct {
        class_unique: u64,
        /// Unique ID of the Rigid type variable.  Zero for non-Rigid or unknown.
        tyvar_unique: u64,
    };

    pub const DictNameKey = struct {
        class_unique: u64,
        head_name: []const u8,
    };

    pub const DictNameMap = std.ArrayHashMapUnmanaged(
        DictNameKey,
        Name,
        struct {
            pub fn hash(_: @This(), key: DictNameKey) u32 {
                var h = std.hash.Wyhash.init(0);
                h.update(std.mem.asBytes(&key.class_unique));
                h.update(key.head_name);
                return @truncate(h.final());
            }
            pub fn eql(_: @This(), a: DictNameKey, b: DictNameKey, _: usize) bool {
                return a.class_unique == b.class_unique and std.mem.eql(u8, a.head_name, b.head_name);
            }
        },
        true,
    );

    /// Key for the evidence map: identifies a constraint by the use-site
    /// variable and the class.
    pub const EvidenceKey = struct {
        var_unique: u64,
        /// The span's file, not just its line and column.  Uniques are
        /// per-module and a line/column pair says nothing about which file it
        /// came from, so without this a constraint in one module can
        /// overwrite one at the same position in another (#962).
        span_file_id: u32,
        span_start_line: u32,
        span_start_col: u32,
        class_unique: u64,
    };

    pub const EvidenceMap = std.ArrayHashMapUnmanaged(
        EvidenceKey,
        *const solver_mod.DictEvidence,
        struct {
            pub fn hash(_: @This(), key: EvidenceKey) u32 {
                var h = std.hash.Wyhash.init(0);
                h.update(std.mem.asBytes(&key.var_unique));
                h.update(std.mem.asBytes(&key.span_file_id));
                h.update(std.mem.asBytes(&key.span_start_line));
                h.update(std.mem.asBytes(&key.span_start_col));
                h.update(std.mem.asBytes(&key.class_unique));
                return @truncate(h.final());
            }
            pub fn eql(_: @This(), a: EvidenceKey, b: EvidenceKey, _: usize) bool {
                return a.var_unique == b.var_unique and
                    a.span_file_id == b.span_file_id and
                    a.span_start_line == b.span_start_line and
                    a.span_start_col == b.span_start_col and
                    a.class_unique == b.class_unique;
            }
        },
        true,
    );
};

// Synthetic span for desugared constructs
fn syntheticSpan() SourceSpan {
    return SourceSpan.init(SourcePos.invalid(), SourcePos.invalid());
}

fn htypeToCore(alloc: std.mem.Allocator, ty: *const htype_mod.HType) !ast_mod.CoreType {
    return ty.toCore(alloc);
}

fn schemeToCore(alloc: std.mem.Allocator, scheme: env_mod.TyScheme) !ast_mod.CoreType {
    // Convert the scheme's body to CoreType.
    var ty = try scheme.body.toCore(alloc);
    // Wrap in ForAllTy for each binder.
    // TyScheme binders are just Unique IDs. We have to synthesize Names for them.
    for (scheme.binders) |b_id| {
        const p_ty = try alloc.create(ast_mod.CoreType);
        p_ty.* = ty;
        ty = ast_mod.CoreType{
            .ForAllTy = .{
                .binder = Name{ .base = "a", .unique = .{ .value = b_id } },
                .body = p_ty,
            },
        };
    }
    return ty;
}

/// Result of desugaring a module.
pub const DesugarResult = struct {
    /// The desugared Core program.
    program: ast_mod.CoreProgram,
    /// Dictionary name map accumulated during desugaring.
    /// Maps (class_unique, head_type_name) → dictionary Name.
    /// The REPL session persists this across inputs so that
    /// dictionary evidence resolution can find dictionaries
    /// declared in prior inputs (#578).
    dict_names: DesugarCtx.DictNameMap,
};

pub fn desugarModule(
    alloc: std.mem.Allocator,
    module: renamer_mod.RenamedModule,
    module_types: *infer_mod.ModuleTypes,
    diags: *DiagnosticCollector,
    u_supply: *naming_mod.UniqueSupply,
    external_dict_names: ?*const DesugarCtx.DictNameMap,
) std.mem.Allocator.Error!DesugarResult {
    var ctx = DesugarCtx{
        .alloc = alloc,
        .types = module_types,
        .diags = diags,
        .u_supply = u_supply,
    };

    // Extract the True constructor name from the renamed module's
    // data declarations. Guard desugaring needs this to build
    // `case cond of { True -> rhs ; _ -> fallback }`.
    // The renamer may have assigned a fresh unique to True when
    // processing `data Bool = False | True` from the Prelude.
    for (module.declarations) |decl| {
        switch (decl) {
            .DataDecl => |dd| {
                if (std.mem.eql(u8, dd.name.base, "Bool")) {
                    for (dd.constructors) |con| {
                        if (std.mem.eql(u8, con.name.base, "True")) {
                            ctx.true_name = con.name;
                            break;
                        }
                    }
                    break;
                }
            },
            else => {},
        }
    }

    // Seed with dictionary names from prior REPL inputs so that
    // evidence resolution can find dictionaries declared earlier.
    if (external_dict_names) |ext| {
        for (ext.keys(), ext.values()) |key, val| {
            try ctx.dict_names.put(alloc, key, val);
        }
    }

    // Build the constructor signature environment for pattern-match
    // exhaustiveness/redundancy warnings (#378): the wired-in
    // list/unit/tuple constructors plus this module's data declarations.
    // Constructors from other modules are absent — their types stay
    // "open" and the checker never claims completeness for them
    // (cross-module signatures are a tracked follow-up).
    var sig_env = match_check.SigEnv{};
    defer sig_env.deinit(alloc);
    try sig_env.addBuiltins(alloc);
    for (module.declarations) |decl| {
        switch (decl) {
            .DataDecl => |dd| {
                if (dd.constructors.len == 0) continue;
                const refs = try alloc.alloc(match_check.SigEnv.ConRef, dd.constructors.len);
                defer alloc.free(refs);
                for (dd.constructors, 0..) |con, i| {
                    refs[i] = .{
                        .unique = con.name.unique.value,
                        .base = con.name.base,
                        .arity = @intCast(con.fields.len),
                    };
                }
                try sig_env.addType(alloc, refs);
            },
            else => {},
        }
    }
    ctx.sig_env = &sig_env;

    // Build evidence map from solved constraints so the expression desugarer
    // can look up dictionary evidence for each variable use site.
    try buildEvidenceMap(&ctx);

    var binds = std.ArrayListUnmanaged(ast_mod.Bind).empty;
    errdefer binds.deinit(alloc);

    var data_decls = std.ArrayListUnmanaged(ast_mod.CoreDataDecl).empty;
    errdefer data_decls.deinit(alloc);

    // Pass 1a: Register every instance's dictionary name before desugaring
    // any instance *body*.  An instance method may reference another
    // instance's dictionary that is declared later in source order (e.g.
    // `instance Num Int`'s `signum` using `==` from `instance Eq Int`);
    // resolving evidence against an unregistered instance minted a dangling
    // placeholder unique and failed at link time (#881).
    for (module.declarations) |decl| {
        switch (decl) {
            .InstanceDecl => |id_decl| try registerInstanceDictName(&ctx, id_decl),
            else => {},
        }
    }

    // Pass 1b: Process class and instance declarations.
    // This populates the selector functions and dictionary CAF binds; the
    // dictionary names themselves were registered in Pass 1a.
    for (module.declarations) |decl| {
        switch (decl) {
            .ClassDecl => |cd| {
                try desugarClassDecl(&ctx, cd, &data_decls, &binds);
            },
            .InstanceDecl => |id_decl| {
                try desugarInstanceDecl(&ctx, id_decl, &binds);
            },
            else => {},
        }
    }

    // Pass 2: Process all other declarations (FunBind, PatBind, DataDecl, etc.).
    for (module.declarations) |decl| {
        switch (decl) {
            .ClassDecl => {}, // Handled in Pass 1
            .InstanceDecl => {}, // Handled in Pass 1
            .FunBind => |fb| {
                const scheme = module_types.schemes.get(fb.name.unique) orelse continue;
                const core_ty = try schemeToCore(alloc, scheme);

                const binder_id = ast_mod.Id{
                    .name = fb.name,
                    .ty = core_ty,
                    .span = fb.span,
                };

                // Check if this FunBind needs pattern match compilation
                var needs_match_compiler = fb.equations.len > 1;
                if (!needs_match_compiler and fb.equations.len > 0) {
                    for (fb.equations[0].patterns) |pat| {
                        if (pat != .Var) {
                            needs_match_compiler = true;
                            break;
                        }
                    }
                }

                // Pre-populate dict_param_names so that buildDictExpr (.param
                // case) can reference the correct binder unique when desugaring
                // the body.  wrapWithDictLambdas will then reuse these names
                // instead of generating fresh ones.
                ctx.dict_param_names.clearRetainingCapacity();
                for (scheme.constraints) |constraint| {
                    const dpn = Name{
                        .base = try std.fmt.allocPrint(alloc, "dict${s}", .{constraint.class_name.base}),
                        .unique = ctx.u_supply.fresh(),
                    };
                    const chased_ty = constraint.ty.*.chase();
                    const tyvar_unique: u64 = switch (chased_ty) {
                        .Rigid => |r| r.unique.value,
                        else => 0,
                    };
                    try ctx.dict_param_names.put(alloc, .{
                        .class_unique = constraint.class_name.unique.value,
                        .tyvar_unique = tyvar_unique,
                    }, dpn);
                }

                if (needs_match_compiler) {
                    const p_body = try desugarMatch(&ctx, fb.equations, core_ty);
                    // Wrap with dictionary lambdas if the function is constrained.
                    const wrapped_body = try wrapWithDictLambdas(&ctx, scheme, p_body, fb.span);
                    try binds.append(alloc, .{ .NonRec = .{
                        .binder = binder_id,
                        .rhs = wrapped_body,
                    } });
                } else if (fb.equations.len > 0) {
                    const eq = fb.equations[0];
                    var body = try desugarRhs(&ctx, eq.rhs);

                    // Wrap body in lambdas for the parameters
                    var i = eq.patterns.len;
                    while (i > 0) {
                        i -= 1;
                        const pat = eq.patterns[i];
                        switch (pat) {
                            .Var => |v| {
                                const p_body = try alloc.create(ast_mod.Expr);
                                p_body.* = body;

                                const p_ty_ptr = module_types.local_binders.get(v.name.unique) orelse {
                                    std.debug.panic("Missing type for parameter {s}", .{v.name.base});
                                };
                                const p_ty = try htypeToCore(alloc, p_ty_ptr);

                                body = ast_mod.Expr{
                                    .Lam = .{
                                        .binder = ast_mod.Id{ .name = v.name, .ty = p_ty, .span = v.span },
                                        .body = p_body,
                                        .span = syntheticSpan(), // ideally span covering lam
                                    },
                                };
                            },
                            else => unreachable, // Blocked by needs_match_compiler check
                        }
                    }

                    // Wrap with dictionary lambdas if the function is constrained.
                    const body_ptr = try alloc.create(ast_mod.Expr);
                    body_ptr.* = body;
                    const wrapped = try wrapWithDictLambdas(&ctx, scheme, body_ptr, fb.span);

                    try binds.append(alloc, .{ .NonRec = .{
                        .binder = binder_id,
                        .rhs = wrapped,
                    } });
                }
            },
            .PatBind => |pb| {
                switch (pb.pattern) {
                    .Var => |v| {
                        const ty_ptr = module_types.local_binders.get(v.name.unique) orelse {
                            std.debug.panic("Missing type for top-level patbind {s}", .{v.name.base});
                        };
                        const core_ty = try htypeToCore(alloc, ty_ptr);
                        const binder_id = ast_mod.Id{
                            .name = v.name,
                            .ty = core_ty,
                            .span = v.span,
                        };
                        const rhs = try alloc.create(ast_mod.Expr);
                        rhs.* = try desugarRhs(&ctx, pb.rhs);
                        try binds.append(alloc, .{ .NonRec = .{
                            .binder = binder_id,
                            .rhs = rhs,
                        } });
                    },
                    else => std.debug.panic("Complex top-level pattern bindings not implemented in desugarer", .{}),
                }
            },
            .DataDecl => |dd| {
                var tyvars = try alloc.alloc(Name, dd.tyvars.len);
                for (dd.tyvars, 0..) |tv_str, i| {
                    tyvars[i] = Name{ .base = tv_str, .unique = .{ .value = 0 } };
                }

                var cons = try alloc.alloc(ast_mod.Id, dd.constructors.len);
                for (dd.constructors, 0..) |con, i| {
                    const scheme = module_types.schemes.get(con.name.unique) orelse {
                        std.debug.panic("Missing type scheme for data constructor {s}", .{con.name.base});
                    };
                    const core_ty = try schemeToCore(alloc, scheme);
                    cons[i] = ast_mod.Id{
                        .name = con.name,
                        .ty = core_ty,
                        .span = con.span,
                    };
                }

                try data_decls.append(alloc, .{
                    .name = dd.name,
                    .tyvars = tyvars,
                    .constructors = cons,
                    .span = dd.span,
                });

                // Synthesise a function body for every record field selector
                // declared by this type.  The renamer bound the selector names
                // and the typechecker assigned them schemes, but neither emits
                // an implementation — see #853.
                try synthRecordSelectors(&ctx, dd, &binds);
            },
            .ForeignPrim => |fp| {
                // Validate the imported name at compile time.
                //
                // `prim` convention accepts:
                //   1. raw PrimOp enum names (e.g. "add_Int") via fromString
                //   2. Prelude-level aliases (e.g. "putStrLn" → putStrLn_)
                //   3. backend-only names recognised directly by the LLVM
                //      backend's `PrimOpMapping` but with no PrimOp enum
                //      variant (e.g. ">>=", "div#"). See #534.
                //
                // `ccall` convention (#536) accepts the RTS symbols the
                // LLVM backend has signature descriptors for.
                const is_known = switch (fp.convention) {
                    .prim => primop_mod.PrimOp.fromString(fp.primop_name) != null or
                        primop_mod.PrimOp.fromPreludeName(fp.primop_name) != null or
                        primop_mod.PrimOp.isBackendOnlyName(fp.primop_name),
                    .ccall => primop_mod.PrimOp.isSupportedCCallSymbol(fp.primop_name),
                };
                if (!is_known) {
                    const msg = switch (fp.convention) {
                        .prim => try std.fmt.allocPrint(
                            alloc,
                            "unknown primitive operation: `{s}`",
                            .{fp.primop_name},
                        ),
                        .ccall => try std.fmt.allocPrint(
                            alloc,
                            "unsupported ccall symbol: `{s}` (supported RTS symbols: rts_putStrLn, rts_putStr, rts_putChar, rts_error)",
                            .{fp.primop_name},
                        ),
                    };
                    try diags.emit(alloc, .{
                        .severity = .@"error",
                        .code = .unknown_primop,
                        .span = fp.span,
                        .message = msg,
                    });
                    continue;
                }

                const scheme = module_types.schemes.get(fp.name.unique) orelse continue;
                const core_ty = try schemeToCore(alloc, scheme);

                // Count the function arity from the type (number of top-level arrows).
                const arity = countFunctionArity(core_ty);

                // Resolve the user-facing name to the canonical PrimOp enum
                // name.  This normalises aliases: e.g.
                //   foreign import prim "putStrLn" ...  → "putStrLn_"
                //   foreign import prim "putStr"  ...  → "write_stdout"
                // so the LLVM backend's PrimOpMapping only needs to match
                // canonical names.  Raw enum names (e.g. "add_Int") pass
                // through unchanged via fromString.
                //
                // ccall symbols (#536) pass through unchanged: the backend
                // matches the RTS symbol name directly.
                const canonical_base = if (fp.convention == .ccall)
                    fp.primop_name
                else if (primop_mod.PrimOp.fromString(fp.primop_name)) |_|
                    fp.primop_name
                else if (primop_mod.PrimOp.fromPreludeName(fp.primop_name)) |op|
                    op.name()
                else
                    // Backend-only names (#534): pass through unchanged so
                    // the LLVM backend's `PrimOpMapping` can intercept them
                    // via string equality. Validated above.
                    fp.primop_name;

                // `seq` gets the stable PrimOp unique (#954): Core→GRIN and
                // demand analysis recognise the canonical primitive by this
                // identity rather than by the source name "seq".
                const primop_unique: ?u64 = if (primop_mod.PrimOp.fromString(canonical_base)) |op| switch (op) {
                    .seq => primop_mod.PrimOpRegistry.getName(op).unique.value,
                    else => null,
                } else null;
                const primop_name = Name{
                    .base = canonical_base,
                    .unique = .{ .value = primop_unique orelse ctx.u_supply.fresh().value },
                };

                // Build the lambda wrapper: \x1 -> \x2 -> ... -> primop x1 x2 ...
                const bind = try buildPrimOpWrapper(
                    alloc,
                    &ctx,
                    fp.name,
                    primop_name,
                    core_ty,
                    arity,
                    fp.span,
                );
                try binds.append(alloc, bind);
            },
            .TypeSig => {},
        }
    }

    // Merge the sequential pattern-match case chains the desugaring
    // above produces (see simplify.zig) so every downstream consumer —
    // demand analysis, GRIN translation, golden dumps — sees a single
    // multi-alternative case per scrutinee instead of a re-evaluating
    // chain.
    const program = try simplify.simplifyProgram(alloc, ast_mod.CoreProgram{
        .data_decls = try data_decls.toOwnedSlice(alloc),
        .binds = try binds.toOwnedSlice(alloc),
    });

    return DesugarResult{
        .program = program,
        .dict_names = ctx.dict_names,
    };
}

// ── Type class desugaring ──────────────────────────────────────────────
//
// Dictionary-passing translation (Wadler & Blott 1989).
//
// For each class declaration, we generate:
//   1. A dictionary data type:  data Dict$Eq a = MkDict$Eq (method types...)
//   2. Selector functions:      (==) = \dict -> case dict of MkDict$Eq f0 f1 -> f0
//
// For each instance declaration, we generate:
//   1. A dictionary value:      dict$Eq$Int = MkDict$Eq primEqInt ...

/// Desugar a class declaration into a dictionary data type and method selectors.
fn desugarClassDecl(
    ctx: *DesugarCtx,
    cd: renamer_mod.RClassDecl,
    data_decls: *std.ArrayListUnmanaged(ast_mod.CoreDataDecl),
    binds: *std.ArrayListUnmanaged(ast_mod.Bind),
) std.mem.Allocator.Error!void {
    const alloc = ctx.alloc;
    const class_env = &ctx.types.class_env;

    // Look up the class info populated during type inference (Pass 0b).
    const class_info = class_env.lookupClass(cd.name.unique.value) orelse return;

    // ── 1. Dictionary data type ───────────────────────────────────────
    //
    // data Dict$Eq a = MkDict$Eq (method_type_1) (method_type_2) ...

    const dict_tycon_name = Name{
        .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{cd.name.base}),
        .unique = ctx.u_supply.fresh(),
    };
    const dict_con_name = Name{
        .base = try std.fmt.allocPrint(alloc, "MkDict${s}", .{cd.name.base}),
        .unique = ctx.u_supply.fresh(),
    };

    // Build the constructor type: method_1_ty -> method_2_ty -> ... -> Dict$Class a
    // We use a placeholder CoreType for the dictionary type itself.
    const tyvar_name = Name{ .base = cd.tyvar.base, .unique = cd.tyvar.unique };
    const dict_result_ty = ast_mod.CoreType{
        .TyCon = .{
            .name = dict_tycon_name,
            .args = try alloc.dupe(ast_mod.CoreType, &.{ast_mod.CoreType{ .TyVar = tyvar_name }}),
        },
    };

    // Store the dictionary constructor name in ClassEnv so that instance
    // declarations can reuse it (issue #569).  Registered BEFORE the method
    // selectors and default bodies below: a default body whose superclass
    // extraction chain passes through THIS class needs the constructor name
    // already resolvable (#898) — with the placeholder name the case
    // alternative carried unique 0, colliding in the GRIN tag registry and
    // loading garbage fields at runtime.
    ctx.types.class_env.setDictConName(cd.name.unique.value, dict_con_name);

    // Build constructor type: sc1 -> ... -> field1 -> field2 -> ... -> Dict$Class a
    //
    // Superclass dictionary fields come FIRST, before the method fields,
    // mirroring GHC's dictionary layout (#889):
    //   class Eq a => Ord a  ⇒  MkDict$Ord :: Dict$Eq a -> compare_ty -> ... -> Dict$Ord a
    var con_ty: ast_mod.CoreType = dict_result_ty;
    {
        var i = class_info.methods.len;
        while (i > 0) {
            i -= 1;
            const method_htype = class_info.methods[i].ty;
            const method_core_ty = try method_htype.toCore(alloc);
            const p_arg = try alloc.create(ast_mod.CoreType);
            p_arg.* = method_core_ty;
            const p_res = try alloc.create(ast_mod.CoreType);
            p_res.* = con_ty;
            con_ty = ast_mod.CoreType{ .FunTy = .{ .arg = p_arg, .res = p_res } };
        }
    }
    {
        var i = class_info.superclasses.len;
        while (i > 0) {
            i -= 1;
            const p_arg = try alloc.create(ast_mod.CoreType);
            p_arg.* = try dictPlaceholderTy(alloc, class_info.superclasses[i].base);
            const p_res = try alloc.create(ast_mod.CoreType);
            p_res.* = con_ty;
            con_ty = ast_mod.CoreType{ .FunTy = .{ .arg = p_arg, .res = p_res } };
        }
    }

    // Wrap in forall for the class tyvar.
    const fa_body = try alloc.create(ast_mod.CoreType);
    fa_body.* = con_ty;
    con_ty = ast_mod.CoreType{ .ForAllTy = .{ .binder = tyvar_name, .body = fa_body } };

    const con_id = ast_mod.Id{
        .name = dict_con_name,
        .ty = con_ty,
        .span = cd.span,
    };

    try data_decls.append(alloc, .{
        .name = dict_tycon_name,
        .tyvars = try alloc.dupe(Name, &.{tyvar_name}),
        .constructors = try alloc.dupe(ast_mod.Id, &.{con_id}),
        .span = cd.span,
    });

    // ── 2. Method selector functions ──────────────────────────────────
    //
    // For each method at index `i`:
    //   method_i = \dict -> case dict of { MkDict$Class f0 f1 ... -> fi }
    //
    // The selector uses the ORIGINAL method Name so downstream references
    // (from user code) resolve correctly.

    const num_supers = class_info.superclasses.len;
    for (class_info.methods, 0..) |method, method_idx| {
        // Build field binders for the case alternative: superclass dictionary
        // slots first (#889), then one slot per method.
        var field_binders = try alloc.alloc(ast_mod.Id, num_supers + class_info.methods.len);
        for (class_info.superclasses, 0..) |sc, j| {
            field_binders[j] = ast_mod.Id{
                .name = Name{
                    .base = try std.fmt.allocPrint(alloc, "sc{d}", .{j}),
                    .unique = ctx.u_supply.fresh(),
                },
                .ty = try dictPlaceholderTy(alloc, sc.base),
                .span = cd.span,
            };
        }
        for (class_info.methods, 0..) |m, j| {
            const field_name = Name{
                .base = try std.fmt.allocPrint(alloc, "f{d}", .{j}),
                .unique = ctx.u_supply.fresh(),
            };
            field_binders[num_supers + j] = ast_mod.Id{
                .name = field_name,
                .ty = try m.ty.toCore(alloc),
                .span = cd.span,
            };
        }

        // Eta-expand the selector to the full method arity.
        //
        // Without eta-expansion, `showIt = \dict -> case dict of { ... -> f0 }`
        // has arity 1 (just the dict param). But `showIt dict MkA` passes 2
        // arguments, triggering the over-application path which emits a call
        // to `apply` — a function that is not yet defined in the runtime.
        //
        // With eta-expansion: `showIt = \dict x0 -> case dict of { ... -> f0 x0 }`
        // has arity 2, matching the call site and avoiding over-application.
        // This is how GHC generates dictionary selectors.

        // Count the method's own arity from its type (number of Fun arrows).
        const method_arity = countFunArity(method.ty);

        // Create fresh binders for the eta-expanded parameters.
        var eta_binders = try alloc.alloc(ast_mod.Id, method_arity);
        {
            var remaining_ty = method.ty;
            for (0..method_arity) |ei| {
                const chased = remaining_ty.chase();
                const arg_core_ty = switch (chased) {
                    .Fun => |f| try f.arg.toCore(alloc),
                    else => ast_mod.CoreType{ .TyCon = .{ .name = Known.Type.Unit, .args = &.{} } },
                };
                eta_binders[ei] = ast_mod.Id{
                    .name = Name{
                        .base = try std.fmt.allocPrint(alloc, "x{d}", .{ei}),
                        .unique = ctx.u_supply.fresh(),
                    },
                    .ty = arg_core_ty,
                    .span = cd.span,
                };
                remaining_ty = switch (chased) {
                    .Fun => |f| f.res.*,
                    else => remaining_ty,
                };
            }
        }

        // Build the case body: apply the extracted field to eta params.
        // `f_i x0 x1 ...`
        var case_body: *const ast_mod.Expr = blk: {
            const v = try alloc.create(ast_mod.Expr);
            v.* = ast_mod.Expr{ .Var = field_binders[num_supers + method_idx] };
            break :blk v;
        };
        for (eta_binders) |eb| {
            const arg_expr = try alloc.create(ast_mod.Expr);
            arg_expr.* = ast_mod.Expr{ .Var = eb };
            const app_expr = try alloc.create(ast_mod.Expr);
            app_expr.* = ast_mod.Expr{
                .App = .{ .fn_expr = case_body, .arg = arg_expr, .span = cd.span },
            };
            case_body = app_expr;
        }

        // The case alternative: MkDict$Class f0 f1 ... -> f_i x0 x1 ...
        const alt = ast_mod.Alt{
            .con = .{ .DataAlt = dict_con_name },
            .binders = field_binders,
            .body = case_body,
        };

        // The dict parameter binder
        const dict_param_name = Name{
            .base = "dict",
            .unique = ctx.u_supply.fresh(),
        };

        // Dict type for the parameter (use a placeholder — not critical for GRIN)
        const dict_param_ty = ast_mod.CoreType{
            .TyCon = .{ .name = dict_tycon_name, .args = &.{} },
        };
        const dict_param_id = ast_mod.Id{
            .name = dict_param_name,
            .ty = dict_param_ty,
            .span = cd.span,
        };

        // Scrutinee: the dict parameter variable
        const scrutinee = try alloc.create(ast_mod.Expr);
        scrutinee.* = ast_mod.Expr{ .Var = dict_param_id };

        // Result type is the return type after all eta params are applied.
        const result_core_ty = blk: {
            var ty = method.ty;
            for (0..method_arity) |_| {
                const chased = ty.chase();
                ty = switch (chased) {
                    .Fun => |f| f.res.*,
                    else => break,
                };
            }
            break :blk try ty.toCore(alloc);
        };

        // Case expression
        const case_expr = try alloc.create(ast_mod.Expr);
        case_expr.* = ast_mod.Expr{
            .Case = .{
                .scrutinee = scrutinee,
                .binder = dict_param_id,
                .ty = result_core_ty,
                .alts = try alloc.dupe(ast_mod.Alt, &.{alt}),
                .span = cd.span,
            },
        };

        // Build the lambda chain: \dict -> \x0 -> \x1 -> ... -> case ...
        // Start from the innermost (case expr) and wrap with eta params
        // from right to left, then add the dict param outermost.
        var body_expr: *const ast_mod.Expr = case_expr;
        {
            var i = method_arity;
            while (i > 0) {
                i -= 1;
                const lam = try alloc.create(ast_mod.Expr);
                lam.* = ast_mod.Expr{
                    .Lam = .{
                        .binder = eta_binders[i],
                        .body = body_expr,
                        .span = cd.span,
                    },
                };
                body_expr = lam;
            }
        }

        // Outermost lambda: \dict -> ...
        const lam_expr = try alloc.create(ast_mod.Expr);
        lam_expr.* = ast_mod.Expr{
            .Lam = .{
                .binder = dict_param_id,
                .body = body_expr,
                .span = cd.span,
            },
        };

        // The selector binding uses the original method name.
        const selector_ty = if (ctx.types.schemes.get(method.name.unique)) |method_scheme|
            try schemeToCore(alloc, method_scheme)
        else
            try method.ty.toCore(alloc);

        const selector_id = ast_mod.Id{
            .name = method.name,
            .ty = selector_ty,
            .span = cd.span,
        };

        try binds.append(alloc, .{ .NonRec = .{
            .binder = selector_id,
            .rhs = lam_expr,
        } });
    }

    // ── 3. Default method bindings ────────────────────────────────────
    //
    // For each method with `has_default == true` and a non-null default_impl,
    // generate:
    //   default$ClassName$methodName = \dict -> \x1 -> ... -> body
    //
    // where `body` is the compiled default implementation. The dict parameter
    // allows the instance desugarer to reference this binding and pass the
    // instance dictionary when a method is not explicitly provided.

    for (cd.methods) |method| {
        const default_impl = method.default_impl orelse continue;
        if (default_impl.len == 0) continue;

        const default_name = Name{
            .base = try std.fmt.allocPrint(alloc, "default${s}${s}", .{ cd.name.base, method.name.base }),
            .unique = ctx.u_supply.fresh(),
        };

        // Record the default-method name in the ClassEnv so that
        // desugarInstanceDecl — possibly in a *different* module — can reference
        // the same unique when a method is not explicitly provided.  Stored in
        // the (cross-module, serialised) ClassEnv rather than a per-ctx map so
        // that user instances of a Prelude class can find Prelude defaults.
        ctx.types.class_env.setDefaultName(
            cd.name.unique.value,
            method.name.unique.value,
            default_name,
        );

        // Compile the default method body using the pattern match compiler.
        // The default body is a slice of RMatch equations (same as FunBind).
        const method_htype = class_info.methods[0].ty; // Placeholder — use method's own type
        var method_core_ty: ast_mod.CoreType = undefined;

        // Find the correct method info by name.
        for (class_info.methods) |mi| {
            if (mi.name.unique.value == method.name.unique.value) {
                method_core_ty = try mi.ty.toCore(alloc);
                break;
            }
        } else {
            method_core_ty = try method_htype.toCore(alloc);
        }

        // The dictionary lambda binder: \dict -> body
        const dict_param_name = Name{
            .base = "dict",
            .unique = ctx.u_supply.fresh(),
        };
        const dict_param_ty = ast_mod.CoreType{
            .TyCon = .{ .name = dict_tycon_name, .args = &.{} },
        };
        const dict_param_id = ast_mod.Id{
            .name = dict_param_name,
            .ty = dict_param_ty,
            .span = cd.span,
        };

        // Make the default's dictionary parameter visible to evidence
        // resolution while the body is desugared (#898): a superclass
        // method call in the body records a `.param` wanted over the class
        // tyvar (the Pass 0a Rigid, reused by the default-body inference
        // pass), which buildSuperclassEntailment resolves by extracting
        // from this parameter.  Scoped put/remove, mirroring the
        // local-binding dict handling (#875).
        const default_dict_key = DesugarCtx.DictParamKey{
            .class_unique = cd.name.unique.value,
            .tyvar_unique = class_info.tyvar,
        };
        const had_prev_entry = ctx.dict_param_names.contains(default_dict_key);
        if (!had_prev_entry)
            try ctx.dict_param_names.put(alloc, default_dict_key, dict_param_name);
        defer if (!had_prev_entry) {
            _ = ctx.dict_param_names.remove(default_dict_key);
        };

        const raw_body = try desugarMatch(ctx, default_impl, method_core_ty);

        // Thread the dictionary parameter through class method calls in the body.
        // E.g. `doubled x = method1 x + method1 x` becomes
        //       `doubled = \dict -> \x -> (method1 dict) x + (method1 dict) x`
        // This is necessary because default bodies aren't type-checked,
        // so the evidence resolver has no constraint entries for them.
        var method_uniques = try alloc.alloc(u64, class_info.methods.len);
        for (class_info.methods, 0..) |m, mi| {
            method_uniques[mi] = m.name.unique.value;
        }
        const body_expr = try applyDictToClassMethods(alloc, raw_body, method_uniques, dict_param_id);

        const lam_default = try alloc.create(ast_mod.Expr);
        lam_default.* = ast_mod.Expr{
            .Lam = .{
                .binder = dict_param_id,
                .body = body_expr,
                .span = cd.span,
            },
        };

        const default_id = ast_mod.Id{
            .name = default_name,
            .ty = method_core_ty,
            .span = cd.span,
        };

        try binds.append(alloc, .{ .NonRec = .{
            .binder = default_id,
            .rhs = lam_default,
        } });
    }
}

/// Synthesise a Core binding for every record field selector of a data
/// declaration (#853).
///
/// For `data Point = Point { px :: Int, py :: Int }` this emits
///
///   px = \rec -> case rec of { Point f0 f1 -> f0 }
///   py = \rec -> case rec of { Point f0 f1 -> f1 }
///
/// mirroring the dictionary-method selectors built by `desugarClassDecl`.
/// The renamer already bound each selector name and recorded it in
/// `dd.selectors`; the typechecker assigned the selector a scheme.  Here we
/// only supply the implementation.
///
/// The selector is arity-1 (no eta-expansion).  Over-applying a selector whose
/// field is itself a function (`getCallback x arg`) is the general
/// over-application case, not specific to selectors — see #853.
fn synthRecordSelectors(
    ctx: *DesugarCtx,
    dd: renamer_mod.RDataDecl,
    binds: *std.ArrayListUnmanaged(ast_mod.Bind),
) std.mem.Allocator.Error!void {
    if (dd.selectors.count() == 0) return;
    const alloc = ctx.alloc;

    for (dd.constructors) |con| {
        const arity = con.fields.len;
        if (arity == 0) continue;

        // Recover per-field Core types and the result (data) type by peeling
        // the constructor's scheme: `forall vs. t0 -> .. -> t{n-1} -> T vs`.
        const con_scheme = ctx.types.schemes.get(con.name.unique) orelse continue;
        var peeled = try schemeToCore(alloc, con_scheme);
        while (peeled == .ForAllTy) peeled = peeled.ForAllTy.body.*;

        const field_tys = try alloc.alloc(ast_mod.CoreType, arity);
        var ok = true;
        for (0..arity) |j| {
            switch (peeled) {
                .FunTy => |f| {
                    field_tys[j] = f.arg.*;
                    peeled = f.res.*;
                },
                else => {
                    ok = false;
                    break;
                },
            }
        }
        // Defensive: a constructor scheme that does not match the field count
        // (should not happen) — skip rather than emit a malformed selector.
        if (!ok) continue;
        const result_ty = peeled;

        for (con.fields, 0..) |field, idx| {
            if (field != .Record) continue;
            const sel_info = dd.selectors.get(field.Record.name) orelse continue;
            const sel_name = sel_info.name;

            // Field binders f0 .. f{arity-1} for the constructor alternative.
            const field_binders = try alloc.alloc(ast_mod.Id, arity);
            for (0..arity) |j| {
                field_binders[j] = .{
                    .name = .{
                        .base = try std.fmt.allocPrint(alloc, "f{d}", .{j}),
                        .unique = ctx.u_supply.fresh(),
                    },
                    .ty = field_tys[j],
                    .span = con.span,
                };
            }

            // Body: the binder for the selected field.
            const body = try alloc.create(ast_mod.Expr);
            body.* = .{ .Var = field_binders[idx] };

            const alt = ast_mod.Alt{
                .con = .{ .DataAlt = con.name },
                .binders = field_binders,
                .body = body,
            };

            // The lambda/scrutinee binder, of the data type.
            const rec_id = ast_mod.Id{
                .name = .{ .base = "rec", .unique = ctx.u_supply.fresh() },
                .ty = result_ty,
                .span = con.span,
            };
            const scrutinee = try alloc.create(ast_mod.Expr);
            scrutinee.* = .{ .Var = rec_id };

            const case_expr = try alloc.create(ast_mod.Expr);
            case_expr.* = .{ .Case = .{
                .scrutinee = scrutinee,
                .binder = rec_id,
                .ty = field_tys[idx],
                .alts = try alloc.dupe(ast_mod.Alt, &.{alt}),
                .span = con.span,
            } };

            const lam = try alloc.create(ast_mod.Expr);
            lam.* = .{ .Lam = .{ .binder = rec_id, .body = case_expr, .span = con.span } };

            // Prefer the precise scheme the typechecker assigned; otherwise
            // fall back to `result_ty -> field_ty`.
            const sel_ty = if (ctx.types.schemes.get(sel_name.unique)) |s|
                try schemeToCore(alloc, s)
            else blk: {
                const a_ptr = try alloc.create(ast_mod.CoreType);
                a_ptr.* = result_ty;
                const r_ptr = try alloc.create(ast_mod.CoreType);
                r_ptr.* = field_tys[idx];
                break :blk ast_mod.CoreType{ .FunTy = .{ .arg = a_ptr, .res = r_ptr } };
            };

            try binds.append(alloc, .{ .NonRec = .{
                .binder = .{ .name = sel_name, .ty = sel_ty, .span = con.span },
                .rhs = lam,
            } });
        }
    }
}

/// Desugar an instance declaration into a dictionary value binding.
/// Find the `InstanceInfo` for an instance declaration by source span.
///
/// Needed to read the instance's HType head — both for the Rigid context
/// lookup in `desugarInstanceDecl` and to decide the dictionary keying
/// scheme (overlap groups key by full head).
fn findInstanceInfo(
    ctx: *DesugarCtx,
    id_decl: renamer_mod.RInstanceDecl,
) ?class_env_mod.InstanceInfo {
    const instances_for_class = ctx.types.class_env.lookupInstances(id_decl.class_name.unique.value);
    for (instances_for_class) |inst| {
        if (inst.span.startsAt(id_decl.span)) {
            return inst;
        }
    }
    return null;
}

/// Compute the dictionary head-name key for an instance declaration.
/// Convention: `dict$<ClassName>$<HeadType>` keys on this head name.
///
/// Instances that belong to an overlap group (e.g. `Describe [a]` and
/// `Describe {-# OVERLAPPING #-} [Bool]`) key by full head (`List__`,
/// `List_Bool`) so each overlapping instance gets a distinct dictionary;
/// every other instance keeps the simpler head-constructor name, leaving
/// non-overlapping programs byte-identical.
fn instanceDictHeadName(
    ctx: *DesugarCtx,
    id_decl: renamer_mod.RInstanceDecl,
    matched_inst: ?class_env_mod.InstanceInfo,
) std.mem.Allocator.Error![]const u8 {
    const class_env = &ctx.types.class_env;
    if (matched_inst) |mi| {
        if (class_env.inOverlapGroup(id_decl.class_name.unique.value, mi.head))
            return mi.head.canonicalHeadKey(ctx.alloc);
    }
    return instanceHeadName(ctx.alloc, id_decl.instance_type);
}

/// Register the `dict$Class$Head` name for an instance declaration in
/// `ctx.dict_names`.  Called for *every* instance in a pre-pass before any
/// instance method body is desugared, so a body may reference any other
/// instance's dictionary regardless of declaration order (#881).  Without
/// the pre-pass, evidence resolution for a not-yet-registered instance
/// minted a dangling placeholder unique and the program failed at link
/// time (`undefined reference to dict$Eq$Int_NNNN`).
fn registerInstanceDictName(
    ctx: *DesugarCtx,
    id_decl: renamer_mod.RInstanceDecl,
) std.mem.Allocator.Error!void {
    // Skip instances of unknown classes — desugarInstanceDecl ignores them.
    if (ctx.types.class_env.lookupClass(id_decl.class_name.unique.value) == null) return;

    const matched_inst = findInstanceInfo(ctx, id_decl);
    const head_name = try instanceDictHeadName(ctx, id_decl, matched_inst);
    const dict_name = Name{
        .base = try std.fmt.allocPrint(ctx.alloc, "dict${s}${s}", .{ id_decl.class_name.base, head_name }),
        .unique = ctx.u_supply.fresh(),
    };
    // Overwrites an imported dictionary entry for the same key, matching
    // the pre-#881 behaviour: a locally-declared instance owns its key.
    try ctx.dict_names.put(ctx.alloc, .{
        .class_unique = id_decl.class_name.unique.value,
        .head_name = head_name,
    }, dict_name);
}

fn desugarInstanceDecl(
    ctx: *DesugarCtx,
    id_decl: renamer_mod.RInstanceDecl,
    binds: *std.ArrayListUnmanaged(ast_mod.Bind),
) std.mem.Allocator.Error!void {
    const alloc = ctx.alloc;
    const class_env = &ctx.types.class_env;

    // Look up the class to know method order.
    const class_info = class_env.lookupClass(id_decl.class_name.unique.value) orelse return;

    // Reuse the dictionary constructor name from the class declaration.
    // This ensures all instances use the same constructor unique (issue #569).
    const dict_con_name = class_info.dict_con_name;

    const matched_inst = findInstanceInfo(ctx, id_decl);

    // Look up the dictionary name registered by the pre-pass (#881).
    const head_name = try instanceDictHeadName(ctx, id_decl, matched_inst);
    const dict_key = DesugarCtx.DictNameKey{
        .class_unique = id_decl.class_name.unique.value,
        .head_name = head_name,
    };
    const dict_name = ctx.dict_names.get(dict_key) orelse blk: {
        // Defensive: an instance that somehow skipped the pre-pass still
        // gets a usable dictionary name.
        const fresh = Name{
            .base = try std.fmt.allocPrint(alloc, "dict${s}${s}", .{ id_decl.class_name.base, head_name }),
            .unique = ctx.u_supply.fresh(),
        };
        try ctx.dict_names.put(alloc, dict_key, fresh);
        break :blk fresh;
    };

    // If the instance has context constraints (e.g. `Show a => Show [a]`),
    // pre-populate dict_param_names so that evidence resolution inside method
    // bodies can reference the enclosing dictionary parameters.  These names
    // are reused when wrapping the dictionary expression with lambdas below.
    //
    // We key by (class_unique, tyvar_unique) to correctly handle instances
    // with multiple constraints on the same class, e.g.:
    //   instance (Show a, Show b) => Show (Either a b)
    // Without the Rigid unique as part of the key, the second constraint
    // would overwrite the first in the map, causing the wrong dict parameter
    // to be used inside the method body.
    //
    // To obtain the Rigid unique, we look up the InstanceInfo from the
    // ClassEnv (which stores the HType context with Rigid references) and
    // match it to our current instance declaration by source span.
    const inst_context: []const class_env_mod.ClassConstraint =
        if (matched_inst) |mi| mi.context else &.{};

    var context_param_names = try alloc.alloc(Name, id_decl.context.len);
    if (id_decl.context.len > 0) {
        ctx.dict_param_names.clearRetainingCapacity();
        for (id_decl.context, 0..) |assertion, ci| {
            const dpn = Name{
                .base = try std.fmt.allocPrint(alloc, "dict${s}", .{assertion.class_name.base}),
                .unique = ctx.u_supply.fresh(),
            };
            context_param_names[ci] = dpn;
            const tyvar_unique: u64 = if (ci < inst_context.len) blk: {
                const chased = inst_context[ci].ty.*.chase();
                break :blk switch (chased) {
                    .Rigid => |r| r.unique.value,
                    else => 0,
                };
            } else 0;
            try ctx.dict_param_names.put(alloc, .{
                .class_unique = assertion.class_name.unique.value,
                .tyvar_unique = tyvar_unique,
            }, dpn);
        }
    }

    // Build the dictionary value: MkDict$Class method1_impl method2_impl ...
    // For each method in class declaration order, find the binding in the instance.
    // If not found and the class has a default, use a placeholder.
    var method_exprs = try alloc.alloc(*const ast_mod.Expr, class_info.methods.len);
    for (class_info.methods, 0..) |method, i| {
        // Look for this method in the instance bindings
        var found_binding: ?renamer_mod.RInstanceBinding = null;
        for (id_decl.bindings) |binding| {
            if (binding.name.unique.value == method.name.unique.value) {
                found_binding = binding;
                break;
            }
        }

        if (found_binding) |binding| {
            // Desugar the instance method body.
            if (binding.equations.len == 1 and binding.equations[0].patterns.len == 0) {
                // Simple case: no patterns, just an RHS
                const body = try alloc.create(ast_mod.Expr);
                body.* = try desugarRhs(ctx, binding.equations[0].rhs);
                method_exprs[i] = body;
            } else {
                // Use the pattern match compiler for multi-equation / pattern methods
                const method_scheme = ctx.types.schemes.get(method.name.unique) orelse continue;
                const method_core_ty = try schemeToCore(alloc, method_scheme);
                method_exprs[i] = try desugarMatch(ctx, binding.equations, method_core_ty);
            }
        } else if (method.has_default) {
            // Use the compiled default method for this instance.
            // The default method is: default$Class$method = \dict -> \x -> body
            // We need to create an eta-expanded wrapper binding so the
            // dictionary field holds a direct function reference (not a
            // partial application thunk that the LLVM backend can't call
            // through):
            //
            //   _inst$Class$method$Type = \x -> default$Class$method dict$Class$Type x
            //
            // Then the dictionary constructor uses _inst$... as the field.
            //
            // When the instance has a context, `dict$Class$Type` is not a
            // dictionary value but a *function* from the context dictionaries
            // to one (see the lambda wrapping at the end of this function), so
            // the wrapper has to re-supply them before the default method can
            // project a field out of it (#948):
            //
            //   _inst$C$m$W = \dctx -> \x -> default$C$m (dict$C$W dctx) x
            //
            // and the dictionary field becomes `_inst$C$m$W dctx`, applied to
            // the enclosing instance's own context parameters.
            //
            // Look up the name recorded in the ClassEnv during class desugaring
            // so that the reference matches the binding's unique (issue #660).
            // This is read from `MethodInfo.default_name`, which the ClassEnv
            // carries across module boundaries (issue #713).
            const default_method_name = method.default_name orelse {
                // `has_default` is true but no compiled default-binding name was
                // recorded.  This is an internal inconsistency: the class was
                // type-checked with a default but never desugared (or the
                // ClassEnv was not threaded through).  Crash rather than emit a
                // dangling reference.
                std.debug.panic(
                    "desugarInstanceDecl: missing default-method binding for {s}.{s}",
                    .{ id_decl.class_name.base, method.name.base },
                );
            };

            // Count the method arity (excluding the dict param which we supply).
            const method_arity = countFunArity(method.ty);

            // Fresh binders for the instance context dictionaries, local to
            // the wrapper.  The dictionary expression's own context
            // parameters (`context_param_names`) are bound by lambdas that do
            // not scope over this top-level wrapper, so the wrapper cannot
            // reference them directly.
            const dict_placeholder_ty = ast_mod.CoreType{ .TyCon = .{ .name = dict_con_name, .args = &.{} } };
            var wrapper_ctx_binders = try alloc.alloc(ast_mod.Id, id_decl.context.len);
            for (id_decl.context, 0..) |assertion, ci| {
                wrapper_ctx_binders[ci] = .{
                    .name = .{
                        .base = try std.fmt.allocPrint(alloc, "dict${s}", .{assertion.class_name.base}),
                        .unique = ctx.u_supply.fresh(),
                    },
                    .ty = try dictPlaceholderTy(alloc, assertion.class_name.base),
                    .span = id_decl.span,
                };
            }

            // Build: _inst$Class$method$Type = \d0 .. \x0 -> ... -> default$... (dict$... d0 ..) x0 ...
            var wrapper_body: *const ast_mod.Expr = blk_fn: {
                // Start with: default$Class$method
                var expr: *const ast_mod.Expr = blk_def: {
                    const e = try alloc.create(ast_mod.Expr);
                    e.* = .{ .Var = .{
                        .name = default_method_name,
                        .ty = try method.ty.toCore(alloc),
                        .span = id_decl.span,
                    } };
                    break :blk_def e;
                };
                // The instance dictionary, saturated with its context.
                var dict_ref: *const ast_mod.Expr = blk_dict: {
                    const d = try alloc.create(ast_mod.Expr);
                    d.* = .{ .Var = .{
                        .name = dict_name,
                        .ty = dict_placeholder_ty,
                        .span = id_decl.span,
                    } };
                    break :blk_dict d;
                };
                for (wrapper_ctx_binders) |ctx_binder| {
                    const arg = try alloc.create(ast_mod.Expr);
                    arg.* = .{ .Var = ctx_binder };
                    const app = try alloc.create(ast_mod.Expr);
                    app.* = .{ .App = .{
                        .fn_expr = dict_ref,
                        .arg = arg,
                        .span = id_decl.span,
                    } };
                    dict_ref = app;
                }
                const app_dict = try alloc.create(ast_mod.Expr);
                app_dict.* = .{ .App = .{
                    .fn_expr = expr,
                    .arg = dict_ref,
                    .span = id_decl.span,
                } };
                expr = app_dict;
                break :blk_fn expr;
            };

            // Create eta binders and apply them.
            var eta_binders = try alloc.alloc(ast_mod.Id, method_arity);
            {
                var remaining_ty = method.ty;
                for (0..method_arity) |ei| {
                    const chased = remaining_ty.chase();
                    const arg_core_ty = switch (chased) {
                        .Fun => |f| try f.arg.toCore(alloc),
                        else => ast_mod.CoreType{ .TyCon = .{ .name = Known.Type.Unit, .args = &.{} } },
                    };
                    eta_binders[ei] = ast_mod.Id{
                        .name = Name{
                            .base = try std.fmt.allocPrint(alloc, "eta{d}", .{ei}),
                            .unique = ctx.u_supply.fresh(),
                        },
                        .ty = arg_core_ty,
                        .span = id_decl.span,
                    };
                    // Apply eta binder: expr eta_i
                    const arg_ref = try alloc.create(ast_mod.Expr);
                    arg_ref.* = .{ .Var = eta_binders[ei] };
                    const app = try alloc.create(ast_mod.Expr);
                    app.* = .{ .App = .{
                        .fn_expr = wrapper_body,
                        .arg = arg_ref,
                        .span = id_decl.span,
                    } };
                    wrapper_body = app;
                    remaining_ty = switch (chased) {
                        .Fun => |f| f.res.*,
                        else => remaining_ty,
                    };
                }
            }

            // Wrap with lambdas: \d0 -> ... -> \eta0 -> \eta1 -> ... -> body
            {
                var k = method_arity;
                while (k > 0) {
                    k -= 1;
                    const lam = try alloc.create(ast_mod.Expr);
                    lam.* = .{ .Lam = .{
                        .binder = eta_binders[k],
                        .body = wrapper_body,
                        .span = id_decl.span,
                    } };
                    wrapper_body = lam;
                }
                var c = wrapper_ctx_binders.len;
                while (c > 0) {
                    c -= 1;
                    const lam = try alloc.create(ast_mod.Expr);
                    lam.* = .{ .Lam = .{
                        .binder = wrapper_ctx_binders[c],
                        .body = wrapper_body,
                        .span = id_decl.span,
                    } };
                    wrapper_body = lam;
                }
            }

            // Create the wrapper binding name.
            const wrapper_name = Name{
                .base = try std.fmt.allocPrint(alloc, "_inst${s}${s}${s}", .{
                    id_decl.class_name.base,
                    method.name.base,
                    head_name,
                }),
                .unique = ctx.u_supply.fresh(),
            };
            const wrapper_id = ast_mod.Id{
                .name = wrapper_name,
                .ty = try method.ty.toCore(alloc),
                .span = id_decl.span,
            };

            // Emit the wrapper as a top-level binding.
            try binds.append(alloc, .{ .NonRec = .{
                .binder = wrapper_id,
                .rhs = wrapper_body,
            } });

            // Use the wrapper in the dictionary constructor, supplying this
            // instance's own context dictionaries.
            var wrapper_ref: *const ast_mod.Expr = blk_ref: {
                const w = try alloc.create(ast_mod.Expr);
                w.* = .{ .Var = wrapper_id };
                break :blk_ref w;
            };
            for (context_param_names, 0..) |ctx_param, ci| {
                const arg = try alloc.create(ast_mod.Expr);
                arg.* = .{ .Var = .{
                    .name = ctx_param,
                    .ty = try dictPlaceholderTy(alloc, id_decl.context[ci].class_name.base),
                    .span = id_decl.span,
                } };
                const app = try alloc.create(ast_mod.Expr);
                app.* = .{ .App = .{
                    .fn_expr = wrapper_ref,
                    .arg = arg,
                    .span = id_decl.span,
                } };
                wrapper_ref = app;
            }
            method_exprs[i] = wrapper_ref;
        } else {
            // Missing method with no default — emit diagnostic.
            const msg = try std.fmt.allocPrint(
                alloc,
                "missing method `{s}` in instance `{s} {s}`",
                .{ method.name.base, id_decl.class_name.base, head_name },
            );
            try ctx.diags.emit(alloc, .{
                .severity = .@"error",
                .code = .type_error,
                .span = id_decl.span,
                .message = msg,
            });
            // Use error expression as placeholder
            const err_expr = try alloc.create(ast_mod.Expr);
            err_expr.* = ast_mod.Expr{
                .Var = ast_mod.Id{
                    .name = Known.Fn.@"error",
                    .ty = try method.ty.toCore(alloc),
                    .span = id_decl.span,
                },
            };
            method_exprs[i] = err_expr;
        }
    }

    // Superclass dictionary arguments (#889): for `instance C τ` where
    // `class S a => C a`, the dictionary embeds the `S τ` dictionary as its
    // first field(s).  The evidence was solved during type inference from
    // the wanted `S τ` pushed at the instance declaration (keyed by the
    // class unique + instance span); a missing superclass instance already
    // produced an E002 diagnostic there, so the fallback here only guards
    // against desugaring after a reported type error.
    const superclass_names = class_env.superclasses(id_decl.class_name.unique.value);
    var super_exprs = try alloc.alloc(*const ast_mod.Expr, superclass_names.len);
    for (superclass_names, 0..) |sc_name, j| {
        const ev_key = DesugarCtx.EvidenceKey{
            .var_unique = id_decl.class_name.unique.value,
            .span_file_id = id_decl.span.start.file_id,
            .span_start_line = id_decl.span.start.line,
            .span_start_col = id_decl.span.start.column,
            .class_unique = sc_name.unique.value,
        };
        if (ctx.evidence_map.get(ev_key)) |ev| {
            super_exprs[j] = try buildDictExpr(ctx, ev, id_decl.span);
        } else {
            // Best-effort fallback: reference the superclass dictionary at
            // the same head directly.
            const sc_dict = lookupDictName(&ctx.dict_names, sc_name.unique.value, head_name) orelse Name{
                .base = try std.fmt.allocPrint(alloc, "dict${s}${s}", .{ sc_name.base, head_name }),
                .unique = .{ .value = 0 },
            };
            const v = try alloc.create(ast_mod.Expr);
            v.* = .{ .Var = .{
                .name = sc_dict,
                .ty = try dictPlaceholderTy(alloc, sc_name.base),
                .span = id_decl.span,
            } };
            super_exprs[j] = v;
        }
    }

    // Build: MkDict$Class sc1 ... method1 method2 ...
    // This is a chain of App nodes: (((MkDict$Class sc1) m1) m2) ...
    const con_ty = ast_mod.CoreType{ .TyCon = .{ .name = dict_con_name, .args = &.{} } };
    var dict_expr: *const ast_mod.Expr = blk: {
        const p = try alloc.create(ast_mod.Expr);
        p.* = ast_mod.Expr{
            .Var = ast_mod.Id{
                .name = dict_con_name,
                .ty = con_ty,
                .span = id_decl.span,
            },
        };
        break :blk p;
    };

    for (super_exprs) |sc_expr| {
        const app = try alloc.create(ast_mod.Expr);
        app.* = ast_mod.Expr{
            .App = .{
                .fn_expr = dict_expr,
                .arg = sc_expr,
                .span = id_decl.span,
            },
        };
        dict_expr = app;
    }

    for (method_exprs) |method_expr| {
        const app = try alloc.create(ast_mod.Expr);
        app.* = ast_mod.Expr{
            .App = .{
                .fn_expr = dict_expr,
                .arg = method_expr,
                .span = id_decl.span,
            },
        };
        dict_expr = app;
    }

    // If the instance has context constraints, wrap the dictionary expression
    // with lambdas for each constraint.  E.g. for `instance Show a => Show [a]`:
    //   dict$Show$List = \dict$Show -> MkDict$Show (\xs -> showListWith dict$Show xs)
    // This makes the dictionary a function that accepts the sub-dictionaries.
    if (id_decl.context.len > 0) {
        var i = id_decl.context.len;
        while (i > 0) {
            i -= 1;
            const dict_param_ty = ast_mod.CoreType{ .TyCon = .{
                .name = Name{
                    .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{id_decl.context[i].class_name.base}),
                    .unique = .{ .value = 0 },
                },
                .args = &.{},
            } };
            const wrapped = try alloc.create(ast_mod.Expr);
            wrapped.* = .{ .Lam = .{
                .binder = .{
                    .name = context_param_names[i],
                    .ty = dict_param_ty,
                    .span = id_decl.span,
                },
                .body = dict_expr,
                .span = id_decl.span,
            } };
            dict_expr = wrapped;
        }
    }

    // The dictionary binding type (placeholder — not critical for GRIN translation).
    const dict_ty = ast_mod.CoreType{ .TyCon = .{ .name = dict_con_name, .args = &.{} } };
    const dict_id = ast_mod.Id{
        .name = dict_name,
        .ty = dict_ty,
        .span = id_decl.span,
    };

    try binds.append(alloc, .{ .NonRec = .{
        .binder = dict_id,
        .rhs = dict_expr,
    } });
}

/// Extract a string name from an instance head type for dictionary naming.
/// E.g., `Int` → "Int", `[a]` → "List", `(a, b)` → "Tuple2".
fn instanceHeadName(alloc: std.mem.Allocator, ty: @import("../frontend/ast.zig").Type) std.mem.Allocator.Error![]const u8 {
    return switch (ty) {
        // The bare list type constructor — `instance Functor []` — must
        // spell its head the same way `[a]` does, or the two derivation
        // paths mint different dictionary symbols for the same instance
        // and the link fails (#926).
        .Con => |qname| if (std.mem.eql(u8, qname.name, "[]"))
            try alloc.dupe(u8, "List")
        else
            try alloc.dupe(u8, qname.name),
        .App => |parts| if (parts.len > 0) instanceHeadName(alloc, parts[0].*) else try alloc.dupe(u8, "Unknown"),
        .List => try alloc.dupe(u8, "List"),
        // Arity-qualified so distinct tuple widths get distinct dictionaries.
        // Must match `htypeHeadName`'s spelling for the corresponding tuple
        // type constructor (#927).
        .Tuple => |parts| try alloc.dupe(u8, Known.Con.tupleHeadName(parts.len) orelse "Tuple"),
        .Paren => |inner| instanceHeadName(alloc, inner.*),
        .Var => |name| try alloc.dupe(u8, name),
        .Fun, .Forall, .IParam => try alloc.dupe(u8, "Unknown"),
    };
}

// ── Dictionary-passing helpers ─────────────────────────────────────────

/// Build the evidence map from solved constraints in `ModuleTypes`.
///
/// Iterates over `wanted_constraints` and for each `Class` constraint that
/// has both a `var_unique` and resolved `evidence`, inserts an entry keyed
/// by `(var_unique, span_start, class_unique)`.
fn buildEvidenceMap(ctx: *DesugarCtx) std.mem.Allocator.Error!void {
    for (ctx.types.wanted_constraints.items) |c| {
        switch (c) {
            .Class => |cc| {
                const ev = cc.evidence orelse continue;
                const vu = cc.var_unique orelse continue;
                const key = DesugarCtx.EvidenceKey{
                    .var_unique = vu.value,
                    .span_file_id = cc.span.start.file_id,
                    .span_start_line = cc.span.start.line,
                    .span_start_col = cc.span.start.column,
                    .class_unique = cc.class_name.unique.value,
                };
                try ctx.evidence_map.put(ctx.alloc, key, ev);
            },
            .Eq => {},
        }
    }
}

/// Wrap a function body with dictionary lambda parameters for each class
/// constraint in the function's type scheme.
///
/// For `f :: Eq a => a -> Bool`, this transforms `\x -> body` into
/// `\dict$Eq -> \x -> body`, where `dict$Eq` is a fresh binder for the
/// Eq dictionary parameter.
fn wrapWithDictLambdas(
    ctx: *DesugarCtx,
    scheme: env_mod.TyScheme,
    body: *const ast_mod.Expr,
    span: SourceSpan,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    if (scheme.constraints.len == 0) return body;

    const alloc = ctx.alloc;
    var current: *const ast_mod.Expr = body;

    // Wrap in reverse order so the first constraint is the outermost lambda.
    var i = scheme.constraints.len;
    while (i > 0) {
        i -= 1;
        const constraint = scheme.constraints[i];

        // Reuse the pre-populated name if available (set before body desugaring),
        // otherwise generate a fresh one.
        const cty_chased = constraint.ty.*.chase();
        const cty_unique: u64 = switch (cty_chased) {
            .Rigid => |r| r.unique.value,
            else => 0,
        };
        const dict_param_name = ctx.dict_param_names.get(.{
            .class_unique = constraint.class_name.unique.value,
            .tyvar_unique = cty_unique,
        }) orelse Name{
            .base = try std.fmt.allocPrint(alloc, "dict${s}", .{constraint.class_name.base}),
            .unique = ctx.u_supply.fresh(),
        };

        // The dictionary parameter type is a placeholder.
        // A full implementation would compute the proper dictionary type.
        const dict_ty = ast_mod.CoreType{ .TyCon = .{
            .name = Name{
                .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{constraint.class_name.base}),
                .unique = .{ .value = 0 },
            },
            .args = &.{},
        } };

        const wrapped = try alloc.create(ast_mod.Expr);
        wrapped.* = .{ .Lam = .{
            .binder = .{ .name = dict_param_name, .ty = dict_ty, .span = span },
            .body = current,
            .span = span,
        } };
        current = wrapped;
    }

    return current;
}

/// Placeholder Core type for a class dictionary: `Dict$<Class>` with a zero
/// unique.  Dictionary types are not consulted by GRIN translation, matching
/// the existing convention throughout this file.
fn dictPlaceholderTy(alloc: std.mem.Allocator, class_base: []const u8) std.mem.Allocator.Error!ast_mod.CoreType {
    return .{ .TyCon = .{
        .name = Name{
            .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{class_base}),
            .unique = .{ .value = 0 },
        },
        .args = &.{},
    } };
}

/// One step of a superclass extraction chain: at class `info`, select the
/// `super_index`-th superclass dictionary field.
const SuperStep = struct {
    info: class_env_mod.ClassInfo,
    super_index: usize,
};

/// Depth-first search through the superclass graph from `from_unique` to
/// `target_unique`, recording the extraction steps in `path`.  The `path`
/// doubles as the visited set (H2010 forbids superclass cycles, but user
/// input is untrusted — a cycle must not hang the compiler).
fn findSuperclassPath(
    ctx: *DesugarCtx,
    from_unique: u64,
    target_unique: u64,
    path: *std.ArrayListUnmanaged(SuperStep),
) std.mem.Allocator.Error!bool {
    for (path.items) |step| {
        if (step.info.name.unique.value == from_unique) return false;
    }
    const info = ctx.types.class_env.lookupClass(from_unique) orelse return false;
    for (info.superclasses, 0..) |sc, idx| {
        try path.append(ctx.alloc, .{ .info = info, .super_index = idx });
        if (sc.unique.value == target_unique) return true;
        if (try findSuperclassPath(ctx, sc.unique.value, target_unique, path)) return true;
        _ = path.pop();
    }
    return false;
}

/// Emit `case <dict_expr> of MkDict$C sc0 .. scK f0 .. fN -> sc_<super_index>`
/// — extract one superclass dictionary field from a dictionary value (#889).
fn extractSuperclassField(
    ctx: *DesugarCtx,
    dict_expr: *const ast_mod.Expr,
    step: SuperStep,
    span: SourceSpan,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    const alloc = ctx.alloc;
    const info = step.info;
    const total_fields = info.superclasses.len + info.methods.len;

    var binders = try alloc.alloc(ast_mod.Id, total_fields);
    for (0..total_fields) |j| {
        binders[j] = ast_mod.Id{
            .name = Name{
                .base = try std.fmt.allocPrint(alloc, "d{d}", .{j}),
                .unique = ctx.u_supply.fresh(),
            },
            .ty = try dictPlaceholderTy(alloc, info.name.base),
            .span = span,
        };
    }

    const body = try alloc.create(ast_mod.Expr);
    body.* = ast_mod.Expr{ .Var = binders[step.super_index] };

    const alt = ast_mod.Alt{
        .con = .{ .DataAlt = info.dict_con_name },
        .binders = binders,
        .body = body,
    };

    const case_binder = ast_mod.Id{
        .name = Name{ .base = "dict", .unique = ctx.u_supply.fresh() },
        .ty = try dictPlaceholderTy(alloc, info.name.base),
        .span = span,
    };

    const case_expr = try alloc.create(ast_mod.Expr);
    case_expr.* = ast_mod.Expr{ .Case = .{
        .scrutinee = dict_expr,
        .binder = case_binder,
        .ty = try dictPlaceholderTy(alloc, info.superclasses[step.super_index].base),
        .alts = try alloc.dupe(ast_mod.Alt, &.{alt}),
        .span = span,
    } };
    return case_expr;
}

/// Superclass entailment at dictionary-parameter resolution (#889).
///
/// A wanted constraint `C a` over a rigid `a` that is NOT one of the
/// enclosing binding's dictionary parameters may still be entailed by one of
/// them: for `f :: Ord a => ...` calling `(==)`, the wanted `Eq a` is
/// satisfied by extracting the Eq dictionary embedded in the Ord dictionary
/// parameter.  Search the given params for one whose class reaches
/// `target_class` through the superclass graph and emit the extraction
/// chain.  Returns null when no given entails the constraint.
fn buildSuperclassEntailment(
    ctx: *DesugarCtx,
    target_class: Name,
    tyvar_unique: u64,
    span: SourceSpan,
) std.mem.Allocator.Error!?*const ast_mod.Expr {
    const alloc = ctx.alloc;
    var it = ctx.dict_param_names.iterator();
    while (it.next()) |entry| {
        if (entry.key_ptr.tyvar_unique != tyvar_unique) continue;
        if (entry.key_ptr.class_unique == target_class.unique.value) continue;

        var path = std.ArrayListUnmanaged(SuperStep).empty;
        defer path.deinit(alloc);
        if (!try findSuperclassPath(ctx, entry.key_ptr.class_unique, target_class.unique.value, &path)) continue;

        const given_class = ctx.types.class_env.lookupClass(entry.key_ptr.class_unique) orelse continue;
        var expr: *const ast_mod.Expr = blk: {
            const v = try alloc.create(ast_mod.Expr);
            v.* = .{ .Var = .{
                .name = entry.value_ptr.*,
                .ty = try dictPlaceholderTy(alloc, given_class.name.base),
                .span = span,
            } };
            break :blk v;
        };
        for (path.items) |step| {
            expr = try extractSuperclassField(ctx, expr, step, span);
        }
        return expr;
    }
    return null;
}

/// Convert a `DictEvidence` to a Core expression.
///
/// - `instance`: looks up the dictionary name from `ctx.dict_names` and
///   returns a `Var` reference.
/// - `param`: returns a `Var` referencing the enclosing function's
///   dictionary parameter (identified by class name); when the class is not
///   a direct parameter, falls back to superclass entailment (#889).
fn buildDictExpr(
    ctx: *DesugarCtx,
    evidence: *const solver_mod.DictEvidence,
    span: SourceSpan,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    const alloc = ctx.alloc;
    switch (evidence.*) {
        .instance => |inst| {
            // Look up the dictionary name.  For an instance in an overlap
            // group the solver supplies the selected instance's full-head key
            // (e.g. `List_Bool`); otherwise fall back to the head-constructor
            // name of the target type.
            const head_name = inst.inst_head_key orelse htypeHeadName(inst.head_ty);
            const dict_name = lookupDictName(&ctx.dict_names, inst.class_name.unique.value, head_name);

            if (dict_name) |dn| {
                var node = try alloc.create(ast_mod.Expr);
                const dict_ty = ast_mod.CoreType{ .TyCon = .{
                    .name = Name{
                        .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{inst.class_name.base}),
                        .unique = .{ .value = 0 },
                    },
                    .args = &.{},
                } };
                node.* = .{ .Var = .{ .name = dn, .ty = dict_ty, .span = span } };

                // Apply context evidence as arguments for constrained instances.
                // E.g. for `Show [Int]` resolved via `instance Show a => Show [a]`,
                // the context_evidence contains [Show Int], so we generate:
                //   dict$Show$List dict$Show$Int
                for (inst.context_evidence) |ctx_ev| {
                    const sub_dict = try buildDictExpr(ctx, &ctx_ev, span);
                    const app = try alloc.create(ast_mod.Expr);
                    app.* = .{ .App = .{
                        .fn_expr = node,
                        .arg = sub_dict,
                        .span = span,
                    } };
                    node = app;
                }

                return node;
            } else {
                // Dictionary not found — emit a placeholder.
                // This can happen if the instance was not in scope.
                const node = try alloc.create(ast_mod.Expr);
                const name = Name{
                    .base = try std.fmt.allocPrint(alloc, "dict${s}${s}", .{ inst.class_name.base, head_name }),
                    .unique = ctx.u_supply.fresh(),
                };
                node.* = .{ .Var = .{
                    .name = name,
                    .ty = ast_mod.CoreType{ .TyCon = .{
                        .name = Name{ .base = "Dict", .unique = .{ .value = 0 } },
                        .args = &.{},
                    } },
                    .span = span,
                } };
                return node;
            }
        },
        .param => |p| {
            // Reference the dictionary parameter of the enclosing function.
            // Look up the actual unique from dict_param_names, which was
            // populated by desugarInstanceDecl / the FunBind path before
            // body desugaring.  The compound key (class_unique, tyvar_unique)
            // correctly identifies which parameter to use when the same class
            // appears multiple times, e.g. `(Show a, Show b) =>`.
            const dict_param_name = if (ctx.dict_param_names.get(.{
                .class_unique = p.class_name.unique.value,
                .tyvar_unique = p.tyvar_unique,
            })) |name|
                name
            else if (try buildSuperclassEntailment(ctx, p.class_name, p.tyvar_unique, span)) |extracted|
                // Not a direct dictionary parameter, but entailed by one
                // through the superclass graph (#889).
                return extracted
            else
                Name{
                    .base = try std.fmt.allocPrint(alloc, "dict${s}", .{p.class_name.base}),
                    .unique = .{ .value = 0 },
                };
            const node = try alloc.create(ast_mod.Expr);
            node.* = .{ .Var = .{
                .name = dict_param_name,
                .ty = ast_mod.CoreType{ .TyCon = .{
                    .name = Name{
                        .base = try std.fmt.allocPrint(alloc, "Dict${s}", .{p.class_name.base}),
                        .unique = .{ .value = 0 },
                    },
                    .args = &.{},
                } },
                .span = span,
            } };
            return node;
        },
    }
}

/// Linear scan lookup for dictionary names.
///
/// Works around an issue where `ArrayHashMap.get()` fails to find
/// entries that were seeded from an external map (likely a hash
/// function inconsistency when keys are copied between maps).
fn lookupDictName(map: *const DesugarCtx.DictNameMap, class_unique: u64, head_name: []const u8) ?Name {
    for (map.keys(), map.values()) |k, v| {
        if (k.class_unique == class_unique and std.mem.eql(u8, k.head_name, head_name)) {
            return v;
        }
    }
    return null;
}

/// Extract a base name from an HType for dictionary name lookup.
/// Maps concrete types to their base name string (e.g. `Con(Int)` → "Int").
fn htypeHeadName(ty: htype_mod.HType) []const u8 {
    const chased = ty.chase();
    return switch (chased) {
        // `[]` and the tuple constructors are written in surface syntax that
        // is not a legal identifier, so both name-derivation paths agree on a
        // spelled-out stand-in.  `instanceHeadName` produces the same strings
        // from the AST side; they must not drift apart (#927).
        .Con => |c| if (std.mem.eql(u8, c.name.base, "[]"))
            "List"
        else if (Known.Con.tupleHeadNameForCon(c.name.base)) |head|
            head
        else
            c.name.base,
        .Rigid => |r| r.base,
        .AppTy => |a| htypeHeadName(a.head.*),
        .Meta => "Meta",
        .Fun => "Fun",
        .ForAll => "ForAll",
    };
}

/// The `>>=` / `>>` expressions a `do` block sequences with.
///
/// Each is a fully-formed Core expression: for a dictionary-dispatched monad
/// it is the class-method selector already applied to its `Monad` dictionary,
/// so the caller only has to supply the action and the continuation.  An
/// operator the block's §3.14 translation does not use is `null` at the
/// renamer level and gets an unused structural placeholder here.
const DoMonadOps = struct {
    bind: *const ast_mod.Expr,
    then: *const ast_mod.Expr,
};

/// Key span for a do-block's `Monad m` evidence.  Must match
/// `infer.doEvidenceSpan` — the block's identity lives in its
/// `evidence_unique`, not in a span.
fn doEvidenceSpan() SourceSpan {
    return syntheticSpan();
}

/// Decide how a `do` block sequences and build its `>>=` / `>>` operators.
///
/// Two lowerings, chosen by the solved `Monad` dictionary (#926):
///
///   * **`IO`, or no dictionary at all** — emit the wired-in do-notation
///     names (`Known.Fn.bind` / `Known.Fn.then`).  GRIN lowers those to a
///     structural `Bind`, which *is* an IO bind in an imperative monadic IR;
///     there is nothing for a dictionary to add.  The no-dictionary case
///     covers boot modules compiled with `NoImplicitPrelude`, where `>>=` is
///     not a class method yet.
///   * **Anything else** — emit the `Monad` class methods applied to the
///     solved dictionary, so `Maybe`, `Either e`, `[]` and user instances all
///     work.
///
/// `IO`'s instance is a real one (`instance Monad IO` in `GHC.Base`); it is
/// what a *named* `>>=` at `IO` resolves to.  Only the `do` lowering
/// short-circuits it.
/// tracked in: https://github.com/adinapoli/rusholme/issues/941
fn resolveDoMonadOps(
    ctx: *DesugarCtx,
    bind_name: ?Name,
    then_name: ?Name,
    evidence_unique: naming_mod.Unique,
) std.mem.Allocator.Error!DoMonadOps {
    return .{
        .bind = try resolveDoMonadOp(ctx, bind_name, Known.Fn.bind, evidence_unique),
        .then = try resolveDoMonadOp(ctx, then_name, Known.Fn.then, evidence_unique),
    };
}

/// Resolve one do-notation operator independently: `null` (not needed by
/// the block's translation) and the wired-in fallback yield the structural
/// placeholder; a resolved zero-constraint operator emits its own `Var`; a
/// solved non-`IO` monad dictionary produces `method dict`.
fn resolveDoMonadOp(
    ctx: *DesugarCtx,
    maybe_name: ?Name,
    structural_name: Name,
    evidence_unique: naming_mod.Unique,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    const alloc = ctx.alloc;
    const dummy_ty = ast_mod.CoreType{ .TyVar = Name{ .base = "_t", .unique = .{ .value = 0 } } };

    // `null` means the block's §3.14 translation never mentions this
    // operator and the placeholder is discarded by `desugarExpr`.
    const name = maybe_name orelse return varExpr(alloc, structural_name, dummy_ty);

    if (ctx.types.schemes.get(name.unique)) |scheme| {
        // A zero-constraint scheme is an ordinary resolved function, e.g. a
        // user operator shadowing Prelude's `>>`/`>>=`.  Emit it under its
        // own name rather than replacing it with the wired structural one.
        if (scheme.constraints.len == 0)
            return varExpr(alloc, name, try schemeToCore(alloc, scheme));

        const evidences = try findEvidenceForVar(ctx, evidence_unique.value, doEvidenceSpan(), scheme);
        if (evidences.len != 1) return varExpr(alloc, structural_name, dummy_ty);
        const ev = evidences[0];

        // `IO` keeps the structural lowering.
        switch (ev.*) {
            .instance => |inst| {
                if (std.mem.eql(u8, htypeHeadName(inst.head_ty), "IO"))
                    return varExpr(alloc, structural_name, dummy_ty);
            },
            else => {},
        }

        const dict = try buildDictExpr(ctx, ev, doEvidenceSpan());
        return try applyDict(ctx, name, scheme, dict);
    }

    // A `let`-bound operator has only a monomorphic `local_binders` entry
    // (unconstrained local schemes are not copied into `ModuleTypes.schemes`).
    if (ctx.types.local_binders.get(name.unique)) |ty_ptr| {
        return varExpr(alloc, name, try htypeToCore(alloc, ty_ptr));
    }

    // No scheme: the wired-in `Known.Fn.bind`/`then` fallback (boot modules
    // or Prelude-less compilation) keeps its structural lowering.
    return varExpr(alloc, structural_name, dummy_ty);
}

/// Build a Core variable expression with a synthetic span.
fn varExpr(alloc: std.mem.Allocator, name: Name, ty: ast_mod.CoreType) std.mem.Allocator.Error!*const ast_mod.Expr {
    const node = try alloc.create(ast_mod.Expr);
    node.* = .{ .Var = .{ .name = name, .ty = ty, .span = syntheticSpan() } };
    return node;
}

/// Build `Var(method) dict` — a class-method selector saturated with its
/// dictionary argument.
fn applyDict(
    ctx: *DesugarCtx,
    method: Name,
    scheme: env_mod.TyScheme,
    dict: *const ast_mod.Expr,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    const alloc = ctx.alloc;
    const method_var = try alloc.create(ast_mod.Expr);
    method_var.* = .{ .Var = .{
        .name = method,
        .ty = try schemeToCore(alloc, scheme),
        .span = syntheticSpan(),
    } };
    const app = try alloc.create(ast_mod.Expr);
    app.* = .{ .App = .{
        .fn_expr = method_var,
        .arg = dict,
        .span = syntheticSpan(),
    } };
    return app;
}

/// Look up all solved evidence entries for a given variable use site.
///
/// Returns the evidence entries keyed by `(var_unique, span)` that match
/// the given variable and span. Used by `desugarExpr` to find which
/// dictionary arguments to insert at a method call site.
fn findEvidenceForVar(
    ctx: *const DesugarCtx,
    var_unique: u64,
    span: SourceSpan,
    scheme: env_mod.TyScheme,
) std.mem.Allocator.Error![]const *const solver_mod.DictEvidence {
    if (scheme.constraints.len == 0) return &.{};

    var result = std.ArrayListUnmanaged(*const solver_mod.DictEvidence).empty;
    for (scheme.constraints) |constraint| {
        const key = DesugarCtx.EvidenceKey{
            .var_unique = var_unique,
            .span_file_id = span.start.file_id,
            .span_start_line = span.start.line,
            .span_start_col = span.start.column,
            .class_unique = constraint.class_name.unique.value,
        };
        if (ctx.evidence_map.get(key)) |ev| {
            try result.append(ctx.alloc, ev);
        }
    }
    return try result.toOwnedSlice(ctx.alloc);
}

/// Peephole for #140: fold `fromInteger @Int <IntLit>` to the bare literal.
///
/// At the `Int` instance `fromInteger` is the identity (`instance Num Int`
/// defines `fromInteger = intIdentity`), so `fromInteger n :: Int` ≡ `n`.
/// Beyond removing a redundant dictionary call, this keeps an integer literal
/// an *atomic* operand instead of a nested application `fromInteger n`: the
/// GRIN lazy-argument lowering suspends atomic-argument calls as thunks but
/// evaluates nested-application arguments eagerly, so without this fold a
/// lazily-demanded literal argument (e.g. `myConst x (loop 0)`) would be
/// forced and could diverge.  That general nested-application laziness gap is
/// pre-existing and tracked in #913.
///
/// Only the concrete `Num Int` *instance* is folded.  A polymorphic `Num a =>`
/// use resolves to `.param` evidence and is left untouched; `Num Double`
/// widens through `intToDouble` (not the identity) and is never folded.
/// Returns the desugared literal on a hit, `null` otherwise.
fn tryFoldFromIntegerAtInt(
    ctx: *DesugarCtx,
    fn_expr: *const renamer_mod.RExpr,
    arg_expr: *const renamer_mod.RExpr,
) std.mem.Allocator.Error!?*ast_mod.Expr {
    const fn_var = switch (fn_expr.*) {
        .Var => |v| v,
        else => return null,
    };
    if (fn_var.name.unique.value != Known.Fn.fromInteger.unique.value) return null;
    switch (arg_expr.*) {
        .Lit => |l| switch (l) {
            .Int => {},
            else => return null,
        },
        else => return null,
    }
    const scheme = ctx.types.schemes.get(fn_var.name.unique) orelse return null;
    const evidences = try findEvidenceForVar(ctx, fn_var.name.unique.value, fn_var.span, scheme);
    for (evidences) |ev| {
        switch (ev.*) {
            .instance => |inst| {
                if (std.mem.eql(u8, htypeHeadName(inst.head_ty), "Int")) {
                    return try desugarExpr(ctx, arg_expr.*);
                }
            },
            else => {},
        }
    }
    return null;
}

/// Wrap the hidden `enumFrom*` function reference behind arithmetic-
/// sequence sugar (`[n..]`, `[n..m]`, …) with its solved dictionary
/// evidence, mirroring what `desugarExpr` does for ordinary
/// class-method `Var` occurrences. The typechecker records the wanted
/// `Enum` constraint keyed by the sugar node's span and the renamer-
/// attached `fn_name` unique (see infer.zig `constrainEnumSugar`).
fn applyEnumSugarEvidence(
    ctx: *DesugarCtx,
    fn_var: *const ast_mod.Expr,
    fn_name: Name,
    span: SourceSpan,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    const scheme = ctx.types.schemes.get(fn_name.unique) orelse return fn_var;
    const evidences = try findEvidenceForVar(ctx, fn_name.unique.value, span, scheme);
    var current = fn_var;
    for (evidences) |ev| {
        const dict_arg = try buildDictExpr(ctx, ev, span);
        const app_node = try ctx.alloc.create(ast_mod.Expr);
        app_node.* = .{ .App = .{
            .fn_expr = current,
            .arg = dict_arg,
            .span = span,
        } };
        current = app_node;
    }
    return current;
}

// ── Default method dict threading ─────────────────────────────────────

/// Walk a Core expression and wrap every reference to a class method
/// variable with a dictionary application: `method` → `method dict`.
///
/// This is needed because default method bodies (e.g. `doubled x = method1 x + method1 x`)
/// reference class method selectors that expect a dictionary as their first argument,
/// but the typechecker does not type-check default method bodies and therefore
/// produces no evidence entries. This post-processing step inserts the dictionary
/// argument explicitly.
fn applyDictToClassMethods(
    alloc: std.mem.Allocator,
    expr: *const ast_mod.Expr,
    method_uniques: []const u64,
    dict_param: ast_mod.Id,
) std.mem.Allocator.Error!*const ast_mod.Expr {
    switch (expr.*) {
        .Var => |id| {
            for (method_uniques) |mu| {
                if (id.name.unique.value == mu) {
                    // Wrap: method → App(method, dict_param)
                    const dict_ref = try alloc.create(ast_mod.Expr);
                    dict_ref.* = .{ .Var = dict_param };
                    const app = try alloc.create(ast_mod.Expr);
                    app.* = .{ .App = .{
                        .fn_expr = expr,
                        .arg = dict_ref,
                        .span = id.span,
                    } };
                    return app;
                }
            }
            return expr;
        },
        .App => |a| {
            const new_fn = try applyDictToClassMethods(alloc, a.fn_expr, method_uniques, dict_param);
            const new_arg = try applyDictToClassMethods(alloc, a.arg, method_uniques, dict_param);
            if (new_fn == a.fn_expr and new_arg == a.arg) return expr;
            const result = try alloc.create(ast_mod.Expr);
            result.* = .{ .App = .{
                .fn_expr = new_fn,
                .arg = new_arg,
                .span = a.span,
            } };
            return result;
        },
        .Lam => |l| {
            // Don't descend into lambdas whose binder shadows a class method.
            for (method_uniques) |mu| {
                if (l.binder.name.unique.value == mu) return expr;
            }
            const new_body = try applyDictToClassMethods(alloc, l.body, method_uniques, dict_param);
            if (new_body == l.body) return expr;
            const result = try alloc.create(ast_mod.Expr);
            result.* = .{ .Lam = .{
                .binder = l.binder,
                .body = new_body,
                .span = l.span,
            } };
            return result;
        },
        .Let => |lt| {
            const new_bind = switch (lt.bind) {
                .NonRec => |nr| blk: {
                    const new_rhs = try applyDictToClassMethods(alloc, nr.rhs, method_uniques, dict_param);
                    break :blk ast_mod.Bind{ .NonRec = .{ .binder = nr.binder, .rhs = new_rhs } };
                },
                .Rec => |pairs| blk: {
                    var new_pairs = try alloc.alloc(ast_mod.BindPair, pairs.len);
                    for (pairs, 0..) |p, i| {
                        new_pairs[i] = .{
                            .binder = p.binder,
                            .rhs = try applyDictToClassMethods(alloc, p.rhs, method_uniques, dict_param),
                        };
                    }
                    break :blk ast_mod.Bind{ .Rec = new_pairs };
                },
            };
            const new_body = try applyDictToClassMethods(alloc, lt.body, method_uniques, dict_param);
            const result = try alloc.create(ast_mod.Expr);
            result.* = .{ .Let = .{
                .bind = new_bind,
                .body = new_body,
                .span = lt.span,
            } };
            return result;
        },
        .Case => |c| {
            const new_scrut = try applyDictToClassMethods(alloc, c.scrutinee, method_uniques, dict_param);
            var new_alts = try alloc.alloc(ast_mod.Alt, c.alts.len);
            for (c.alts, 0..) |alt, i| {
                new_alts[i] = .{
                    .con = alt.con,
                    .binders = alt.binders,
                    .body = try applyDictToClassMethods(alloc, alt.body, method_uniques, dict_param),
                };
            }
            const result = try alloc.create(ast_mod.Expr);
            result.* = .{ .Case = .{
                .scrutinee = new_scrut,
                .binder = c.binder,
                .ty = c.ty,
                .alts = new_alts,
                .span = c.span,
            } };
            return result;
        },
        .Lit, .Type, .Coercion => return expr,
    }
}

// ── Foreign import prim helpers ────────────────────────────────────────

/// Count the number of top-level function arrows in a Core type.
/// `Int -> Int -> Bool` has arity 2.
/// `forall a. a -> a` has arity 1 (skips ForAllTy).
/// Count the number of `Fun` arrows in an HType.
///
/// For `a -> b -> c` this returns 2. Used to determine how many
/// extra parameters a class method selector needs for eta-expansion.
fn countFunArity(ty: htype_mod.HType) u32 {
    var count: u32 = 0;
    var current = ty;
    while (true) {
        const chased = current.chase();
        switch (chased) {
            .Fun => |f| {
                count += 1;
                current = f.res.*;
            },
            .ForAll => |fa| {
                current = fa.body.*;
            },
            else => break,
        }
    }
    return count;
}

fn countFunctionArity(ty: ast_mod.CoreType) u32 {
    var count: u32 = 0;
    var current = ty;
    while (true) {
        switch (current) {
            .FunTy => |f| {
                count += 1;
                current = f.res.*;
            },
            .ForAllTy => |fa| {
                current = fa.body.*;
            },
            else => break,
        }
    }
    return count;
}

/// Build a Core lambda wrapper for a foreign import prim declaration.
///
/// For `foreign import prim "add_Int" primAddInt :: Int -> Int -> Int`,
/// generates:
///
///   primAddInt = \x0 -> \x1 -> add_Int x0 x1
///
/// The inner `add_Int` uses the stable PrimOp Name from the registry,
/// which the GRIN translator and LLVM backend already know how to handle.
fn buildPrimOpWrapper(
    alloc: std.mem.Allocator,
    ctx: *DesugarCtx,
    binding_name: Name,
    primop_name: Name,
    core_ty: ast_mod.CoreType,
    arity: u32,
    span: SourceSpan,
) !ast_mod.Bind {
    // Collect parameter types by walking the FunTy chain.
    var param_types = std.ArrayListUnmanaged(ast_mod.CoreType).empty;
    defer param_types.deinit(alloc);
    var result_ty = core_ty;
    // Skip ForAllTy wrappers.
    while (result_ty == .ForAllTy) {
        result_ty = result_ty.ForAllTy.body.*;
    }
    for (0..arity) |_| {
        switch (result_ty) {
            .FunTy => |f| {
                try param_types.append(alloc, f.arg.*);
                result_ty = f.res.*;
            },
            else => break,
        }
    }

    // Generate fresh parameter names and Ids.
    var param_ids = try alloc.alloc(ast_mod.Id, arity);
    for (0..arity) |i| {
        const param_name = ctx.u_supply.freshName("x");
        const param_ty = if (i < param_types.items.len)
            param_types.items[i]
        else
            ast_mod.CoreType{ .TyCon = .{
                .name = Name{ .base = "Any", .unique = .{ .value = 0 } },
                .args = &.{},
            } };
        param_ids[i] = ast_mod.Id{
            .name = param_name,
            .ty = param_ty,
            .span = span,
        };
    }

    // Build the innermost expression: primop_name x0 x1 ... xN
    // Core uses curried application: App(App(primop, x0), x1)
    var primop_id = ast_mod.Id{
        .name = primop_name,
        .ty = core_ty,
        .span = span,
    };
    var body_ptr = try alloc.create(ast_mod.Expr);
    body_ptr.* = .{ .Var = primop_id };

    for (param_ids) |param| {
        const arg_ptr = try alloc.create(ast_mod.Expr);
        arg_ptr.* = .{ .Var = param };

        const new_body = try alloc.create(ast_mod.Expr);
        new_body.* = .{ .App = .{
            .fn_expr = body_ptr,
            .arg = arg_ptr,
            .span = span,
        } };
        body_ptr = new_body;

        // Update primop_id type for the next application (strip one FunTy).
        switch (primop_id.ty) {
            .FunTy => |f| primop_id.ty = f.res.*,
            else => {},
        }
    }

    // Wrap in lambdas: \x0 -> \x1 -> ... -> body
    // Build from inside out (last parameter first).
    var i: usize = arity;
    while (i > 0) {
        i -= 1;
        const lam_body = body_ptr;
        body_ptr = try alloc.create(ast_mod.Expr);
        body_ptr.* = .{ .Lam = .{
            .binder = param_ids[i],
            .body = lam_body,
            .span = span,
        } };
    }

    const binder_id = ast_mod.Id{
        .name = binding_name,
        .ty = core_ty,
        .span = span,
    };

    return .{ .NonRec = .{
        .binder = binder_id,
        .rhs = body_ptr,
    } };
}

fn desugarRhs(ctx: *DesugarCtx, rhs: renamer_mod.RRhs) !ast_mod.Expr {
    switch (rhs) {
        .UnGuarded => |expr| return (try desugarExpr(ctx, expr)).*,
        .Guarded => |grhs_list| return desugarGuardedRhs(ctx, grhs_list),
    }
}

/// Desugar a sequence of guarded RHS alternatives into nested Core `if/case`
/// expressions.
///
/// Each `RGuardedRhs` has a list of guards and an RHS expression.  Guards are
/// desugared left-to-right as conjunctive conditions:
///
///   | g1, g2 = rhs   →   if g1 then (if g2 then rhs else <next>) else <next>
///
/// The final fallback is the non-exhaustive error literal (same as in
/// `desugarMatch`).  The special name `otherwise` (and the literal `True`) are
/// recognised as always-true guards and short-circuit to the RHS directly.
///
/// Only `ExprGuard` is implemented here.  `PatGuard` (pattern guards,
/// `pat <- expr`) is a GHC extension not in Haskell 2010 and is not
/// yet supported.
fn desugarGuardedRhs(
    ctx: *DesugarCtx,
    grhs_list: []const renamer_mod.RGuardedRhs,
) !ast_mod.Expr {
    const alloc = ctx.alloc;

    // Start with the non-exhaustive fallback.
    var fallback = try patternMatchError(alloc, "Non-exhaustive patterns in function");

    // Build from the last guarded RHS back to the first so that each
    // alternative wraps around the previous fallback.
    var idx: usize = grhs_list.len;
    while (idx > 0) {
        idx -= 1;
        const grhs = grhs_list[idx];

        var rhs_expr = try desugarExpr(ctx, grhs.rhs);

        // Apply guards from right to left (innermost guard wraps rhs_expr,
        // outer guards wrap that result with the same fallback).
        var g_idx: usize = grhs.guards.len;
        while (g_idx > 0) {
            g_idx -= 1;
            const guard = grhs.guards[g_idx];
            switch (guard) {
                .ExprGuard => |cond_expr| {
                    // `otherwise` and `True` are always-true sentinels — emit
                    // the RHS directly without a conditional wrapper.
                    const is_trivially_true = switch (cond_expr) {
                        .Var => |v| std.mem.eql(u8, v.name.base, "otherwise") or
                            std.mem.eql(u8, v.name.base, "True"),
                        else => false,
                    };
                    if (is_trivially_true) continue;

                    // General boolean guard: desugar to
                    //   case <cond> of { True -> rhs ; _ -> fallback }
                    const cond = try desugarExpr(ctx, cond_expr);

                    const dummy_ty = ast_mod.CoreType{
                        .TyVar = Name{ .base = "_t", .unique = .{ .value = 0 } },
                    };
                    const wild_id = ast_mod.Id{
                        .name = Name{ .base = "wild", .unique = ctx.u_supply.fresh() },
                        .ty = dummy_ty,
                        .span = syntheticSpan(),
                    };

                    var alts = try alloc.alloc(ast_mod.Alt, 2);
                    alts[0] = .{
                        .con = .{ .DataAlt = ctx.true_name },
                        .binders = &.{},
                        .body = rhs_expr,
                    };
                    alts[1] = .{
                        .con = .Default,
                        .binders = &.{},
                        .body = fallback,
                    };

                    const new_rhs = try alloc.create(ast_mod.Expr);
                    new_rhs.* = .{ .Case = .{
                        .scrutinee = cond,
                        .binder = wild_id,
                        .ty = dummy_ty,
                        .alts = alts,
                        .span = syntheticSpan(),
                    } };
                    rhs_expr = new_rhs;
                },
                .PatGuard => {
                    // Pattern guards are a GHC extension, not in Haskell 2010.
                    // Emit the RHS unconditionally so compilation does not panic;
                    // a proper implementation is left for a future issue.
                    // tracked in: https://github.com/adinapoli/rusholme/issues/417
                    break;
                },
            }
        }

        // This guarded RHS result becomes the new fallback for the previous one.
        fallback = rhs_expr;
    }

    return fallback.*;
}

pub fn desugarExpr(ctx: *DesugarCtx, expr: renamer_mod.RExpr) std.mem.Allocator.Error!*ast_mod.Expr {
    const alloc = ctx.alloc;
    const node = try alloc.create(ast_mod.Expr);

    switch (expr) {
        .Var => |v| {
            // It could be a local binder or a top-level scheme.
            if (ctx.types.local_binders.get(v.name.unique)) |ty_ptr| {
                const ty = try htypeToCore(alloc, ty_ptr);
                node.* = .{ .Var = .{ .name = v.name, .ty = ty, .span = v.span } };
            } else if (ctx.types.schemes.get(v.name.unique)) |scheme| {
                const ty = try schemeToCore(alloc, scheme);
                node.* = .{ .Var = .{ .name = v.name, .ty = ty, .span = v.span } };

                // If this variable has class constraints, look up the solved
                // evidence and wrap the variable in App nodes with dictionary
                // arguments.
                const evidences = try findEvidenceForVar(ctx, v.name.unique.value, v.span, scheme);
                if (evidences.len > 0) {
                    var current: *const ast_mod.Expr = node;
                    for (evidences) |ev| {
                        const dict_arg = try buildDictExpr(ctx, ev, v.span);
                        const app_node = try alloc.create(ast_mod.Expr);
                        app_node.* = .{ .App = .{
                            .fn_expr = current,
                            .arg = dict_arg,
                            .span = v.span,
                        } };
                        current = app_node;
                    }
                    return @constCast(current);
                }
            } else {
                std.debug.panic("Variable {s} (id {d}) not found in type definitions", .{ v.name.base, v.name.unique.value });
            }

            // Even for variables found in local_binders, check if there's a
            // polymorphic scheme with constraints.  This handles recursive
            // calls to constrained functions: `showListTail` is in
            // local_binders (mono binding from Pass 1) but also has a scheme
            // with `Show a =>` constraints.  Without this, the dictionary
            // argument is omitted from the recursive call.
            if (ctx.types.schemes.get(v.name.unique)) |scheme| {
                if (scheme.constraints.len > 0) {
                    const evidences = try findEvidenceForVar(ctx, v.name.unique.value, v.span, scheme);
                    if (evidences.len > 0) {
                        var current: *const ast_mod.Expr = node;
                        for (evidences) |ev| {
                            const dict_arg = try buildDictExpr(ctx, ev, v.span);
                            const app_node = try alloc.create(ast_mod.Expr);
                            app_node.* = .{ .App = .{
                                .fn_expr = current,
                                .arg = dict_arg,
                                .span = v.span,
                            } };
                            current = app_node;
                        }
                        return @constCast(current);
                    }
                }
            }
        },
        .Lit => |l| {
            node.* = .{ .Lit = .{ .val = desugarLiteral(l), .span = l.getSpan() } };
        },
        .App => |a| {
            // #140 peephole: `fromInteger @Int <IntLit>` folds to the bare
            // literal (see `tryFoldFromIntegerAtInt`).
            if (try tryFoldFromIntegerAtInt(ctx, a.fn_expr, a.arg_expr)) |folded| {
                node.* = folded.*;
            } else {
                node.* = .{
                    .App = .{
                        .fn_expr = try desugarExpr(ctx, a.fn_expr.*),
                        .arg = try desugarExpr(ctx, a.arg_expr.*),
                        .span = syntheticSpan(), // Can improve span tracking
                    },
                };
            }
        },
        .Lambda => |lam| {
            var body = (try desugarExpr(ctx, lam.body.*)).*;
            var i = lam.params.len;
            while (i > 0) {
                i -= 1;
                const param = lam.params[i];
                const span = lam.param_spans[i];

                const p_body = try alloc.create(ast_mod.Expr);
                p_body.* = body;

                const p_ty_ptr = ctx.types.local_binders.get(param.unique) orelse {
                    std.debug.panic("Missing type for lambda param {s}", .{param.base});
                };
                const p_ty = try htypeToCore(alloc, p_ty_ptr);

                body = ast_mod.Expr{ .Lam = .{
                    .binder = ast_mod.Id{ .name = param, .ty = p_ty, .span = span },
                    .body = p_body,
                    .span = syntheticSpan(),
                } };
            }
            node.* = body;
        },
        .Let => |let_blk| {
            const body = try desugarExpr(ctx, let_blk.body.*);
            node.* = (try buildLetBindings(ctx, let_blk.binds, body)).*;
        },
        .If => {
            // The renamer desugars if-then-else into Case on True/False,
            // so the desugarer should never encounter .If nodes.
            unreachable;
        },
        .List => |elems| {
            // [e1, e2, ..., en] desugars to (:) e1 ((:) e2 (... ((:) en []) ...))
            const cons_ty = blk: {
                const scheme = ctx.types.schemes.get(Known.Con.Cons.unique) orelse
                    std.debug.panic("Missing type scheme for (:) constructor", .{});
                break :blk try schemeToCore(alloc, scheme);
            };
            const nil_ty = blk: {
                const scheme = ctx.types.schemes.get(Known.Con.Nil.unique) orelse
                    std.debug.panic("Missing type scheme for [] constructor", .{});
                break :blk try schemeToCore(alloc, scheme);
            };

            // Start with Nil: []
            var result = try alloc.create(ast_mod.Expr);
            result.* = .{ .Var = .{ .name = Known.Con.Nil, .ty = nil_ty, .span = syntheticSpan() } };

            // Right-fold: iterate elements from right to left
            var i = elems.len;
            while (i > 0) {
                i -= 1;
                const elem = try desugarExpr(ctx, elems[i]);

                // Build: (:) elem result
                // First apply Cons to the element: ((:) elem)
                const cons_var = try alloc.create(ast_mod.Expr);
                cons_var.* = .{ .Var = .{ .name = Known.Con.Cons, .ty = cons_ty, .span = syntheticSpan() } };

                const app1 = try alloc.create(ast_mod.Expr);
                app1.* = .{ .App = .{ .fn_expr = cons_var, .arg = elem, .span = syntheticSpan() } };

                // Then apply to the tail: ((:) elem) result
                const app2 = try alloc.create(ast_mod.Expr);
                app2.* = .{ .App = .{ .fn_expr = app1, .arg = result, .span = syntheticSpan() } };

                result = app2;
            }

            node.* = result.*;
        },
        .Paren => |inner| {
            // Parenthesised expression — just unwrap.
            const inner_result = try desugarExpr(ctx, inner.*);
            node.* = inner_result.*;
        },

        // ── Not yet implemented ─────────────────────────────────────────
        //
        // Each unsupported case has its own explicit handler below (tracked in
        // https://github.com/adinapoli/rusholme/issues/361). See #309 for ListComp.
        .Case => |c| {
            // Desugar case expressions using the same pattern-match
            // compiler infrastructure as function equations (applyPat).
            //
            //   case scrut of { p1 -> rhs1; p2 -> rhs2; ... }
            //
            // becomes nested Core Case expressions, built bottom-to-top:
            // the last alternative's failure falls through to a
            // non-exhaustive error, each earlier alternative wraps the
            // accumulated body as its failure branch.

            const scrut_core = try desugarExpr(ctx, c.scrutinee.*);

            // #378: exhaustiveness/redundancy warnings for the alternatives.
            if (c.alts.len > 0) {
                const rows = try alloc.alloc([]const renamer_mod.RPat, c.alts.len);
                defer alloc.free(rows);
                // One-pattern row per alternative; the cells must outlive
                // the loop iteration, so they live in their own slice.
                const pat_cells = try alloc.alloc(renamer_mod.RPat, c.alts.len);
                defer alloc.free(pat_cells);
                const guarded = try alloc.alloc(bool, c.alts.len);
                defer alloc.free(guarded);
                const spans = try alloc.alloc(SourceSpan, c.alts.len);
                defer alloc.free(spans);
                for (c.alts, 0..) |alt, i| {
                    pat_cells[i] = alt.pattern;
                    rows[i] = pat_cells[i .. i + 1];
                    guarded[i] = alt.rhs == .Guarded;
                    spans[i] = alt.span;
                }
                warnMatchGroup(ctx, rows, guarded, spans, c.alts[0].span, "case alternatives");
            }

            // Synthetic binder for the scrutinee value.
            const scrut_id = ast_mod.Id{
                .name = .{ .base = "_case_scrut", .unique = ctx.u_supply.fresh() },
                .ty = dummyCoreType(),
                .span = syntheticSpan(),
            };

            // Start with a non-exhaustive error as the fallback.
            var current_body = try patternMatchError(alloc, "Non-exhaustive patterns in case");

            // Process alternatives bottom-to-top.
            var alt_idx: usize = c.alts.len;
            while (alt_idx > 0) {
                alt_idx -= 1;
                const alt = c.alts[alt_idx];

                const rhs_body = try alloc.create(ast_mod.Expr);
                rhs_body.* = try desugarRhs(ctx, alt.rhs);

                current_body = try applyPat(
                    ctx,
                    scrut_core,
                    scrut_id,
                    dummyCoreType(),
                    alt.pattern,
                    rhs_body,
                    current_body,
                    0,
                    0,
                );
            }

            node.* = current_body.*;
        },
        .Do => {
            // Do-notation desugaring (issue #464)
            //
            // Desugars do-notation statements into bind chaining:
            //   do { x <- m; body }   →   m >>= (\x -> body)
            //   do { m; body }        →   m >> body
            //   do { let x = v; body} →   let x = v in body
            //
            // Build from right to left: the rightmost statement is the innermost body.
            const dummy_ty = ast_mod.CoreType{ .TyVar = Name{ .base = "_t", .unique = .{ .value = 0 } } };

            // How this block sequences (#926).  `IO` keeps the wired-in
            // do-notation names, which the GRIN translator lowers to a
            // structural `Bind` — that *is* an IO bind in GRIN, so routing it
            // through a dictionary would only obscure it.  Every other monad
            // goes through the solved `Monad` dictionary, so `do` works for
            // `Maybe`, `Either e`, `[]` and any user instance.
            const monad_ops = try resolveDoMonadOps(ctx, expr.Do.bind_name, expr.Do.then_name, expr.Do.evidence_unique);

            // Start with the last statement as the initial body
            var body: *ast_mod.Expr = undefined;
            var last_idx = expr.Do.stmts.len;

            // First, find the rightmost qualifier or stmt to start
            while (last_idx > 0) {
                last_idx -= 1;
                const stmt = expr.Do.stmts[last_idx];
                if (stmt == .Qualifier or stmt == .Stmt) {
                    const expr_ptr = if (stmt == .Qualifier) stmt.Qualifier else stmt.Stmt;
                    body = try desugarExpr(ctx, expr_ptr);
                    break;
                } else if (stmt == .Generator) {
                    // x <- m - need a dummy body for now, will be wrapped below
                    const dummy_body = try alloc.create(ast_mod.Expr);
                    dummy_body.* = .{ .Var = .{
                        .name = Name{ .base = "unit", .unique = Known.Con.Unit.unique },
                        .ty = dummy_ty,
                        .span = syntheticSpan(),
                    } };
                    body = dummy_body;
                    break;
                } else if (stmt == .LetStmt) {
                    // let statements define bindings, use unit as body
                    const dummy_body = try alloc.create(ast_mod.Expr);
                    dummy_body.* = .{ .Var = .{
                        .name = Name{ .base = "unit", .unique = Known.Con.Unit.unique },
                        .ty = dummy_ty,
                        .span = syntheticSpan(),
                    } };
                    body = dummy_body;
                    break;
                }
            }

            if (last_idx == 0 and expr.Do.stmts.len > 0) {
                // Didn't find a starting point, handle first statement
                const first_stmt = expr.Do.stmts[0];
                if (first_stmt == .Qualifier) {
                    body = try desugarExpr(ctx, first_stmt.Qualifier);
                } else if (first_stmt == .Stmt) {
                    body = try desugarExpr(ctx, first_stmt.Stmt);
                } else {
                    const dummy_body = try alloc.create(ast_mod.Expr);
                    dummy_body.* = .{ .Var = .{
                        .name = Name{ .base = "unit", .unique = Known.Con.Unit.unique },
                        .ty = dummy_ty,
                        .span = syntheticSpan(),
                    } };
                    body = dummy_body;
                }
            }

            // Process remaining statements from right to left
            while (last_idx > 0) {
                last_idx -= 1;
                const stmt = expr.Do.stmts[last_idx];

                switch (stmt) {
                    .Generator => |g| {
                        // x <- m  =>  m >>= (\x -> body)
                        const m_expr = try desugarExpr(ctx, g.expr);
                        const pat = g.pat;

                        // Build lambda: \x -> body
                        // For variable patterns: simple lambda
                        const binder_id = if (pat == .Var) blk: {
                            const v = pat.Var;
                            const ty_ptr = ctx.types.local_binders.get(v.name.unique);
                            const v_ty = if (ty_ptr) |p| try htypeToCore(alloc, p) else dummy_ty;
                            break :blk ast_mod.Id{ .name = v.name, .ty = v_ty, .span = v.span };
                        } else blk: {
                            // Complex pattern: use a fresh variable
                            const fresh_name = Name{
                                .base = "do_pat",
                                .unique = ctx.u_supply.fresh(),
                            };
                            break :blk ast_mod.Id{ .name = fresh_name, .ty = dummy_ty, .span = syntheticSpan() };
                        };

                        const p_body = try alloc.create(ast_mod.Expr);
                        p_body.* = body.*;

                        const lambda = try alloc.create(ast_mod.Expr);
                        lambda.* = .{ .Lam = .{
                            .binder = binder_id,
                            .body = p_body,
                            .span = syntheticSpan(),
                        } };

                        // Build (>>=) application: ((>>=) m) lambda
                        const bind_var = monad_ops.bind;

                        const app1 = try alloc.create(ast_mod.Expr);
                        app1.* = .{ .App = .{
                            .fn_expr = bind_var,
                            .arg = m_expr,
                            .span = syntheticSpan(),
                        } };

                        const app2 = try alloc.create(ast_mod.Expr);
                        app2.* = .{ .App = .{
                            .fn_expr = app1,
                            .arg = lambda,
                            .span = syntheticSpan(),
                        } };

                        body = app2;
                    },
                    .Qualifier => |q| {
                        // m  =>  m >> body
                        const m_expr = try desugarExpr(ctx, q);

                        // Build (>>) application: ((>>) m) body
                        const then_var = monad_ops.then;

                        const app1 = try alloc.create(ast_mod.Expr);
                        app1.* = .{ .App = .{
                            .fn_expr = then_var,
                            .arg = m_expr,
                            .span = syntheticSpan(),
                        } };

                        const app2 = try alloc.create(ast_mod.Expr);
                        app2.* = .{ .App = .{
                            .fn_expr = app1,
                            .arg = body,
                            .span = syntheticSpan(),
                        } };

                        body = app2;
                    },
                    .Stmt => |s| {
                        // Same as qualifier - treat as m >> body
                        const m_expr = try desugarExpr(ctx, s);

                        const then_var = monad_ops.then;

                        const app1 = try alloc.create(ast_mod.Expr);
                        app1.* = .{ .App = .{
                            .fn_expr = then_var,
                            .arg = m_expr,
                            .span = syntheticSpan(),
                        } };

                        const app2 = try alloc.create(ast_mod.Expr);
                        app2.* = .{ .App = .{
                            .fn_expr = app1,
                            .arg = body,
                            .span = syntheticSpan(),
                        } };

                        body = app2;
                    },
                    .LetStmt => |binds| {
                        // `do { let decls; rest }` ⇒ `let decls in rest`.  The
                        // remaining statements have already been folded into
                        // `body`, so wrap them in the let group.  Reuses the
                        // shared binding desugarer, so pattern bindings such as
                        // `let (a, b) = e` get the same selector treatment as in
                        // an expression `let` (#847).
                        body = try buildLetBindings(ctx, binds, body);
                    },
                }
            }

            node.* = body.*;
        },
        .InfixApp => |infix| {
            // Infix operator application: `left op right` desugars to
            // `App(App(op, left), right)` using curried form.
            // tracked in: https://github.com/adinapoli/rusholme/issues/361

            // Special case: `$` (function application operator) is purely
            // syntactic — `f $ x` is identical to `f x`.  Desugar directly
            // to `App(left, right)` without materialising an operator node.
            if (std.mem.eql(u8, infix.op.base, "$")) {
                const left_result = try desugarExpr(ctx, infix.left.*);
                const right_result = try desugarExpr(ctx, infix.right.*);
                const app = try alloc.create(ast_mod.Expr);
                app.* = .{ .App = .{
                    .fn_expr = left_result,
                    .arg = right_result,
                    .span = syntheticSpan(),
                } };
                node.* = app.*;
                return node;
            }

            // General case: look up the operator's Core type.
            const op_ty_ptr = ctx.types.local_binders.get(infix.op.unique);
            const core_op_ty: ast_mod.CoreType = if (op_ty_ptr) |ty| blk: {
                // Guard against unsolved metavariables — if the operator type
                // is still a free meta the solver could not determine it.
                const chased = ty.chase();
                if (chased == .Meta) {
                    // Operator type could not be resolved (constraint solver
                    // incomplete). Use a synthetic TyVar as a placeholder so
                    // downstream passes do not crash.
                    // tracked in: https://github.com/adinapoli/rusholme/issues/407
                    break :blk ast_mod.CoreType{ .TyVar = Name{ .base = infix.op.base, .unique = infix.op.unique } };
                }
                break :blk try htypeToCore(alloc, ty);
            } else if (ctx.types.schemes.get(infix.op.unique)) |scheme|
                try schemeToCore(alloc, scheme)
            else blk: {
                // Operator is not in local_binders or schemes (e.g. a free
                // variable that the renamer could not resolve).  Use a
                // synthetic type rather than panicking — the program is
                // already ill-typed but we produce a best-effort Core IR.
                // tracked in: https://github.com/adinapoli/rusholme/issues/407
                break :blk ast_mod.CoreType{ .TyVar = Name{ .base = infix.op.base, .unique = infix.op.unique } };
            };

            const op_var = try alloc.create(ast_mod.Expr);
            op_var.* = .{ .Var = .{
                .name = Name{ .base = infix.op.base, .unique = infix.op.unique },
                .ty = core_op_ty,
                .span = syntheticSpan(),
            } };

            // If the operator has class constraints, look up the solved
            // evidence and wrap it in App nodes with dictionary arguments.
            var op_with_dicts: *const ast_mod.Expr = op_var;
            if (ctx.types.schemes.get(infix.op.unique)) |scheme| {
                const evidences = try findEvidenceForVar(ctx, infix.op.unique.value, infix.op_span, scheme);
                if (evidences.len > 0) {
                    // Build an App chain: (==) dict1 dict2 ...
                    for (evidences) |ev| {
                        const dict_arg = try buildDictExpr(ctx, ev, infix.op_span);
                        const dict_app = try alloc.create(ast_mod.Expr);
                        dict_app.* = .{ .App = .{
                            .fn_expr = op_with_dicts,
                            .arg = dict_arg,
                            .span = infix.op_span,
                        } };
                        op_with_dicts = dict_app;
                    }
                }
            }

            // Desugar left operand
            const left_result = try desugarExpr(ctx, infix.left.*);

            // Create app: (op dict...) left
            const app1 = try alloc.create(ast_mod.Expr);
            app1.* = .{ .App = .{
                .fn_expr = op_with_dicts,
                .arg = left_result,
                .span = syntheticSpan(),
            } };

            // Desugar right operand
            const right_result = try desugarExpr(ctx, infix.right.*);

            // Create app: (op left) right
            const app2 = try alloc.create(ast_mod.Expr);
            app2.* = .{ .App = .{
                .fn_expr = app1,
                .arg = right_result,
                .span = syntheticSpan(),
            } };

            node.* = app2.*;
        },
        .LeftSection, .RightSection, .Negate => {
            // The renamer rewrites operator sections to `Lambda + InfixApp`
            // and `Negate` to `App(negate, e)` (Haskell 2010 §3.4 / §3.5),
            // so these variants must never reach the Core desugarer.
            std.debug.panic("desugar: unexpected RExpr variant {s} (renamer desugaring failed)", .{@tagName(expr)});
        },
        .Tuple => |elems| {
            // (e1, e2, …, en) desugars to (,) e1 e2 … en — i.e. an
            // App-chain of the appropriate tuple constructor (see
            // `Known.Con.tuple`). Arity 1 is just a parenthesised
            // expression and never reaches the renamer as a Tuple;
            // arity 0 is the Unit constructor and is parsed separately;
            // arities above `max_tuple_arity` are not yet wired.
            // See issue #572.
            //
            // `()` reaches here as a zero-width tuple (the parser has no
            // separate Unit expression node), so map it onto the wired-in
            // unit constructor.  `pure ()` / `return ()` depend on it (#926).
            if (elems.len == 0) {
                node.* = .{ .Var = .{
                    .name = Name{ .base = "unit", .unique = Known.Con.Unit.unique },
                    .ty = .{ .TyCon = .{ .name = Known.Type.Unit, .args = &.{} } },
                    .span = syntheticSpan(),
                } };
                return node;
            }
            const tuple_name = Known.Con.tuple(elems.len) orelse std.debug.panic(
                "desugar: tuple of arity {} is not supported (only 2..{})",
                .{ elems.len, Known.Con.max_tuple_arity },
            );
            const tuple_ty = blk: {
                const scheme = ctx.types.schemes.get(tuple_name.unique) orelse
                    std.debug.panic("Missing type scheme for tuple constructor {s}", .{tuple_name.base});
                break :blk try schemeToCore(alloc, scheme);
            };
            // Start from the constructor applied left-to-right.
            var result = try alloc.create(ast_mod.Expr);
            result.* = .{ .Var = .{ .name = tuple_name, .ty = tuple_ty, .span = syntheticSpan() } };
            for (elems) |elem_rexpr| {
                const elem = try desugarExpr(ctx, elem_rexpr);
                const app = try alloc.create(ast_mod.Expr);
                app.* = .{ .App = .{ .fn_expr = result, .arg = elem, .span = syntheticSpan() } };
                result = app;
            }
            node.* = result.*;
        },
        .EnumFrom => |enum_from| {
            // [n..] → enumFrom n
            const fn_var = try alloc.create(ast_mod.Expr);
            fn_var.* = .{ .Var = .{
                .name = enum_from.fn_name,
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = enum_from.span,
            } };
            const callee = try applyEnumSugarEvidence(ctx, fn_var, enum_from.fn_name, enum_from.span);
            const from_arg = try desugarExpr(ctx, enum_from.from.*);
            node.* = .{ .App = .{
                .fn_expr = callee,
                .arg = from_arg,
                .span = enum_from.span,
            } };
        },
        .EnumFromTo => |enum_from_to| {
            // [n..m] → enumFromTo n m
            const fn_var = try alloc.create(ast_mod.Expr);
            fn_var.* = .{ .Var = .{
                .name = enum_from_to.fn_name,
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = enum_from_to.span,
            } };
            const callee = try applyEnumSugarEvidence(ctx, fn_var, enum_from_to.fn_name, enum_from_to.span);
            const from_arg = try desugarExpr(ctx, enum_from_to.from.*);
            const to_arg = try desugarExpr(ctx, enum_from_to.to.*);
            const partial = try alloc.create(ast_mod.Expr);
            partial.* = .{ .App = .{
                .fn_expr = callee,
                .arg = from_arg,
                .span = enum_from_to.span,
            } };
            node.* = .{ .App = .{
                .fn_expr = partial,
                .arg = to_arg,
                .span = enum_from_to.span,
            } };
        },
        .EnumFromThen => |enum_from_then| {
            // [n,n2..] → enumFromThen n n2
            const fn_var = try alloc.create(ast_mod.Expr);
            fn_var.* = .{ .Var = .{
                .name = enum_from_then.fn_name,
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = enum_from_then.span,
            } };
            const callee = try applyEnumSugarEvidence(ctx, fn_var, enum_from_then.fn_name, enum_from_then.span);
            const from_arg = try desugarExpr(ctx, enum_from_then.from.*);
            const then_arg = try desugarExpr(ctx, enum_from_then.then.*);
            const partial = try alloc.create(ast_mod.Expr);
            partial.* = .{ .App = .{
                .fn_expr = callee,
                .arg = from_arg,
                .span = enum_from_then.span,
            } };
            node.* = .{ .App = .{
                .fn_expr = partial,
                .arg = then_arg,
                .span = enum_from_then.span,
            } };
        },
        .EnumFromThenTo => |enum_from_then_to| {
            // [n,n2..m] → enumFromThenTo n n2 m
            const fn_var = try alloc.create(ast_mod.Expr);
            fn_var.* = .{ .Var = .{
                .name = enum_from_then_to.fn_name,
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = enum_from_then_to.span,
            } };
            const callee = try applyEnumSugarEvidence(ctx, fn_var, enum_from_then_to.fn_name, enum_from_then_to.span);
            const from_arg = try desugarExpr(ctx, enum_from_then_to.from.*);
            const then_arg = try desugarExpr(ctx, enum_from_then_to.then.*);
            const to_arg = try desugarExpr(ctx, enum_from_then_to.to.*);
            const partial1 = try alloc.create(ast_mod.Expr);
            partial1.* = .{ .App = .{
                .fn_expr = callee,
                .arg = from_arg,
                .span = enum_from_then_to.span,
            } };
            const partial2 = try alloc.create(ast_mod.Expr);
            partial2.* = .{ .App = .{
                .fn_expr = partial1,
                .arg = then_arg,
                .span = enum_from_then_to.span,
            } };
            node.* = .{ .App = .{
                .fn_expr = partial2,
                .arg = to_arg,
                .span = enum_from_then_to.span,
            } };
        },
        .TypeAnn => |ta| {
            // Type annotations are erased after typechecking — desugar
            // the inner expression and discard the annotation.
            const inner = try desugarExpr(ctx, ta.expr.*);
            node.* = inner.*;
        },
        .TypeApp => {
            // Type applications (erased at this stage)
            // tracked in: https://github.com/adinapoli/rusholme/issues/361
            node.* = .{ .Var = .{
                .name = Name{ .base = "unit", .unique = .{ .value = 0 } },
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = syntheticSpan(),
            } };
        },
        .Field => {
            // Field-access dot syntax (`p.x`) — a GHC extension, not Haskell
            // 2010.  (Record construction and update are desugared in the
            // renamer, so they never reach here.)
            // tracked in: https://github.com/adinapoli/rusholme/issues/361
            node.* = .{ .Var = .{
                .name = Name{ .base = "todo_record", .unique = .{ .value = 0 } },
                .ty = ast_mod.CoreType{ .TyVar = Name{ .base = "t", .unique = .{ .value = 0 } } },
                .span = syntheticSpan(),
            } };
        },
    }

    return node;
}

fn desugarLiteral(lit: @import("../frontend/ast.zig").Literal) ast_mod.Literal {
    return switch (lit) {
        .Int => |i| .{ .Int = i.value },
        .Float => |f| .{ .Float = f.value },
        .Char => |c| .{ .Char = c.value },
        .String => |s| .{ .String = s.value },
        .Rational => |r| .{ .Int = r.numerator }, // Simple approximation for now
    };
}

// ── Pattern Match Compiler (Tier 1) ────────────────────────────────────

/// Extract the argument types from a function's CoreType by peeling off
/// ForAllTy and FunTy layers.
fn getArgTypes(alloc: std.mem.Allocator, ty: ast_mod.CoreType, num_args: usize) ![]const ast_mod.CoreType {
    var types = try alloc.alloc(ast_mod.CoreType, num_args);
    var current = ty;
    // skip foralls
    while (current == .ForAllTy) {
        current = current.ForAllTy.body.*;
    }
    for (0..num_args) |i| {
        if (current != .FunTy) {
            std.debug.panic("Expected FunTy for argument {d}, got {any}", .{ i, current });
        }
        types[i] = current.FunTy.arg.*;
        current = current.FunTy.res.*;
    }
    return types;
}

/// Run exhaustiveness/redundancy checking (#378) on one match group and
/// emit warnings. Diagnostics only — never affects compilation, and any
/// internal failure (OOM in the scratch arena) silently skips the check.
fn warnMatchGroup(
    ctx: *DesugarCtx,
    rows: []const []const renamer_mod.RPat,
    guarded: []const bool,
    row_spans: []const SourceSpan,
    group_span: SourceSpan,
    context_word: []const u8,
) void {
    const sig = ctx.sig_env orelse return;

    var arena = std.heap.ArenaAllocator.init(ctx.alloc);
    defer arena.deinit();
    const aa = arena.allocator();

    const maybe = match_check.checkMatch(aa, sig, rows, guarded) catch return;
    const result = maybe orelse return;

    if (result.missing) |witness| {
        const wtxt = match_check.formatWitness(aa, witness) catch return;
        const msg = std.fmt.allocPrint(
            ctx.alloc,
            "non-exhaustive patterns in {s}: not matched: {s}",
            .{ context_word, wtxt },
        ) catch return;
        ctx.diags.emit(ctx.alloc, .{
            .severity = .warning,
            .code = .non_exhaustive_patterns,
            .span = group_span,
            .message = msg,
        }) catch return;
    }

    for (result.redundant) |i| {
        const msg = std.fmt.allocPrint(
            ctx.alloc,
            "redundant pattern in {s}: this clause is unreachable",
            .{context_word},
        ) catch return;
        ctx.diags.emit(ctx.alloc, .{
            .severity = .warning,
            .code = .redundant_pattern,
            .span = row_spans[i],
            .message = msg,
        }) catch return;
    }
}

/// Pattern Match Compiler (Tier 2: nested patterns, as-patterns, tuples, infix cons).
///
/// Translates multi-equation `FunBind`s or single equations with non-Var patterns
/// into a series of `Lam` abstractions over a nested sequential `Case` tree.
///
/// This implements Sestoft's sequential algorithm (SLPJ Ch.5 mixture rule):
/// each equation's patterns are matched left-to-right; each pattern match
/// produces either a `Case` expression (for constructor/literal patterns), a
/// `let` binding (for variable/as patterns), or nothing (for wildcards).  Nested
/// constructor patterns are handled by binding each constructor field to a fresh
/// variable, then recursively matching the sub-pattern against that field.
///
/// Supported pattern kinds:
///   Var, Wild, Lit, Con (including nested), Tuple, InfixCon (:), AsPat
///   Paren — transparent wrapper, unwrapped before dispatch
///
/// Tracked limitations (separate issues):
///   Guards          — tracked in: https://github.com/adinapoli/rusholme/issues/417
///   List patterns   — tracked in: https://github.com/adinapoli/rusholme/issues/418
///   Decision trees  — tracked in: https://github.com/adinapoli/rusholme/issues/378
fn desugarMatch(
    ctx: *DesugarCtx,
    equations: []const renamer_mod.RMatch,
    core_ty: ast_mod.CoreType,
) !*ast_mod.Expr {
    const num_args = equations[0].patterns.len;
    if (num_args == 0) {
        // Nullary function -- just desugar the first equation's RHS.
        const rhs_expr = try ctx.alloc.create(ast_mod.Expr);
        rhs_expr.* = try desugarRhs(ctx, equations[0].rhs);
        return rhs_expr;
    }

    // #378: exhaustiveness/redundancy warnings for this equation group.
    {
        const rows = try ctx.alloc.alloc([]const renamer_mod.RPat, equations.len);
        defer ctx.alloc.free(rows);
        const guarded = try ctx.alloc.alloc(bool, equations.len);
        defer ctx.alloc.free(guarded);
        const spans = try ctx.alloc.alloc(SourceSpan, equations.len);
        defer ctx.alloc.free(spans);
        for (equations, 0..) |eq, i| {
            rows[i] = eq.patterns;
            guarded[i] = eq.rhs == .Guarded;
            spans[i] = eq.span;
        }
        warnMatchGroup(ctx, rows, guarded, spans, equations[0].span, "function equations");
    }

    const arg_tys = try getArgTypes(ctx.alloc, core_ty, num_args);

    // Create fresh lambda binders: `arg_0, arg_1, ...`
    // Each binder gets a fresh unique so that the GRIN translator's var_map
    // can distinguish parameters that share the same base name (e.g. when the
    // pattern-match compiler generates multiple `arg_N` parameters).
    var binders = try ctx.alloc.alloc(ast_mod.Id, num_args);
    for (0..num_args) |i| {
        const arg_name = try std.fmt.allocPrint(ctx.alloc, "arg_{d}", .{i});
        binders[i] = .{
            .name = .{ .base = arg_name, .unique = ctx.u_supply.fresh() },
            .ty = arg_tys[i],
            .span = syntheticSpan(),
        };
    }

    // Process equations from top to bottom.
    // We build the body inside-out: start with the last fallback (a non-exhaustive
    // error literal), then layer on the equations from bottom to top.
    var current_body = try patternMatchError(ctx.alloc, "Non-exhaustive patterns in function");

    // Pre-register pattern variables in `local_binders` so that `desugarRhs`
    // can resolve them.  This is necessary for instance method bindings whose
    // bodies are not type-checked by `inferPat` (the typechecker skips
    // InstanceDecl bodies).  For top-level FunBinds this is a harmless no-op
    // because `inferPat` already populated `local_binders`.
    try registerPatBinders(ctx, equations, arg_tys);

    // Also pre-register binders introduced *inside* each equation's body
    // (let bindings, lambda parameters, case/do pattern variables).  Class
    // default methods and instance methods are not type-checked, so binders
    // such as the `step` in `let step = ... in ...` never reach
    // `local_binders` via inference and would otherwise crash `desugarExpr`
    // with a "Variable ... not found in type definitions" panic.  As with
    // `registerPatBinders`, this is a no-op for already-typed bodies thanks
    // to the `contains` guard in `registerBinder`.
    for (equations) |eq| {
        try registerRhsBinders(ctx, eq.rhs);
    }

    var eq_idx: usize = equations.len;
    while (eq_idx > 0) {
        eq_idx -= 1;
        const eq = equations[eq_idx];

        // The base RHS for this equation.
        var eq_body = try ctx.alloc.create(ast_mod.Expr);
        eq_body.* = try desugarRhs(ctx, eq.rhs);

        // Build sequential matches for each argument, from right to left.
        var arg_idx: usize = num_args;
        while (arg_idx > 0) {
            arg_idx -= 1;
            // Unwrap Paren layers — `(Pat)` is semantically identical to `Pat`.
            var pat = eq.patterns[arg_idx];
            while (pat == .Paren) pat = pat.Paren.*;

            const scrut_expr = try ctx.alloc.create(ast_mod.Expr);
            scrut_expr.* = .{ .Var = binders[arg_idx] };

            eq_body = try applyPat(
                ctx,
                scrut_expr,
                binders[arg_idx],
                arg_tys[arg_idx],
                pat,
                eq_body,
                current_body,
                arg_idx,
                0,
            );
        }
        current_body = eq_body;
    }

    // Wrap the assembled body in lambdas for each parameter.
    const final_expr = current_body;
    var lam_idx: usize = num_args;
    while (lam_idx > 0) {
        lam_idx -= 1;
        const p_body = try ctx.alloc.create(ast_mod.Expr);
        p_body.* = final_expr.*;
        final_expr.* = .{ .Lam = .{
            .binder = binders[lam_idx],
            .body = p_body,
            .span = syntheticSpan(),
        } };
    }

    return final_expr;
}

/// Apply a single pattern to a scrutinee, wrapping `success` in the appropriate
/// Core construct, falling through to `failure` on mismatch.
///
/// `scrut_id` is the Id used as the case binder (the scrutinee variable).
/// `depth` and `arg_idx` are used only for fresh-binder name generation.
fn applyPat(
    ctx: *DesugarCtx,
    scrut_expr: *ast_mod.Expr,
    scrut_id: ast_mod.Id,
    scrut_ty: ast_mod.CoreType,
    pat: renamer_mod.RPat,
    success: *ast_mod.Expr,
    failure: *ast_mod.Expr,
    arg_idx: usize,
    depth: usize,
) !*ast_mod.Expr {
    // Unwrap parentheses transparently.
    if (pat == .Paren) {
        return applyPat(ctx, scrut_expr, scrut_id, scrut_ty, pat.Paren.*, success, failure, arg_idx, depth);
    }

    return switch (pat) {
        // ── Variable pattern ───────────────────────────────────────────────
        // Always succeeds; bind the scrutinee to the variable name.
        .Var => |v| blk: {
            const inner = success;
            const result = try ctx.alloc.create(ast_mod.Expr);
            const var_id = ast_mod.Id{ .name = v.name, .ty = scrut_ty, .span = v.span };
            result.* = .{ .Let = .{
                .bind = .{ .NonRec = .{ .binder = var_id, .rhs = scrut_expr } },
                .body = inner,
                .span = syntheticSpan(),
            } };
            break :blk result;
        },

        // ── Wildcard pattern ──────────────────────────────────────────────
        // Always succeeds; no binding needed.
        .Wild => success,

        // ── Literal pattern ───────────────────────────────────────────────
        .Lit => |l| blk: {
            const alt = ast_mod.Alt{
                .con = .{ .LitAlt = desugarLiteral(l) },
                .binders = &.{},
                .body = success,
            };
            const default_alt = ast_mod.Alt{
                .con = .Default,
                .binders = &.{},
                .body = failure,
            };
            const result = try ctx.alloc.create(ast_mod.Expr);
            result.* = .{ .Case = .{
                .scrutinee = scrut_expr,
                .binder = scrut_id,
                .ty = scrut_ty,
                .alts = try ctx.alloc.dupe(ast_mod.Alt, &.{ alt, default_alt }),
                .span = syntheticSpan(),
            } };
            break :blk result;
        },

        // ── Constructor pattern ───────────────────────────────────────────
        //
        // For each constructor argument:
        //   • If it is a Var: use the variable name directly as the field binder.
        //   • If it is a Wild: mint a fresh `_field_` binder.
        //   • Otherwise (nested pattern): mint a fresh `field_` binder, then
        //     wrap `success` in an inner applyPat for the sub-pattern.
        //
        // This implements the constructor rule from SLPJ Ch.5.
        .Con => |c| blk: {
            var inner_success = success;

            // Allocate binders for all constructor arguments.
            var con_binders = try ctx.alloc.alloc(ast_mod.Id, c.args.len);

            // Process args in *reverse* order so that nested inner cases
            // wrap the body correctly (innermost last, outermost first).
            var field_i: usize = c.args.len;
            while (field_i > 0) {
                field_i -= 1;
                var sub_pat = c.args[field_i];
                while (sub_pat == .Paren) sub_pat = sub_pat.Paren.*;

                const field_binder = try freshFieldBinder(ctx.alloc, ctx.u_supply, arg_idx, depth, field_i);

                // The binder always captures the field value, regardless of whether
                // the sub-pattern matches.
                con_binders[field_i] = field_binder;

                switch (sub_pat) {
                    // Variable: rename the binder to the variable name directly.
                    .Var => |v| {
                        // Get the type from local_binders if available; fall back to a dummy.
                        const p_ty: ast_mod.CoreType = if (ctx.types.local_binders.get(v.name.unique)) |ty_ptr|
                            try htypeToCore(ctx.alloc, ty_ptr)
                        else
                            dummyCoreType();
                        con_binders[field_i] = .{
                            .name = v.name,
                            .ty = p_ty,
                            .span = v.span,
                        };
                    },
                    // Wildcard: leave the fresh dummy binder.
                    .Wild => {},
                    // Nested pattern: keep the fresh binder, then recursively match.
                    else => {
                        // The fresh binder's type is unknown without full type propagation.
                        // We look up from local_binders; if not found use a dummy.
                        const field_scrut = try ctx.alloc.create(ast_mod.Expr);
                        field_scrut.* = .{ .Var = field_binder };
                        inner_success = try applyPat(
                            ctx,
                            field_scrut,
                            field_binder,
                            field_binder.ty,
                            sub_pat,
                            inner_success,
                            failure,
                            arg_idx,
                            depth + 1,
                        );
                    },
                }
            }

            const alt = ast_mod.Alt{
                .con = .{ .DataAlt = c.name },
                .binders = con_binders,
                .body = inner_success,
            };
            const default_alt = ast_mod.Alt{
                .con = .Default,
                .binders = &.{},
                .body = failure,
            };
            const result = try ctx.alloc.create(ast_mod.Expr);
            result.* = .{ .Case = .{
                .scrutinee = scrut_expr,
                .binder = scrut_id,
                .ty = scrut_ty,
                .alts = try ctx.alloc.dupe(ast_mod.Alt, &.{ alt, default_alt }),
                .span = syntheticSpan(),
            } };
            break :blk result;
        },

        // ── As-pattern (@) ────────────────────────────────────────────────
        //
        // `xs@pat` binds the scrutinee to `xs` and also matches `pat`.
        // Desugar as: let xs = scrut in applyPat(scrut, pat, success, failure)
        .AsPat => |as_| blk: {
            const inner = try applyPat(ctx, scrut_expr, scrut_id, scrut_ty, as_.pat.*, success, failure, arg_idx, depth);
            const result = try ctx.alloc.create(ast_mod.Expr);
            const var_id = ast_mod.Id{ .name = as_.name, .ty = scrut_ty, .span = as_.span };
            result.* = .{ .Let = .{
                .bind = .{ .NonRec = .{ .binder = var_id, .rhs = scrut_expr } },
                .body = inner,
                .span = syntheticSpan(),
            } };
            break :blk result;
        },

        // ── Tuple pattern ─────────────────────────────────────────────────
        //
        // `(a, b)` matches a tuple constructor `(,)` with two fields.
        // We treat it identically to a constructor pattern.
        .Tuple => |elems| blk: {
            var inner_success = success;
            var con_binders = try ctx.alloc.alloc(ast_mod.Id, elems.len);

            var field_i: usize = elems.len;
            while (field_i > 0) {
                field_i -= 1;
                var sub_pat = elems[field_i];
                while (sub_pat == .Paren) sub_pat = sub_pat.Paren.*;

                const field_binder = try freshFieldBinder(ctx.alloc, ctx.u_supply, arg_idx, depth, field_i);
                con_binders[field_i] = field_binder;

                switch (sub_pat) {
                    .Var => |v| {
                        const p_ty: ast_mod.CoreType = if (ctx.types.local_binders.get(v.name.unique)) |ty_ptr|
                            try htypeToCore(ctx.alloc, ty_ptr)
                        else
                            dummyCoreType();
                        con_binders[field_i] = .{ .name = v.name, .ty = p_ty, .span = v.span };
                    },
                    .Wild => {},
                    else => {
                        const field_scrut = try ctx.alloc.create(ast_mod.Expr);
                        field_scrut.* = .{ .Var = field_binder };
                        inner_success = try applyPat(
                            ctx,
                            field_scrut,
                            field_binder,
                            field_binder.ty,
                            sub_pat,
                            inner_success,
                            failure,
                            arg_idx,
                            depth + 1,
                        );
                    },
                }
            }

            // Use the wired-in tuple constructor for this arity so the alt
            // carries the constructor's *stable* unique.  A placeholder unique
            // (0) collides in the backend tag registry — every arity would
            // share key 0, and only the first-registered arity's discriminant
            // would survive, so wider-tuple patterns silently matched the
            // 2-tuple tag and fell through to the non-exhaustive default.
            const tuple_con = Known.Con.tuple(elems.len) orelse std.debug.panic(
                "desugar: tuple pattern of arity {} is not supported (only 2..{})",
                .{ elems.len, Known.Con.max_tuple_arity },
            );
            const alt = ast_mod.Alt{
                .con = .{ .DataAlt = .{ .base = tuple_con.base, .unique = tuple_con.unique } },
                .binders = con_binders,
                .body = inner_success,
            };
            const default_alt = ast_mod.Alt{ .con = .Default, .binders = &.{}, .body = failure };
            const result = try ctx.alloc.create(ast_mod.Expr);
            result.* = .{ .Case = .{
                .scrutinee = scrut_expr,
                .binder = scrut_id,
                .ty = scrut_ty,
                .alts = try ctx.alloc.dupe(ast_mod.Alt, &.{ alt, default_alt }),
                .span = syntheticSpan(),
            } };
            break :blk result;
        },

        // ── Infix constructor pattern ──────────────────────────────────────
        //
        // `x:xs` — treated as `Con (:) [x, xs]`.
        .InfixCon => |inf| blk: {
            const synthetic_con = renamer_mod.RPat{ .Con = .{
                .name = inf.con,
                .con_span = inf.con_span,
                .args = try ctx.alloc.dupe(renamer_mod.RPat, &.{ inf.left.*, inf.right.* }),
            } };
            break :blk try applyPat(ctx, scrut_expr, scrut_id, scrut_ty, synthetic_con, success, failure, arg_idx, depth);
        },

        // ── Negated literal ───────────────────────────────────────────────
        //
        // `-n` is the same as matching on the literal `-n`.
        .Negate => |inner_pat| blk: {
            // `Negate` wraps a literal pattern.  We synthesize a negative literal.
            switch (inner_pat.*) {
                .Lit => |l| {
                    const neg_lit: ast_mod.Literal = switch (l) {
                        .Int => |i| .{ .Int = -i.value },
                        .Float => |f| .{ .Float = -f.value },
                        else => {
                            std.debug.panic("Negate pattern applied to non-numeric literal: {}", .{l});
                        },
                    };
                    const alt = ast_mod.Alt{
                        .con = .{ .LitAlt = neg_lit },
                        .binders = &.{},
                        .body = success,
                    };
                    const default_alt = ast_mod.Alt{ .con = .Default, .binders = &.{}, .body = failure };
                    const result = try ctx.alloc.create(ast_mod.Expr);
                    result.* = .{ .Case = .{
                        .scrutinee = scrut_expr,
                        .binder = scrut_id,
                        .ty = scrut_ty,
                        .alts = try ctx.alloc.dupe(ast_mod.Alt, &.{ alt, default_alt }),
                        .span = syntheticSpan(),
                    } };
                    break :blk result;
                },
                else => {
                    std.debug.panic("Negate pattern applied to non-literal sub-pattern: {}", .{inner_pat.*});
                },
            }
        },

        // ── Paren (transparent) ───────────────────────────────────────────
        // Already unwrapped at the call sites; handle here for completeness.
        .Paren => |inner| try applyPat(ctx, scrut_expr, scrut_id, scrut_ty, inner.*, success, failure, arg_idx, depth),

        // ── List pattern ──────────────────────────────────────────────────
        //
        // `[]`       → Con(Nil, [])
        // `[p1,..,pn]` → InfixCon(p1, :, InfixCon(p2, :, ... Con(Nil, []) ...))
        //
        // We synthesise the equivalent `RPat` and recurse via `applyPat`.
        .List => |elems| blk: {
            // Build from the right: start with the Nil pattern.
            var right_pat = try ctx.alloc.create(renamer_mod.RPat);
            right_pat.* = renamer_mod.RPat{ .Con = .{
                .name = Known.Con.Nil,
                .con_span = syntheticSpan(),
                .args = &.{},
            } };

            // Wrap each element from the right: InfixCon(elem, :, right_pat)
            var i: usize = elems.len;
            while (i > 0) {
                i -= 1;
                const elem_ptr = try ctx.alloc.create(renamer_mod.RPat);
                elem_ptr.* = elems[i];

                const new_right = try ctx.alloc.create(renamer_mod.RPat);
                new_right.* = renamer_mod.RPat{ .InfixCon = .{
                    .left = elem_ptr,
                    .con = Known.Con.Cons,
                    .con_span = syntheticSpan(),
                    .right = right_pat,
                } };
                right_pat = new_right;
            }

            break :blk try applyPat(ctx, scrut_expr, scrut_id, scrut_ty, right_pat.*, success, failure, arg_idx, depth);
        },
    };
}

/// Allocate a fresh `Id` for a constructor field binder.
/// Create a fresh binder for a constructor field in a pattern match.
///
/// Each binder gets a fresh unique from `u_supply` so that the downstream
/// passes can distinguish field binders that share a base name pattern.
fn freshFieldBinder(
    alloc: std.mem.Allocator,
    u_supply: *naming_mod.UniqueSupply,
    arg_idx: usize,
    depth: usize,
    field_i: usize,
) !ast_mod.Id {
    const name = try std.fmt.allocPrint(alloc, "_field_{d}_{d}_{d}", .{ arg_idx, depth, field_i });
    return .{
        .name = .{ .base = name, .unique = u_supply.fresh() },
        .ty = dummyCoreType(),
        .span = syntheticSpan(),
    };
}

/// A variable bound by a pattern, paired with its source span.
const BoundVar = struct { name: Name, span: SourceSpan };

/// Collect every variable bound by `pat`, in left-to-right order.
///
/// Used to desugar lazy `let`/`where` pattern bindings: each bound variable
/// becomes its own selector.  `Wild` and `Lit` bind nothing.
fn collectPatVars(
    alloc: std.mem.Allocator,
    pat: renamer_mod.RPat,
    out: *std.ArrayListUnmanaged(BoundVar),
) std.mem.Allocator.Error!void {
    switch (pat) {
        .Var => |v| try out.append(alloc, .{ .name = v.name, .span = v.span }),
        .Wild, .Lit => {},
        .AsPat => |as_| {
            try out.append(alloc, .{ .name = as_.name, .span = as_.span });
            try collectPatVars(alloc, as_.pat.*, out);
        },
        .Con => |c| for (c.args) |arg| try collectPatVars(alloc, arg, out),
        .Tuple => |elems| for (elems) |e| try collectPatVars(alloc, e, out),
        .List => |elems| for (elems) |e| try collectPatVars(alloc, e, out),
        .InfixCon => |inf| {
            try collectPatVars(alloc, inf.left.*, out);
            try collectPatVars(alloc, inf.right.*, out);
        },
        .Negate => |inner| try collectPatVars(alloc, inner.*, out),
        .Paren => |inner| try collectPatVars(alloc, inner.*, out),
    }
}

/// Return a copy of `pat` with every bound variable's `Name` replaced by a
/// fresh unique.  If a variable whose original unique is `target` is
/// encountered, its fresh `Name` is written to `found`.
///
/// Alpha-renaming the pattern lets a selector `v = case t of { p' -> v' }`
/// reuse `applyPat` without the selector's outer binder (`v`) and the case's
/// field binder (`v'`) ever sharing a unique — a downstream invariant the
/// GRIN translator and backend rely on.
fn freshenPattern(
    ctx: *DesugarCtx,
    pat: renamer_mod.RPat,
    target: u64,
    found: *?Name,
) std.mem.Allocator.Error!renamer_mod.RPat {
    const alloc = ctx.alloc;
    switch (pat) {
        .Var => |v| {
            const fresh = ctx.u_supply.freshName(v.name.base);
            if (v.name.unique.value == target) found.* = fresh;
            return .{ .Var = .{ .name = fresh, .span = v.span } };
        },
        .Wild, .Lit => return pat,
        .AsPat => |as_| {
            const fresh = ctx.u_supply.freshName(as_.name.base);
            if (as_.name.unique.value == target) found.* = fresh;
            const inner = try alloc.create(renamer_mod.RPat);
            inner.* = try freshenPattern(ctx, as_.pat.*, target, found);
            return .{ .AsPat = .{ .name = fresh, .span = as_.span, .pat = inner } };
        },
        .Con => |c| {
            const args = try alloc.alloc(renamer_mod.RPat, c.args.len);
            for (c.args, 0..) |arg, i| args[i] = try freshenPattern(ctx, arg, target, found);
            return .{ .Con = .{ .name = c.name, .con_span = c.con_span, .args = args } };
        },
        .Tuple => |elems| {
            const out = try alloc.alloc(renamer_mod.RPat, elems.len);
            for (elems, 0..) |e, i| out[i] = try freshenPattern(ctx, e, target, found);
            return .{ .Tuple = out };
        },
        .List => |elems| {
            const out = try alloc.alloc(renamer_mod.RPat, elems.len);
            for (elems, 0..) |e, i| out[i] = try freshenPattern(ctx, e, target, found);
            return .{ .List = out };
        },
        .InfixCon => |inf| {
            const left = try alloc.create(renamer_mod.RPat);
            left.* = try freshenPattern(ctx, inf.left.*, target, found);
            const right = try alloc.create(renamer_mod.RPat);
            right.* = try freshenPattern(ctx, inf.right.*, target, found);
            return .{ .InfixCon = .{ .left = left, .con = inf.con, .con_span = inf.con_span, .right = right } };
        },
        .Negate => |inner| {
            const out = try alloc.create(renamer_mod.RPat);
            out.* = try freshenPattern(ctx, inner.*, target, found);
            return .{ .Negate = out };
        },
        .Paren => |inner| {
            const out = try alloc.create(renamer_mod.RPat);
            out.* = try freshenPattern(ctx, inner.*, target, found);
            return .{ .Paren = out };
        },
    }
}

/// Desugar a group of `let`/`where` declarations wrapping `body` into a Core
/// `Let` expression.  Shared by the `.Let` expression arm and the do-notation
/// `LetStmt` desugaring so both treat function, simple-variable and pattern
/// bindings identically.
///
/// Returns `body` unchanged when the group binds nothing.
fn buildLetBindings(
    ctx: *DesugarCtx,
    binds: []const renamer_mod.RDecl,
    body: *ast_mod.Expr,
) std.mem.Allocator.Error!*ast_mod.Expr {
    const alloc = ctx.alloc;

    // Nested lets: `let x = ...; y = ... in body` desugars to either Rec binds
    // or nested NonRec binds.  We assume mutual recursion and build a Rec block
    // for all FunBinds (a full dependency analysis is #566).
    var pairs = std.ArrayListUnmanaged(ast_mod.BindPair).empty;
    defer pairs.deinit(alloc);

    for (binds) |bd| {
        switch (bd) {
            .FunBind => |fb| {
                if (fb.equations.len > 0) {
                    const ty_ptr = ctx.types.local_binders.get(fb.name.unique) orelse {
                        std.debug.panic("Missing type for let funbind {s}", .{fb.name.base});
                    };
                    const ty = try htypeToCore(alloc, ty_ptr);

                    // If this local (`let`/`where`) binding was generalised over
                    // class constraints, abstract its dictionaries exactly as the
                    // top-level FunBind path does (#875): register a fresh dict
                    // parameter per constraint BEFORE desugaring the body so
                    // `buildDictExpr`'s `.param` case resolves the body's method
                    // uses to them, then wrap the desugared RHS in the matching
                    // dict lambdas.  Call sites supply the resolved dictionary via
                    // the evidence path in `desugarExpr`'s `Var` handler.
                    const local_scheme: ?env_mod.TyScheme = blk: {
                        const s = ctx.types.schemes.get(fb.name.unique) orelse break :blk null;
                        break :blk if (s.constraints.len > 0) s else null;
                    };
                    var added_dict_keys = std.ArrayListUnmanaged(DesugarCtx.DictParamKey).empty;
                    defer added_dict_keys.deinit(alloc);
                    if (local_scheme) |s| {
                        for (s.constraints) |constraint| {
                            const chased = constraint.ty.*.chase();
                            const tyvar_unique: u64 = switch (chased) {
                                .Rigid => |r| r.unique.value,
                                else => 0,
                            };
                            const key = DesugarCtx.DictParamKey{
                                .class_unique = constraint.class_name.unique.value,
                                .tyvar_unique = tyvar_unique,
                            };
                            const dpn = Name{
                                .base = try std.fmt.allocPrint(alloc, "dict${s}", .{constraint.class_name.base}),
                                .unique = ctx.u_supply.fresh(),
                            };
                            try ctx.dict_param_names.put(alloc, key, dpn);
                            try added_dict_keys.append(alloc, key);
                        }
                    }

                    // Check if this let-bound function needs the match compiler
                    // (multiple equations or non-Var patterns).
                    var needs_match_compiler = fb.equations.len > 1;
                    if (!needs_match_compiler) {
                        for (fb.equations[0].patterns) |pat| {
                            if (pat != .Var) {
                                needs_match_compiler = true;
                                break;
                            }
                        }
                    }

                    const rhs = try alloc.create(ast_mod.Expr);
                    if (needs_match_compiler) {
                        rhs.* = (try desugarMatch(ctx, fb.equations, ty)).*;
                    } else {
                        const eq = fb.equations[0];
                        var body_expr = try desugarRhs(ctx, eq.rhs);

                        // Wrap body in lambdas for parameters (right-to-left).
                        var i = eq.patterns.len;
                        while (i > 0) {
                            i -= 1;
                            const pat = eq.patterns[i];
                            switch (pat) {
                                .Var => |v| {
                                    const p_body = try alloc.create(ast_mod.Expr);
                                    p_body.* = body_expr;

                                    const p_ty_ptr = ctx.types.local_binders.get(v.name.unique) orelse {
                                        std.debug.panic("Missing type for let param {s}", .{v.name.base});
                                    };
                                    const p_ty = try htypeToCore(alloc, p_ty_ptr);

                                    body_expr = ast_mod.Expr{
                                        .Lam = .{
                                            .binder = ast_mod.Id{ .name = v.name, .ty = p_ty, .span = v.span },
                                            .body = p_body,
                                            .span = syntheticSpan(),
                                        },
                                    };
                                },
                                else => unreachable, // guarded by needs_match_compiler check
                            }
                        }
                        rhs.* = body_expr;
                    }

                    // Wrap the body in the constraint dict lambdas (if any), then
                    // drop this binding's dict parameters so sibling/enclosing
                    // bindings don't see them.
                    const final_rhs: *ast_mod.Expr = if (local_scheme) |s|
                        @constCast(try wrapWithDictLambdas(ctx, s, rhs, fb.span))
                    else
                        rhs;
                    for (added_dict_keys.items) |key| {
                        _ = ctx.dict_param_names.remove(key);
                    }

                    try pairs.append(alloc, .{
                        .binder = ast_mod.Id{ .name = fb.name, .ty = ty, .span = fb.span },
                        .rhs = final_rhs,
                    });
                }
            },
            .PatBind => |pb| {
                var pat = pb.pattern;
                while (pat == .Paren) pat = pat.Paren.*;
                if (pat == .Var) {
                    const v = pat.Var;
                    const rhs = try alloc.create(ast_mod.Expr);
                    rhs.* = try desugarRhs(ctx, pb.rhs);

                    const ty_ptr = ctx.types.local_binders.get(v.name.unique) orelse {
                        std.debug.panic("Missing type for let patbind {s}", .{v.name.base});
                    };
                    const ty = try htypeToCore(alloc, ty_ptr);

                    try pairs.append(alloc, .{
                        .binder = ast_mod.Id{ .name = v.name, .ty = ty, .span = v.span },
                        .rhs = rhs,
                    });
                } else {
                    // Lazy `let`/`where` pattern binding: desugar into a shared
                    // RHS thunk plus one lazy selector per bound variable
                    // (Haskell 2010 §3.12).
                    try appendPatternBindingSelectors(ctx, pat, pb.rhs, &pairs, alloc);
                }
            },
            else => {},
        }
    }

    // No bindings (e.g. a `let` containing only unsupported decls): the body
    // stands alone.
    if (pairs.items.len == 0) return body;

    // Use NonRec for single bindings (avoids unnecessary heap indirection in
    // the Rec store/update path). A full dependency analysis (#566) would allow
    // nested NonRec for multiple independent bindings; for now, multiple
    // bindings still default to Rec for safety.
    const owned_pairs = try pairs.toOwnedSlice(alloc);
    const bind: ast_mod.Bind = if (owned_pairs.len == 1)
        .{ .NonRec = .{
            .binder = owned_pairs[0].binder,
            .rhs = owned_pairs[0].rhs,
        } }
    else
        .{ .Rec = owned_pairs };

    const result = try alloc.create(ast_mod.Expr);
    result.* = .{ .Let = .{
        .bind = bind,
        .body = body,
        .span = syntheticSpan(),
    } };
    return result;
}

/// Build an expression that projects the variable `target` out of `scrut`,
/// assuming `scrut` matches the (irrefutable) pattern `pat`.
///
/// Emits single-alternative cases with fresh field binders and *no* failure
/// branch — exactly GHC's selector desugaring for single-constructor / tuple
/// patterns, where the constructor tag always matches so a default is dead.
/// Returns `null` if `target` is not bound by `pat`, or for a shape we decline
/// to project without a failure branch (currently only tuples whose arity
/// exceeds the wired maximum, see #848); the caller then falls back to the
/// general `applyPat` path.
fn buildSelector(
    ctx: *DesugarCtx,
    scrut: *ast_mod.Expr,
    pat: renamer_mod.RPat,
    target: u64,
) std.mem.Allocator.Error!?*ast_mod.Expr {
    switch (pat) {
        .Paren => |inner| return buildSelector(ctx, scrut, inner.*, target),
        .Var => |v| return if (v.name.unique.value == target) scrut else null,
        .AsPat => |as_| {
            if (as_.name.unique.value == target) return scrut;
            return buildSelector(ctx, scrut, as_.pat.*, target);
        },
        .Wild, .Lit, .Negate => return null,
        .Tuple => |elems| {
            const con = Known.Con.tuple(elems.len) orelse return null;
            return buildConSelector(ctx, scrut, con, elems, target);
        },
        .Con => |c| return buildConSelector(ctx, scrut, c.name, c.args, target),
        .InfixCon => |inf| {
            const args = try ctx.alloc.dupe(renamer_mod.RPat, &.{ inf.left.*, inf.right.* });
            return buildConSelector(ctx, scrut, inf.con, args, target);
        },
        .List => |elems| {
            // `[p1, …, pn]` ≡ `p1 : (… : (pn : []))`.  Re-associate into a
            // chain of `:` constructor patterns and recurse so the projection
            // descends through each cons cell.
            var right = try ctx.alloc.create(renamer_mod.RPat);
            right.* = .{ .Con = .{ .name = Known.Con.Nil, .con_span = syntheticSpan(), .args = &.{} } };
            var i: usize = elems.len;
            while (i > 0) {
                i -= 1;
                const elem_ptr = try ctx.alloc.create(renamer_mod.RPat);
                elem_ptr.* = elems[i];
                const new_right = try ctx.alloc.create(renamer_mod.RPat);
                new_right.* = .{ .InfixCon = .{
                    .left = elem_ptr,
                    .con = Known.Con.Cons,
                    .con_span = syntheticSpan(),
                    .right = right,
                } };
                right = new_right;
            }
            return buildSelector(ctx, scrut, right.*, target);
        },
    }
}

/// Helper for `buildSelector`: project `target` out of a constructor pattern
/// `con args` applied to `scrut`.  Binds every field to a fresh binder and
/// recurses into the one field that binds `target`.
fn buildConSelector(
    ctx: *DesugarCtx,
    scrut: *ast_mod.Expr,
    con: Name,
    args: []const renamer_mod.RPat,
    target: u64,
) std.mem.Allocator.Error!?*ast_mod.Expr {
    const binders = try ctx.alloc.alloc(ast_mod.Id, args.len);
    var inner: ?*ast_mod.Expr = null;
    for (args, 0..) |arg, i| {
        binders[i] = try freshFieldBinder(ctx.alloc, ctx.u_supply, 0, 0, i);
        if (inner != null) continue; // target already located in an earlier field
        const field_scrut = try ctx.alloc.create(ast_mod.Expr);
        field_scrut.* = .{ .Var = binders[i] };
        inner = try buildSelector(ctx, field_scrut, arg, target);
    }
    const body = inner orelse return null; // target not bound by this pattern

    const scrut_id = ast_mod.Id{
        .name = ctx.u_supply.freshName("_sel"),
        .ty = dummyCoreType(),
        .span = syntheticSpan(),
    };
    const alt = ast_mod.Alt{ .con = .{ .DataAlt = con }, .binders = binders, .body = body };
    const result = try ctx.alloc.create(ast_mod.Expr);
    result.* = .{ .Case = .{
        .scrutinee = scrut,
        .binder = scrut_id,
        .ty = dummyCoreType(),
        .alts = try ctx.alloc.dupe(ast_mod.Alt, &.{alt}),
        .span = syntheticSpan(),
    } };
    return result;
}

/// Desugar a lazy `let`/`where` pattern binding `p = rhs` (where `p` is not a
/// bare variable) into Core selector bindings, appending them to `pairs`.
///
/// Following Haskell 2010 §3.12, the RHS is bound once to a fresh shared thunk
/// `t`, and each variable `v` bound by `p` becomes a lazy selector
/// `v = case t of { p' -> v' }` that re-matches `t`.  The pattern's binders are
/// alpha-renamed to fresh names (`p'`/`v'`) so a selector's outer binder never
/// collides with the case's field binders.  Laziness is preserved: `t` and
/// every selector are independent thunks, so an unforced or divergent
/// component is never evaluated.
fn appendPatternBindingSelectors(
    ctx: *DesugarCtx,
    pat: renamer_mod.RPat,
    rhs: renamer_mod.RRhs,
    pairs: *std.ArrayListUnmanaged(ast_mod.BindPair),
    alloc: std.mem.Allocator,
) !void {
    // `let (_, _) = e` binds nothing and is a no-op in a lazy language, so
    // there is no selector — and therefore no reason to bind the RHS either.
    var vars = std.ArrayListUnmanaged(BoundVar).empty;
    defer vars.deinit(alloc);
    try collectPatVars(alloc, pat, &vars);
    if (vars.items.len == 0) return;

    // Bind the RHS to a single fresh thunk shared by every selector so the
    // RHS is evaluated at most once regardless of how many variables `p` binds.
    const t_id = ast_mod.Id{
        .name = ctx.u_supply.freshName("_patbind"),
        .ty = dummyCoreType(),
        .span = syntheticSpan(),
    };
    const rhs_expr = try alloc.create(ast_mod.Expr);
    rhs_expr.* = try desugarRhs(ctx, rhs);
    try pairs.append(alloc, .{ .binder = t_id, .rhs = rhs_expr });

    // One lazy selector per bound variable.
    for (vars.items, 0..) |v, sel_idx| {
        const scrut = try alloc.create(ast_mod.Expr);
        scrut.* = .{ .Var = t_id };

        const selector = (try buildSelector(ctx, scrut, pat, v.name.unique.value)) orelse blk: {
            // Fallback for pattern shapes `buildSelector` declines to project
            // without a failure branch (e.g. tuples of arity > 7, #848).
            // Re-match the whole pattern with `applyPat`, alpha-renaming its
            // binders so the selector's outer binder never shares a unique with
            // the case's field binders.
            var found: ?Name = null;
            const fresh_pat = try freshenPattern(ctx, pat, v.name.unique.value, &found);
            const fresh_target = found orelse unreachable; // `v` is in `pat` by construction.

            const success = try alloc.create(ast_mod.Expr);
            success.* = .{ .Var = .{ .name = fresh_target, .ty = dummyCoreType(), .span = v.span } };

            const failure = try patternMatchError(alloc, "irrefutable pattern binding failed");

            break :blk try applyPat(ctx, scrut, t_id, dummyCoreType(), fresh_pat, success, failure, sel_idx, 0);
        };

        // The selector's outer binder keeps the original variable name and its
        // real type, so the body of the `let` resolves `v` exactly as before.
        const v_ty: ast_mod.CoreType = if (ctx.types.local_binders.get(v.name.unique)) |ty_ptr|
            try htypeToCore(alloc, ty_ptr)
        else
            dummyCoreType();
        try pairs.append(alloc, .{
            .binder = ast_mod.Id{ .name = v.name, .ty = v_ty, .span = v.span },
            .rhs = selector,
        });
    }
}

/// A placeholder CoreType used for fresh binders whose precise type we do not
/// track through the pattern match compiler (no full type propagation yet).
fn dummyCoreType() ast_mod.CoreType {
    return .{ .TyVar = .{ .base = "_t", .unique = .{ .value = 0 } } };
}

/// Build the pattern-match-failure fallback expression: `error "<msg>"`.
///
/// The fallback is a real application of the `error` builtin rather than a
/// bare string literal so that Core stays honest about divergence: the
/// demand analysis (#802) treats bottoming expressions as demanding every
/// variable (⊥ is the bottom of the demand lattice), so an unreachable
/// non-exhaustive branch cannot weaken the strictness of the reachable
/// alternatives. It also means a genuinely non-exhaustive match aborts
/// with a diagnostic instead of returning the message string as if it
/// were the matched value.
fn patternMatchError(
    alloc: std.mem.Allocator,
    msg: []const u8,
) std.mem.Allocator.Error!*ast_mod.Expr {
    const err_fn = try alloc.create(ast_mod.Expr);
    err_fn.* = .{ .Var = .{
        .name = Known.Fn.@"error",
        .ty = dummyCoreType(),
        .span = syntheticSpan(),
    } };
    const lit = try alloc.create(ast_mod.Expr);
    lit.* = .{ .Lit = .{
        .val = .{ .String = msg },
        .span = syntheticSpan(),
    } };
    const call = try alloc.create(ast_mod.Expr);
    call.* = .{ .App = .{
        .fn_expr = err_fn,
        .arg = lit,
        .span = syntheticSpan(),
    } };
    return call;
}

/// Convert a CoreType back to HType so it can be stored in `local_binders`.
///
/// This is the inverse of `HType.toCore`.  Used by `registerPatBinders` to
/// populate `local_binders` for instance method pattern variables that were
/// never processed by the typechecker's `inferPat`.
fn coreTypeToHType(alloc: std.mem.Allocator, ty: ast_mod.CoreType) std.mem.Allocator.Error!*htype_mod.HType {
    const node = try alloc.create(htype_mod.HType);
    node.* = switch (ty) {
        .TyVar => |n| htype_mod.HType{ .Rigid = n },
        .TyCon => |tc| blk: {
            const args = try alloc.alloc(htype_mod.HType, tc.args.len);
            for (tc.args, 0..) |arg, i| {
                args[i] = (try coreTypeToHType(alloc, arg)).*;
            }
            break :blk htype_mod.HType{ .Con = .{ .name = tc.name, .args = args } };
        },
        .AppTy => |at| blk: {
            const head_p = try coreTypeToHType(alloc, at.head.*);
            const arg_p = try coreTypeToHType(alloc, at.arg.*);
            break :blk htype_mod.HType{ .AppTy = .{ .head = head_p, .arg = arg_p } };
        },
        .FunTy => |f| blk: {
            const arg_p = try coreTypeToHType(alloc, f.arg.*);
            const res_p = try coreTypeToHType(alloc, f.res.*);
            break :blk htype_mod.HType{ .Fun = .{ .arg = arg_p, .res = res_p } };
        },
        .ForAllTy => |fa| blk: {
            const body_p = try coreTypeToHType(alloc, fa.body.*);
            break :blk htype_mod.HType{ .ForAll = .{ .binder = fa.binder, .body = body_p } };
        },
    };
    return node;
}

/// Register pattern variables in `local_binders` so that `desugarExpr` can
/// find their types during RHS desugaring.
///
/// When instance methods have pattern-matching bindings (e.g. `show n = ...`),
/// the typechecker skips their bodies, so pattern variables are never added to
/// `local_binders` via `inferPat`.  This function fills that gap by walking
/// each equation's patterns and registering `.Var` patterns with the
/// corresponding argument type derived from the method's declared type.
fn registerPatBinders(
    ctx: *DesugarCtx,
    equations: []const renamer_mod.RMatch,
    arg_tys: []const ast_mod.CoreType,
) std.mem.Allocator.Error!void {
    for (equations) |eq| {
        for (eq.patterns, 0..) |pat, i| {
            if (i >= arg_tys.len) break;
            try registerPatBindersRec(ctx, pat, arg_tys[i]);
        }
    }
}

/// Recursively walk a pattern and register any variable binders in `local_binders`.
///
/// For top-level argument patterns, `ty` is the argument type from the method
/// signature.  For sub-patterns inside constructors, we pass a dummy type since
/// decomposing the constructor's field types is not available here; the
/// desugarer's `applyPat` will later assign the correct type in the Core AST
/// via the Case binder.
fn registerPatBindersRec(
    ctx: *DesugarCtx,
    pat: renamer_mod.RPat,
    ty: ast_mod.CoreType,
) std.mem.Allocator.Error!void {
    const dummy = dummyCoreType();
    switch (pat) {
        .Var => |v| try registerBinder(ctx, v.name, ty),
        .Paren => |inner| try registerPatBindersRec(ctx, inner.*, ty),
        .AsPat => |as_| {
            try registerBinder(ctx, as_.name, ty);
            try registerPatBindersRec(ctx, as_.pat.*, ty);
        },
        .Con => |c| {
            for (c.args) |sub| try registerPatBindersRec(ctx, sub, dummy);
        },
        .InfixCon => |ic| {
            try registerPatBindersRec(ctx, ic.left.*, dummy);
            try registerPatBindersRec(ctx, ic.right.*, dummy);
        },
        .Tuple => |elems| {
            for (elems) |sub| try registerPatBindersRec(ctx, sub, dummy);
        },
        .List => |elems| {
            for (elems) |sub| try registerPatBindersRec(ctx, sub, dummy);
        },
        .Negate => |inner| try registerPatBindersRec(ctx, inner.*, ty),
        .Lit, .Wild => {},
    }
}

/// Register a single binder in `local_binders` with the given Core type,
/// converted to an `HType`.  No-op if the binder is already present, so it
/// never overwrites a type computed by the typechecker (top-level FunBinds)
/// or by an earlier registration pass.
fn registerBinder(
    ctx: *DesugarCtx,
    name: Name,
    ty: ast_mod.CoreType,
) std.mem.Allocator.Error!void {
    if (ctx.types.local_binders.contains(name.unique)) return;
    const hty = try coreTypeToHType(ctx.alloc, ty);
    try ctx.types.local_binders.put(ctx.alloc, name.unique, hty);
}

/// Register every binder introduced inside the body of an *untyped* equation
/// so that `desugarExpr` can resolve them.
///
/// Class default methods and instance methods are not type-checked (the
/// typechecker skips their bodies), so any binder introduced *within* the
/// body — a `let`-bound name, a lambda parameter, or a `case`/`do` pattern
/// variable — is absent from `local_binders`.  `desugarExpr` panics when it
/// cannot resolve such a binder.  `registerPatBinders` already covers the
/// equation's *argument* patterns; these helpers complete the invariant for
/// the body so the panic is removed by construction rather than by an ad-hoc
/// limit.  Each binder is registered with a placeholder type, which is all the
/// downstream GRIN translator needs (the Core types of these binders are only
/// used structurally; see `registerPatBindersRec`).
fn registerRhsBinders(ctx: *DesugarCtx, rhs: renamer_mod.RRhs) std.mem.Allocator.Error!void {
    switch (rhs) {
        .UnGuarded => |expr| try registerExprBinders(ctx, expr),
        .Guarded => |grhs_list| {
            for (grhs_list) |grhs| {
                for (grhs.guards) |guard| {
                    switch (guard) {
                        .ExprGuard => |e| try registerExprBinders(ctx, e),
                        .PatGuard => |pg| {
                            try registerPatBindersRec(ctx, pg.pat, dummyCoreType());
                            try registerExprBinders(ctx, pg.expr);
                        },
                    }
                }
                try registerExprBinders(ctx, grhs.rhs);
            }
        },
    }
}

/// Walk an `RExpr` and register all binders it introduces.  See
/// `registerRhsBinders` for why this is necessary.
fn registerExprBinders(ctx: *DesugarCtx, expr: renamer_mod.RExpr) std.mem.Allocator.Error!void {
    const dummy = dummyCoreType();
    switch (expr) {
        .Var, .Lit => {},
        .App => |a| {
            try registerExprBinders(ctx, a.fn_expr.*);
            try registerExprBinders(ctx, a.arg_expr.*);
        },
        .InfixApp => |ia| {
            try registerExprBinders(ctx, ia.left.*);
            try registerExprBinders(ctx, ia.right.*);
        },
        .LeftSection => |ls| try registerExprBinders(ctx, ls.expr.*),
        .RightSection => |rs| try registerExprBinders(ctx, rs.expr.*),
        .Lambda => |lam| {
            for (lam.params) |p| try registerBinder(ctx, p, dummy);
            try registerExprBinders(ctx, lam.body.*);
        },
        .Let => |let_blk| {
            try registerDeclBinders(ctx, let_blk.binds);
            try registerExprBinders(ctx, let_blk.body.*);
        },
        .Case => |c| {
            try registerExprBinders(ctx, c.scrutinee.*);
            for (c.alts) |alt| {
                try registerPatBindersRec(ctx, alt.pattern, dummy);
                try registerRhsBinders(ctx, alt.rhs);
            }
        },
        .If => |i| {
            try registerExprBinders(ctx, i.condition.*);
            try registerExprBinders(ctx, i.then_expr.*);
            try registerExprBinders(ctx, i.else_expr.*);
        },
        .Do => |d| {
            for (d.stmts) |stmt| {
                switch (stmt) {
                    .Generator => |g| {
                        try registerPatBindersRec(ctx, g.pat, dummy);
                        try registerExprBinders(ctx, g.expr);
                    },
                    .Qualifier, .Stmt => |e| try registerExprBinders(ctx, e),
                    .LetStmt => |binds| try registerDeclBinders(ctx, binds),
                }
            }
        },
        .Tuple, .List => |elems| {
            for (elems) |e| try registerExprBinders(ctx, e);
        },
        .EnumFrom => |e| try registerExprBinders(ctx, e.from.*),
        .EnumFromThen => |e| {
            try registerExprBinders(ctx, e.from.*);
            try registerExprBinders(ctx, e.then.*);
        },
        .EnumFromTo => |e| {
            try registerExprBinders(ctx, e.from.*);
            try registerExprBinders(ctx, e.to.*);
        },
        .EnumFromThenTo => |e| {
            try registerExprBinders(ctx, e.from.*);
            try registerExprBinders(ctx, e.then.*);
            try registerExprBinders(ctx, e.to.*);
        },
        .TypeAnn => |ta| try registerExprBinders(ctx, ta.expr.*),
        .TypeApp => |ta| try registerExprBinders(ctx, ta.fn_expr.*),
        .Negate => |inner| try registerExprBinders(ctx, inner.*),
        .Paren => |inner| try registerExprBinders(ctx, inner.*),
        .Field => |f| try registerExprBinders(ctx, f.expr.*),
    }
}

/// Register binders for the declarations bound by a `let`/`where` block inside
/// an untyped body: the names of `FunBind` equations, their argument patterns,
/// and `PatBind` patterns, descending into each body recursively.
fn registerDeclBinders(ctx: *DesugarCtx, binds: []const renamer_mod.RDecl) std.mem.Allocator.Error!void {
    const dummy = dummyCoreType();
    for (binds) |bd| {
        switch (bd) {
            .FunBind => |fb| {
                try registerBinder(ctx, fb.name, dummy);
                for (fb.equations) |eq| {
                    for (eq.patterns) |pat| try registerPatBindersRec(ctx, pat, dummy);
                    try registerRhsBinders(ctx, eq.rhs);
                }
            },
            .PatBind => |pb| {
                try registerPatBindersRec(ctx, pb.pattern, dummy);
                try registerRhsBinders(ctx, pb.rhs);
            },
            else => {},
        }
    }
}

// ── Literal conversions ─────────────────────────────────────────────────────────────

const testing = std.testing;

test "desugarMatch: Tier 1 literal and wildcard" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var u_supply = naming_mod.UniqueSupply{};
    var ctx = DesugarCtx{
        .alloc = alloc,
        .types = &types,
        .diags = &diags,
        .u_supply = &u_supply,
    };

    // f 0 = "zero"
    // f _ = "many"
    // Type: Int -> String
    const int_ty_name = renamer_mod.Name{ .base = "Int", .unique = .{ .value = 1 } };
    const str_ty_name = renamer_mod.Name{ .base = "String", .unique = .{ .value = 2 } };
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const str_ty = ast_mod.CoreType{ .TyCon = .{ .name = str_ty_name, .args = &.{} } };

    const arg_ty_ptr = try alloc.create(ast_mod.CoreType);
    arg_ty_ptr.* = int_ty;
    const res_ty_ptr = try alloc.create(ast_mod.CoreType);
    res_ty_ptr.* = str_ty;

    const fun_ty = ast_mod.CoreType{ .FunTy = .{ .arg = arg_ty_ptr, .res = res_ty_ptr } };

    // Fake LHS patterns:
    const pat1 = renamer_mod.RPat{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } };
    const pat2 = renamer_mod.RPat{ .Wild = syntheticSpan() };

    // Fake RHS expressions:
    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .String = .{ .value = "zero", .span = syntheticSpan() } } } };
    const rhs2 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .String = .{ .value = "many", .span = syntheticSpan() } } } };

    // Equations
    const eq1 = renamer_mod.RMatch{
        .patterns = try alloc.dupe(renamer_mod.RPat, &.{pat1}),
        .rhs = rhs1,
        .span = syntheticSpan(),
    };
    const eq2 = renamer_mod.RMatch{
        .patterns = try alloc.dupe(renamer_mod.RPat, &.{pat2}),
        .rhs = rhs2,
        .span = syntheticSpan(),
    };

    const expr = try desugarMatch(&ctx, &.{ eq1, eq2 }, fun_ty);

    // It should be a Lam (Case ... -> "zero" ; _ -> "many")
    try testing.expect(expr.* == .Lam);
    try testing.expectEqualStrings("arg_0", expr.Lam.binder.name.base);

    const body = expr.Lam.body.*;
    try testing.expect(body == .Case);
    try testing.expectEqual(@as(usize, 2), body.Case.alts.len);

    const alt1 = body.Case.alts[0];
    try testing.expect(alt1.con == .LitAlt);
    try testing.expectEqual(@as(i64, 0), alt1.con.LitAlt.Int);

    const alt2 = body.Case.alts[1];
    try testing.expect(alt2.con == .Default);
    // The default body should be the eq2 translation (which has wildcard so just the string)
    // Wait, wildcard doesn't emit case, just passes eq_body
    try testing.expect(alt2.body.* == .Lit);
    try testing.expectEqualStrings("many", alt2.body.Lit.val.String);
}

fn testName(base: []const u8, id: u64) Name {
    return .{ .base = base, .unique = .{ .value = id } };
}

test "desugarExpr: Var and Lit" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var u_supply = naming_mod.UniqueSupply{};
    var ctx = DesugarCtx{
        .alloc = alloc,
        .types = &types,
        .diags = &diags,
        .u_supply = &u_supply,
    };

    // Add a local binder type mapping
    const int_h_ty = try alloc.create(htype_mod.HType);
    int_h_ty.* = .{ .Con = .{ .name = testName("Int", 0), .args = &.{} } };
    const x_name = testName("x", 42);
    try types.local_binders.put(alloc, x_name.unique, int_h_ty);

    // Test Lit
    const lit_node = renamer_mod.RExpr{
        .Lit = .{ .Int = .{ .value = 123, .span = syntheticSpan() } },
    };
    const c_lit = try desugarExpr(&ctx, lit_node);
    try testing.expect(c_lit.* == .Lit);
    try testing.expectEqual(@as(i64, 123), c_lit.Lit.val.Int);

    // Test Var
    const var_node = renamer_mod.RExpr{
        .Var = .{ .name = x_name, .span = syntheticSpan() },
    };
    const c_var = try desugarExpr(&ctx, var_node);
    try testing.expect(c_var.* == .Var);
    try testing.expectEqualStrings("x", c_var.Var.name.base);
    try testing.expect(c_var.Var.ty == .TyCon);
    try testing.expectEqualStrings("Int", c_var.Var.ty.TyCon.name.base);
}

test "desugarExpr: List desugars to Cons/Nil chain" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    // Build (:) scheme: forall a. a -> [a] -> [a]
    {
        const a_id: u64 = 10000;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_rigid = htype_mod.HType{ .Rigid = a_name };
        const list_a_args = try alloc.dupe(htype_mod.HType, &.{a_rigid});
        const list_a = htype_mod.HType{ .Con = .{ .name = Known.Type.List, .args = list_a_args } };

        const a_ptr = try alloc.create(htype_mod.HType);
        a_ptr.* = a_rigid;
        const list_a_ptr = try alloc.create(htype_mod.HType);
        list_a_ptr.* = list_a;
        const list_a_ptr2 = try alloc.create(htype_mod.HType);
        list_a_ptr2.* = list_a;

        // [a] -> [a]
        const inner_fun_ptr = try alloc.create(htype_mod.HType);
        inner_fun_ptr.* = .{ .Fun = .{ .arg = list_a_ptr, .res = list_a_ptr2 } };
        // a -> [a] -> [a]
        const cons_body = htype_mod.HType{ .Fun = .{ .arg = a_ptr, .res = inner_fun_ptr } };

        const binders = try alloc.dupe(u64, &.{a_id});
        try types.schemes.put(alloc, Known.Con.Cons.unique, .{ .binders = binders, .constraints = &.{}, .body = cons_body });
    }

    // Build [] scheme: forall a. [a]
    {
        const a_id: u64 = 10001;
        const a_name = Name{ .base = "a", .unique = .{ .value = a_id } };
        const a_rigid = htype_mod.HType{ .Rigid = a_name };
        const list_a_args = try alloc.dupe(htype_mod.HType, &.{a_rigid});
        const nil_body = htype_mod.HType{ .Con = .{ .name = Known.Type.List, .args = list_a_args } };

        const binders = try alloc.dupe(u64, &.{a_id});
        try types.schemes.put(alloc, Known.Con.Nil.unique, .{ .binders = binders, .constraints = &.{}, .body = nil_body });
    }

    var u_supply = naming_mod.UniqueSupply{};
    var ctx = DesugarCtx{
        .alloc = alloc,
        .types = &types,
        .diags = &diags,
        .u_supply = &u_supply,
    };

    // Test empty list: [] desugars to Var(Nil)
    {
        const empty_list = renamer_mod.RExpr{ .List = &.{} };
        const result = try desugarExpr(&ctx, empty_list);
        try testing.expect(result.* == .Var);
        try testing.expectEqualStrings("[]", result.Var.name.base);
        try testing.expectEqual(@as(u64, 207), result.Var.name.unique.value);
    }

    // Test [1, 2]: desugars to (:) 1 ((:) 2 [])
    {
        const elems = try alloc.dupe(renamer_mod.RExpr, &.{
            .{ .Lit = .{ .Int = .{ .value = 1, .span = syntheticSpan() } } },
            .{ .Lit = .{ .Int = .{ .value = 2, .span = syntheticSpan() } } },
        });
        const list_expr = renamer_mod.RExpr{ .List = elems };
        const result = try desugarExpr(&ctx, list_expr);

        // Outermost: App(App(Cons, 1), ...)
        try testing.expect(result.* == .App);
        const outer_app = result.App;

        // outer_app.fn_expr = App(Cons, 1)
        try testing.expect(outer_app.fn_expr.* == .App);
        const cons_app1 = outer_app.fn_expr.App;
        try testing.expect(cons_app1.fn_expr.* == .Var);
        try testing.expectEqualStrings("(:)", cons_app1.fn_expr.Var.name.base);
        try testing.expect(cons_app1.arg.* == .Lit);
        try testing.expectEqual(@as(i64, 1), cons_app1.arg.Lit.val.Int);

        // outer_app.arg = App(App(Cons, 2), Nil)
        try testing.expect(outer_app.arg.* == .App);
        const inner_app = outer_app.arg.App;

        // inner_app.fn_expr = App(Cons, 2)
        try testing.expect(inner_app.fn_expr.* == .App);
        const cons_app2 = inner_app.fn_expr.App;
        try testing.expect(cons_app2.fn_expr.* == .Var);
        try testing.expectEqualStrings("(:)", cons_app2.fn_expr.Var.name.base);
        try testing.expect(cons_app2.arg.* == .Lit);
        try testing.expectEqual(@as(i64, 2), cons_app2.arg.Lit.val.Int);

        // inner_app.arg = Nil
        try testing.expect(inner_app.arg.* == .Var);
        try testing.expectEqualStrings("[]", inner_app.arg.Var.name.base);
    }
}

test "desugarExpr: Paren unwraps inner expression" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    // Add a local binder for x
    const int_h_ty = try alloc.create(htype_mod.HType);
    int_h_ty.* = .{ .Con = .{ .name = testName("Int", 0), .args = &.{} } };
    const x_name = testName("x", 42);
    try types.local_binders.put(alloc, x_name.unique, int_h_ty);

    var u_supply = naming_mod.UniqueSupply{};
    var ctx = DesugarCtx{
        .alloc = alloc,
        .types = &types,
        .diags = &diags,
        .u_supply = &u_supply,
    };

    const inner = try alloc.create(renamer_mod.RExpr);
    inner.* = .{ .Var = .{ .name = x_name, .span = syntheticSpan() } };

    const paren_expr = renamer_mod.RExpr{ .Paren = inner };
    const result = try desugarExpr(&ctx, paren_expr);

    try testing.expect(result.* == .Var);
    try testing.expectEqualStrings("x", result.Var.name.base);
}

// ── Tier 2 pattern match tests ──────────────────────────────────────────────

/// Helper: build a DesugarCtx backed by an ArenaAllocator for pattern tests.
fn makeCtx(alloc: std.mem.Allocator, types: *infer_mod.ModuleTypes, diags: *DiagnosticCollector, u_supply: *naming_mod.UniqueSupply) DesugarCtx {
    return .{ .alloc = alloc, .types = types, .diags = diags, .u_supply = u_supply };
}

/// Helper: build a simple `Con_name -> T` function type for single-arg functions.
fn singleArgFunTy(alloc: std.mem.Allocator, arg_ty: ast_mod.CoreType, res_ty: ast_mod.CoreType) !ast_mod.CoreType {
    const arg_ptr = try alloc.create(ast_mod.CoreType);
    arg_ptr.* = arg_ty;
    const res_ptr = try alloc.create(ast_mod.CoreType);
    res_ptr.* = res_ty;
    return .{ .FunTy = .{ .arg = arg_ptr, .res = res_ptr } };
}

test "desugarMatch: Tier 2 constructor pattern with Var sub-pattern" {
    // f (Just x) = x
    // f Nothing  = 0
    // Type: Maybe Int -> Int  (simplified: TyCon "Maybe" -> TyCon "Int")
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const maybe_ty_name = testName("Maybe", 10);
    const int_ty_name = testName("Int", 1);
    const maybe_ty = ast_mod.CoreType{ .TyCon = .{ .name = maybe_ty_name, .args = &.{} } };
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const fun_ty = try singleArgFunTy(alloc, maybe_ty, int_ty);

    // Patterns
    const x_name = testName("x", 99);
    const x_pat = renamer_mod.RPat{ .Var = .{ .name = x_name, .span = syntheticSpan() } };
    const just_pat = renamer_mod.RPat{ .Con = .{
        .name = testName("Just", 50),
        .con_span = syntheticSpan(),
        .args = try alloc.dupe(renamer_mod.RPat, &.{x_pat}),
    } };
    const nothing_pat = renamer_mod.RPat{ .Con = .{
        .name = testName("Nothing", 51),
        .con_span = syntheticSpan(),
        .args = &.{},
    } };

    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 42, .span = syntheticSpan() } } } };
    const rhs2 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } } };

    const eq1 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{just_pat}), .rhs = rhs1, .span = syntheticSpan() };
    const eq2 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{nothing_pat}), .rhs = rhs2, .span = syntheticSpan() };

    const expr = try desugarMatch(&ctx, &.{ eq1, eq2 }, fun_ty);

    // \arg_0 -> case arg_0 { Just x -> 42 ; _ -> case arg_0 { Nothing -> 0 ; _ -> <fallback> } }
    try testing.expect(expr.* == .Lam);
    const body = expr.Lam.body.*;
    try testing.expect(body == .Case);
    try testing.expectEqual(@as(usize, 2), body.Case.alts.len);

    // First alt: Just x -> 42
    const just_alt = body.Case.alts[0];
    try testing.expect(just_alt.con == .DataAlt);
    try testing.expectEqualStrings("Just", just_alt.con.DataAlt.base);
    // The Just constructor has 1 binder; because sub-pat is Var the binder name = "x".
    try testing.expectEqual(@as(usize, 1), just_alt.binders.len);
    try testing.expectEqualStrings("x", just_alt.binders[0].name.base);

    // Default branch leads to the Nothing case
    const default_alt = body.Case.alts[1];
    try testing.expect(default_alt.con == .Default);
    try testing.expect(default_alt.body.* == .Case);
    const nothing_case = default_alt.body.*;
    try testing.expectEqual(@as(usize, 2), nothing_case.Case.alts.len);
    try testing.expect(nothing_case.Case.alts[0].con == .DataAlt);
    try testing.expectEqualStrings("Nothing", nothing_case.Case.alts[0].con.DataAlt.base);
}

test "desugarMatch: Tier 2 as-pattern" {
    // f xs@(Just _) = 1
    // f Nothing     = 0
    // Type: Maybe Int -> Int  (RHS uses Lit to avoid Var type-lookup overhead)
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const maybe_ty_name = testName("Maybe", 10);
    const int_ty_name = testName("Int", 1);
    const maybe_ty = ast_mod.CoreType{ .TyCon = .{ .name = maybe_ty_name, .args = &.{} } };
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const fun_ty = try singleArgFunTy(alloc, maybe_ty, int_ty);

    // xs@(Just _)
    const wild_ptr = try alloc.create(renamer_mod.RPat);
    wild_ptr.* = .{ .Wild = syntheticSpan() };
    const just_con_ptr = try alloc.create(renamer_mod.RPat);
    just_con_ptr.* = .{ .Con = .{
        .name = testName("Just", 50),
        .con_span = syntheticSpan(),
        .args = try alloc.dupe(renamer_mod.RPat, &.{wild_ptr.*}),
    } };
    const as_pat = renamer_mod.RPat{ .AsPat = .{
        .name = testName("xs", 77),
        .pat = just_con_ptr,
        .span = syntheticSpan(),
    } };
    const nothing_pat = renamer_mod.RPat{ .Con = .{
        .name = testName("Nothing", 51),
        .con_span = syntheticSpan(),
        .args = &.{},
    } };

    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 1, .span = syntheticSpan() } } } };
    const rhs2 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } } };

    const eq1 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{as_pat}), .rhs = rhs1, .span = syntheticSpan() };
    const eq2 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{nothing_pat}), .rhs = rhs2, .span = syntheticSpan() };

    const expr = try desugarMatch(&ctx, &.{ eq1, eq2 }, fun_ty);

    // \arg_0 -> let xs = arg_0 in case arg_0 { Just _ -> 1 ; _ -> ... }
    try testing.expect(expr.* == .Lam);

    // The as-pattern wraps the inner match in a let-binding first.
    const body = expr.Lam.body.*;
    try testing.expect(body == .Let);
    try testing.expect(body.Let.bind == .NonRec);
    try testing.expectEqualStrings("xs", body.Let.bind.NonRec.binder.name.base);

    // Inside the let: a Case on arg_0 with Just -> 1 ; _ -> ...
    const inner = body.Let.body.*;
    try testing.expect(inner == .Case);
    try testing.expectEqual(@as(usize, 2), inner.Case.alts.len);
    try testing.expect(inner.Case.alts[0].con == .DataAlt);
    try testing.expectEqualStrings("Just", inner.Case.alts[0].con.DataAlt.base);
}

test "desugarMatch: Tier 2 tuple pattern" {
    // f (a, _) = 99   -- RHS uses Lit to avoid Var type-lookup overhead
    // Type: (Int, Int) -> Int
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const int_ty_name = testName("Int", 1);
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const tuple_ty_name = testName("(,)", 20);
    const tuple_ty = ast_mod.CoreType{ .TyCon = .{ .name = tuple_ty_name, .args = &.{} } };
    const fun_ty = try singleArgFunTy(alloc, tuple_ty, int_ty);

    // (a, _)
    const a_name = testName("a", 88);
    const a_pat = renamer_mod.RPat{ .Var = .{ .name = a_name, .span = syntheticSpan() } };
    const wild_pat = renamer_mod.RPat{ .Wild = syntheticSpan() };
    const tuple_pat = renamer_mod.RPat{ .Tuple = try alloc.dupe(renamer_mod.RPat, &.{ a_pat, wild_pat }) };

    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 99, .span = syntheticSpan() } } } };
    const eq1 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{tuple_pat}), .rhs = rhs1, .span = syntheticSpan() };

    const expr = try desugarMatch(&ctx, &.{eq1}, fun_ty);

    // \arg_0 -> case arg_0 { (,) a _ -> 99 ; _ -> <fallback> }
    try testing.expect(expr.* == .Lam);
    const body = expr.Lam.body.*;
    try testing.expect(body == .Case);
    try testing.expectEqual(@as(usize, 2), body.Case.alts.len);

    const tuple_alt = body.Case.alts[0];
    try testing.expect(tuple_alt.con == .DataAlt);
    try testing.expectEqualStrings("(,)", tuple_alt.con.DataAlt.base);
    // 2 binders: first = "a" (from Var), second = fresh wildcard binder
    try testing.expectEqual(@as(usize, 2), tuple_alt.binders.len);
    try testing.expectEqualStrings("a", tuple_alt.binders[0].name.base);
}

// ── List pattern tests (#418) ────────────────────────────────────────────────

test "desugarMatch: empty list pattern []" {
    // f [] = 0
    // f _  = 1
    // Type: [Int] -> Int
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const list_ty_name = testName("[]", 110);
    const int_ty_name = testName("Int", 1);
    const list_ty = ast_mod.CoreType{ .TyCon = .{ .name = list_ty_name, .args = &.{} } };
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const fun_ty = try singleArgFunTy(alloc, list_ty, int_ty);

    // [] pattern (empty list)
    const nil_pat = renamer_mod.RPat{ .List = &.{} };
    const wild_pat = renamer_mod.RPat{ .Wild = syntheticSpan() };

    const rhs0 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } } };
    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 1, .span = syntheticSpan() } } } };

    const eq1 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{nil_pat}), .rhs = rhs0, .span = syntheticSpan() };
    const eq2 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{wild_pat}), .rhs = rhs1, .span = syntheticSpan() };

    const expr = try desugarMatch(&ctx, &.{ eq1, eq2 }, fun_ty);

    // \arg_0 -> case arg_0 { [] -> 0 ; _ -> 1 }
    // The empty list pattern desugars to Con(Nil,[]) which is a DataAlt on "[]".
    try testing.expect(expr.* == .Lam);
    const body = expr.Lam.body.*;
    try testing.expect(body == .Case);
    try testing.expectEqual(@as(usize, 2), body.Case.alts.len);

    const nil_alt = body.Case.alts[0];
    try testing.expect(nil_alt.con == .DataAlt);
    try testing.expectEqualStrings("[]", nil_alt.con.DataAlt.base);
    try testing.expectEqual(@as(usize, 0), nil_alt.binders.len);
    try testing.expect(nil_alt.body.* == .Lit);
    try testing.expectEqual(@as(i64, 0), nil_alt.body.Lit.val.Int);
}

test "desugarMatch: non-empty list pattern [x, y]" {
    // f [x, y] = x
    // f _      = 0
    // Type: [Int] -> Int
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const list_ty_name = testName("[]", 110);
    const int_ty_name = testName("Int", 1);
    const list_ty = ast_mod.CoreType{ .TyCon = .{ .name = list_ty_name, .args = &.{} } };
    const int_ty = ast_mod.CoreType{ .TyCon = .{ .name = int_ty_name, .args = &.{} } };
    const fun_ty = try singleArgFunTy(alloc, list_ty, int_ty);

    const x_name = testName("x", 91);
    const y_name = testName("y", 92);
    const x_pat = renamer_mod.RPat{ .Var = .{ .name = x_name, .span = syntheticSpan() } };
    const y_pat = renamer_mod.RPat{ .Var = .{ .name = y_name, .span = syntheticSpan() } };

    // [x, y] pattern
    const list_pat = renamer_mod.RPat{ .List = try alloc.dupe(renamer_mod.RPat, &.{ x_pat, y_pat }) };
    const wild_pat = renamer_mod.RPat{ .Wild = syntheticSpan() };

    const rhs1 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 42, .span = syntheticSpan() } } } };
    const rhs2 = renamer_mod.RRhs{ .UnGuarded = .{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } } };

    const eq1 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{list_pat}), .rhs = rhs1, .span = syntheticSpan() };
    const eq2 = renamer_mod.RMatch{ .patterns = try alloc.dupe(renamer_mod.RPat, &.{wild_pat}), .rhs = rhs2, .span = syntheticSpan() };

    const expr = try desugarMatch(&ctx, &.{ eq1, eq2 }, fun_ty);

    // \arg_0 -> case arg_0 { (:) x ys -> case ys { (:) y [] -> 42 ; _ -> ... } ; _ -> 0 }
    // The outermost case must be a DataAlt on "(:)".
    try testing.expect(expr.* == .Lam);
    const body = expr.Lam.body.*;
    try testing.expect(body == .Case);

    const cons_alt = body.Case.alts[0];
    try testing.expect(cons_alt.con == .DataAlt);
    try testing.expectEqualStrings("(:)", cons_alt.con.DataAlt.base);
    // (:) binder 0 = x (Var sub-pattern), binder 1 = fresh tail binder
    try testing.expectEqual(@as(usize, 2), cons_alt.binders.len);
    try testing.expectEqualStrings("x", cons_alt.binders[0].name.base);
}

// ── Guard tests (#417) ───────────────────────────────────────────────────────

test "desugarRhs: simple boolean guard" {
    // | x > 0 = "pos"   (represented as ExprGuard with a Var placeholder)
    // | otherwise = "non-pos"
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    // Use a Var "cond_var" as the guard expression (stands in for any boolean expr).
    // We need a type for it in the type environment.
    const bool_h_ty = try alloc.create(htype_mod.HType);
    bool_h_ty.* = .{ .Con = .{ .name = testName("Bool", 104), .args = &.{} } };
    const cond_name = testName("cond_var", 200);
    try types.local_binders.put(alloc, cond_name.unique, bool_h_ty);

    // Guard 1: ExprGuard(Var "cond_var") -> "pos"
    // Guard 2: ExprGuard(Var "otherwise") -> "non-pos"
    const cond_expr = renamer_mod.RExpr{ .Var = .{ .name = cond_name, .span = syntheticSpan() } };
    const otherwise_expr = renamer_mod.RExpr{ .Var = .{ .name = Known.Fn.otherwise, .span = syntheticSpan() } };

    // We need `otherwise` in the type env too.
    const bool_h_ty2 = try alloc.create(htype_mod.HType);
    bool_h_ty2.* = .{ .Con = .{ .name = testName("Bool", 104), .args = &.{} } };
    try types.local_binders.put(alloc, Known.Fn.otherwise.unique, bool_h_ty2);

    const grhs1 = renamer_mod.RGuardedRhs{
        .guards = try alloc.dupe(renamer_mod.RGuard, &.{.{ .ExprGuard = cond_expr }}),
        .rhs = .{ .Lit = .{ .String = .{ .value = "pos", .span = syntheticSpan() } } },
    };
    const grhs2 = renamer_mod.RGuardedRhs{
        .guards = try alloc.dupe(renamer_mod.RGuard, &.{.{ .ExprGuard = otherwise_expr }}),
        .rhs = .{ .Lit = .{ .String = .{ .value = "non-pos", .span = syntheticSpan() } } },
    };

    const rhs = renamer_mod.RRhs{ .Guarded = try alloc.dupe(renamer_mod.RGuardedRhs, &.{ grhs1, grhs2 }) };
    const result = try desugarRhs(&ctx, rhs);

    // Expected: case cond_var of { True -> "pos" ; _ -> "non-pos" }
    // (the `otherwise` guard is trivially true so grhs2 becomes the fallback directly)
    try testing.expect(result == .Case);
    try testing.expectEqual(@as(usize, 2), result.Case.alts.len);
    try testing.expect(result.Case.alts[0].con == .DataAlt);
    try testing.expectEqualStrings("True", result.Case.alts[0].con.DataAlt.base);
    try testing.expect(result.Case.alts[0].body.* == .Lit);
    try testing.expectEqualStrings("pos", result.Case.alts[0].body.Lit.val.String);
    // Default branch is the `otherwise` case body: "non-pos"
    try testing.expect(result.Case.alts[1].con == .Default);
    try testing.expect(result.Case.alts[1].body.* == .Lit);
    try testing.expectEqualStrings("non-pos", result.Case.alts[1].body.Lit.val.String);
}

test "desugarRhs: otherwise-only guard is transparent" {
    // | otherwise = 42
    // The `otherwise` sentinel should pass through directly without wrapping in a Case.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{ .schemes = .{}, .local_binders = .{}, .class_env = infer_mod.ClassEnv.init(alloc) };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const otherwise_expr = renamer_mod.RExpr{ .Var = .{ .name = Known.Fn.otherwise, .span = syntheticSpan() } };
    const bool_h_ty = try alloc.create(htype_mod.HType);
    bool_h_ty.* = .{ .Con = .{ .name = testName("Bool", 104), .args = &.{} } };
    try types.local_binders.put(alloc, Known.Fn.otherwise.unique, bool_h_ty);

    const grhs = renamer_mod.RGuardedRhs{
        .guards = try alloc.dupe(renamer_mod.RGuard, &.{.{ .ExprGuard = otherwise_expr }}),
        .rhs = .{ .Lit = .{ .Int = .{ .value = 42, .span = syntheticSpan() } } },
    };

    const rhs = renamer_mod.RRhs{ .Guarded = try alloc.dupe(renamer_mod.RGuardedRhs, &.{grhs}) };
    const result = try desugarRhs(&ctx, rhs);

    // `otherwise` is trivially true: no Case wrapper, just the Lit directly.
    try testing.expect(result == .Lit);
    try testing.expectEqual(@as(i64, 42), result.Lit.val.Int);
}

test "registerRhsBinders: let-bound name in an untyped body is registered (#713)" {
    // Reproduces the desugarer crash that issue #713 fixed: a default/instance
    // method body containing `let step = 0 in step` introduces the binder
    // `step`, which the typechecker never sees (class/instance bodies are not
    // type-checked).  Before the fix, `desugarExpr` panicked with
    // "Variable step not found in type definitions".  `registerRhsBinders`
    // must populate `local_binders` for such interior binders.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);

    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    const step_name = testName("step", 9001);

    // let step = 0 in step
    const zero_lit = renamer_mod.RExpr{ .Lit = .{ .Int = .{ .value = 0, .span = syntheticSpan() } } };
    const step_var = try alloc.create(renamer_mod.RExpr);
    step_var.* = .{ .Var = .{ .name = step_name, .span = syntheticSpan() } };
    const step_decl = renamer_mod.RDecl{ .PatBind = .{
        .pattern = .{ .Var = .{ .name = step_name, .span = syntheticSpan() } },
        .rhs = .{ .UnGuarded = zero_lit },
        .span = syntheticSpan(),
    } };
    const let_expr = renamer_mod.RExpr{ .Let = .{
        .binds = try alloc.dupe(renamer_mod.RDecl, &.{step_decl}),
        .body = step_var,
    } };
    const rhs = renamer_mod.RRhs{ .UnGuarded = let_expr };

    // Precondition: the binder is unknown to the typechecker.
    try testing.expect(!types.local_binders.contains(step_name.unique));

    try registerRhsBinders(&ctx, rhs);

    // The interior `step` binder is now registered, so `desugarExpr` will not
    // panic when it reaches the let binding.
    try testing.expect(types.local_binders.contains(step_name.unique));

    const result = try desugarExpr(&ctx, let_expr);
    try testing.expect(result.* == .Let);
}

test "desugarExpr: #823 resolved local do operator keeps its own name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();

    var types = infer_mod.ModuleTypes{
        .schemes = .{},
        .local_binders = .{},
        .class_env = infer_mod.ClassEnv.init(alloc),
    };
    defer types.deinit(alloc);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(alloc);
    var u_supply = naming_mod.UniqueSupply{};
    var ctx = makeCtx(alloc, &types, &diags, &u_supply);

    // A local (>>) with a zero-constraint scheme `Int -> Int -> Int`.
    const int_ty = htype_mod.HType{ .Con = .{ .name = Known.Type.Int, .args = &.{} } };
    const int_left = try alloc.create(htype_mod.HType);
    int_left.* = int_ty;
    const int_right = try alloc.create(htype_mod.HType);
    int_right.* = int_ty;
    const int_res = try alloc.create(htype_mod.HType);
    int_res.* = int_ty;
    const partial = try alloc.create(htype_mod.HType);
    partial.* = .{ .Fun = .{ .arg = int_right, .res = int_res } };
    const fun_ty = htype_mod.HType{ .Fun = .{ .arg = int_left, .res = partial } };

    const default_stmts = [_]renamer_mod.RStmt{
        .{ .Stmt = .{ .Lit = .{ .Int = .{ .value = 1, .span = syntheticSpan() } } } },
        .{ .Stmt = .{ .Lit = .{ .Int = .{ .value = 2, .span = syntheticSpan() } } } },
    };

    const local_then = testName(">>", 19510);
    try types.schemes.put(alloc, local_then.unique, .{
        .binders = &.{},
        .constraints = &.{},
        .body = fun_ty,
    });
    const do_expr = renamer_mod.RExpr{ .Do = .{
        .stmts = &default_stmts,
        .bind_name = null,
        .then_name = local_then,
        .evidence_unique = testName("doShadowed", 19511).unique,
    } };
    const core = try desugarExpr(&ctx, do_expr);
    // ((>>) 1) 2 using the resolved local name, not Known.Fn.then.
    try testing.expect(core.* == .App);
    const inner_app = core.App.fn_expr.*;
    try testing.expect(inner_app == .App);
    const then_var = inner_app.App.fn_expr.*;
    try testing.expect(then_var == .Var);
    try testing.expectEqual(@as(u64, local_then.unique.value), then_var.Var.name.unique.value);

    // A let-bound operator without a scheme lives only in `local_binders`.
    const let_then = testName(">>", 19512);
    const fun_ptr = try alloc.create(htype_mod.HType);
    fun_ptr.* = fun_ty;
    try types.local_binders.put(alloc, let_then.unique, fun_ptr);
    const let_do = renamer_mod.RExpr{ .Do = .{
        .stmts = &default_stmts,
        .bind_name = null,
        .then_name = let_then,
        .evidence_unique = testName("doLetShadowed", 19513).unique,
    } };
    const let_core = try desugarExpr(&ctx, let_do);
    try testing.expect(let_core.* == .App);
    const let_inner = let_core.App.fn_expr.*;
    try testing.expect(let_inner == .App);
    const let_var = let_inner.App.fn_expr.*;
    try testing.expect(let_var == .Var);
    try testing.expectEqual(@as(u64, let_then.unique.value), let_var.Var.name.unique.value);
}
