//! Haskell 2010 §5.3.1 import specification filtering.
//!
//! Decides whether a single entity exported by an imported module is visible
//! to the importing module under that import declaration's specification:
//! an unrestricted import, an explicit import list, or a `hiding` list.
//!
//! The filter is purely a query over a `ModIface` and an `ImportDecl`; it does
//! not allocate and does not mutate the interface.

const std = @import("std");
const ast = @import("../frontend/ast.zig");
const span_mod = @import("../diagnostics/span.zig");
const iface_mod = @import("mod_iface.zig");
const known_mod = @import("../naming/known.zig");

pub const ImportFilter = struct {
    iface: *const iface_mod.ModIface,
    specs: ?ast.ImportSpecs,

    pub fn init(iface: *const iface_mod.ModIface, imp: ast.ImportDecl) ImportFilter {
        return .{ .iface = iface, .specs = imp.specs };
    }

    pub fn allowsValue(self: ImportFilter, name: []const u8) bool {
        const specs = self.specs orelse return true;
        if (specs.hiding) {
            for (specs.items) |spec| {
                if (self.hidingSpecHidesValue(spec, name)) return false;
            }
            return true;
        }
        for (specs.items) |spec| {
            if (self.explicitSpecAllowsValue(spec, name)) return true;
        }
        return false;
    }

    pub fn allowsType(self: ImportFilter, type_name: []const u8) bool {
        const specs = self.specs orelse return true;
        if (specs.hiding) {
            for (specs.items) |spec| {
                switch (spec) {
                    .TyCon => |t| if (eql(t.name, type_name)) return false,
                    .Var, .Con, .Class => {},
                }
            }
            return true;
        }
        for (specs.items) |spec| {
            switch (spec) {
                .TyCon => |t| if (eql(t.name, type_name)) return true,
                .Var, .Con, .Class => {},
            }
        }
        return false;
    }

    pub fn allowsConstructor(self: ImportFilter, type_name: []const u8, con_name: []const u8) bool {
        const specs = self.specs orelse return true;
        if (specs.hiding) {
            for (specs.items) |spec| {
                switch (spec) {
                    .Con => |c| if (eql(c, con_name)) return false,
                    .Var, .Class => {},
                    .TyCon => |t| {
                        if (eql(t.name, type_name)) {
                            switch (t.sub) {
                                .None => {},
                                .All => return false,
                                .Named => |names| if (containsName(names, con_name)) return false,
                            }
                        }
                        // `hiding (C)` names only the entity `C`.  For a
                        // constructor this hides `C` itself (including when
                        // `C` is also a type, e.g. `data T = T | U`), while
                        // `hiding (Shape)` leaves Shape's constructors alone.
                        if (t.sub == .None and eql(t.name, con_name)) return false;
                    },
                }
            }
            return true;
        }
        for (specs.items) |spec| {
            switch (spec) {
                .Con => |c| if (eql(c, con_name)) return true,
                .Var, .Class => {},
                .TyCon => |t| {
                    // §5.3.1: a bare `conid` in an import list names only a
                    // type or class, never a data constructor.  Constructors
                    // are selected through `T(..)` / `T(C1, ...)` or, for
                    // constructor operators, through a parenthesised consym
                    // (`(:)`, `(:+:)`), which the parser emits as `.Con`.
                    // Bare conids still arrive as `TyCon{ .sub = .None }`;
                    // that parser gap is tracked in:
                    // https://github.com/adinapoli/rusholme/issues/991
                    if (!eql(t.name, type_name)) continue;
                    switch (t.sub) {
                        .All => return true,
                        .Named => |names| if (containsName(names, con_name)) return true,
                        .None => {},
                    }
                },
            }
        }
        return false;
    }

    pub fn allowsClass(self: ImportFilter, class_name: []const u8) bool {
        const specs = self.specs orelse return true;
        if (specs.hiding) {
            for (specs.items) |spec| {
                switch (spec) {
                    .Class => |c| if (eql(c, class_name)) return false,
                    .TyCon => |t| if (eql(t.name, class_name)) return false,
                    .Var, .Con => {},
                }
            }
            return true;
        }
        for (specs.items) |spec| {
            switch (spec) {
                .Class => |c| if (eql(c, class_name)) return true,
                .TyCon => |t| if (eql(t.name, class_name)) return true,
                .Var, .Con => {},
            }
        }
        return false;
    }

    pub fn allowsMethod(self: ImportFilter, class_name: []const u8, method_name: []const u8) bool {
        const specs = self.specs orelse return true;
        if (specs.hiding) {
            for (specs.items) |spec| {
                switch (spec) {
                    .Var => |v| if (eql(v, method_name)) return false,
                    .Con => {},
                    .Class => {},
                    .TyCon => |t| {
                        if (!eql(t.name, class_name)) continue;
                        switch (t.sub) {
                            .None => {},
                            .All => return false,
                            .Named => |names| if (containsName(names, method_name)) return false,
                        }
                    },
                }
            }
            return true;
        }
        for (specs.items) |spec| {
            switch (spec) {
                .Var => |v| if (eql(v, method_name)) return true,
                .Con, .Class => {},
                .TyCon => |t| {
                    if (!eql(t.name, class_name)) continue;
                    switch (t.sub) {
                        .All => return true,
                        .Named => |names| if (containsName(names, method_name)) return true,
                        .None => {},
                    }
                },
            }
        }
        return false;
    }

    // ── Spec helpers ─────────────────────────────────────────────────────

    fn explicitSpecAllowsValue(self: ImportFilter, spec: ast.ImportSpec, name: []const u8) bool {
        switch (spec) {
            .Var => |v| return eql(v, name),
            .Con, .Class => return false,
            .TyCon => |t| {
                if (!self.ifaceClassHasMethod(t.name, name) and
                    !self.ifaceTypeHasSelector(t.name, name)) return false;
                return switch (t.sub) {
                    .None => false,
                    .All => true,
                    .Named => |names| containsName(names, name),
                };
            },
        }
    }

    fn hidingSpecHidesValue(self: ImportFilter, spec: ast.ImportSpec, name: []const u8) bool {
        switch (spec) {
            .Var => |v| return eql(v, name),
            .Con => return false,
            // `hiding (Class)` hides the class itself; its methods stay
            // imported unless listed explicitly or covered by `(..)`.
            .Class => return false,
            .TyCon => |t| {
                if (!self.ifaceClassHasMethod(t.name, name) and
                    !self.ifaceTypeHasSelector(t.name, name)) return false;
                return switch (t.sub) {
                    .None => false,
                    .All => true,
                    .Named => |names| containsName(names, name),
                };
            },
        }
    }

    fn ifaceClassHasMethod(self: ImportFilter, class_name: []const u8, method_name: []const u8) bool {
        for (self.iface.class_infos) |ci| {
            if (!eql(ci.name.base, class_name)) continue;
            for (ci.methods) |method| {
                if (eql(method.name.base, method_name)) return true;
            }
        }
        return false;
    }

    fn ifaceTypeHasSelector(self: ImportFilter, type_name: []const u8, selector_name: []const u8) bool {
        for (self.iface.data_decls) |dd| {
            if (!eql(dd.name, type_name)) continue;
            for (dd.selectors) |selector| {
                if (eql(selector, selector_name)) return true;
            }
        }
        return false;
    }
};

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn containsName(names: []const []const u8, needle: []const u8) bool {
    for (names) |name| {
        if (eql(name, needle)) return true;
    }
    return false;
}

// ── Effective Prelude import visibility ──────────────────────────────────

const unit_ty = iface_mod.SerialisedCoreType{
    .tag = "TyCon",
    .name = "()",
    .unique = 0,
    .args = &.{},
};

const empty_scheme = iface_mod.SerialisedScheme{
    .binder_uniques = &.{},
    .binder_names = &.{},
    .constraints = &.{},
    .body = unit_ty,
};

const builtin_show_methods = [_]iface_mod.SerialisedMethodInfo{
    .{ .name = .{ .base = "show", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = "showsPrec", .unique = 0 }, .ty = unit_ty, .has_default = false },
};
const builtin_read_methods = [_]iface_mod.SerialisedMethodInfo{
    .{ .name = .{ .base = "read", .unique = 0 }, .ty = unit_ty, .has_default = false },
};
const builtin_num_methods = [_]iface_mod.SerialisedMethodInfo{
    .{ .name = .{ .base = "fromInteger", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = "negate", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = "abs", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = "signum", .unique = 0 }, .ty = unit_ty, .has_default = false },
};
const builtin_monad_methods = [_]iface_mod.SerialisedMethodInfo{
    .{ .name = .{ .base = "return", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = ">>=", .unique = 0 }, .ty = unit_ty, .has_default = false },
    .{ .name = .{ .base = ">>", .unique = 0 }, .ty = unit_ty, .has_default = false },
};
const builtin_prelude_classes = [_]iface_mod.SerialisedClassInfo{
    .{
        .name = .{ .base = "Show", .unique = 0 },
        .tyvar = 0,
        .superclasses = &.{},
        .methods = &builtin_show_methods,
        .dict_con_name = .{ .base = "ShowDict", .unique = 0 },
    },
    .{
        .name = .{ .base = "Read", .unique = 0 },
        .tyvar = 0,
        .superclasses = &.{},
        .methods = &builtin_read_methods,
        .dict_con_name = .{ .base = "ReadDict", .unique = 0 },
    },
    .{
        .name = .{ .base = "Num", .unique = 0 },
        .tyvar = 0,
        .superclasses = &.{},
        .methods = &builtin_num_methods,
        .dict_con_name = .{ .base = "NumDict", .unique = 0 },
    },
    .{
        .name = .{ .base = "Monad", .unique = 0 },
        .tyvar = 0,
        .superclasses = &.{},
        .methods = &builtin_monad_methods,
        .dict_con_name = .{ .base = "MonadDict", .unique = 0 },
    },
};

/// Minimal interface used when the Prelude's source interface is unavailable
/// (e.g. a unit test compiling a single module).  It carries only the class
/// metadata needed to resolve method names in wired-in Prelude filtering.
const builtin_prelude_iface = iface_mod.ModIface{
    .module_name = "Prelude",
    .values = &.{},
    .data_decls = &.{},
    .class_infos = &builtin_prelude_classes,
};

/// Combined visibility of Prelude names across every `import Prelude`
/// declaration in a module (multiple declarations union their imports).
///
/// This adapts `ImportFilter` to `known.PreludeFilter` so the renamer and
/// typechecker can filter their wired-in Prelude bindings without depending
/// on the modules layer.
pub const PreludeVisibility = struct {
    iface: ?*const iface_mod.ModIface,
    imports: []const ast.ImportDecl,

    pub fn init(iface: ?*const iface_mod.ModIface, imports: []const ast.ImportDecl) PreludeVisibility {
        return .{ .iface = iface, .imports = imports };
    }

    fn filterFor(self: *const PreludeVisibility, imp: ast.ImportDecl) ImportFilter {
        const ifc = self.iface orelse &builtin_prelude_iface;
        return ImportFilter.init(ifc, imp);
    }

    pub fn allowsValue(self: *const PreludeVisibility, name: []const u8) bool {
        for (self.imports) |imp| {
            if (imp.qualified) continue;
            if (!eql(imp.module_name, "Prelude")) continue;
            if (self.filterFor(imp).allowsValue(name)) return true;
        }
        return false;
    }

    pub fn allowsType(self: *const PreludeVisibility, name: []const u8) bool {
        for (self.imports) |imp| {
            if (imp.qualified) continue;
            if (!eql(imp.module_name, "Prelude")) continue;
            if (self.filterFor(imp).allowsType(name)) return true;
        }
        return false;
    }

    pub fn allowsConstructor(self: *const PreludeVisibility, type_name: []const u8, con_name: []const u8) bool {
        for (self.imports) |imp| {
            if (imp.qualified) continue;
            if (!eql(imp.module_name, "Prelude")) continue;
            if (self.filterFor(imp).allowsConstructor(type_name, con_name)) return true;
        }
        return false;
    }

    pub fn allowsClass(self: *const PreludeVisibility, name: []const u8) bool {
        for (self.imports) |imp| {
            if (imp.qualified) continue;
            if (!eql(imp.module_name, "Prelude")) continue;
            if (self.filterFor(imp).allowsClass(name)) return true;
        }
        return false;
    }

    pub fn asFilter(self: *const PreludeVisibility) known_mod.PreludeFilter {
        return .{
            .ctx = @ptrCast(self),
            .allows_value_fn = allowsValueCb,
            .allows_type_fn = allowsTypeCb,
            .allows_constructor_fn = allowsConstructorCb,
            .allows_class_fn = allowsClassCb,
        };
    }

    fn allowsValueCb(ctx: *const anyopaque, name: []const u8) bool {
        const self: *const PreludeVisibility = @ptrCast(@alignCast(ctx));
        return self.allowsValue(name);
    }

    fn allowsTypeCb(ctx: *const anyopaque, name: []const u8) bool {
        const self: *const PreludeVisibility = @ptrCast(@alignCast(ctx));
        return self.allowsType(name);
    }

    fn allowsConstructorCb(ctx: *const anyopaque, type_name: []const u8, con_name: []const u8) bool {
        const self: *const PreludeVisibility = @ptrCast(@alignCast(ctx));
        return self.allowsConstructor(type_name, con_name);
    }

    fn allowsClassCb(ctx: *const anyopaque, name: []const u8) bool {
        const self: *const PreludeVisibility = @ptrCast(@alignCast(ctx));
        return self.allowsClass(name);
    }
};

// ── Tests ────────────────────────────────────────────────────────────────

const testing = std.testing;

const test_iface = iface_mod.ModIface{
    .module_name = "A",
    .values = &[_]iface_mod.ExportedValue{
        .{ .name = "foo", .unique = 10, .scheme = empty_scheme },
        .{ .name = "bar", .unique = 11, .scheme = empty_scheme },
        .{ .name = "baz", .unique = 12, .scheme = empty_scheme },
        .{ .name = "show", .unique = 32, .scheme = empty_scheme },
        .{ .name = "showsPrec", .unique = 33, .scheme = empty_scheme },
        .{ .name = "fromInteger", .unique = 42, .scheme = empty_scheme },
    },
    .data_decls = &[_]iface_mod.ExportedDataDecl{
        .{
            .name = "Shape",
            .unique = 100,
            .tyvar_names = &.{},
            .tyvar_uniques = &.{},
            .constructors = &[_]iface_mod.DataCon{
                .{ .name = "C1", .unique = 101, .ty = unit_ty },
                .{ .name = "C2", .unique = 102, .ty = unit_ty },
            },
            .selectors = &.{"radius"},
        },
        .{
            // A type and a constructor that share a name (`data T = T | U`).
            .name = "T",
            .unique = 200,
            .tyvar_names = &.{},
            .tyvar_uniques = &.{},
            .constructors = &[_]iface_mod.DataCon{
                .{ .name = "T", .unique = 201, .ty = unit_ty },
                .{ .name = "U", .unique = 202, .ty = unit_ty },
            },
        },
    },
    .class_infos = &[_]iface_mod.SerialisedClassInfo{
        .{
            .name = .{ .base = "Show", .unique = 30 },
            .tyvar = 31,
            .superclasses = &.{},
            .methods = &[_]iface_mod.SerialisedMethodInfo{
                .{ .name = .{ .base = "show", .unique = 32 }, .ty = unit_ty, .has_default = false },
                .{ .name = .{ .base = "showsPrec", .unique = 33 }, .ty = unit_ty, .has_default = false },
            },
            .dict_con_name = .{ .base = "ShowDict", .unique = 34 },
        },
        .{
            .name = .{ .base = "Num", .unique = 40 },
            .tyvar = 41,
            .superclasses = &.{},
            .methods = &[_]iface_mod.SerialisedMethodInfo{
                .{ .name = .{ .base = "fromInteger", .unique = 42 }, .ty = unit_ty, .has_default = false },
            },
            .dict_con_name = .{ .base = "NumDict", .unique = 44 },
        },
    },
};

fn testImport(specs: ?ast.ImportSpecs) ast.ImportDecl {
    const invalid_pos = span_mod.SourcePos.invalid();
    return .{
        .module_name = "A",
        .specs = specs,
        .span = span_mod.SourceSpan.init(invalid_pos, invalid_pos),
    };
}

test "import filter #823: no specs allows every exported entity" {
    const filter = ImportFilter.init(&test_iface, testImport(null));

    try testing.expect(filter.allowsValue("foo"));
    try testing.expect(filter.allowsType("Shape"));
    try testing.expect(filter.allowsConstructor("Shape", "C1"));
    try testing.expect(filter.allowsConstructor("Shape", "C2"));
    try testing.expect(filter.allowsConstructor("T", "T"));
    try testing.expect(filter.allowsConstructor("T", "U"));
    try testing.expect(filter.allowsClass("Show"));
    try testing.expect(filter.allowsMethod("Show", "show"));
    try testing.expect(filter.allowsMethod("Show", "showsPrec"));
}

test "import filter #823: explicit Var selects a value or class method only" {
    const items = [_]ast.ImportSpec{
        .{ .Var = "foo" },
        .{ .Var = "showsPrec" },
    };
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &items,
    }));

    try testing.expect(filter.allowsValue("foo"));
    try testing.expect(filter.allowsValue("showsPrec"));
    try testing.expect(!filter.allowsValue("bar"));
    try testing.expect(!filter.allowsValue("baz"));
    try testing.expect(!filter.allowsValue("show"));
    try testing.expect(filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(!filter.allowsMethod("Show", "show"));
    try testing.expect(!filter.allowsType("Shape"));
    try testing.expect(!filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!filter.allowsClass("Show"));
}

test "import filter #823: explicit Class and Con specs select only that entity" {
    const class_items = [_]ast.ImportSpec{.{ .Class = "Show" }};
    const class_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &class_items,
    }));
    try testing.expect(class_filter.allowsClass("Show"));
    try testing.expect(!class_filter.allowsClass("Num"));
    // A bare class spec does not pull in its methods.
    try testing.expect(!class_filter.allowsMethod("Show", "show"));
    try testing.expect(!class_filter.allowsValue("show"));

    const con_items = [_]ast.ImportSpec{.{ .Con = "C1" }};
    const con_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &con_items,
    }));
    try testing.expect(con_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!con_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(!con_filter.allowsType("Shape"));
    try testing.expect(!con_filter.allowsValue("foo"));
}

test "import filter #823: explicit Con spec selects a constructor operator" {
    const op_iface = iface_mod.ModIface{
        .module_name = "M",
        .values = &.{},
        .data_decls = &[_]iface_mod.ExportedDataDecl{.{
            .name = "List",
            .unique = 1,
            .tyvar_names = &.{},
            .tyvar_uniques = &.{},
            .constructors = &[_]iface_mod.DataCon{
                .{ .name = ":", .unique = 2, .ty = unit_ty },
                .{ .name = "Nil", .unique = 3, .ty = unit_ty },
            },
        }},
    };
    const explicit_items = [_]ast.ImportSpec{.{ .Con = ":" }};
    const explicit = ImportFilter.init(&op_iface, testImport(.{
        .hiding = false,
        .items = &explicit_items,
    }));
    try testing.expect(explicit.allowsConstructor("List", ":"));
    try testing.expect(!explicit.allowsConstructor("List", "Nil"));
    try testing.expect(!explicit.allowsType("List"));

    const hiding_filter = ImportFilter.init(&op_iface, testImport(.{
        .hiding = true,
        .items = &explicit_items,
    }));
    try testing.expect(!hiding_filter.allowsConstructor("List", ":"));
    try testing.expect(hiding_filter.allowsConstructor("List", "Nil"));
}

test "import filter #823: explicit TyCon Shape None/All/Named" {
    const none_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .None } }};
    const none_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &none_items,
    }));
    try testing.expect(none_filter.allowsType("Shape"));
    try testing.expect(!none_filter.allowsType("T"));
    try testing.expect(!none_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!none_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(!none_filter.allowsValue("foo"));

    const all_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .All } }};
    const all_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &all_items,
    }));
    try testing.expect(all_filter.allowsType("Shape"));
    try testing.expect(all_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(all_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(!all_filter.allowsConstructor("T", "T"));

    const named_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .{ .Named = &.{"C1"} } } }};
    const named_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &named_items,
    }));
    try testing.expect(named_filter.allowsType("Shape"));
    try testing.expect(named_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!named_filter.allowsConstructor("Shape", "C2"));
}

test "import filter #823: record selectors follow T(..) and hiding" {
    const all_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .All } }};
    const explicit_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &all_items,
    }));
    try testing.expect(explicit_filter.allowsValue("radius"));
    try testing.expect(!explicit_filter.allowsValue("foo"));

    const none_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .None } }};
    const none_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &none_items,
    }));
    try testing.expect(!none_filter.allowsValue("radius"));

    const hiding_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &all_items,
    }));
    try testing.expect(!hiding_filter.allowsValue("radius"));
    try testing.expect(hiding_filter.allowsValue("foo"));

    const hiding_bare = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &none_items,
    }));
    // `hiding (Shape)` hides only the type; constructors and selectors stay.
    try testing.expect(hiding_bare.allowsValue("radius"));
}

test "import filter #823: bare data-constructor spec imports nothing" {
    // §5.3.1: a bare `conid` in an explicit import list names only a type or
    // class.  The parser emits `TyCon{name="C1", .None}` for `C1`, which
    // names only a data constructor; it must not import the constructor.
    // (GHC rejects this import item with a suggestion to use `Shape(C1)`.)
    const items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "C1", .sub = .None } }};
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &items,
    }));

    try testing.expect(!filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!filter.allowsConstructor("Shape", "C2"));
    try testing.expect(!filter.allowsType("Shape"));
    try testing.expect(!filter.allowsValue("foo"));
}

test "import filter #823: explicit class spec All and Named select methods and values" {
    const all_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Show", .sub = .All } }};
    const all_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &all_items,
    }));
    try testing.expect(all_filter.allowsClass("Show"));
    try testing.expect(all_filter.allowsMethod("Show", "show"));
    try testing.expect(all_filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(all_filter.allowsValue("show"));
    try testing.expect(all_filter.allowsValue("showsPrec"));
    try testing.expect(!all_filter.allowsValue("foo"));
    try testing.expect(!all_filter.allowsType("Shape"));

    const named_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Show", .sub = .{ .Named = &.{"show"} } } }};
    const named_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &named_items,
    }));
    try testing.expect(named_filter.allowsClass("Show"));
    try testing.expect(named_filter.allowsMethod("Show", "show"));
    try testing.expect(!named_filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(named_filter.allowsValue("show"));
    try testing.expect(!named_filter.allowsValue("showsPrec"));
    try testing.expect(!named_filter.allowsValue("fromInteger"));
}

test "import filter #823: hiding a type hides only the type unless (..)" {
    const items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .None } }};
    const none_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &items,
    }));
    try testing.expect(!none_filter.allowsType("Shape"));
    // §5.3.1: `hiding (Shape)` names only the type; its constructors stay.
    try testing.expect(none_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(none_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(none_filter.allowsType("T"));
    try testing.expect(none_filter.allowsConstructor("T", "T"));
    try testing.expect(none_filter.allowsConstructor("T", "U"));
    try testing.expect(none_filter.allowsValue("foo"));

    const all_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .All } }};
    const all_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &all_items,
    }));
    try testing.expect(!all_filter.allowsType("Shape"));
    try testing.expect(!all_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(!all_filter.allowsConstructor("Shape", "C2"));

    const named_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Shape", .sub = .{ .Named = &.{"C1"} } } }};
    const named_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &named_items,
    }));
    try testing.expect(!named_filter.allowsType("Shape"));
    try testing.expect(!named_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(named_filter.allowsConstructor("Shape", "C2"));
}

test "import filter #823: hiding a class hides only the class unless (..)" {
    const items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Show", .sub = .None } }};
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &items,
    }));
    try testing.expect(!filter.allowsClass("Show"));
    // §5.3.1: `hiding (Show)` names only the class; its methods stay.
    try testing.expect(filter.allowsMethod("Show", "show"));
    try testing.expect(filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(filter.allowsValue("show"));
    try testing.expect(filter.allowsValue("showsPrec"));
    try testing.expect(filter.allowsValue("foo"));
    try testing.expect(filter.allowsClass("Num"));
    try testing.expect(filter.allowsMethod("Num", "fromInteger"));
    try testing.expect(filter.allowsType("Shape"));
    try testing.expect(filter.allowsConstructor("Shape", "C1"));

    const class_items = [_]ast.ImportSpec{.{ .Class = "Show" }};
    const class_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &class_items,
    }));
    try testing.expect(!class_filter.allowsClass("Show"));
    try testing.expect(class_filter.allowsMethod("Show", "show"));
    try testing.expect(class_filter.allowsValue("show"));

    const all_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Show", .sub = .All } }};
    const all_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &all_items,
    }));
    try testing.expect(!all_filter.allowsClass("Show"));
    try testing.expect(!all_filter.allowsMethod("Show", "show"));
    try testing.expect(!all_filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(!all_filter.allowsValue("show"));

    const named_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "Show", .sub = .{ .Named = &.{"show"} } } }};
    const named_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &named_items,
    }));
    try testing.expect(!named_filter.allowsClass("Show"));
    try testing.expect(!named_filter.allowsMethod("Show", "show"));
    try testing.expect(named_filter.allowsMethod("Show", "showsPrec"));
    try testing.expect(!named_filter.allowsValue("show"));
    try testing.expect(named_filter.allowsValue("showsPrec"));
}

test "import filter #823: hiding a constructor hides only that constructor" {
    const bare_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "C1", .sub = .None } }};
    const bare_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &bare_items,
    }));
    try testing.expect(!bare_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(bare_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(bare_filter.allowsType("Shape"));
    try testing.expect(bare_filter.allowsValue("foo"));

    const con_items = [_]ast.ImportSpec{.{ .Con = "C1" }};
    const con_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &con_items,
    }));
    try testing.expect(!con_filter.allowsConstructor("Shape", "C1"));
    try testing.expect(con_filter.allowsConstructor("Shape", "C2"));
    try testing.expect(con_filter.allowsType("Shape"));
}

test "import filter #823: hiding T(C1) hides T and C1 but leaves C2" {
    const items = [_]ast.ImportSpec{.{ .TyCon = .{
        .name = "Shape",
        .sub = .{ .Named = &.{"C1"} },
    } }};
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &items,
    }));

    try testing.expect(!filter.allowsType("Shape"));
    try testing.expect(!filter.allowsConstructor("Shape", "C1"));
    try testing.expect(filter.allowsConstructor("Shape", "C2"));
}

test "import filter #823: shared type/constructor name selects only the type explicitly" {
    const items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "T", .sub = .None } }};
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = false,
        .items = &items,
    }));

    // §5.3.1: using `T` in an import list names only the class or type, so
    // constructor `T` is not brought into term scope.
    try testing.expect(filter.allowsType("T"));
    try testing.expect(!filter.allowsConstructor("T", "T"));
    try testing.expect(!filter.allowsConstructor("T", "U"));
    try testing.expect(!filter.allowsType("Shape"));
    try testing.expect(!filter.allowsConstructor("Shape", "C1"));

    // Hiding the shared name hides the type and the constructor named `T`,
    // but not its sibling constructors.
    const hiding_filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &items,
    }));
    try testing.expect(!hiding_filter.allowsType("T"));
    try testing.expect(!hiding_filter.allowsConstructor("T", "T"));
    try testing.expect(hiding_filter.allowsConstructor("T", "U"));
    try testing.expect(hiding_filter.allowsType("Shape"));
    try testing.expect(hiding_filter.allowsConstructor("Shape", "C1"));

    // An explicit sublist decides constructors on its own; `hiding (T(U))`
    // leaves constructor `T` visible.
    const named_items = [_]ast.ImportSpec{.{ .TyCon = .{ .name = "T", .sub = .{ .Named = &.{"U"} } } }};
    const named_hiding = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &named_items,
    }));
    try testing.expect(!named_hiding.allowsType("T"));
    try testing.expect(named_hiding.allowsConstructor("T", "T"));
    try testing.expect(!named_hiding.allowsConstructor("T", "U"));
}

test "import filter #823: hiding a Var hides that value" {
    const items = [_]ast.ImportSpec{.{ .Var = "foo" }};
    const filter = ImportFilter.init(&test_iface, testImport(.{
        .hiding = true,
        .items = &items,
    }));

    try testing.expect(!filter.allowsValue("foo"));
    try testing.expect(filter.allowsValue("bar"));
    try testing.expect(filter.allowsMethod("Show", "show"));
    try testing.expect(filter.allowsMethod("Show", "showsPrec"));
}

test "import filter #823: Prelude visibility — unrestricted, hiding, empty" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);
    const prelude_imp = ast.ImportDecl{ .module_name = "Prelude", .span = invalid_span };

    // No Prelude import at all: nothing is visible.
    const none = PreludeVisibility.init(null, &.{});
    try testing.expect(!none.allowsValue("putStrLn"));
    try testing.expect(!none.allowsType("Bool"));
    try testing.expect(!none.allowsConstructor("Bool", "True"));
    try testing.expect(!none.allowsClass("Show"));

    // Implicit/unrestricted import: everything is visible.
    const implicit_imports = [_]ast.ImportDecl{prelude_imp};
    const all = PreludeVisibility.init(null, &implicit_imports);
    try testing.expect(all.allowsValue("putStrLn"));
    try testing.expect(all.allowsValue("map"));
    try testing.expect(all.allowsValue("show"));
    try testing.expect(all.allowsType("Bool"));
    try testing.expect(all.allowsConstructor("Bool", "True"));
    try testing.expect(all.allowsClass("Show"));

    // hiding (putStrLn, map): those are invisible, others remain.
    const hide_items = [_]ast.ImportSpec{
        .{ .Var = "putStrLn" },
        .{ .Var = "map" },
    };
    const hide_imports = [_]ast.ImportDecl{ast.ImportDecl{
        .module_name = "Prelude",
        .specs = .{ .hiding = true, .items = &hide_items },
        .span = invalid_span,
    }};
    const hiding = PreludeVisibility.init(null, &hide_imports);
    try testing.expect(!hiding.allowsValue("putStrLn"));
    try testing.expect(!hiding.allowsValue("map"));
    try testing.expect(hiding.allowsValue("print"));
    try testing.expect(hiding.allowsValue("head"));

    // import Prelude (): no Prelude names are visible.
    const empty_specs = ast.ImportSpecs{ .hiding = false, .items = &.{} };
    const empty_imports = [_]ast.ImportDecl{ast.ImportDecl{
        .module_name = "Prelude",
        .specs = empty_specs,
        .span = invalid_span,
    }};
    const empty = PreludeVisibility.init(null, &empty_imports);
    try testing.expect(!empty.allowsValue("putStrLn"));
    try testing.expect(!empty.allowsType("Bool"));
    try testing.expect(!empty.allowsConstructor("Bool", "True"));
    try testing.expect(!empty.allowsClass("Show"));
}

test "import filter #823: Prelude visibility — explicit import list" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);
    const items = [_]ast.ImportSpec{
        .{ .TyCon = .{ .name = "Bool", .sub = .All } },
        .{ .TyCon = .{ .name = "IO", .sub = .None } },
        .{ .Var = "putStrLn" },
        .{ .Var = "show" },
        .{ .Var = "++" },
        .{ .Var = "map" },
        .{ .TyCon = .{ .name = "Num", .sub = .All } },
    };
    const imports = [_]ast.ImportDecl{ast.ImportDecl{
        .module_name = "Prelude",
        .specs = .{ .hiding = false, .items = &items },
        .span = invalid_span,
    }};
    const vis = PreludeVisibility.init(null, &imports);

    try testing.expect(vis.allowsType("Bool"));
    try testing.expect(vis.allowsConstructor("Bool", "True"));
    try testing.expect(vis.allowsConstructor("Bool", "False"));
    try testing.expect(vis.allowsType("IO"));
    try testing.expect(vis.allowsValue("putStrLn"));
    try testing.expect(vis.allowsValue("show"));
    try testing.expect(vis.allowsValue("++"));
    try testing.expect(vis.allowsValue("map"));
    try testing.expect(vis.allowsValue("fromInteger"));
    try testing.expect(vis.allowsClass("Num"));

    try testing.expect(!vis.allowsValue("head"));
    try testing.expect(!vis.allowsValue("print"));
    try testing.expect(!vis.allowsType("Int"));
    try testing.expect(!vis.allowsConstructor("Maybe", "Nothing"));
    try testing.expect(!vis.allowsConstructor("Shape", "C1"));
}

test "import filter #823: Prelude visibility — multiple imports union visibility" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);

    // `hiding (putStrLn, show)` plus an explicit list that includes
    // `putStrLn` unions: the explicit import makes putStrLn visible again
    // while `show` stays hidden.
    const hide_items = [_]ast.ImportSpec{
        .{ .Var = "putStrLn" },
        .{ .Var = "show" },
    };
    const explicit_items = [_]ast.ImportSpec{
        .{ .Var = "putStrLn" },
        .{ .Var = "map" },
    };
    const union_imports = [_]ast.ImportDecl{
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = true, .items = &hide_items },
            .span = invalid_span,
        },
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = false, .items = &explicit_items },
            .span = invalid_span,
        },
    };
    const union_vis = PreludeVisibility.init(null, &union_imports);
    try testing.expect(union_vis.allowsValue("putStrLn"));
    try testing.expect(union_vis.allowsValue("map"));
    try testing.expect(union_vis.allowsValue("head"));
    try testing.expect(!union_vis.allowsValue("show"));

    // A hiding import still contributes every non-hidden name even when a
    // second explicit import omits those names.
    const map_only = [_]ast.ImportSpec{.{ .Var = "map" }};
    const mixed_imports = [_]ast.ImportDecl{
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = true, .items = &hide_items },
            .span = invalid_span,
        },
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = false, .items = &map_only },
            .span = invalid_span,
        },
    };
    const mixed_vis = PreludeVisibility.init(null, &mixed_imports);
    try testing.expect(!mixed_vis.allowsValue("putStrLn"));
    try testing.expect(!mixed_vis.allowsValue("show"));
    try testing.expect(mixed_vis.allowsValue("map"));
    try testing.expect(mixed_vis.allowsValue("print"));
    try testing.expect(mixed_vis.allowsValue("head"));

    // Two explicit lists union their entries.
    const map_items = [_]ast.ImportSpec{.{ .Var = "map" }};
    const show_items = [_]ast.ImportSpec{.{ .Var = "show" }};
    const explicit_imports = [_]ast.ImportDecl{
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = false, .items = &map_items },
            .span = invalid_span,
        },
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = false, .items = &show_items },
            .span = invalid_span,
        },
    };
    const explicit_vis = PreludeVisibility.init(null, &explicit_imports);
    try testing.expect(explicit_vis.allowsValue("map"));
    try testing.expect(explicit_vis.allowsValue("show"));
    try testing.expect(!explicit_vis.allowsValue("putStrLn"));
}

test "import filter #823: Prelude visibility — qualified Prelude exposes no unqualified names" {
    const invalid_pos = span_mod.SourcePos.invalid();
    const invalid_span = span_mod.SourceSpan.init(invalid_pos, invalid_pos);

    const qualified_imports = [_]ast.ImportDecl{ast.ImportDecl{
        .module_name = "Prelude",
        .qualified = true,
        .span = invalid_span,
    }};
    const qualified = PreludeVisibility.init(null, &qualified_imports);
    try testing.expect(!qualified.allowsValue("putStrLn"));
    try testing.expect(!qualified.allowsValue("map"));
    try testing.expect(!qualified.allowsType("Bool"));
    try testing.expect(!qualified.allowsConstructor("Bool", "True"));
    try testing.expect(!qualified.allowsClass("Show"));

    // A qualified import adds nothing to an explicit unqualified one.
    const map_items = [_]ast.ImportSpec{.{ .Var = "map" }};
    const mixed_imports = [_]ast.ImportDecl{
        .{
            .module_name = "Prelude",
            .qualified = true,
            .span = invalid_span,
        },
        .{
            .module_name = "Prelude",
            .specs = .{ .hiding = false, .items = &map_items },
            .span = invalid_span,
        },
    };
    const mixed = PreludeVisibility.init(null, &mixed_imports);
    try testing.expect(mixed.allowsValue("map"));
    try testing.expect(!mixed.allowsValue("putStrLn"));
    try testing.expect(!mixed.allowsType("Bool"));
}
