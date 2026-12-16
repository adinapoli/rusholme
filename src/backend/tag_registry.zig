//! Tag Registry — Persistent Discriminant Assignment
//!
//! Owns all constructor/function/partial-application discriminant
//! assignments for GRIN → LLVM translation.  In the REPL, a single
//! `TagRegistry` lives in `JitEngine` and is shared across every
//! compilation.  In the batch compiler a local instance is created.
//!
//! ## Key invariant
//!
//! **Once a tag receives a discriminant, it never changes.**
//!
//! `register()` is idempotent: calling it again for an already-known
//! tag is a no-op.  Each tag class owns a fixed reserved sub-range of
//! `[first_discriminant, tag_limit_exclusive)` and a monotonic counter, so
//! incremental REPL batches never introduce holes inside a class range
//! (#964).  The append-only property prevents the discriminant-drift
//! segfaults that occur when a tag table is rebuilt from scratch and the
//! scanning order changes (#631, #637).
//!
//! See: https://github.com/adinapoli/rusholme/issues/636

const std = @import("std");

const grin = @import("../grin/ast.zig");
const rts_node = @import("../rts/node.zig");
pub const FieldType = grin.FieldType;

// Well-known Prelude constructor unique IDs.
const known = struct {
    pub const nil_val = 207; // []
    pub const cons_val = 208; // (:)
};

/// Well-known constructor discriminants captured from the registry.
/// Used by the JIT engine to format results correctly.
pub const KnownTags = struct {
    true_disc: ?i64 = null,
    false_disc: ?i64 = null,
    nil_disc: ?i64 = null,
    cons_disc: ?i64 = null,
    nothing_disc: ?i64 = null,
    just_disc: ?i64 = null,
    unit_disc: ?i64 = null,
};

// ═══════════════════════════════════════════════════════════════════════
// TagRegistry
// ═══════════════════════════════════════════════════════════════════════

/// Persistent, append-only tag discriminant registry.
///
/// Built once before translation starts by scanning all `ConstTagNode`
/// values in the program.  A composite key (encoding tag type + name
/// unique + partial-application missing count) ensures that `C:Foo`,
/// `F:Foo`, `P(1):Foo`, and `P(2):Foo` all receive distinct
/// discriminants even when they share the same name unique.
///
/// Discriminants are allocated in per-class reserved regions inside
/// `[first_discriminant, tag_limit_exclusive)` (#964):
///
///   Con  [0x1000, 0x2800)  upward
///   Pn   [0x2800, 0x3000)  downward (P(1), P(2), ...)
///   P(0) [0x3000, 0x3800)  downward
///   F    [0x3800, 0x4000)  upward
///
/// F and P(0) are anchored at the shared boundary `0x3800` and grow away
/// from it, so the force switch cases (`F ∪ P(0)`) stay dense across
/// incremental batches even when new tags arrive in different orders.
/// P(0) and P(n>0) each remain dense inside their own regions; because a
/// later batch may add either class, the all-P apply cases can span the
/// unallocated gap between those two regions.
///
/// See: https://github.com/adinapoli/rusholme/issues/449
pub const TagRegistry = struct {
    /// Discriminant assigned to each tag, keyed by composite `tagKey`.
    discriminants: std.AutoHashMapUnmanaged(u64, i64),
    /// Number of fields for each tag, keyed by composite `tagKey`.
    field_counts: std.AutoHashMapUnmanaged(u64, u32),
    /// Field types per tag, keyed by composite `tagKey`.
    /// Each slice contains FieldType for each field position.
    /// This is HPT-lite: a simplified type tracking that will be
    /// extended when implementing full HPT (M2.4).
    field_types: std.AutoHashMapUnmanaged(u64, []const FieldType),
    /// Set of composite keys that are F-tags (function thunks).
    /// Used by the inline eval loop to distinguish thunks from constructors.
    fun_tags: std.AutoHashMapUnmanaged(u64, void),
    /// Maps F-tag composite keys to their GRIN names for LLVM function lookup.
    fun_tag_names: std.AutoHashMapUnmanaged(u64, grin.Name),
    /// Set of composite keys that are P-tags (partial applications).
    /// Used by the apply function to dispatch on partial application nodes.
    partial_tags: std.AutoHashMapUnmanaged(u64, void),
    /// Maps P-tag composite keys to their tag info (name + missing count + field count).
    partial_tag_info: std.AutoHashMapUnmanaged(u64, PartialTagInfo),
    /// Maps constructor base name strings to their discriminants.
    /// Populated during register() for Con tags. Used by findByName()
    /// to look up well-known constructors (True, False, [], (:), etc.)
    /// regardless of which unique ID the renamer assigned.
    con_name_to_disc: std.StringHashMapUnmanaged(i64),
    /// Next free constructor slot (`[con_base, con_limit)`, upward).
    next_con: i64,
    /// Next free P(n>0) slot (`[pn_base, pn_limit)`, downward).
    next_pn: i64,
    /// Next free P(0) slot (`[p0_floor, p0_limit)`, downward).
    next_p0: i64,
    /// Next free F slot (`[fun_base, fun_limit)`, upward).
    next_fun: i64,

    pub const PartialTagInfo = struct {
        name: grin.Name,
        missing: u32,
        n_fields: u32,
    };

    pub const RegistrationError = error{
        OutOfMemory,
        TagSpaceExhausted,
    };

    // Start discriminants at 0x1000 to avoid colliding with RTS special
    // tags (Unit=0, Int=1, Char=2, String=3, Thunk=0x100, Ind=0x101,
    // Closure=0x200). This matches rts/node.zig Tag.Data = 0x1000.
    pub const first_discriminant: i64 = 0x1000;

    /// Exclusive upper bound shared with the RTS pointer-mask table.
    pub const tag_limit_exclusive: i64 = @intCast(rts_node.max_tag_id);

    // Fixed per-class regions inside the tag space.  They partition
    // `[first_discriminant, tag_limit_exclusive)` without overlap.
    pub const con_base: i64 = first_discriminant;
    pub const con_limit: i64 = 0x2800;
    pub const pn_base: i64 = 0x2800;
    pub const pn_limit: i64 = 0x3000;
    pub const p0_floor: i64 = 0x3000;
    pub const p0_limit: i64 = 0x3800;
    pub const fun_base: i64 = 0x3800;
    pub const fun_limit: i64 = tag_limit_exclusive;

    pub fn init() TagRegistry {
        return .{
            .discriminants = .{},
            .field_counts = .{},
            .field_types = .{},
            .fun_tags = .{},
            .fun_tag_names = .{},
            .partial_tags = .{},
            .partial_tag_info = .{},
            .con_name_to_disc = .{},
            .next_con = con_base,
            .next_pn = pn_limit,
            .next_p0 = p0_limit,
            .next_fun = fun_base,
        };
    }

    /// Pre-register the wired-in constructors (True/False/Nil/Cons/…)
    /// with stable discriminants so cross-module translation that
    /// references them (e.g. `wrapComparisonAsBool` in a `foreign
    /// import prim` wrapper compiled before any data declaration is
    /// seen) gets the same discriminant the later `data` declaration
    /// will reuse.  Each call is idempotent.
    ///
    /// Without this, RHC.Prim's `primLtInt` lowers to a Bool-tagged
    /// `(True=2, False=3)` immediate while Prelude later registers
    /// True/False under `(True=0x1000, False=0x1001)` — the case
    /// alternatives never match and execution falls into the
    /// non-exhaustive default arm.  Tracked in #826/#829.
    pub fn preregisterWiredInCons(self: *TagRegistry, alloc: std.mem.Allocator) !void {
        const Known = @import("../naming/known.zig");
        const wired = [_]struct { name: grin.Name, n_fields: u32 }{
            .{ .name = Known.Con.True, .n_fields = 0 },
            .{ .name = Known.Con.False, .n_fields = 0 },
            .{ .name = Known.Con.Unit, .n_fields = 0 },
            .{ .name = Known.Con.Nil, .n_fields = 0 },
            .{ .name = Known.Con.Cons, .n_fields = 2 },
            .{ .name = Known.Con.Nothing, .n_fields = 0 },
            .{ .name = Known.Con.Just, .n_fields = 1 },
            .{ .name = Known.Con.Left, .n_fields = 1 },
            .{ .name = Known.Con.Right, .n_fields = 1 },
        };
        for (wired) |w| {
            const tag = grin.Tag{ .name = w.name, .tag_type = .Con };
            try self.register(alloc, tag, w.n_fields);
        }
    }

    pub fn deinit(self: *TagRegistry, alloc: std.mem.Allocator) void {
        self.discriminants.deinit(alloc);
        self.field_counts.deinit(alloc);
        // Free each field_types slice.
        var iter = self.field_types.iterator();
        while (iter.next()) |entry| {
            alloc.free(entry.value_ptr.*);
        }
        self.field_types.deinit(alloc);
        self.fun_tags.deinit(alloc);
        self.fun_tag_names.deinit(alloc);
        self.partial_tags.deinit(alloc);
        self.partial_tag_info.deinit(alloc);
        self.con_name_to_disc.deinit(alloc);
    }

    // ── Registration ─────────────────────────────────────────────────

    const PendingTag = struct {
        tag: grin.Tag,
        n_fields: u32,
    };

    /// Staged registration batch. Nothing in `TagRegistry` is mutated until
    /// `commit` has validated capacity and pre-allocated all fallible state.
    const Batch = struct {
        registry: *TagRegistry,
        alloc: std.mem.Allocator,
        pending: std.ArrayListUnmanaged(PendingTag) = .empty,
        seen: std.AutoHashMapUnmanaged(u64, void) = .empty,
        staged_con_bases: std.StringHashMapUnmanaged(void) = .empty,

        fn init(registry: *TagRegistry, alloc: std.mem.Allocator) Batch {
            return .{ .registry = registry, .alloc = alloc };
        }

        fn deinit(self: *Batch) void {
            self.pending.deinit(self.alloc);
            self.seen.deinit(self.alloc);
            self.staged_con_bases.deinit(self.alloc);
        }

        /// Stage a tag if it is neither already registered nor staged.
        /// Returns true when a new pending entry was added.
        fn add(self: *Batch, tag: grin.Tag, n_fields: u32) !bool {
            const key = TagRegistry.tagKey(tag);
            if (self.registry.discriminants.contains(key)) return false;
            if (self.seen.contains(key)) return false;
            try self.seen.put(self.alloc, key, {});
            try self.pending.append(self.alloc, .{ .tag = tag, .n_fields = n_fields });
            if (tag.tag_type == .Con) {
                try self.staged_con_bases.put(self.alloc, tag.name.base, {});
            }
            return true;
        }

        fn addTag(self: *Batch, tag: grin.Tag, n_fields: u32) !void {
            _ = try self.add(tag, n_fields);
        }

        fn hasConBase(self: *const Batch, base: []const u8) bool {
            return self.registry.con_name_to_disc.contains(base) or
                self.staged_con_bases.contains(base);
        }

        /// Ensure list constructors (`[]` and `(:)`) are present, accounting
        /// for staged constructors not yet committed.
        fn stageListConstructors(self: *Batch) !void {
            if (!self.hasConBase("[]")) {
                const nil_tag = grin.Tag{
                    .tag_type = .Con,
                    .name = .{ .base = "[]", .unique = .{ .value = known.nil_val } },
                };
                _ = try self.add(nil_tag, 0);
            }
            if (!self.hasConBase("(:)")) {
                const cons_tag = grin.Tag{
                    .tag_type = .Con,
                    .name = .{ .base = "(:)", .unique = .{ .value = known.cons_val } },
                };
                _ = try self.add(cons_tag, 2);
            }
        }

        /// Stage all intermediate partial tags (`P(n-1)` chains) reachable
        /// from the registry's existing P-tags and the batch's staged ones.
        fn addIntermediatePartialTags(self: *Batch) !void {
            var worklist: std.ArrayListUnmanaged(PartialTagInfo) = .empty;
            defer worklist.deinit(self.alloc);

            var iter = self.registry.partial_tag_info.valueIterator();
            while (iter.next()) |info_ptr| {
                const info = info_ptr.*;
                if (info.missing > 1) try worklist.append(self.alloc, info);
            }
            for (self.pending.items) |p| {
                switch (p.tag.tag_type) {
                    .Partial => |missing| {
                        if (missing > 1) {
                            try worklist.append(self.alloc, .{
                                .name = p.tag.name,
                                .missing = missing,
                                .n_fields = p.n_fields,
                            });
                        }
                    },
                    else => {},
                }
            }

            var idx: usize = 0;
            while (idx < worklist.items.len) : (idx += 1) {
                const info = worklist.items[idx];
                const child_missing = info.missing - 1;
                const new_tag = grin.Tag{
                    .tag_type = .{ .Partial = child_missing },
                    .name = info.name,
                };
                const new_n_fields = info.n_fields + 1;
                const added = try self.add(new_tag, new_n_fields);
                if (added and child_missing > 1) {
                    try worklist.append(self.alloc, .{
                        .name = info.name,
                        .missing = child_missing,
                        .n_fields = new_n_fields,
                    });
                }
            }
        }

        fn commitBatch(self: *Batch) RegistrationError!void {
            const reg = self.registry;
            const alloc = self.alloc;
            const n_pending = self.pending.items.len;
            if (n_pending == 0) return;

            const assigned = try alloc.alloc(i64, n_pending);
            defer alloc.free(assigned);

            var new_con_bases: std.StringHashMapUnmanaged(i64) = .empty;
            defer new_con_bases.deinit(alloc);

            var next_con = reg.next_con;
            var next_pn = reg.next_pn;
            var next_p0 = reg.next_p0;
            var next_fun = reg.next_fun;

            // Each class draws from its own reserved region and counter.
            // F grows upward from the shared F/P(0) boundary while P(0)
            // grows downward from it, keeping F ∪ P(0) contiguous across
            // batches. All assignments are staged in `assigned`, so an
            // exhaustion error leaves the registry untouched.
            for (self.pending.items, 0..) |p, i| {
                switch (p.tag.tag_type) {
                    .Con => {
                        if (reg.con_name_to_disc.get(p.tag.name.base)) |existing| {
                            assigned[i] = existing;
                        } else if (new_con_bases.get(p.tag.name.base)) |existing| {
                            assigned[i] = existing;
                        } else {
                            if (next_con >= con_limit) return error.TagSpaceExhausted;
                            assigned[i] = next_con;
                            try new_con_bases.put(alloc, p.tag.name.base, next_con);
                            next_con += 1;
                        }
                    },
                    .Fun => {
                        if (next_fun >= fun_limit) return error.TagSpaceExhausted;
                        assigned[i] = next_fun;
                        next_fun += 1;
                    },
                    .Partial => |missing| {
                        if (missing == 0) {
                            if (next_p0 <= p0_floor) return error.TagSpaceExhausted;
                            next_p0 -= 1;
                            assigned[i] = next_p0;
                        } else {
                            if (next_pn <= pn_base) return error.TagSpaceExhausted;
                            next_pn -= 1;
                            assigned[i] = next_pn;
                        }
                    },
                }
            }

            // Pre-allocate field-type slices and reserve all map capacity so
            // the commit loop below is infallible.
            const types = try alloc.alloc([]FieldType, n_pending);
            var types_allocated: usize = 0;
            var committed = false;
            defer {
                if (!committed) {
                    for (types[0..types_allocated]) |slice| alloc.free(slice);
                }
                alloc.free(types);
            }
            for (self.pending.items, 0..) |p, i| {
                const field_types = try alloc.alloc(FieldType, p.n_fields);
                types_allocated += 1;
                for (field_types) |*t| t.* = .ptr;
                types[i] = field_types;
            }

            var n_con: u32 = 0;
            var n_fun: u32 = 0;
            var n_partial: u32 = 0;
            for (self.pending.items) |p| switch (p.tag.tag_type) {
                .Con => n_con += 1,
                .Fun => n_fun += 1,
                .Partial => n_partial += 1,
            };
            const n_pending_u32: u32 = @intCast(n_pending);
            try reg.discriminants.ensureTotalCapacity(alloc, reg.discriminants.count() + n_pending_u32);
            try reg.field_counts.ensureTotalCapacity(alloc, reg.field_counts.count() + n_pending_u32);
            try reg.field_types.ensureTotalCapacity(alloc, reg.field_types.count() + n_pending_u32);
            if (n_fun > 0) {
                try reg.fun_tags.ensureTotalCapacity(alloc, reg.fun_tags.count() + n_fun);
                try reg.fun_tag_names.ensureTotalCapacity(alloc, reg.fun_tag_names.count() + n_fun);
            }
            if (n_partial > 0) {
                try reg.partial_tags.ensureTotalCapacity(alloc, reg.partial_tags.count() + n_partial);
                try reg.partial_tag_info.ensureTotalCapacity(alloc, reg.partial_tag_info.count() + n_partial);
            }
            if (n_con > 0) {
                try reg.con_name_to_disc.ensureTotalCapacity(alloc, reg.con_name_to_disc.count() + n_con);
            }

            for (self.pending.items, 0..) |p, i| {
                const key = TagRegistry.tagKey(p.tag);
                const disc = assigned[i];
                reg.discriminants.putAssumeCapacity(key, disc);
                reg.field_counts.putAssumeCapacity(key, p.n_fields);
                reg.field_types.putAssumeCapacity(key, types[i]);
                switch (p.tag.tag_type) {
                    .Con => reg.con_name_to_disc.putAssumeCapacity(p.tag.name.base, disc),
                    .Fun => {
                        reg.fun_tags.putAssumeCapacity(key, {});
                        reg.fun_tag_names.putAssumeCapacity(key, p.tag.name);
                    },
                    .Partial => |missing| {
                        reg.partial_tags.putAssumeCapacity(key, {});
                        reg.partial_tag_info.putAssumeCapacity(key, .{
                            .name = p.tag.name,
                            .missing = missing,
                            .n_fields = p.n_fields,
                        });
                    },
                }
            }
            committed = true;
            reg.next_con = next_con;
            reg.next_pn = next_pn;
            reg.next_p0 = next_p0;
            reg.next_fun = next_fun;
        }
    };

    /// Register a tag with the given field count.
    /// If already registered, this is a no-op (idempotent).
    /// F-tags (Fun) are recorded in the fun_tags set for eval dispatch.
    /// P-tags (Partial) are recorded in the partial_tags set for apply dispatch.
    /// Returns `error.TagSpaceExhausted` without mutating the registry when
    /// no discriminant is available.
    pub fn register(self: *TagRegistry, alloc: std.mem.Allocator, tag: grin.Tag, n_fields: u32) RegistrationError!void {
        var batch = Batch.init(self, alloc);
        defer batch.deinit();
        _ = try batch.add(tag, n_fields);
        try batch.commitBatch();
    }

    /// Register all tags from a set of GRIN defs.  Idempotent — safe to
    /// call with overlapping or previously-registered def sets.
    ///
    /// This replaces the 4-phase scan logic that was previously
    /// spread across `translateProgramToModule` and
    /// `prepareGlobalTagTable`.  It:
    ///   1. Scans each def's body for C-tags and F-tags (Store, Case patterns).
    ///   2. Pre-registers every def with params > 0 as a potential F-tag.
    ///   3. Ensures list constructors ([] and (:)) are present.
    ///   4. Ensures intermediate partial tags (P(n-1) chains) are present.
    ///
    /// The whole def set is committed as one grouped batch: the registry is
    /// mutated only after capacity has been validated, so an exhausted tag
    /// space reports `error.TagSpaceExhausted` with no partial assignment.
    pub fn registerDefsAndBodies(self: *TagRegistry, alloc: std.mem.Allocator, defs: []const grin.Def) RegistrationError!void {
        var batch = Batch.init(self, alloc);
        defer batch.deinit();

        // Phase 1: scan def bodies for tags.
        for (defs) |def| {
            try scanExprForTagsSink(def.body, &batch);
        }
        // Phase 2: pre-register all defs as potential F-tags.
        for (defs) |def| {
            if (def.params.len > 0) {
                const fun_tag = grin.Tag{ .name = def.name, .tag_type = .Fun };
                _ = try batch.add(fun_tag, @intCast(def.params.len));
            }
        }
        // Phase 3: ensure list constructors.
        try batch.stageListConstructors();
        // Phase 4: ensure intermediate partial tags.
        try batch.addIntermediatePartialTags();

        try batch.commitBatch();
    }

    /// Merge program-specific field types into the registry.
    /// Constructor field types from the GRIN program's field_types map
    /// override the default all-ptr types assigned during registration.
    ///
    /// Note: field type refinement is safe for code compiled *after* the
    /// call but not retroactively for already-JIT'd code.  In the REPL
    /// this is fine since each expression is freshly compiled.
    pub fn registerFieldTypes(self: *TagRegistry, alloc: std.mem.Allocator, program_field_types: std.AutoHashMapUnmanaged(u64, []const FieldType)) !void {
        var iter = program_field_types.iterator();
        while (iter.next()) |entry| {
            const unique = entry.key_ptr.*;
            const field_types = entry.value_ptr.*;
            const key = unique *% 4; // Con key encoding

            if (self.field_types.get(key)) |existing| {
                alloc.free(existing);
            }

            const types = try alloc.alloc(FieldType, field_types.len);
            @memcpy(types, field_types);
            try self.field_types.put(alloc, key, types);
        }
    }

    // ── Lookups ──────────────────────────────────────────────────────

    /// Return the discriminant for a tag, or null if unknown.
    pub fn discriminant(self: *const TagRegistry, tag: grin.Tag) ?i64 {
        return self.discriminants.get(tagKey(tag));
    }

    /// Return the field count for a tag, or null if unknown.
    pub fn fieldCount(self: *const TagRegistry, tag: grin.Tag) ?u32 {
        return self.field_counts.get(tagKey(tag));
    }

    /// Return field types for a tag, or null if unknown.
    pub fn fieldTypes(self: *const TagRegistry, tag: grin.Tag) ?[]const FieldType {
        return self.field_types.get(tagKey(tag));
    }

    /// Return true if the named variable is a known nullary constructor.
    pub fn isNullaryByName(self: *const TagRegistry, name: grin.Name) bool {
        const con_key = name.unique.value *% 4; // Con key encoding
        const fc = self.field_counts.get(con_key) orelse return false;
        return fc == 0;
    }

    /// Return the discriminant for a variable if it is a known nullary
    /// constructor, otherwise null.
    pub fn discriminantByName(self: *const TagRegistry, name: grin.Name) ?i64 {
        if (!self.isNullaryByName(name)) return null;
        const con_key = name.unique.value *% 4; // Con key encoding
        return self.discriminants.get(con_key);
    }

    /// Find a constructor discriminant by base name string.
    pub fn findByName(self: *const TagRegistry, name_base: []const u8) ?i64 {
        return self.con_name_to_disc.get(name_base);
    }

    /// Extract well-known constructor discriminants for result formatting.
    pub fn getKnownDiscriminants(self: *const TagRegistry) KnownTags {
        return .{
            .true_disc = self.findByName("True"),
            .false_disc = self.findByName("False"),
            .nil_disc = self.findByName("[]"),
            .cons_disc = self.findByName("(:)"),
            .nothing_disc = self.findByName("Nothing"),
            .just_disc = self.findByName("Just"),
            .unit_disc = self.findByName("()"),
        };
    }

    // ── Key encoding ─────────────────────────────────────────────────

    /// Compute a composite key that distinguishes tag types sharing
    /// the same name unique.
    ///
    /// Encoding:
    ///   Con:        unique * 4
    ///   Fun:        unique * 4 + 1
    ///   Partial(n): (unique * 4 + 2) * 31 + n
    pub fn tagKey(tag: grin.Tag) u64 {
        const base = tag.name.unique.value;
        return switch (tag.tag_type) {
            .Con => base *% 4,
            .Fun => base *% 4 +% 1,
            .Partial => |n| (base *% 4 +% 2) *% 31 +% @as(u64, n),
        };
    }
};

// ═══════════════════════════════════════════════════════════════════════
// Body Scanning
// ═══════════════════════════════════════════════════════════════════════

/// Recursively scan a GRIN expression for constructor/function tags,
/// staging them into `sink` (production uses a `Batch` so the whole def
/// set commits atomically and grouped by class).
fn scanExprForTagsSink(expr: *const grin.Expr, sink: anytype) !void {
    switch (expr.*) {
        .Return => |v| try scanValForTagsSink(v, sink),
        .Store => |v| try scanValForTagsSink(v, sink),
        .App => |a| for (a.args) |arg| try scanValForTagsSink(arg, sink),
        .Bind => |b| {
            try scanExprForTagsSink(b.lhs, sink);
            try scanValForTagsSink(b.pat, sink);
            try scanExprForTagsSink(b.rhs, sink);
        },
        .Case => |k| {
            try scanValForTagsSink(k.scrutinee, sink);
            for (k.alts) |alt| {
                switch (alt.pat) {
                    .NodePat => |np| try sink.addTag(np.tag, @intCast(np.fields.len)),
                    .TagPat => |t| try sink.addTag(t, 0),
                    else => {},
                }
                try scanExprForTagsSink(alt.body, sink);
            }
        },
        .Update => |u| try scanValForTagsSink(u.val, sink),
        .Fetch => {},
        .Block => |inner| try scanExprForTagsSink(inner, sink),
    }
}

fn scanValForTagsSink(val: grin.Val, sink: anytype) !void {
    switch (val) {
        .ConstTagNode => |ctn| {
            try sink.addTag(ctn.tag, @intCast(ctn.fields.len));
            for (ctn.fields) |f| try scanValForTagsSink(f, sink);
        },
        .ValTag => |t| try sink.addTag(t, 0),
        .VarTagNode => |vtn| for (vtn.fields) |f| try scanValForTagsSink(f, sink),
        .Var => {},
        .Lit => {},
        .Unit => {},
    }
}

// ═══════════════════════════════════════════════════════════════════════
// Convenience: build a registry from a complete program
// ═══════════════════════════════════════════════════════════════════════

/// Create a fully-populated registry from a GRIN program.
/// Convenience for the batch compiler path.
pub fn buildRegistry(alloc: std.mem.Allocator, program: grin.Program) !TagRegistry {
    var registry = TagRegistry.init();
    errdefer registry.deinit(alloc);
    try registry.registerDefsAndBodies(alloc, program.defs);
    try registry.registerFieldTypes(alloc, program.field_types);
    return registry;
}

// ═══════════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════════

const testing = std.testing;

test "TagRegistry: register and discriminant" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const tag_a = grin.Tag{
        .tag_type = .Con,
        .name = .{ .base = "A", .unique = .{ .value = 1 } },
    };
    try reg.register(testing.allocator, tag_a, 2);

    try testing.expectEqual(@as(i64, 0x1000), reg.discriminant(tag_a).?);
    try testing.expectEqual(@as(u32, 2), reg.fieldCount(tag_a).?);
}

test "TagRegistry: isNullaryByName" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const tag_nil = grin.Tag{
        .tag_type = .Con,
        .name = .{ .base = "Nil", .unique = .{ .value = 10 } },
    };
    try reg.register(testing.allocator, tag_nil, 0);

    try testing.expect(reg.isNullaryByName(.{ .base = "Nil", .unique = .{ .value = 10 } }));
    try testing.expect(!reg.isNullaryByName(.{ .base = "Unknown", .unique = .{ .value = 99 } }));
}

test "TagRegistry: idempotent re-registration" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const tag = grin.Tag{
        .tag_type = .Con,
        .name = .{ .base = "X", .unique = .{ .value = 5 } },
    };
    try reg.register(testing.allocator, tag, 1);
    const disc1 = reg.discriminant(tag).?;

    // Re-register — should be a no-op.
    try reg.register(testing.allocator, tag, 1);
    try testing.expectEqual(disc1, reg.discriminant(tag).?);
}

test "TagRegistry: composite keying distinguishes Con, Fun, and Partial tags" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const name = grin.Name{ .base = "foo", .unique = .{ .value = 5 } };

    const con_tag = grin.Tag{ .tag_type = .Con, .name = name };
    const fun_tag = grin.Tag{ .tag_type = .Fun, .name = name };
    const par_tag = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = name };

    try reg.register(testing.allocator, con_tag, 0);
    try reg.register(testing.allocator, fun_tag, 1);
    try reg.register(testing.allocator, par_tag, 3);

    const disc_con = reg.discriminant(con_tag).?;
    const disc_fun = reg.discriminant(fun_tag).?;
    const disc_par = reg.discriminant(par_tag).?;

    // All three must have distinct discriminants.
    try testing.expect(disc_con != disc_fun);
    try testing.expect(disc_con != disc_par);
    try testing.expect(disc_fun != disc_par);

    // Verify composite keys are different.
    try testing.expect(TagRegistry.tagKey(con_tag) != TagRegistry.tagKey(fun_tag));
    try testing.expect(TagRegistry.tagKey(con_tag) != TagRegistry.tagKey(par_tag));
    try testing.expect(TagRegistry.tagKey(fun_tag) != TagRegistry.tagKey(par_tag));
}

test "TagRegistry: P(1) and P(2) get distinct discriminants" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const name = grin.Name{ .base = "bar", .unique = .{ .value = 7 } };
    const p1 = grin.Tag{ .tag_type = .{ .Partial = 1 }, .name = name };
    const p2 = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = name };

    try reg.register(testing.allocator, p1, 2);
    try reg.register(testing.allocator, p2, 1);

    try testing.expect(reg.discriminant(p1).? != reg.discriminant(p2).?);
    try testing.expect(TagRegistry.tagKey(p1) != TagRegistry.tagKey(p2));
}

test "TagRegistry: intermediate partial tags are created by the batch path" {
    const alloc = testing.allocator;
    var reg = TagRegistry.init();
    defer reg.deinit(alloc);

    const name = grin.Name{ .base = "baz", .unique = .{ .value = 9 } };
    const p3 = grin.Tag{ .tag_type = .{ .Partial = 3 }, .name = name };
    var p3_expr = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = p3, .fields = &.{} } } };
    const defs = [_]grin.Def{
        .{ .name = .{ .base = "d", .unique = .{ .value = 19 } }, .params = &.{}, .body = &p3_expr },
    };
    try reg.registerDefsAndBodies(alloc, &defs);

    // P(3) plus the full chain P(3) → P(2) → P(1) generated in one batch.
    try testing.expectEqual(@as(u32, 3), reg.partial_tags.count());
    try testing.expect(reg.discriminant(p3) != null);
    try testing.expect(reg.discriminant(.{ .tag_type = .{ .Partial = 2 }, .name = name }) != null);
    try testing.expect(reg.discriminant(.{ .tag_type = .{ .Partial = 1 }, .name = name }) != null);

    // Re-registering the same defs is idempotent.
    try reg.registerDefsAndBodies(alloc, &defs);
    try testing.expectEqual(@as(u32, 3), reg.partial_tags.count());
}

fn expectDense(discs: []i64) !void {
    try testing.expect(discs.len > 0);
    std.sort.pdq(i64, discs, {}, std.sort.asc(i64));
    for (discs, 0..) |disc, i| {
        try testing.expectEqual(discs[0] + @as(i64, @intCast(i)), disc);
    }
}

fn collectTagDiscs(
    alloc: std.mem.Allocator,
    reg: *const TagRegistry,
    tags: []const grin.Tag,
) ![]i64 {
    const discs = try alloc.alloc(i64, tags.len);
    errdefer alloc.free(discs);
    for (tags, 0..) |tag, i| {
        discs[i] = reg.discriminant(tag) orelse return error.TestUnexpectedResult;
        try testing.expect(discs[i] >= TagRegistry.first_discriminant);
        try testing.expect(discs[i] < TagRegistry.tag_limit_exclusive);
    }
    return discs;
}

fn sortedRange(discs: []i64) struct { min: i64, max: i64 } {
    std.sort.pdq(i64, discs, {}, std.sort.asc(i64));
    return .{ .min = discs[0], .max = discs[discs.len - 1] };
}

test "TagRegistry: tag limit matches RTS mask table (#964)" {
    try testing.expectEqual(@as(i64, @intCast(rts_node.max_tag_id)), TagRegistry.tag_limit_exclusive);
    try testing.expectEqual(@as(i64, 0x4000), TagRegistry.tag_limit_exclusive);
}

test "TagRegistry: grouped dense assignment for force/apply switches (#964)" {
    const alloc = testing.allocator;
    var reg = TagRegistry.init();
    defer reg.deinit(alloc);

    const con_a = grin.Tag{ .tag_type = .Con, .name = .{ .base = "ConA", .unique = .{ .value = 100 } } };
    const con_b = grin.Tag{ .tag_type = .Con, .name = .{ .base = "ConB", .unique = .{ .value = 101 } } };
    const p0_a = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "p0a", .unique = .{ .value = 200 } } };
    const p0_b = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "p0b", .unique = .{ .value = 201 } } };
    const p2_a = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = .{ .base = "p2a", .unique = .{ .value = 300 } } };
    // Generated by phase 4 from P(2) above.
    const p1_a = grin.Tag{ .tag_type = .{ .Partial = 1 }, .name = .{ .base = "p2a", .unique = .{ .value = 300 } } };
    const fun_body = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "funBody", .unique = .{ .value = 400 } } };
    const fun_def1 = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "funDef1", .unique = .{ .value = 401 } } };
    const fun_def2 = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "funDef2", .unique = .{ .value = 402 } } };

    // Interleave Con / P(0) / P(n>0) / Fun in discovery order.
    const expr_tags = [_]grin.Tag{ con_a, p0_a, p2_a, con_b, fun_body, p0_b };
    var exprs: [expr_tags.len]grin.Expr = undefined;
    for (expr_tags, 0..) |tag, i| {
        exprs[i] = .{ .Return = .{ .ConstTagNode = .{ .tag = tag, .fields = &.{} } } };
    }
    const params = [_]grin.Name{.{ .base = "x", .unique = .{ .value = 900 } }};
    const defs = [_]grin.Def{
        .{ .name = .{ .base = "d0", .unique = .{ .value = 500 } }, .params = &.{}, .body = &exprs[0] },
        .{ .name = .{ .base = "d1", .unique = .{ .value = 501 } }, .params = &.{}, .body = &exprs[1] },
        .{ .name = .{ .base = "funDef1", .unique = .{ .value = 401 } }, .params = &params, .body = &exprs[2] },
        .{ .name = .{ .base = "funDef2", .unique = .{ .value = 402 } }, .params = &params, .body = &exprs[3] },
        .{ .name = .{ .base = "d4", .unique = .{ .value = 504 } }, .params = &.{}, .body = &exprs[4] },
        .{ .name = .{ .base = "d5", .unique = .{ .value = 505 } }, .params = &.{}, .body = &exprs[5] },
    };
    try reg.registerDefsAndBodies(alloc, &defs);

    const nil_tag = grin.Tag{ .tag_type = .Con, .name = .{ .base = "[]", .unique = .{ .value = known.nil_val } } };
    const cons_tag = grin.Tag{ .tag_type = .Con, .name = .{ .base = "(:)", .unique = .{ .value = known.cons_val } } };
    const con_discs = try collectTagDiscs(alloc, &reg, &.{ con_a, con_b, nil_tag, cons_tag });
    defer alloc.free(con_discs);
    try expectDense(con_discs);
    try testing.expectEqual(TagRegistry.con_base, con_discs[0]);
    const con_range = sortedRange(con_discs);
    try testing.expect(con_range.max < TagRegistry.con_limit);

    // F and P(0) are anchored at the shared boundary and dense together.
    const fun_discs = try collectTagDiscs(alloc, &reg, &.{ fun_body, fun_def1, fun_def2 });
    defer alloc.free(fun_discs);
    try expectDense(fun_discs);
    const p0_discs = try collectTagDiscs(alloc, &reg, &.{ p0_a, p0_b });
    defer alloc.free(p0_discs);
    try expectDense(p0_discs);
    var force_discs: std.ArrayListUnmanaged(i64) = .empty;
    defer force_discs.deinit(alloc);
    try force_discs.appendSlice(alloc, fun_discs);
    try force_discs.appendSlice(alloc, p0_discs);
    try expectDense(force_discs.items);

    // P(n>0) tags are dense in their own region.
    const pn_discs = try collectTagDiscs(alloc, &reg, &.{ p1_a, p2_a });
    defer alloc.free(pn_discs);
    try expectDense(pn_discs);
    const pn_range = sortedRange(pn_discs);
    try testing.expect(pn_range.min >= TagRegistry.pn_base);
    try testing.expect(pn_range.max < TagRegistry.pn_limit);

    const f_range = sortedRange(fun_discs);
    const p0_range = sortedRange(p0_discs);
    try testing.expectEqual(TagRegistry.fun_base, f_range.min);
    try testing.expectEqual(TagRegistry.fun_base - 1, p0_range.max);
    try testing.expectEqual(f_range.min - 1, p0_range.max);
    const con_range2 = sortedRange(con_discs);
    try testing.expect(con_range2.max < pn_range.min);
    try testing.expectEqual(@as(u32, 3), reg.fun_tags.count());
    try testing.expectEqual(@as(u32, 4), reg.partial_tags.count());
}

test "TagRegistry: incremental registration preserves discriminants (#964)" {
    const alloc = testing.allocator;
    var reg = TagRegistry.init();
    defer reg.deinit(alloc);

    const old_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "OldCon", .unique = .{ .value = 1000 } } };
    const old_p2 = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = .{ .base = "oldFn", .unique = .{ .value = 1001 } } };
    var old_expr_con = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = old_con, .fields = &.{} } } };
    var old_expr_p = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = old_p2, .fields = &.{} } } };
    const params = [_]grin.Name{.{ .base = "x", .unique = .{ .value = 1002 } }};
    const old_defs = [_]grin.Def{
        .{ .name = .{ .base = "oldDef", .unique = .{ .value = 1003 } }, .params = &.{}, .body = &old_expr_con },
        .{ .name = .{ .base = "oldFun", .unique = .{ .value = 1004 } }, .params = &params, .body = &old_expr_p },
    };
    try reg.registerDefsAndBodies(alloc, &old_defs);

    // Snapshot every existing discriminant -> value.
    var snapshot: std.AutoHashMapUnmanaged(u64, i64) = .empty;
    defer snapshot.deinit(alloc);
    var old_discs: std.AutoHashMapUnmanaged(i64, void) = .empty;
    defer old_discs.deinit(alloc);
    var snap_iter = reg.discriminants.iterator();
    while (snap_iter.next()) |entry| {
        try snapshot.put(alloc, entry.key_ptr.*, entry.value_ptr.*);
        try old_discs.put(alloc, entry.value_ptr.*, {});
    }

    // Second REPL-like batch: new Con, same-base Con with new unique,
    // new P(0), new F.
    const new_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "NewCon", .unique = .{ .value = 2000 } } };
    const reuse_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "OldCon", .unique = .{ .value = 2001 } } };
    const new_p0 = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "newP", .unique = .{ .value = 2002 } } };
    var new_expr_con = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = new_con, .fields = &.{} } } };
    var new_expr_reuse = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = reuse_con, .fields = &.{} } } };
    var new_expr_p0 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = new_p0, .fields = &.{} } } };
    const new_defs = [_]grin.Def{
        .{ .name = .{ .base = "newConDef", .unique = .{ .value = 2003 } }, .params = &.{}, .body = &new_expr_con },
        .{ .name = .{ .base = "reuseDef", .unique = .{ .value = 2004 } }, .params = &.{}, .body = &new_expr_reuse },
        .{ .name = .{ .base = "newPDef", .unique = .{ .value = 2005 } }, .params = &.{}, .body = &new_expr_p0 },
        .{ .name = .{ .base = "newFun", .unique = .{ .value = 2006 } }, .params = &params, .body = &new_expr_p0 },
    };
    try reg.registerDefsAndBodies(alloc, &new_defs);

    // Every old key keeps its original discriminant.
    var check_iter = snapshot.iterator();
    while (check_iter.next()) |entry| {
        try testing.expectEqual(entry.value_ptr.*, reg.discriminants.get(entry.key_ptr.*).?);
    }

    // New keys got fresh, distinct, in-range discriminants.
    const new_tags = [_]grin.Tag{
        new_con,
        reuse_con,
        new_p0,
        .{ .tag_type = .Fun, .name = .{ .base = "newFun", .unique = .{ .value = 2006 } } },
    };
    for (new_tags) |tag| {
        const disc = reg.discriminant(tag) orelse return error.TestUnexpectedResult;
        try testing.expect(disc >= TagRegistry.first_discriminant);
        try testing.expect(disc < TagRegistry.tag_limit_exclusive);
    }
    // Con base-name reuse: same discriminant as the old constructor.
    try testing.expectEqual(reg.findByName("OldCon").?, reg.discriminant(reuse_con).?);
    // Genuinely new keys don't collide with pre-existing discriminants.
    try testing.expect(!old_discs.contains(reg.discriminant(new_con).?));
    try testing.expect(!old_discs.contains(reg.discriminant(new_p0).?));
}

test "TagRegistry: cross-batch density is preserved (#964)" {
    const alloc = testing.allocator;
    var reg = TagRegistry.init();
    defer reg.deinit(alloc);

    const batch1_f = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "f1", .unique = .{ .value = 1200 } } };
    const batch1_p2 = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = .{ .base = "g1", .unique = .{ .value = 1201 } } };
    const batch1_p0 = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "h1", .unique = .{ .value = 1202 } } };
    var e_f1 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch1_f, .fields = &.{} } } };
    var e_p2 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch1_p2, .fields = &.{} } } };
    var e_p0 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch1_p0, .fields = &.{} } } };
    const one_param = [_]grin.Name{.{ .base = "x", .unique = .{ .value = 1203 } }};
    const batch1 = [_]grin.Def{
        .{ .name = .{ .base = "b1fun", .unique = .{ .value = 1204 } }, .params = &one_param, .body = &e_f1 },
        .{ .name = .{ .base = "b1p2", .unique = .{ .value = 1205 } }, .params = &.{}, .body = &e_p2 },
        .{ .name = .{ .base = "b1p0", .unique = .{ .value = 1206 } }, .params = &.{}, .body = &e_p0 },
    };
    try reg.registerDefsAndBodies(alloc, &batch1);

    var old_discs: std.AutoHashMapUnmanaged(i64, void) = .empty;
    defer old_discs.deinit(alloc);
    var it = reg.discriminants.valueIterator();
    while (it.next()) |d| try old_discs.put(alloc, d.*, {});

    // Batch 2 adds F, P(0), and another P(0)+P(2). No discriminant may drift.
    const batch2_f = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "f2", .unique = .{ .value = 2200 } } };
    const batch2_p0 = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "h2", .unique = .{ .value = 2201 } } };
    const batch2_p2 = grin.Tag{ .tag_type = .{ .Partial = 2 }, .name = .{ .base = "g2", .unique = .{ .value = 2202 } } };
    const batch2_p0b = grin.Tag{ .tag_type = .{ .Partial = 0 }, .name = .{ .base = "h3", .unique = .{ .value = 2203 } } };
    var e_f2 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch2_f, .fields = &.{} } } };
    var e_p0_2 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch2_p0, .fields = &.{} } } };
    var e_p2_2 = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch2_p2, .fields = &.{} } } };
    var e_p0b = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = batch2_p0b, .fields = &.{} } } };
    const batch2 = [_]grin.Def{
        .{ .name = .{ .base = "b2fun", .unique = .{ .value = 2204 } }, .params = &one_param, .body = &e_f2 },
        .{ .name = .{ .base = "b2p0", .unique = .{ .value = 2205 } }, .params = &.{}, .body = &e_p0_2 },
        .{ .name = .{ .base = "b2p2", .unique = .{ .value = 2206 } }, .params = &.{}, .body = &e_p2_2 },
        .{ .name = .{ .base = "b2p0b", .unique = .{ .value = 2207 } }, .params = &.{}, .body = &e_p0b },
    };
    try reg.registerDefsAndBodies(alloc, &batch2);

    var stable = reg.discriminants.valueIterator();
    var stable_count: usize = 0;
    while (stable.next()) |d| {
        if (old_discs.contains(d.*)) stable_count += 1;
    }
    try testing.expectEqual(old_discs.count(), stable_count);

    const all_f = try collectTagDiscs(alloc, &reg, &.{
        batch1_f,
        .{ .tag_type = .Fun, .name = .{ .base = "b1fun", .unique = .{ .value = 1204 } } },
        batch2_f,
        .{ .tag_type = .Fun, .name = .{ .base = "b2fun", .unique = .{ .value = 2204 } } },
    });
    defer alloc.free(all_f);
    try expectDense(all_f);
    const all_p0 = try collectTagDiscs(alloc, &reg, &.{ batch1_p0, batch2_p0, batch2_p0b });
    defer alloc.free(all_p0);
    try expectDense(all_p0);
    var all_force: std.ArrayListUnmanaged(i64) = .empty;
    defer all_force.deinit(alloc);
    try all_force.appendSlice(alloc, all_f);
    try all_force.appendSlice(alloc, all_p0);
    try expectDense(all_force.items);

    // P(n>0), including intermediates generated in each batch.
    const all_pn = try collectTagDiscs(alloc, &reg, &.{
        batch1_p2,
        .{ .tag_type = .{ .Partial = 1 }, .name = .{ .base = "g1", .unique = .{ .value = 1201 } } },
        batch2_p2,
        .{ .tag_type = .{ .Partial = 1 }, .name = .{ .base = "g2", .unique = .{ .value = 2202 } } },
    });
    defer alloc.free(all_pn);
    try expectDense(all_pn);
}

test "TagRegistry: tag space exhaustion is a clean error (#964)" {
    const alloc = testing.allocator;
    var reg = TagRegistry.init();
    defer reg.deinit(alloc);

    try reg.register(alloc, .{ .tag_type = .Con, .name = .{ .base = "[]", .unique = .{ .value = known.nil_val } } }, 0);
    try reg.register(alloc, .{ .tag_type = .Con, .name = .{ .base = "(:)", .unique = .{ .value = known.cons_val } } }, 2);

    const fun_capacity: usize = @intCast(TagRegistry.fun_limit - TagRegistry.fun_base);
    for (0..fun_capacity - 1) |i| {
        const fill_tag = grin.Tag{
            .tag_type = .Fun,
            .name = .{ .base = "fill", .unique = .{ .value = 10_000 + i } },
        };
        try reg.register(alloc, fill_tag, 0);
    }

    // Failing batch needs one Con and two F slots (only one remains).
    const fail_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "FailCon", .unique = .{ .value = 900_001 } } };
    var fail_expr = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = fail_con, .fields = &.{} } } };
    var unit_expr = grin.Expr{ .Return = .{ .Unit = {} } };
    const one_param = [_]grin.Name{.{ .base = "x", .unique = .{ .value = 900_000 } }};
    const fail_defs = [_]grin.Def{
        .{ .name = .{ .base = "failFun1", .unique = .{ .value = 900_002 } }, .params = &one_param, .body = &fail_expr },
        .{ .name = .{ .base = "failFun2", .unique = .{ .value = 900_003 } }, .params = &one_param, .body = &unit_expr },
    };
    const counts_before = .{
        reg.discriminants.count(),
        reg.field_counts.count(),
        reg.field_types.count(),
        reg.fun_tags.count(),
        reg.partial_tags.count(),
        reg.con_name_to_disc.count(),
    };
    try testing.expectError(error.TagSpaceExhausted, reg.registerDefsAndBodies(alloc, &fail_defs));
    try testing.expectEqual(counts_before[0], reg.discriminants.count());
    try testing.expectEqual(counts_before[1], reg.field_counts.count());
    try testing.expectEqual(counts_before[2], reg.field_types.count());
    try testing.expectEqual(counts_before[3], reg.fun_tags.count());
    try testing.expectEqual(counts_before[4], reg.partial_tags.count());
    try testing.expectEqual(counts_before[5], reg.con_name_to_disc.count());
    try testing.expect(reg.discriminant(fail_con) == null);

    // Success batch needs the last F slot; Con base reuse consumes no slot.
    const good_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "GoodCon", .unique = .{ .value = 900_010 } } };
    const dup_list_con = grin.Tag{ .tag_type = .Con, .name = .{ .base = "[]", .unique = .{ .value = 900_011 } } };
    const dup_val = grin.Val{ .ConstTagNode = .{ .tag = dup_list_con, .fields = &.{} } };
    const good_fields = [_]grin.Val{dup_val};
    var good_expr = grin.Expr{ .Return = .{ .ConstTagNode = .{ .tag = good_con, .fields = &good_fields } } };
    const ok_defs = [_]grin.Def{
        .{ .name = .{ .base = "okFun", .unique = .{ .value = 900_012 } }, .params = &one_param, .body = &good_expr },
    };
    try reg.registerDefsAndBodies(alloc, &ok_defs);
    try testing.expect(reg.discriminant(good_con) != null);
    try testing.expectEqual(reg.findByName("[]").?, reg.discriminant(dup_list_con).?);

    // Registry's F range is now full: another F fails cleanly without mutation.
    const counts_full = reg.discriminants.count();
    const overflow_tag = grin.Tag{ .tag_type = .Fun, .name = .{ .base = "overflow", .unique = .{ .value = 900_020 } } };
    try testing.expectError(error.TagSpaceExhausted, reg.register(alloc, overflow_tag, 0));
    try testing.expectEqual(counts_full, reg.discriminants.count());
    try testing.expect(reg.discriminant(overflow_tag) == null);
}

test "TagRegistry: getKnownDiscriminants" {
    var reg = TagRegistry.init();
    defer reg.deinit(testing.allocator);

    const true_tag = grin.Tag{ .tag_type = .Con, .name = .{ .base = "True", .unique = .{ .value = 200 } } };
    const nil_tag = grin.Tag{ .tag_type = .Con, .name = .{ .base = "[]", .unique = .{ .value = 207 } } };
    try reg.register(testing.allocator, true_tag, 0);
    try reg.register(testing.allocator, nil_tag, 0);

    const kt = reg.getKnownDiscriminants();
    try testing.expect(kt.true_disc != null);
    try testing.expect(kt.nil_disc != null);
    try testing.expect(kt.false_disc == null); // not registered
}
