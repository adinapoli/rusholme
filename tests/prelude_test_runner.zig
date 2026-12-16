//! Prelude regression suite runner (#759, Epic #754 D2).
//!
//! Runs every program in tests/prelude/ through the shared harness
//! (`hs_test_harness.zig`). Together the programs exercise every binding
//! exported from lib/Prelude.hs — see tests/prelude/README.md for the
//! binding → test mapping. A Prelude regression fails CI here even if no
//! e2e test happens to touch the affected binding.

const std = @import("std");
const harness = @import("hs_test_harness.zig");

const prelude_dir = "tests/prelude";

fn testPrelude(allocator: std.mem.Allocator, comptime basename: []const u8) !void {
    return harness.testProgram(allocator, prelude_dir, basename, null);
}

test "prelude: p001_bool" {
    try testPrelude(std.testing.allocator, "p001_bool");
}

test "prelude: p002_arith" {
    try testPrelude(std.testing.allocator, "p002_arith");
}

test "prelude: p003_compare" {
    try testPrelude(std.testing.allocator, "p003_compare");
}

test "prelude: p004_combinators" {
    try testPrelude(std.testing.allocator, "p004_combinators");
}

test "prelude: p005_list_basic" {
    try testPrelude(std.testing.allocator, "p005_list_basic");
}

test "prelude: p006_folds" {
    try testPrelude(std.testing.allocator, "p006_folds");
}

test "prelude: p007_maybe_either" {
    try testPrelude(std.testing.allocator, "p007_maybe_either");
}

test "prelude: p008_io" {
    try testPrelude(std.testing.allocator, "p008_io");
}

test "prelude: p009_char" {
    try testPrelude(std.testing.allocator, "p009_char");
}

test "prelude: p010_show" {
    try testPrelude(std.testing.allocator, "p010_show");
}

test "prelude: p011_enum_bounded" {
    try testPrelude(std.testing.allocator, "p011_enum_bounded");
}

test "prelude: p012_error" {
    try testPrelude(std.testing.allocator, "p012_error");
}

test "prelude: p013_hof_prelude_arg (xfail #764)" {
    try testPrelude(std.testing.allocator, "p013_hof_prelude_arg");
}

test "prelude: p014_bounded" {
    try testPrelude(std.testing.allocator, "p014_bounded");
}

test "prelude: p015_list_extras" {
    try testPrelude(std.testing.allocator, "p015_list_extras");
}

test "prelude: p016_eq_ord" {
    try testPrelude(std.testing.allocator, "p016_eq_ord");
}

test "prelude: p017_list_breadth" {
    try testPrelude(std.testing.allocator, "p017_list_breadth");
}

test "prelude: p018_last_empty" {
    try testPrelude(std.testing.allocator, "p018_last_empty");
}

test "prelude: p019_init_empty" {
    try testPrelude(std.testing.allocator, "p019_init_empty");
}

test "prelude: p020_foldl1_empty" {
    try testPrelude(std.testing.allocator, "p020_foldl1_empty");
}

test "prelude: p021_foldr1_empty" {
    try testPrelude(std.testing.allocator, "p021_foldr1_empty");
}

test "prelude: p022_cycle_empty" {
    try testPrelude(std.testing.allocator, "p022_cycle_empty");
}

test "prelude: p023_gcd_zero_zero" {
    try testPrelude(std.testing.allocator, "p023_gcd_zero_zero");
}

test "prelude: p024_div_mod_signs" {
    try testPrelude(std.testing.allocator, "p024_div_mod_signs");
}

test "prelude: p025_seq" {
    try testPrelude(std.testing.allocator, "p025_seq");
}

test "prelude: p026_seq_forces" {
    try testPrelude(std.testing.allocator, "p026_seq_forces");
}

test "prelude: p027_foldl_strict" {
    try testPrelude(std.testing.allocator, "p027_foldl_strict");
}

test "prelude: p028_seq_semantics" {
    try testPrelude(std.testing.allocator, "p028_seq_semantics");
}

test "prelude: p029_foldl_strict_initial" {
    try testPrelude(std.testing.allocator, "p029_foldl_strict_initial");
}
