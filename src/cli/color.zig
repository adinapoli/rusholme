//! Color-output policy shared by CLI commands.
//!
//! Implements the conventional `--color` / `NO_COLOR` / TTY precedence:
//! an explicit `always` or `never` wins; `auto` emits color only when stdout
//! is a terminal and `NO_COLOR` is unset or empty.

const std = @import("std");

/// User-facing color mode.
pub const ColorChoice = enum {
    auto,
    always,
    never,
};

/// Parse a `--color` value. Returns `null` for anything other than the
/// canonical lowercase mode names.
pub fn parse(s: []const u8) ?ColorChoice {
    if (std.mem.eql(u8, s, "auto")) return .auto;
    if (std.mem.eql(u8, s, "always")) return .always;
    if (std.mem.eql(u8, s, "never")) return .never;
    return null;
}

/// True when a `NO_COLOR` environment value should suppress color.
/// Per no-color.org, only a present, non-empty value counts.
pub fn noColorRequested(env_value: ?[]const u8) bool {
    const value = env_value orelse return false;
    return value.len > 0;
}

/// Resolve whether color should be enabled for the chosen mode.
pub fn shouldColor(choice: ColorChoice, stdout_is_tty: bool, no_color: bool) bool {
    return switch (choice) {
        .always => true,
        .never => false,
        .auto => stdout_is_tty and !no_color,
    };
}

test "cli color: parse accepts auto/always/never and rejects unknown" {
    try std.testing.expectEqual(@as(?ColorChoice, .auto), parse("auto"));
    try std.testing.expectEqual(@as(?ColorChoice, .always), parse("always"));
    try std.testing.expectEqual(@as(?ColorChoice, .never), parse("never"));
    try std.testing.expectEqual(@as(?ColorChoice, null), parse(""));
    try std.testing.expectEqual(@as(?ColorChoice, null), parse("sometimes"));
    try std.testing.expectEqual(@as(?ColorChoice, null), parse("AUTO"));
}

test "cli color: shouldColor matrix respects TTY, NO_COLOR, and explicit override" {
    // auto: TTY only when NO_COLOR is absent.
    try std.testing.expect(shouldColor(.auto, true, false));
    try std.testing.expect(!shouldColor(.auto, true, true));
    try std.testing.expect(!shouldColor(.auto, false, false));
    try std.testing.expect(!shouldColor(.auto, false, true));

    // always overrides both non-TTY and NO_COLOR.
    try std.testing.expect(shouldColor(.always, true, false));
    try std.testing.expect(shouldColor(.always, true, true));
    try std.testing.expect(shouldColor(.always, false, false));
    try std.testing.expect(shouldColor(.always, false, true));

    // never suppresses color in every environment.
    try std.testing.expect(!shouldColor(.never, true, false));
    try std.testing.expect(!shouldColor(.never, true, true));
    try std.testing.expect(!shouldColor(.never, false, false));
    try std.testing.expect(!shouldColor(.never, false, true));
}

test "cli color: noColorRequested treats empty value as unset" {
    try std.testing.expect(noColorRequested("1"));
    try std.testing.expect(noColorRequested("0"));
    try std.testing.expect(!noColorRequested(""));
    try std.testing.expect(!noColorRequested(null));
}
