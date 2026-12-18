//! rhc — Rusholme Haskell Compiler CLI.
//!
//! Usage:
//!   rhc parse [--color <mode>] [--no-color] <file.hs>
//!                          Parse a Haskell file and print the AST.
//!                          --color: auto (default), always, never.
//!                          --no-color: equivalent to `--color never`.
//!   rhc check <file.hs>    Parse, rename, and typecheck; print inferred types
//!   rhc core <file.hs>     Parse, typecheck, and desugar; print Core IR
//!   rhc grin <file.hs>     Full pipeline; print GRIN IR
//!   rhc ll <file.hs>       Full pipeline; emit LLVM IR
//!   rhc build [--backend <kind>] [-o <out>] [--package-db <path>] <file.hs>
//!                          Full pipeline; compile to native executable.
//!                          Backends: native (default), jit, wasm, c.
//!                          --package-db may be given multiple times; paths
//!                          are searched in order for pre-built .rhi files.
//!                          --artifact-dir writes per-module .rhi/.bc files
//!                          (boot artifacts only with --emit-boot-artifacts).
//!   rhc repl               Interactive REPL (read-eval-print loop)
//!   rhc pkg <subcommand>   Package management (list, describe, install, …)
//!   rhc --help             Show this help message
//!   rhc --version          Show version information
//!
//! GHC/Cabal-compatible invocation (#1029):
//!   rhc --numeric-version | --info | --supported-languages | …
//!   rhc [--make|-c] [GHC flags] <file.hs|Module> ... [-o <out>]
//!                          Driver-style invocation mapped onto cmdBuild.
//!                          -c (compile-only) emits per-module .bc/.rhi
//!                          artifacts to -odir/-hidir (default `.`) without
//!                          linking; -o is rejected.
//!   rhc @response-file     GHC/Cabal response files are expanded first.

const std = @import("std");
const Io = std.Io;
const Dir = Io.Dir;
const File = Io.File;

const clap = @import("clap");

// ── Subcommand dispatch ───────────────────────────────────────────────────────

/// All top-level subcommands recognised by rhc.
const SubCommand = enum {
    parse,
    check,
    core,
    grin,
    ll,
    repl,
    build,
    pkg,
};

/// Custom parser set that maps the `<command>` positional type to `SubCommand`.
const main_parsers = .{
    .command = clap.parsers.enumeration(SubCommand),
};

const rusholme = @import("rusholme");
const boot_packages = rusholme.packages.boot_packages;
const Lexer = rusholme.frontend.lexer.Lexer;
const LayoutProcessor = rusholme.frontend.layout.LayoutProcessor;
const Parser = rusholme.frontend.parser.Parser;
const PrettyPrinter = rusholme.frontend.pretty.PrettyPrinter;
const TerminalRenderer = rusholme.diagnostics.terminal.TerminalRenderer;
const DiagnosticCollector = rusholme.diagnostics.diagnostic.DiagnosticCollector;
const FileId = rusholme.FileId;
const SourcePos = rusholme.diagnostics.span.SourcePos;
const SourceSpan = rusholme.diagnostics.span.SourceSpan;
const htype_mod = rusholme.tc.htype;
const color_mod = rusholme.cli.color;
const highlight_mod = rusholme.cli.highlight;

pub const VERSION = rusholme.cli.ghc_compat.version;

/// Shared user-facing message for tag-space exhaustion in every driver path.
const tag_space_exhausted_msg = "rhc: tag space exhausted: program uses more tag discriminants than the RTS pointer-mask table supports (limit 0x4000 / 16384)\n";

/// Get the path to the native RTS library baked in at compile time.
/// Returns the path to librts.a that should be linked into native executables.
fn getRtsLibPath() []const u8 {
    return @embedFile("rts_lib_path");
}

/// Get the path to the WASM RTS library baked in at compile time.
/// Returns the path to librts_wasm.a that is linked into WASM binaries.
fn getWasmRtsLibPath() []const u8 {
    return @embedFile("wasm_rts_lib_path");
}

/// Get the path to the WASM compiler-rt library baked in at compile time.
/// Returns the path to libcompiler_rt_wasm.a that provides 128-bit arithmetic
/// builtins (__divti3, __modti3, etc.) required by the WASM RTS.
fn getWasmCompilerRtLibPath() []const u8 {
    return @embedFile("wasm_compiler_rt_lib_path");
}

/// Get the path to the JIT backend RTS LLVM bitcode baked in at compile time.
/// Returns the path to rts_jit.bc which is merged with program bitcode
/// in-process so that lli can resolve rts_alloc, rts_putStrLn, etc.
fn getJitRtsBcPath() []const u8 {
    return @embedFile("jit_rts_bc_path");
}

/// Get the path to the JIT backend compiler-rt LLVM bitcode baked in at compile time.
/// Provides __zig_probe_stack, __divti3, and other builtins that the Zig RTS
/// references but which are normally resolved by the system linker.
fn getJitCompilerRtBcPath() []const u8 {
    return @embedFile("jit_compiler_rt_bc_path");
}

/// Get the path to the Prelude source file baked in at compile time.
/// Returns the path to lib/Prelude.hs that is compiled before user modules.
fn getPreludePath() []const u8 {
    return @embedFile("prelude_path");
}

/// Get the path to the RHC.Prim source file baked in at compile time.
/// RHC.Prim is the innermost boot package and is compiled before Prelude.
fn getRhcPrimPath() []const u8 {
    return @embedFile("rhc_prim_path");
}

/// Get the path to the Data.Function source file baked in at compile time.
/// Compiled after RHC.Prim and before Prelude.
fn getDataFunctionPath() []const u8 {
    return @embedFile("data_function_path");
}

/// Get the path to the GHC.Base source file baked in at compile time.
/// Compiled after Data.Function and before Prelude.
fn getGhcBasePath() []const u8 {
    return @embedFile("ghc_base_path");
}

fn getDataListPath() []const u8 {
    return @embedFile("data_list_path");
}

fn getDataMaybePath() []const u8 {
    return @embedFile("data_maybe_path");
}

fn getDataEitherPath() []const u8 {
    return @embedFile("data_either_path");
}

fn getDataCharPath() []const u8 {
    return @embedFile("data_char_path");
}

fn getDataTuplePath() []const u8 {
    return @embedFile("data_tuple_path");
}

fn getDataOrdPath() []const u8 {
    return @embedFile("data_ord_path");
}

fn getControlMonadPath() []const u8 {
    return @embedFile("control_monad_path");
}

/// Get the default package-database path baked in at compile time.
/// Points at `zig-out/lib/rhc-store/` (or wherever
/// `-Ddefault-package-db=<path>` was set at build time).  Populated by
/// the stage-2 bootstrap step in `build.zig` with pre-built boot
/// module `.rhi`+`.bc` artifacts.  Appended after the user's
/// `--package-db` paths by `rhc build` (so it is searched last) and used as
/// the `.global` package database by the GHC-compat driver stack, so user
/// invocations resolve imports through cached interfaces.
///
/// At runtime the directory may not exist (clean tree, no
/// `zig build bootstrap` yet) — `tryLoadFromPackageDbs` swallows
/// missing-file errors as cache misses and falls back to the
/// auto-prepended source compilation path.
fn getDefaultPackageDb() []const u8 {
    return @embedFile("default_package_db");
}

/// The GHC-compatible `--print-libdir` / `--info` LibDir value: the directory
/// containing the baked-in package database (`<prefix>/lib/rhc-store` →
/// `<prefix>/lib`).
fn getGhcLibDir() []const u8 {
    const default_db = getDefaultPackageDb();
    return std.fs.path.dirname(default_db) orelse default_db;
}

/// Boot modules that the driver auto-prepends, in dependency order.
///
/// Mirror the layered Prelude per `docs/plans/2026-06-13-ghc-internal-base-split.md`:
///
///   RHC.Prim → Data.Function → GHC.Base
///     → Data.{List, Maybe, Either} → Prelude
///
/// Each entry pairs a declared module name with a callable that returns
/// the baked-in source path.  We use a callable rather than a path string
/// because `@embedFile` requires a compile-time-known import name.
const BootModule = struct {
    module_name: []const u8,
    pathFn: *const fn () []const u8,
};
const boot_modules = [_]BootModule{
    .{ .module_name = "RHC.Prim", .pathFn = getRhcPrimPath },
    .{ .module_name = "Data.Function", .pathFn = getDataFunctionPath },
    .{ .module_name = "GHC.Base", .pathFn = getGhcBasePath },
    .{ .module_name = "Data.List", .pathFn = getDataListPath },
    .{ .module_name = "Data.Maybe", .pathFn = getDataMaybePath },
    .{ .module_name = "Data.Either", .pathFn = getDataEitherPath },
    // Data.Char is not in the implicit Prelude (matches GHC: `Data.Char` is
    // explicit-import only).  We still source-prepend it so cross-references
    // and topo can resolve cleanly when user code does `import Data.Char`.
    .{ .module_name = "Data.Char", .pathFn = getDataCharPath },
    // Data.Tuple: pair accessors + curry/uncurry.  Like Data.Char,
    // not part of implicit Prelude — explicit import required.
    .{ .module_name = "Data.Tuple", .pathFn = getDataTuplePath },
    // Data.Ord: `clamp`, `Down` wrapper.  Explicit import only,
    // matching GHC.  `comparing` deferred pending typechecker fix
    // (#842).
    .{ .module_name = "Data.Ord", .pathFn = getDataOrdPath },
    // Control.Monad: mapM_/forM_/when/unless/foldM/sequence_/void (#926).
    // Explicit import only, matching GHC.
    .{ .module_name = "Control.Monad", .pathFn = getControlMonadPath },
    .{ .module_name = "Prelude", .pathFn = getPreludePath },
};

pub fn main(init: std.process.Init) !void {
    const allocator = init.gpa;
    const io = init.io;
    const arena_alloc = init.arena.allocator();

    const args = try init.minimal.args.toSlice(arena_alloc);
    const user_args = if (args.len > 0) args[1..] else args;

    // ── GHC/Cabal-compatible shell (#1029) ──────────────────────────────────
    if (try tryGhcCompat(allocator, arena_alloc, io, user_args, init.environ_map)) return;

    // ── Top-level: global flags + subcommand ─────────────────────────────────
    const top_params = comptime clap.parseParamsComptime(
        \\-h, --help        Display this help and exit.
        \\-v, --version     Display version information and exit.
        \\<command>
        \\
    );

    var it = clap.args.SliceIterator{ .args = user_args };
    var top_diag = clap.Diagnostic{};
    var top = clap.parseEx(clap.Help, &top_params, main_parsers, &it, .{
        .allocator = arena_alloc,
        .diagnostic = &top_diag,
        .terminating_positional = 0,
    }) catch |err| {
        try top_diag.reportToFile(io, .stderr(), err);
        std.process.exit(1);
    };
    defer top.deinit();

    if (top.args.help != 0) {
        var buf: [4096]u8 = undefined;
        var fw: File.Writer = .init(.stdout(), io, &buf);
        try clap.help(&fw.interface, clap.Help, &top_params, .{});
        try fw.interface.flush();
        return;
    }

    if (top.args.version != 0) {
        try printVersion(io);
        return;
    }

    const subcommand: SubCommand = top.positionals[0] orelse {
        var buf: [4096]u8 = undefined;
        var fw: File.Writer = .init(.stderr(), io, &buf);
        try clap.usage(&fw.interface, clap.Help, &top_params);
        try fw.interface.flush();
        std.process.exit(1);
    };

    switch (subcommand) {
        .parse => {
            const parse_params = comptime clap.parseParamsComptime(
                \\-h, --help       Display this help and exit.
                \\    --color <str>  Color output: auto (default), always, never.
                \\    --no-color     Disable color output (equivalent to --color never).
                \\<str>
                \\
            );
            var parse_diag = clap.Diagnostic{};
            var parse_res = clap.parseEx(clap.Help, &parse_params, clap.parsers.default, &it, .{
                .allocator = arena_alloc,
                .diagnostic = &parse_diag,
            }) catch |err| {
                try parse_diag.reportToFile(io, .stderr(), err);
                std.process.exit(1);
            };
            defer parse_res.deinit();

            if (parse_res.args.help != 0) {
                var buf: [4096]u8 = undefined;
                var fw: File.Writer = .init(.stdout(), io, &buf);
                try clap.help(&fw.interface, clap.Help, &parse_params, .{});
                try fw.interface.flush();
                return;
            }

            const file_path = parse_res.positionals[0] orelse {
                try writeStderr(io, "rhc parse: missing file argument\n");
                std.process.exit(1);
            };

            const has_no_color_flag = parse_res.args.@"no-color" != 0;
            // `--no-color` is the flag spelling of `--color never`. Reject
            // combining the two spellings rather than silently picking one.
            if (parse_res.args.color != null and has_no_color_flag) {
                try emitCliErrorFmt(
                    allocator,
                    io,
                    "rhc parse: --color and --no-color cannot be used together",
                    .{},
                );
                std.process.exit(1);
            }

            const color_choice = if (has_no_color_flag)
                color_mod.ColorChoice.never
            else if (parse_res.args.color) |color_str|
                color_mod.parse(color_str) orelse {
                    try emitCliErrorFmt(
                        allocator,
                        io,
                        "rhc parse: unknown color mode '{s}'\nValid modes: auto, always, never",
                        .{color_str},
                    );
                    std.process.exit(1);
                }
            else
                color_mod.ColorChoice.auto;

            const stdout_is_tty = std.Io.File.stdout().isTty(io) catch false;
            const no_color = color_mod.noColorRequested(init.environ_map.get("NO_COLOR"));
            const color_enabled = color_mod.shouldColor(color_choice, stdout_is_tty, no_color);

            return cmdParse(allocator, io, file_path, color_enabled);
        },

        .check, .core, .grin, .ll => {
            // Shared params for single-file subcommands that dump compiler
            // state. Only `parse` accepts `--color`, so other commands don't
            // silently accept an ignored flag.
            const file_params = comptime clap.parseParamsComptime(
                \\-h, --help  Display this help and exit.
                \\<str>
                \\
            );

            var file_diag = clap.Diagnostic{};
            var file_res = clap.parseEx(clap.Help, &file_params, clap.parsers.default, &it, .{
                .allocator = arena_alloc,
                .diagnostic = &file_diag,
            }) catch |err| {
                try file_diag.reportToFile(io, .stderr(), err);
                std.process.exit(1);
            };
            defer file_res.deinit();

            if (file_res.args.help != 0) {
                var buf: [4096]u8 = undefined;
                var fw: File.Writer = .init(.stdout(), io, &buf);
                try clap.help(&fw.interface, clap.Help, &file_params, .{});
                try fw.interface.flush();
                return;
            }

            const file_path = file_res.positionals[0] orelse {
                try writeStderr(io, "rhc ");
                try writeStderr(io, @tagName(subcommand));
                try writeStderr(io, ": missing file argument\n");
                std.process.exit(1);
            };

            switch (subcommand) {
                .check => return cmdCheck(allocator, io, file_path),
                .core => return cmdCore(allocator, io, file_path),
                .grin => return cmdGrin(allocator, io, file_path),
                .ll => return cmdLl(allocator, io, file_path),
                else => unreachable,
            }
        },

        .repl => {
            const repl_params = comptime clap.parseParamsComptime(
                \\-h, --help    Display this help and exit.
                \\    --server  Run in JSON-RPC server mode.
                \\
            );
            var repl_diag = clap.Diagnostic{};
            var repl_res = clap.parseEx(clap.Help, &repl_params, clap.parsers.default, &it, .{
                .allocator = arena_alloc,
                .diagnostic = &repl_diag,
            }) catch |err| {
                try repl_diag.reportToFile(io, .stderr(), err);
                std.process.exit(1);
            };
            defer repl_res.deinit();

            if (repl_res.args.help != 0) {
                var buf: [4096]u8 = undefined;
                var fw: File.Writer = .init(.stdout(), io, &buf);
                try clap.help(&fw.interface, clap.Help, &repl_params, .{});
                try fw.interface.flush();
                return;
            }
            return cmdRepl(allocator, io, repl_res.args.server != 0);
        },

        .build => {
            // Internal flags (e.g. `--repl`) are accepted by the parser but
            // omitted from `--help` output so they don't appear as user-facing
            // options. See issue #696.
            const build_params = comptime clap.parseParamsComptime(
                \\-h, --help                   Display this help and exit.
                \\-o, --output <str>           Output file name (default: stem of first input).
                \\-O, --opt-level <str>        Optimisation level: 0|1|2|3|s|z (default: 2 for native, 0 otherwise).
                \\    --backend <str>          Backend: native (default), jit, wasm, c.
                \\    --rts <str>              RTS heap backend: arena (default) or immix.
                \\    --package-db <str>...    Package database path (may be repeated).
                \\    --artifact-dir <str>     Write per-module .rhi+.bc artifacts to this dir; module name dots become subdirs.
                \\    --emit-boot-artifacts    Include boot-package artifacts under <pkg>-<version>/ (requires --artifact-dir).
                \\    --no-link                Skip the final link step; emit only per-module artifacts.
                \\    --no-boot                Skip auto-prepend of boot modules (RHC.Prim, Prelude, …).
                \\    --repl                   Compile for REPL use (internal).
                \\<str>...
                \\
            );
            // Keep in sync with `build_params` above: this slice MUST equal
            // `build_params` minus internal-only flags. zig-clap v0.11.0 has
            // no built-in hidden-parameter support, so we maintain two
            // comptime slices.
            const build_params_help = comptime clap.parseParamsComptime(
                \\-h, --help                   Display this help and exit.
                \\-o, --output <str>           Output file name (default: stem of first input).
                \\-O, --opt-level <str>        Optimisation level: 0|1|2|3|s|z (default: 2 for native, 0 otherwise).
                \\    --backend <str>          Backend: native (default), jit, wasm, c.
                \\    --rts <str>              RTS heap backend: arena (default) or immix.
                \\    --package-db <str>...    Package database path (may be repeated).
                \\    --artifact-dir <str>     Write per-module .rhi+.bc artifacts to this dir; module name dots become subdirs.
                \\    --emit-boot-artifacts    Include boot-package artifacts under <pkg>-<version>/ (requires --artifact-dir).
                \\    --no-link                Skip the final link step; emit only per-module artifacts.
                \\    --no-boot                Skip auto-prepend of boot modules (RHC.Prim, Prelude, …).
                \\<str>...
                \\
            );
            var build_diag = clap.Diagnostic{};
            var build_res = clap.parseEx(clap.Help, &build_params, clap.parsers.default, &it, .{
                .allocator = arena_alloc,
                .diagnostic = &build_diag,
            }) catch |err| {
                try build_diag.reportToFile(io, .stderr(), err);
                std.process.exit(1);
            };
            defer build_res.deinit();

            if (build_res.args.help != 0) {
                var buf: [4096]u8 = undefined;
                var fw: File.Writer = .init(.stdout(), io, &buf);
                try clap.help(&fw.interface, clap.Help, &build_params_help, .{});
                try fw.interface.flush();
                return;
            }

            const file_paths = build_res.positionals[0];
            if (file_paths.len == 0) {
                try writeStderr(io, "rhc build: missing file argument\n");
                std.process.exit(1);
            }

            const artifact_dir = build_res.args.@"artifact-dir";
            const emit_boot_artifacts = build_res.args.@"emit-boot-artifacts" != 0;
            if (emit_boot_artifacts and artifact_dir == null) {
                try emitCliErrorFmt(
                    allocator,
                    io,
                    "rhc build: --emit-boot-artifacts requires --artifact-dir",
                    .{},
                );
                std.process.exit(1);
            }

            const backend_kind = if (build_res.args.backend) |b_str|
                rusholme.backend.backend_mod.parseBackendKind(b_str) orelse {
                    var buf: [512]u8 = undefined;
                    var fw: File.Writer = .init(.stderr(), io, &buf);
                    try fw.interface.print(
                        "rhc build: unknown backend '{s}'\nValid backends: native, jit, wasm, c\n",
                        .{b_str},
                    );
                    try fw.interface.flush();
                    std.process.exit(1);
                }
            else
                rusholme.backend.backend_mod.BackendKind.native;

            const out = build_res.args.output orelse
                std.fs.path.stem(std.fs.path.basename(file_paths[0]));

            // Parse `-O <level>` if supplied; otherwise pick the per-backend
            // default. Native binaries default to `-O2` so that compute-bound
            // microbenchmarks aren't sandbagged by the unoptimised mid-level
            // pipeline (epic #754, Track A1).  Other backends keep `-O0` for
            // fast iteration / debug builds.
            const opt_level: rusholme.backend.llvm.OptLevel = if (build_res.args.@"opt-level") |level_str|
                rusholme.backend.llvm.OptLevel.parse(level_str) orelse {
                    var buf: [512]u8 = undefined;
                    var fw: File.Writer = .init(.stderr(), io, &buf);
                    try fw.interface.print(
                        "rhc build: invalid optimisation level '{s}'\nValid levels: 0, 1, 2, 3, s, z\n",
                        .{level_str},
                    );
                    try fw.interface.flush();
                    std.process.exit(1);
                }
            else switch (backend_kind) {
                .native => rusholme.backend.llvm.OptLevel.O2,
                .jit, .wasm, .c => rusholme.backend.llvm.OptLevel.O0,
            };

            const rts_backend: rusholme.backend.grin_to_llvm.RtsBackend = if (build_res.args.rts) |rts_str|
                rusholme.backend.grin_to_llvm.RtsBackend.parse(rts_str) orelse {
                    var buf: [512]u8 = undefined;
                    var fw: File.Writer = .init(.stderr(), io, &buf);
                    try fw.interface.print(
                        "rhc build: unknown RTS backend '{s}'\nValid backends: arena, immix\n",
                        .{rts_str},
                    );
                    try fw.interface.flush();
                    std.process.exit(1);
                }
            else
                rusholme.backend.grin_to_llvm.RtsBackend.arena;

            const default_db = getDefaultPackageDb();
            var build_package_dbs: std.ArrayListUnmanaged([]const u8) = .empty;
            try build_package_dbs.appendSlice(arena_alloc, build_res.args.@"package-db");
            if (default_db.len > 0) try build_package_dbs.append(arena_alloc, default_db);

            return cmdBuild(
                allocator,
                io,
                file_paths,
                out,
                backend_kind,
                build_res.args.repl != 0,
                build_package_dbs.items,
                .{},
                std.EnumSet(rusholme.frontend.ast.LanguageExtension).initEmpty(),
                opt_level,
                rts_backend,
                .{
                    .rhi_dir = artifact_dir,
                    .bc_dir = artifact_dir,
                    .emit_boot_artifacts = emit_boot_artifacts,
                },
                build_res.args.@"no-link" != 0,
                build_res.args.@"no-boot" != 0,
            );
        },

        .pkg => {
            return rusholme.packages.pkg_cmd.cmdPkgWithGlobalDb(
                allocator,
                io,
                it.args[it.index..],
                getDefaultPackageDb(),
            );
        },
    }
}

/// Whether a `rhc` invocation belongs to the GHC/Cabal-compatible driver
/// shell instead of the native zig-clap subcommand parser (#1029).
///
/// Existing subcommands and the top-level help/version spellings stay on
/// the zig-clap path; a lone `-v` remains the `--version` shorthand, while
/// `-v0` / `-v --make` enter driver mode.
fn shouldUseGhcCompatDriver(user_args: []const []const u8) bool {
    if (user_args.len == 0) return false;
    const first = user_args[0];
    if (isSubcommandName(first)) return false;
    if (std.mem.eql(u8, first, "-h") or
        std.mem.eql(u8, first, "--help") or
        std.mem.eql(u8, first, "--version")) return false;
    if (std.mem.eql(u8, first, "-v") and user_args.len == 1) return false;
    return true;
}

fn isSubcommandName(arg: []const u8) bool {
    inline for (std.meta.fields(SubCommand)) |field| {
        if (std.mem.eql(u8, arg, field.name)) return true;
    }
    return false;
}

/// Validate package databases seeded from `RHC_PACKAGE_PATH` or
/// `GHC_PACKAGE_PATH` (#1050).  Environment-derived paths are checked eagerly
/// after parsing and before input resolution; explicit `-package-db` paths
/// keep #1040's best-effort lookup-miss semantics (eager validation tracked
/// in #1059: https://github.com/adinapoli/rusholme/issues/1059).  Returns an
/// allocated diagnostic on failure; the caller prints it and exits 1.
fn validateEnvPackageDbPaths(
    allocator: std.mem.Allocator,
    io: Io,
    opts: *const rusholme.cli.ghc_compat.DriverOptions,
) error{OutOfMemory}!?[]const u8 {
    const source = opts.env_package_db_source orelse return null;
    for (opts.env_package_db_paths) |path| {
        const dir = Dir.cwd().openDir(io, path, .{ .iterate = true }) catch |err| {
            return switch (err) {
                error.FileNotFound => try std.fmt.allocPrint(
                    allocator,
                    "rhc: package database '{s}' from {s} does not exist",
                    .{ path, source },
                ),
                error.NotDir => try std.fmt.allocPrint(
                    allocator,
                    "rhc: package database '{s}' from {s} is not a directory (single-file package databases are not supported)",
                    .{ path, source },
                ),
                else => try std.fmt.allocPrint(
                    allocator,
                    "rhc: cannot open package database '{s}' from {s}: {s}",
                    .{ path, source, @errorName(err) },
                ),
            };
        };
        dir.close(io);
    }
    return null;
}

/// Handle the GHC/Cabal-compatible CLI surface (#1029): query flags and
/// driver-style invocations.  Returns `true` when the invocation was handled
/// (including exiting on error); `false` leaves it to zig-clap.
fn tryGhcCompat(
    allocator: std.mem.Allocator,
    arena_alloc: std.mem.Allocator,
    io: Io,
    user_args: []const []const u8,
    environ_map: *const std.process.Environ.Map,
) !bool {
    if (!shouldUseGhcCompatDriver(user_args)) return false;

    const ghc_compat = rusholme.cli.ghc_compat;
    const default_pkg_db = getDefaultPackageDb();
    const query_ctx = ghc_compat.QueryContext{
        .libdir = getGhcLibDir(),
        .global_package_db = default_pkg_db,
    };

    if (try ghc_compat.handleQuery(arena_alloc, user_args, query_ctx)) |outcome| {
        switch (outcome) {
            .output => |text| try writeStdout(io, text),
            .@"error" => |msg| {
                try writeStderrLine(io, msg);
                std.process.exit(1);
            },
        }
        return true;
    }

    const expanded = try ghc_compat.expandResponseFiles(arena_alloc, io, user_args);
    const expanded_args = switch (expanded) {
        .ok => |args| args,
        .@"error" => |msg| {
            try writeStderrLine(io, msg);
            std.process.exit(1);
        },
    };

    const driver_env = ghc_compat.DriverEnv{
        .rhc_package_path = environ_map.get("RHC_PACKAGE_PATH"),
        .ghc_package_path = environ_map.get("GHC_PACKAGE_PATH"),
    };
    const parsed = try ghc_compat.parseDriverArgs(arena_alloc, expanded_args, driver_env);
    const opts = switch (parsed) {
        .ok => |o| o,
        .@"error" => |msg| {
            try writeStderrLine(io, msg);
            std.process.exit(1);
        },
    };

    if (try validateEnvPackageDbPaths(arena_alloc, io, &opts)) |msg| {
        try writeStderrLine(io, msg);
        std.process.exit(1);
    }

    const resolved = try ghc_compat.resolveInputs(arena_alloc, io, &opts);
    const input_files = switch (resolved) {
        .ok => |files| files,
        .@"error" => |msg| {
            try writeStderrLine(io, msg);
            std.process.exit(1);
        },
    };

    const out = opts.output orelse
        std.fs.path.stem(std.fs.path.basename(input_files[0]));
    const opt_level: rusholme.backend.llvm.OptLevel = switch (opts.opt_level) {
        .O0 => .O0,
        .O1 => .O1,
        .O2 => .O2,
    };
    const artifact_output = ArtifactOutput{
        .rhi_dir = opts.output_dirs.interface,
        .bc_dir = opts.output_dirs.object,
        .emit_boot_artifacts = false,
    };
    const no_link = opts.mode == .compile_only or opts.no_link;

    var user_package_db: ?[]const u8 = null;
    for (opts.package_db_stack) |db| {
        switch (db) {
            .user => {
                user_package_db = rusholme.packages.store.defaultPath(arena_alloc) catch |err| {
                    var msg_buf: [256]u8 = undefined;
                    const msg = switch (err) {
                        error.HomeDirectoryUnset => "rhc: cannot resolve user package database: HOME is not set",
                        else => std.fmt.bufPrint(
                            &msg_buf,
                            "rhc: cannot resolve user package database: {s}",
                            .{@errorName(err)},
                        ) catch "rhc: cannot resolve user package database",
                    };
                    try writeStderrLine(io, msg);
                    std.process.exit(1);
                };
                break;
            },
            .global, .specific => {},
        }
    }

    const resolved_dbs = try ghc_compat.resolvePackageDbSearchPaths(
        arena_alloc,
        opts.package_db_stack,
        default_pkg_db,
        user_package_db,
    );
    const package_db_paths = switch (resolved_dbs) {
        .ok => |paths| paths,
        .@"error" => |msg| {
            try writeStderrLine(io, msg);
            std.process.exit(1);
        },
    };

    const package_selection = rusholme.packages.package_db.Selection{
        .hide_all_packages = opts.hide_all_packages,
        .packages = opts.packages,
        .package_ids = opts.package_ids,
        .this_unit_id = opts.this_unit_id,
    };

    try cmdBuild(
        allocator,
        io,
        input_files,
        out,
        .native,
        false,
        package_db_paths,
        package_selection,
        opts.language_extensions,
        opt_level,
        .arena,
        artifact_output,
        no_link,
        false,
    );
    return true;
}

fn writeStdout(io: Io, text: []const u8) !void {
    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;
    try stdout.writeAll(text);
    try stdout.flush();
}

fn writeStderrLine(io: Io, msg: []const u8) !void {
    var stderr_buf: [4096]u8 = undefined;
    var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
    const stderr = &stderr_fw.interface;
    try stderr.writeAll(msg);
    if (msg.len == 0 or msg[msg.len - 1] != '\n') try stderr.writeByte('\n');
    try stderr.flush();
}

/// Parse a Haskell source file and either pretty-print the AST or show errors.
fn cmdParse(allocator: std.mem.Allocator, io: Io, file_path: []const u8, color_enabled: bool) !void {
    // Read the source file.
    const source = readSourceFile(allocator, io, file_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        switch (err) {
            error.FileNotFound => try stderr.print("rhc: file not found: {s}\n", .{file_path}),
            error.AccessDenied => try stderr.print("rhc: permission denied: {s}\n", .{file_path}),
            else => try stderr.print("rhc: cannot read file '{s}': {}\n", .{ file_path, err }),
        }
        try stderr.flush();
        std.process.exit(1);
    };
    defer allocator.free(source);

    // Set up the frontend pipeline: Lexer -> Layout -> Parser.
    const file_id: FileId = 1;

    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    var lexer = Lexer.init(arena_alloc, source, file_id);
    var layout = LayoutProcessor.init(arena_alloc, &lexer);
    var diags = DiagnosticCollector.init();
    defer diags.deinit(arena_alloc);
    layout.setDiagnostics(&diags);

    var parser = Parser.init(arena_alloc, &layout, &diags) catch {
        try renderDiagnostics(allocator, io, &diags, file_id, file_path, source);
        std.process.exit(1);
    };

    const module = parser.parseModule() catch {
        try renderDiagnostics(allocator, io, &diags, file_id, file_path, source);
        std.process.exit(1);
    };

    // Check for accumulated diagnostics even on "success" (warnings, etc).
    if (diags.hasErrors()) {
        try renderDiagnostics(allocator, io, &diags, file_id, file_path, source);
        std.process.exit(1);
    }

    // Pretty-print the AST to stdout. Highlighting is an opt-in CLI layer
    // over the rendered text; plain output stays byte-identical.
    var pp = PrettyPrinter.init(arena_alloc);
    defer pp.deinit();
    const plain_output = try pp.printModule(module);
    defer arena_alloc.free(plain_output);

    const output = if (color_enabled)
        try highlight_mod.highlight(arena_alloc, plain_output)
    else
        plain_output;
    defer if (color_enabled) arena_alloc.free(output);

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;
    try stdout.writeAll(output);
    // Ensure trailing newline.
    if (output.len > 0 and output[output.len - 1] != '\n') {
        try stdout.writeByte('\n');
    }
    try stdout.flush();
}

/// Parse, rename, and typecheck a Haskell source file.
/// Prints each top-level binding's inferred type to stdout as `name :: type`.
/// Prints structured diagnostics to stderr on any error.
///
/// Routes through `CompileEnv` / `compileProgram` (the same front-end as
/// `rhc build`) so import specifications (`import Prelude ()`, `hiding`,
/// explicit lists) and the layered boot stack are honoured (#823).
fn cmdCheck(allocator: std.mem.Allocator, io: Io, file_path: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    const compile_env_mod = rusholme.modules.compile_env;
    const source_modules = try assembleSourceModules(arena_alloc, io, &.{file_path}, false, false);

    var effective_pkg_dbs: std.ArrayListUnmanaged([]const u8) = .empty;
    const default_db = getDefaultPackageDb();
    if (default_db.len > 0) try effective_pkg_dbs.append(arena_alloc, default_db);

    var session_result = try compile_env_mod.compileProgram(arena_alloc, io, source_modules, effective_pkg_dbs.items);
    var session = &session_result.env;
    defer session.deinit();
    if (session_result.result.had_errors) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
        std.process.exit(1);
    }

    // The user's file is appended last by `assembleSourceModules`.
    const module_name = source_modules[source_modules.len - 1].module_name;
    const renamed = session.renamed_modules.get(module_name) orelse {
        try writeStderr(io, "rhc check: missing renamed module\n");
        std.process.exit(1);
    };
    const module_types = session.module_types.getPtr(module_name) orelse {
        try writeStderr(io, "rhc check: missing inferred module types\n");
        std.process.exit(1);
    };

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;

    // Walk declarations in source order to print types in a predictable order.
    for (renamed.declarations) |decl| {
        switch (decl) {
            .FunBind => |fb| {
                const scheme = module_types.get(fb.name.unique) orelse continue;
                const ty_str = try htype_mod.prettyScheme(scheme, arena_alloc);
                try stdout.print("{s} :: {s}\n", .{ fb.name.base, ty_str });
            },
            else => {},
        }
    }

    try stdout.flush();
}

/// Parse, check, and desugar a Haskell source file to Core IR.
/// Prints the resulting Core IR to stdout.
fn cmdCore(allocator: std.mem.Allocator, io: Io, file_path: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    const compile_env_mod = rusholme.modules.compile_env;

    // Compile the user file against the full boot Prelude stack (same path as
    // `rhc build`), so Prelude symbols like `show`/`++` resolve and the dumped
    // Core reflects what the compiler actually produces. Implicit-Prelude
    // injection and explicit import specifications (including
    // `NoImplicitPrelude`) are honoured by `compileProgram` (#823).
    const source_modules = try assembleSourceModules(arena_alloc, io, &.{file_path}, false, false);

    var effective_pkg_dbs: std.ArrayListUnmanaged([]const u8) = .empty;
    const default_db = getDefaultPackageDb();
    if (default_db.len > 0) try effective_pkg_dbs.append(arena_alloc, default_db);

    var session_result = try compile_env_mod.compileProgram(arena_alloc, io, source_modules, effective_pkg_dbs.items);
    var session = &session_result.env;
    defer session.deinit();
    if (session_result.result.had_errors) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
        std.process.exit(1);
    }

    // ── Pretty-print the merged whole-program Core ─────────────────────
    const core_prog = session_result.result.core;
    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    var stdout = &stdout_fw.interface;

    var pp = rusholme.core.pretty.CorePrinter(*Io.Writer).init(stdout);
    try stdout.print("=== Core Program ({} data, {} bindings) ===\n", .{ core_prog.data_decls.len, core_prog.binds.len });
    try pp.printProgram(core_prog);
    try stdout.print("\n", .{});

    try stdout.flush();
}

/// Parse, check, desugar, lambda-lift, and translate to GRIN IR.
/// Prints the resulting GRIN IR to stdout.
fn cmdGrin(allocator: std.mem.Allocator, io: Io, file_path: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    const compile_env_mod = rusholme.modules.compile_env;

    // Compile the user file against the full boot Prelude stack so Prelude
    // symbols resolve (see `cmdCore` / `assembleSourceModules`).
    const source_modules = try assembleSourceModules(arena_alloc, io, &.{file_path}, false, false);

    var effective_pkg_dbs: std.ArrayListUnmanaged([]const u8) = .empty;
    const default_db = getDefaultPackageDb();
    if (default_db.len > 0) try effective_pkg_dbs.append(arena_alloc, default_db);

    var session_result = try compile_env_mod.compileProgram(arena_alloc, io, source_modules, effective_pkg_dbs.items);
    var session = &session_result.env;
    defer session.deinit();
    if (session_result.result.had_errors) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
        std.process.exit(1);
    }

    // ── Lambda lift + translate the merged whole-program Core to GRIN ──
    // The merged Core is self-contained (boot stack is source-compiled into
    // it), so there is no external scope.
    var seq_identity = try rusholme.core.seq_identity.collect(arena_alloc, &.{session_result.result.core});
    defer seq_identity.deinit(arena_alloc);
    const lift_result = try rusholme.core.lift.lambdaLift(arena_alloc, session_result.result.core, null, 0);
    const grin_result = try rusholme.grin.translate.translateProgramWithSeqIdentity(arena_alloc, lift_result.program, null, null, null, null, 0, &seq_identity);
    const grin_prog = grin_result.program;

    // ── Pretty-print ───────────────────────────────────────────────────
    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    var stdout = &stdout_fw.interface;

    var pp = rusholme.grin.pretty.GrinPrinter(*Io.Writer).init(stdout);
    try stdout.print("=== GRIN Program ({} defs) ===\n", .{grin_prog.defs.len});
    try pp.printProgram(grin_prog);
    try stdout.print("\n", .{});

    try stdout.flush();
}

/// Parse, check, desugar, lambda-lift, translate to GRIN IR, and emit LLVM IR.
/// Prints the resulting LLVM IR to stdout.
///
/// Routes through `CompileEnv` / `compileProgram` so import specifications
/// and the full boot Prelude stack are honoured (#823).
fn cmdLl(allocator: std.mem.Allocator, io: Io, file_path: []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    const compile_env_mod = rusholme.modules.compile_env;
    const source_modules = try assembleSourceModules(arena_alloc, io, &.{file_path}, false, false);

    var effective_pkg_dbs: std.ArrayListUnmanaged([]const u8) = .empty;
    const default_db = getDefaultPackageDb();
    if (default_db.len > 0) try effective_pkg_dbs.append(arena_alloc, default_db);

    var session_result = try compile_env_mod.compileProgram(arena_alloc, io, source_modules, effective_pkg_dbs.items);
    var session = &session_result.env;
    defer session.deinit();
    if (session_result.result.had_errors) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
        std.process.exit(1);
    }

    // ── Lambda lift + GRIN translation of the merged whole-program Core ──
    // Same front-end output as `rhc grin`: boot modules are source-compiled
    // into the merged Core, so there is no external scope.
    const core_prog = session_result.result.core;
    var seq_identity = try rusholme.core.seq_identity.collect(arena_alloc, &.{core_prog});
    defer seq_identity.deinit(arena_alloc);
    const lift_result = try rusholme.core.lift.lambdaLift(arena_alloc, core_prog, null, 0);
    const grin_result = try rusholme.grin.translate.translateProgramWithSeqIdentity(arena_alloc, lift_result.program, null, null, null, null, 0, &seq_identity);
    const grin_prog = grin_result.program;

    // ── Translate to LLVM ──────────────────────────────────────────────
    var registry = rusholme.backend.grin_to_llvm.TagRegistry.init();
    defer registry.deinit(arena_alloc);
    var translator = rusholme.backend.grin_to_llvm.GrinTranslator.init(arena_alloc, &registry);
    defer translator.deinit();

    const llvm_ir = translator.translateProgram(grin_prog) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        if (err == error.TagSpaceExhausted) {
            try stderr.print(tag_space_exhausted_msg, .{});
        } else {
            try stderr.print("rhc: LLVM codegen failed: {}\n", .{err});
        }
        try stderr.flush();
        std.process.exit(1);
    };
    defer arena_alloc.free(llvm_ir);

    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;
    try stdout.writeAll(llvm_ir);
    if (llvm_ir.len > 0 and llvm_ir[llvm_ir.len - 1] != '\n') {
        try stdout.writeByte('\n');
    }
    try stdout.flush();
}

/// Full pipeline: parse, rename, typecheck, desugar (for each module in
/// topological order), merge, lambda-lift, translate to GRIN, emit to target
/// backend.
///
/// `file_paths` is a list of `.hs` source files to compile.  When multiple
/// files are given, the compiler builds a module graph, determines the
/// topological order, and compiles each module in turn using `CompileEnv`
/// so that cross-module names and types are available to downstream modules.
///
/// Launch the interactive REPL.
fn cmdRepl(allocator: std.mem.Allocator, io: Io, server_mode: bool) !void {
    if (server_mode) {
        try rusholme.repl.cli.runServer(allocator, io);
    } else {
        try rusholme.repl.cli.run(allocator, io);
    }
}

/// Assemble the source-module list a multi-module compile needs: the boot
/// Prelude stack (`RHC.Prim` → … → `Prelude`, in dependency order, skipping any
/// the user shadows by module name) followed by the user's own files, with
/// monotonic `file_id`s (boot modules take the low IDs).
///
/// Shared by `cmdBuild` and the IR-dump subcommands so they all see the full
/// layered Prelude — without it, dumps compiled a user file against only
/// `lib/Prelude.hs`, leaving `show`, `++`, etc. unbound.
///
/// `cache_boot_sources` explicitly controls whether boot modules carry a
/// `source_path` (used by `compileProgram` to read/write sibling `.rhi`
/// caches). Read-only commands (`check`, `core`, `grin`, `ll`) pass `false`
/// so they never write `.rhi` artifacts into the source tree. A missing boot
/// module warns and is skipped; an unreadable user file is fatal (exits).
fn assembleSourceModules(
    arena_alloc: std.mem.Allocator,
    io: Io,
    file_paths: []const []const u8,
    no_boot: bool,
    cache_boot_sources: bool,
) std.mem.Allocator.Error![]rusholme.modules.compile_env.SourceModule {
    const compile_env_mod = rusholme.modules.compile_env;
    var source_modules: std.ArrayListUnmanaged(compile_env_mod.SourceModule) = .empty;

    // Read the user's files first so boot-module shadowing is decided by the
    // *declared* module name (with path inference only as a fallback),
    // matching the `module_name` that `compileProgram` will actually see.
    // Path-derived names would miss an absolute-path shadow such as
    // `/tmp/.../Prelude.hs` declaring `module Prelude`.
    const UserSource = struct {
        path: []const u8,
        source: []const u8,
        module_name: []const u8,
    };
    var user_sources: std.ArrayListUnmanaged(UserSource) = .empty;
    var user_module_names: std.StringHashMapUnmanaged(void) = .empty;
    for (file_paths) |fp| {
        const source = readSourceFile(arena_alloc, io, fp) catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            switch (err) {
                error.FileNotFound => stderr.print("rhc: file not found: {s}\n", .{fp}) catch {},
                error.AccessDenied => stderr.print("rhc: permission denied: {s}\n", .{fp}) catch {},
                else => stderr.print("rhc: cannot read file '{s}': {}\n", .{ fp, err }) catch {},
            }
            stderr.flush() catch {};
            std.process.exit(1);
        };
        const mod_name = extractSourceModuleName(source) orelse
            try rusholme.modules.module_graph.inferModuleName(arena_alloc, fp);
        try user_module_names.put(arena_alloc, mod_name, {});
        try user_sources.append(arena_alloc, .{
            .path = fp,
            .source = source,
            .module_name = mod_name,
        });
    }

    // Start at 1: FileId 0 is the sentinel carried by `SourcePos.invalid()`,
    // so it must never alias a real module in diagnostic lookup tables.
    var next_file_id: u32 = 1;
    if (!no_boot) {
        for (boot_modules) |boot| {
            if (user_module_names.contains(boot.module_name)) continue;
            const boot_path = boot.pathFn();
            if (readSourceFile(arena_alloc, io, boot_path)) |boot_source| {
                const boot_package_name: ?[]const u8 = if (boot_packages.packageForModule(boot.module_name)) |pkg|
                    pkg.name
                else
                    null;
                try source_modules.append(arena_alloc, .{
                    .module_name = boot.module_name,
                    .source = boot_source,
                    .file_id = next_file_id,
                    .source_path = if (cache_boot_sources) boot_path else null,
                    .display_path = boot_path,
                    .package_name = boot_package_name,
                });
                next_file_id += 1;
            } else |err| {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                switch (err) {
                    error.FileNotFound => stderr.print("rhc: warning: boot module '{s}' not found at '{s}'; using built-in names only\n", .{ boot.module_name, boot_path }) catch {},
                    else => stderr.print("rhc: warning: cannot read boot module '{s}' at '{s}': {}; using built-in names only\n", .{ boot.module_name, boot_path, err }) catch {},
                }
                stderr.flush() catch {};
            }
        }
    }

    for (user_sources.items) |u| {
        try source_modules.append(arena_alloc, .{
            .module_name = u.module_name,
            .source = u.source,
            .file_id = next_file_id,
            .display_path = u.path,
        });
        next_file_id += 1;
    }

    return source_modules.toOwnedSlice(arena_alloc);
}

/// Per-module artifact destination plan shared by `cmdBuild`/`emitNative`.
///
/// `null` directory fields preserve the legacy native behaviour for `rhc build`
/// without `--artifact-dir`: no `.rhi` files are written and `.bc` files land
/// in the current working directory. GHC-compatible driver invocations always
/// provide explicit directories (default `.`, #1034), suppressing
/// source-adjacent boot `.rhi` cache writes via `cache_boot_sources = false`.
/// `emit_boot_artifacts` opts into durable `.rhi`/`.bc` files for canonical
/// boot-package modules (package-prefixed layout); otherwise those modules are
/// still compiled and linked but produce no files in user output directories.
const ArtifactOutput = struct {
    rhi_dir: ?[]const u8 = null,
    bc_dir: ?[]const u8 = null,
    emit_boot_artifacts: bool = false,
};

/// Whether `module_name` may emit durable `.rhi`/`.bc` artifacts under
/// `ArtifactOutput`. Canonical boot sources are suppressed unless the caller
/// explicitly opted into boot-store emission; user modules (including a local
/// file shadowing a boot-module name) always emit.
fn shouldEmitModuleArtifact(
    source_modules: []const rusholme.modules.compile_env.SourceModule,
    module_name: []const u8,
    emit_boot_artifacts: bool,
) bool {
    return emit_boot_artifacts or bootPackageForSourceModule(source_modules, module_name) == null;
}

fn cmdBuild(
    allocator: std.mem.Allocator,
    io: Io,
    file_paths: []const []const u8,
    output_name: []const u8,
    backend_kind: rusholme.backend.backend_mod.BackendKind,
    is_repl: bool,
    package_dbs: []const []const u8,
    package_selection: rusholme.packages.package_db.Selection,
    language_extensions: std.EnumSet(rusholme.frontend.ast.LanguageExtension),
    opt_level: rusholme.backend.llvm.OptLevel,
    rts_backend: rusholme.backend.grin_to_llvm.RtsBackend,
    artifact_output: ArtifactOutput,
    no_link: bool,
    no_boot: bool,
) !void {
    // REPL mode placeholder - for WASM backend compiles stateful REPL
    _ = is_repl;

    // ── Compile program and translate to GRIN ───────────────────────────
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    const compile_env_mod = rusholme.modules.compile_env;

    // Package-database policy belongs to the CLI caller: `rhc build` appends
    // the default global DB after user `--package-db` paths, while the
    // GHC-compat driver resolves its ordered stack flags (#1040) and passes
    // the parsed package visibility / unit-id selection (#1032). `cmdBuild`
    // searches exactly the paths it is handed.

    // Boot Prelude stack (unless `--no-boot`) + the user's files, with
    // monotonic file_ids. See `assembleSourceModules`. We still source-prepend
    // the boot stack even when `package_dbs` carries `.rhi`/`.bc`
    // artifacts: the LLVM tag registry and `__rhc_force` module are built from
    // the *fresh* per-module GRIN, and cached modules contribute none, so a
    // cache-only force module would be incomplete and fail to link (full
    // cache-only codegen is tracked in:
    // https://github.com/adinapoli/rusholme/issues/840).
    const cache_boot_sources = artifact_output.rhi_dir == null and artifact_output.bc_dir == null;
    const source_modules = try assembleSourceModules(arena_alloc, io, file_paths, no_boot, cache_boot_sources);

    var session_result = try compile_env_mod.compileProgramWithOptions(
        arena_alloc,
        io,
        source_modules,
        package_dbs,
        .{
            .package_selection = package_selection,
            .language_extensions = language_extensions,
        },
    );
    var session = &session_result.env;
    defer session.deinit();

    if (session_result.result.had_errors) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
        std.process.exit(1);
    }

    // Render warnings (e.g. non-exhaustive patterns, #378) even when the
    // build succeeds. Errors were handled above, so anything left in the
    // collector is warning-severity only.
    if (session.diags.diagnostics.items.len > 0) {
        try renderMultiFileDiagnostics(allocator, io, &session.diags, source_modules);
    }

    const module_order = session_result.result.module_order;

    // ── Per-module `.rhi` export ───────────────────────────────────────
    // When `artifact_output.rhi_dir` is set (native `--artifact-dir` or the
    // GHC-compatible driver's `-hidir`/`-outputdir`, default `.`), write one
    // `.rhi` per locally-compiled module. Canonical boot modules are skipped
    // unless `emit_boot_artifacts` is set (`rhc build --emit-boot-artifacts`),
    // so boot-store artifacts never pollute user output directories; when
    // emitted for bootstrap they land under `<dir>/<pkg>-<version>/`.
    // Arbitrary user modules stay flat at `<dir>/<Module/Path>.rhi` (a user
    // source shadowing a boot module is user code and emits flat).
    // Modules loaded from `--package-db` (including preloaded cached
    // interfaces) have no parsed source entry and already have their `.rhi`
    // in the source db, so they are skipped: rewriting would clobber the
    // cached artifact (e.g. when the package DB is the cwd via `"."`).
    if (artifact_output.rhi_dir) |dir| {
        for (module_order) |mod_name| {
            const parsed = session.parsed_modules.get(mod_name) orelse continue; // package-db/cached module
            if (!shouldEmitModuleArtifact(source_modules, mod_name, artifact_output.emit_boot_artifacts)) continue;
            const iface = session.ifaces.get(mod_name) orelse continue;
            // Prefer the source-declared `module Foo where` name over
            // the path-inferred one so `lib/rhc-prim/RHC/Prim.hs`
            // lands as `RHC/Prim.rhi`, not `lib/rhc-prim/RHC/Prim.rhi`
            // (mirrors the `.bc` stem logic in `emitNative`).
            const stem_name: []const u8 = parsed.module_name;
            const package = bootPackageForSourceModule(source_modules, mod_name);
            try writeArtifactRhi(arena_alloc, io, dir, stem_name, iface, package);
        }
    }

    // ── Whole-program dictionary specialisation (#807) ──────────────────
    // Resolve class-method dispatch through statically-known dictionaries
    // (e.g. `(<) dict$Ord$Int x y` → `primLtInt x y`) before lambda
    // lifting. The environment spans all modules because user code
    // references Prelude dictionaries.
    {
        const specialise = rusholme.core.specialise;
        var spec_env = specialise.SpecialiseEnv{};
        defer spec_env.deinit(arena_alloc);
        for (module_order) |mod_name| {
            const core_prog = session.programs.get(mod_name) orelse continue;
            try specialise.collectEnv(arena_alloc, &spec_env, core_prog);
        }
        for (module_order) |mod_name| {
            const prog_ptr = session.programs.getPtr(mod_name) orelse continue;
            prog_ptr.* = try specialise.specialiseProgram(arena_alloc, &spec_env, prog_ptr.*);
        }
    }

    // Canonical `seq` identities across all modules (#954): resolves the
    // GHC.Base `seq = primSeq` alias and RHC.Prim wrapper once, so every
    // per-module GRIN translation recognises the real `seq` (and only it).
    var seq_identity = rusholme.core.seq_identity.Identity{};
    defer seq_identity.deinit(arena_alloc);
    for (module_order) |mod_name| {
        const core_prog = session.programs.get(mod_name) orelse continue;
        try seq_identity.collectInto(arena_alloc, &.{core_prog});
    }

    // ── Whole-program demand (strictness) analysis (#802) ───────────────
    // Runs after specialisation so class-method calls are already direct
    // calls to instance methods (better strictness). The resulting
    // strict-parameter masks let GRIN translation pass strict arguments
    // eagerly instead of allocating F-tag thunks.
    const demand_info: *rusholme.core.demand.AnalysisResult = blk: {
        var all_progs = std.ArrayListUnmanaged(rusholme.core.ast.CoreProgram).empty;
        for (module_order) |mod_name| {
            const core_prog = session.programs.get(mod_name) orelse continue;
            try all_progs.append(arena_alloc, core_prog);
        }
        const info = try arena_alloc.create(rusholme.core.demand.AnalysisResult);
        info.* = try rusholme.core.demand.analyse(arena_alloc, all_progs.items);
        break :blk info;
    };
    const strict_params: ?*const rusholme.core.demand.StrictnessMap = &demand_info.masks;
    const strict_lets: ?*const rusholme.core.demand.LetSet = &demand_info.strict_lets;

    // ── Per-module lambda lift + GRIN translation ───────────────────────
    // Each Haskell module is lambda-lifted and GRIN-translated independently.
    // The per-module GRIN programs are collected for global tag table
    // construction and for per-module LLVM emission.
    // Collect all top-level binding uniques across all modules so that the
    // lambda lifter for any single module treats cross-module references as
    // globally in-scope (not free variables).
    var all_binding_ids = std.ArrayListUnmanaged(u64).empty;
    {
        var prog_it = session.programs.valueIterator();
        while (prog_it.next()) |prog| {
            for (prog.binds) |bind| {
                switch (bind) {
                    .NonRec => |pair| try all_binding_ids.append(arena_alloc, pair.binder.name.unique.value),
                    .Rec => |pairs| {
                        for (pairs) |pair| try all_binding_ids.append(arena_alloc, pair.binder.name.unique.value);
                    },
                }
            }
        }
    }
    const cross_module_scope = try all_binding_ids.toOwnedSlice(arena_alloc);

    // Build a cross-module constructor map so that each module's GRIN
    // translation knows about data constructors declared in prior modules
    // (e.g. Prelude's `Just`, `Nothing`, `Left`, `Right`).
    //
    // Without this, a user module that applies `Just 42` would not find
    // `Just` in its local con_map and would emit a function call instead of
    // a heap Store — producing an undefined linker reference at link time.
    var cross_module_con_map = std.AutoHashMapUnmanaged(u64, u32){};
    defer cross_module_con_map.deinit(arena_alloc);

    // Build a cross-module arity map so that each module's GRIN translation
    // knows the arity of functions defined in prior modules (e.g. Prelude's
    // `foldl`, `odd`).  Without this, a user module that partially applies
    // `foldl f z` emits a direct 2-argument App instead of a P-tag node,
    // and a bare `odd` value reference never becomes a P-tag wrapper —
    // both crash at runtime (#386, #764).
    var cross_module_arities = std.AutoHashMapUnmanaged(u64, u32){};
    defer cross_module_arities.deinit(arena_alloc);

    var per_module_grin = std.ArrayListUnmanaged(rusholme.grin.ast.Program).empty;
    // Thread the lifted-function name counter across modules so that each
    // module's lifted functions get globally unique LLVM symbol names.
    var next_lift_id: u64 = 0;
    // Thread the GRIN name counter across modules so that each module's
    // lifted thunk names (e.g. _thunk_18) get globally unique LLVM symbols.
    // Without this, two modules that both create 19 thunks would both emit
    // _thunk_18, causing a linker "symbol multiply defined" error (#812).
    var next_grin_name_counter: u64 = 0;
    for (module_order) |mod_name| {
        const core_prog = session.programs.get(mod_name) orelse continue;
        const lift_result = try rusholme.core.lift.lambdaLift(arena_alloc, core_prog, cross_module_scope, next_lift_id);
        next_lift_id = lift_result.next_lifted_id;
        const grin_result = try rusholme.grin.translate.translateProgramWithSeqIdentity(arena_alloc, lift_result.program, &cross_module_arities, &cross_module_con_map, strict_params, strict_lets, next_grin_name_counter, &seq_identity);
        next_grin_name_counter = grin_result.next_name_counter;
        const grin_prog = grin_result.program;
        try per_module_grin.append(arena_alloc, grin_prog);

        // Accumulate this module's function arities for subsequent modules
        // (mirrors the constructor-map accumulation below).
        var arity_it = grin_prog.arities.iterator();
        while (arity_it.next()) |entry| {
            try cross_module_arities.put(arena_alloc, entry.key_ptr.*, entry.value_ptr.*);
        }

        // After translating this module, accumulate its constructor field
        // counts so that subsequent modules can use them as cross-module
        // constructors.  The field count is extracted from the CoreProgram's
        // data declarations, matching the REPL's accumulated_con_map logic.
        for (core_prog.data_decls) |decl| {
            for (decl.constructors) |con| {
                try cross_module_con_map.put(
                    arena_alloc,
                    con.name.unique.value,
                    rusholme.grin.translate.countConFields(con.ty),
                );
            }
        }
    }

    // ── Build merged GRIN for global tag table ──────────────────────────
    // The tag table must cover constructors from ALL modules because module B
    // may pattern-match on a constructor introduced in module A.
    var all_grin_defs = std.ArrayListUnmanaged(rusholme.grin.ast.Def).empty;
    for (per_module_grin.items) |prog| {
        try all_grin_defs.appendSlice(arena_alloc, prog.defs);
    }
    const all_grin = rusholme.grin.ast.Program{
        .defs = all_grin_defs.items,
        .field_types = .{},
        .arities = .{},
    };

    // ── Dispatch to backend-specific emission ─────────────────────────────
    // Explicit artifact directories are only supported on the native backend
    // for now. JIT and WASM paths emit bitcode shapes that aren't directly
    // consumable as store artifacts yet; the boot-store layout only needs
    // native bitcode.
    if ((artifact_output.rhi_dir != null or artifact_output.bc_dir != null) and backend_kind != .native) {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc build: --artifact-dir requires --backend=native\n", .{});
        try stderr.flush();
        std.process.exit(1);
    }
    switch (backend_kind) {
        .native => try emitNative(arena_alloc, io, session, source_modules, module_order, per_module_grin.items, all_grin, output_name, opt_level, rts_backend, strict_params, artifact_output, no_link),
        .jit => try emitJit(arena_alloc, io, session, module_order, per_module_grin.items, all_grin, output_name, opt_level, rts_backend, strict_params),
        .wasm => try emitWasm(arena_alloc, io, session, module_order, per_module_grin.items, all_grin, output_name, opt_level, rts_backend, strict_params),
        .c => {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc build: backend '{s}' is not yet implemented\n", .{
                rusholme.backend.backend_mod.backendName(backend_kind),
            });
            try stderr.flush();
            std.process.exit(1);
        },
    }
}

/// Emit native executable (the original cmdBuild logic).
///
/// When `artifact_output.bc_dir` is non-null, per-module `.bc` files are
/// written into `<bc_dir>/<Module/Path>.bc` (dots → slashes), or under
/// `<bc_dir>/<pkg>-<version>/` for canonical boot package modules when
/// `emit_boot_artifacts` is set. Otherwise `.bc` files land in the current
/// working directory (legacy native behaviour). Boot-package modules are
/// always compiled and linked, but their `.bc` files are only emitted when
/// opted in (`rhc build --emit-boot-artifacts`). When `no_link` is true, the
/// final link step is skipped — useful when emitting boot-package artifacts
/// that have no `main`.
fn emitNative(
    allocator: std.mem.Allocator,
    io: Io,
    session: *const rusholme.modules.compile_env.CompileEnv,
    source_modules: []const rusholme.modules.compile_env.SourceModule,
    module_order: []const []const u8,
    per_module_grin: []const rusholme.grin.ast.Program,
    all_grin: rusholme.grin.ast.Program,
    output_name: []const u8,
    opt_level: rusholme.backend.llvm.OptLevel,
    rts_backend: rusholme.backend.grin_to_llvm.RtsBackend,
    strict_params: ?*const rusholme.core.demand.StrictnessMap,
    artifact_output: ArtifactOutput,
    no_link: bool,
) !void {
    const llvm = rusholme.backend.llvm;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    var registry = rusholme.backend.grin_to_llvm.TagRegistry.init();
    defer registry.deinit(arena_alloc);
    registry.registerDefsAndBodies(arena_alloc, all_grin.defs) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        switch (err) {
            error.TagSpaceExhausted => try stderr.print(tag_space_exhausted_msg, .{}),
            error.OutOfMemory => try stderr.print("rhc: LLVM tag table construction failed: out of memory\n", .{}),
        }
        try stderr.flush();
        std.process.exit(1);
    };
    registry.registerFieldTypes(arena_alloc, all_grin.field_types) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM field type registration failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    var translator = rusholme.backend.grin_to_llvm.GrinTranslator.init(arena_alloc, &registry);
    translator.rts_backend = rts_backend;
    translator.strict_params = strict_params;
    defer translator.deinit();

    // Translate each module to a separate LLVM module and emit its bitcode.
    // Per-module .bc files are durable artifacts (kept after linking).
    // Package-DB/cached modules are not source-parsed in this build; their
    // bitcode is loaded from `session.cached_bc_paths` below instead of being
    // re-emitted (which would clobber the cached `.bc` when the package DB is
    // the cwd, e.g. POSIX empty env / `-package-db .`).
    var llvm_modules = std.ArrayListUnmanaged(llvm.Module).empty;
    for (module_order, per_module_grin) |mod_name, grin_prog| {
        // Cached package-DB modules are not source-parsed in this build; skip
        // them here and consume `session.cached_bc_paths` below instead.
        const parsed = session.parsed_modules.get(mod_name) orelse continue;
        const llvm_mod = translator.translateModuleGrin(mod_name, grin_prog) catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: LLVM codegen failed for module '{s}': {}\n", .{ mod_name, err });
            try stderr.flush();
            std.process.exit(1);
        };

        // Opt-in IR verification (`RHC_VERIFY_LLVM=1`): structural
        // errors (broken dominance, type mismatches) fail loudly here
        // rather than silently miscompiling downstream. Not always-on
        // yet: the translator currently reuses cached function values
        // across `translateModuleGrin` calls, so multi-module builds
        // carry cross-context references that trip the verifier on
        // issues unrelated to the current change.
        // tracked in: https://github.com/adinapoli/rusholme/issues/815
        if (std.c.getenv("RHC_VERIFY_LLVM") != null) {
            llvm.verifyModule(llvm_mod) catch {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                try stderr.print("rhc: internal compiler error — LLVM IR verification failed for module '{s}'\n", .{mod_name});
                try stderr.flush();
                std.process.exit(1);
            };
        }

        // Prefer the source-declared module name (`module Foo where`) for
        // the on-disk `.bc` stem so that files given as absolute paths
        // (e.g. `/tmp/Foo.hs`) produce `Foo.bc` rather than the
        // path-mangled `.tmp.Foo.bc` `inferModuleName` would yield (#453).
        const bc_stem: []const u8 = parsed.module_name;
        const bc_path: ?[]const u8 = if (artifact_output.bc_dir) |dir| blk: {
            if (!shouldEmitModuleArtifact(source_modules, mod_name, artifact_output.emit_boot_artifacts)) break :blk null;
            const package = bootPackageForSourceModule(source_modules, mod_name);
            const full_stem = try artifactStem(arena_alloc, dir, bc_stem, package);
            defer arena_alloc.free(full_stem);
            const p = try std.fmt.allocPrint(arena_alloc, "{s}.bc", .{full_stem});
            try ensureParentDirs(io, p);
            break :blk p;
        } else try std.fmt.allocPrint(arena_alloc, "{s}.bc", .{bc_stem});
        if (bc_path) |path| {
            llvm.writeBitcodeToFile(llvm_mod, path) catch |err| {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                try stderr.print("rhc: failed to write bitcode for module '{s}': {}\n", .{ mod_name, err });
                try stderr.flush();
                std.process.exit(1);
            };
        }

        try llvm_modules.append(arena_alloc, llvm_mod);
    }

    // ── Pull cached-module bitcode into the link ─────────────────────────
    // For every module that was resolved through `--package-db` *and*
    // was NOT also source-compiled (so `session.programs` has no
    // bindings for it), parse its sibling `.bc` and append to the
    // link set.  When source-prepend is active for a boot module its
    // fresh `.bc` already provides the symbols, so loading the cached
    // copy would yield "multiple definition" errors.  This filter
    // matters when the user explicitly opts out of source-prepend
    // (e.g. `rhc build --no-boot --package-db <store> …`).
    var bc_it = session.cached_bc_paths.iterator();
    while (bc_it.next()) |entry| {
        const mod_name = entry.key_ptr.*;
        if (session.programs.get(mod_name)) |prog| {
            if (prog.binds.len > 0 or prog.data_decls.len > 0) continue;
        }
        const bc_path = entry.value_ptr.*;
        const cached_mod = llvm.parseBitcodeFile(bc_path) catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print(
                "rhc: failed to parse cached bitcode for module '{s}' at '{s}': {}\n",
                .{ mod_name, bc_path, err },
            );
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, cached_mod);
    }

    // `--no-link` mode: per-module `.bc` artifacts are the only output.
    // Skip the shared `__rhc_force` module (it covers only this build's tag
    // table, which is incomplete in a per-package build), the in-process
    // bitcode merge, object emission, and final linker invocation.  The
    // user's downstream `rhc build` rebuilds the force module with a full
    // cross-package tag table.
    if (no_link) return;

    // Emit the shared __rhc_force module.  Per-module code declares
    // __rhc_force as external; this module provides the definition.
    // The force module must be emitted after all per-module translations
    // so the tag table is fully populated with all F-tags.
    {
        const force_mod = translator.emitForceModule() catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: failed to emit __rhc_force module: {}\n", .{err});
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, force_mod);
    }

    // ── In-process bitcode linking ──────────────────────────────────────
    // Merge all per-module LLVM modules into one for object emission.
    // LLVMLinkModules2 disposes source modules; only the destination survives.
    const linked_mod: llvm.Module = if (llvm_modules.items.len == 1)
        llvm_modules.items[0]
    else blk: {
        const dest = llvm_modules.items[0];
        for (llvm_modules.items[1..]) |src| {
            llvm.linkModules(dest, src) catch |err| {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                try stderr.print("rhc: LLVM bitcode linking failed: {}\n", .{err});
                try stderr.flush();
                std.process.exit(1);
            };
        }
        break :blk dest;
    };

    // ── Create target machine at the requested optimisation level ──────
    const machine = llvm.createNativeTargetMachine(opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to create target machine: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    defer llvm.disposeTargetMachine(machine);

    llvm.setModuleDataLayout(linked_mod, machine);
    llvm.setModuleTriple(linked_mod);

    // ── Run the LLVM mid-level optimiser (no-op at -O0) ────────────────
    // Without this, the back-end's `LLVMCodeGenOptLevel` setting alone
    // produces essentially unoptimised code, because the front-end IR
    // emitted by `grin_to_llvm` is highly redundant (every Bind becomes
    // a fresh alloca + load/store). Running the new pass manager here
    // is the difference between O0 and O2 output (epic #754, Track A1).
    llvm.runOptimizationPasses(linked_mod, machine, opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM optimisation pipeline failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    const obj_path = try std.fmt.allocPrint(arena_alloc, "{s}.o", .{output_name});

    llvm.emitObjectFile(machine, linked_mod, obj_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to emit object file: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // ── Link ───────────────────────────────────────────────────────────
    // Include the RTS library (librts.a) which provides rts_alloc,
    // rts_store_field, rts_load_field, etc.
    const rts_lib_path = getRtsLibPath();
    const linker = rusholme.backend.linker.Linker{
        .objects = &.{obj_path},
        // libm for the transcendental Double primops (sqrt, sin, …; #895).
        .system_libs = &.{ "c", "m" },
        .runtime_objects = &.{rts_lib_path},
        .output_path = output_name,
    };

    linker.link(allocator, io) catch |err| {
        Dir.deleteFile(.cwd(), io, obj_path) catch {};
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: linking failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // Delete the temp .o (the .bc files are kept as durable artifacts).
    Dir.deleteFile(.cwd(), io, obj_path) catch {};
}

/// Emit LLVM IR for execution via lli (LLVM interpreter/JIT compiler).
///
/// The flow mirrors emitNative / emitWasm:
///   1. Translate each module's GRIN to LLVM IR.
///   2. Link LLVM modules in-process.
///   3. Set native data layout and triple.
///   4. Write combined program bitcode to a temp file.
///   5. Invoke llvm-link to merge program + RTS bitcode → final .bc artifact.
///   6. Clean up the intermediate program bitcode.
///
/// The final output is `{output_name}.bc` which can be run with:
///   lli {output_name}.bc
fn emitJit(
    allocator: std.mem.Allocator,
    io: Io,
    session: *const rusholme.modules.compile_env.CompileEnv,
    module_order: []const []const u8,
    per_module_grin: []const rusholme.grin.ast.Program,
    all_grin: rusholme.grin.ast.Program,
    output_name: []const u8,
    opt_level: rusholme.backend.llvm.OptLevel,
    rts_backend: rusholme.backend.grin_to_llvm.RtsBackend,
    strict_params: ?*const rusholme.core.demand.StrictnessMap,
) !void {
    _ = session;
    const llvm = rusholme.backend.llvm;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    var registry = rusholme.backend.grin_to_llvm.TagRegistry.init();
    defer registry.deinit(arena_alloc);
    registry.registerDefsAndBodies(arena_alloc, all_grin.defs) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        switch (err) {
            error.TagSpaceExhausted => try stderr.print(tag_space_exhausted_msg, .{}),
            error.OutOfMemory => try stderr.print("rhc: LLVM tag table construction failed: out of memory\n", .{}),
        }
        try stderr.flush();
        std.process.exit(1);
    };
    registry.registerFieldTypes(arena_alloc, all_grin.field_types) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM field type registration failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    var translator = rusholme.backend.grin_to_llvm.GrinTranslator.init(arena_alloc, &registry);
    translator.rts_backend = rts_backend;
    translator.strict_params = strict_params;
    defer translator.deinit();

    // ── Per-module LLVM translation ───────────────────────────────────────
    var llvm_modules = std.ArrayListUnmanaged(llvm.Module).empty;
    for (module_order, per_module_grin) |mod_name, grin_prog| {
        const llvm_mod = translator.translateModuleGrin(mod_name, grin_prog) catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: LLVM codegen failed for JIT module '{s}': {}\n", .{ mod_name, err });
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, llvm_mod);
    }

    // Emit the shared __rhc_force module (same as native backend).
    {
        const force_mod = translator.emitForceModule() catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: failed to emit __rhc_force module: {}\n", .{err});
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, force_mod);
    }

    // ── In-process bitcode linking ──────────────────────────────────────
    const linked_mod: llvm.Module = if (llvm_modules.items.len == 1)
        llvm_modules.items[0]
    else blk: {
        const dest = llvm_modules.items[0];
        for (llvm_modules.items[1..]) |src| {
            llvm.linkModules(dest, src) catch |err| {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                try stderr.print("rhc: LLVM bitcode linking failed: {}\n", .{err});
                try stderr.flush();
                std.process.exit(1);
            };
        }
        break :blk dest;
    };

    // ── Set native target layout ────────────────────────────────────────
    // lli accepts bitcode/IR compiled for the host architecture.
    const machine = llvm.createNativeTargetMachine(opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to create target machine: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    defer llvm.disposeTargetMachine(machine);

    llvm.setModuleDataLayout(linked_mod, machine);
    llvm.setModuleTriple(linked_mod);

    // ── In-process RTS + compiler-rt bitcode linking ───────────────────
    // Parse the pre-built RTS and compiler-rt bitcode from disk and merge
    // them into the program module using LLVM's in-process linker.  This
    // avoids shelling out to llvm-link (which can fail on bitcode produced
    // by a different LLVM build — e.g. Zig's embedded LLVM vs Nix LLVM).
    const jit_rts_bc_path = getJitRtsBcPath();
    const rts_mod = llvm.parseBitcodeFile(jit_rts_bc_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to load RTS bitcode '{s}': {}\n", .{ jit_rts_bc_path, err });
        try stderr.flush();
        std.process.exit(1);
    };

    llvm.linkModules(linked_mod, rts_mod) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to link RTS bitcode: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    const jit_compiler_rt_bc_path = getJitCompilerRtBcPath();
    const compiler_rt_mod = llvm.parseBitcodeFile(jit_compiler_rt_bc_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to load compiler-rt bitcode '{s}': {}\n", .{ jit_compiler_rt_bc_path, err });
        try stderr.flush();
        std.process.exit(1);
    };

    llvm.linkModules(linked_mod, compiler_rt_mod) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to link compiler-rt bitcode: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // ── Strip host-specific function attributes ──────────────────────
    // The Zig-compiled RTS/compiler-rt bitcode carries per-function
    // target-cpu and target-features attributes from the build host.
    // These can reference features unknown to the system lli, causing
    // noisy warnings.  Since lli JITs for the host anyway, the
    // attributes are unnecessary — strip them before emitting the IR.
    llvm.stripTargetAttributes(linked_mod);

    // ── Run the LLVM mid-level optimiser (no-op at -O0) ────────────────
    // The default for the JIT backend is `-O0` so this is normally a
    // no-op, but if the user passed `-O<n>` we honour it.
    llvm.runOptimizationPasses(linked_mod, machine, opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM optimisation pipeline failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // ── Write final LLVM IR ────────────────────────────────────────────
    // We emit textual IR (.ll) rather than bitcode (.bc) because Zig
    // embeds its own LLVM build whose bitcode format may be incompatible
    // with the system's lli/llvm-link (even at the same version number).
    // Textual IR is portable across builds and lli accepts it directly.
    const final_ll_path = try std.fmt.allocPrint(arena_alloc, "{s}.ll", .{output_name});
    llvm.writeIRToFile(linked_mod, final_ll_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to write LLVM IR: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
}

/// Emit WebAssembly binary via the WASM backend.
fn emitWasm(
    allocator: std.mem.Allocator,
    io: Io,
    session: *const rusholme.modules.compile_env.CompileEnv,
    module_order: []const []const u8,
    per_module_grin: []const rusholme.grin.ast.Program,
    all_grin: rusholme.grin.ast.Program,
    output_name: []const u8,
    opt_level: rusholme.backend.llvm.OptLevel,
    rts_backend: rusholme.backend.grin_to_llvm.RtsBackend,
    strict_params: ?*const rusholme.core.demand.StrictnessMap,
) !void {
    _ = session; // Unused for WASM backend
    const llvm = rusholme.backend.llvm;
    var arena = std.heap.ArenaAllocator.init(allocator);
    defer arena.deinit();
    const arena_alloc = arena.allocator();

    var registry = rusholme.backend.grin_to_llvm.TagRegistry.init();
    defer registry.deinit(arena_alloc);
    registry.registerDefsAndBodies(arena_alloc, all_grin.defs) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        switch (err) {
            error.TagSpaceExhausted => try stderr.print(tag_space_exhausted_msg, .{}),
            error.OutOfMemory => try stderr.print("rhc: LLVM tag table construction failed: out of memory\n", .{}),
        }
        try stderr.flush();
        std.process.exit(1);
    };
    registry.registerFieldTypes(arena_alloc, all_grin.field_types) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM field type registration failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    var translator = rusholme.backend.grin_to_llvm.GrinTranslator.init(arena_alloc, &registry);
    translator.rts_backend = rts_backend;
    translator.strict_params = strict_params;
    defer translator.deinit();

    // ── Per-module LLVM translation ───────────────────────────────────────
    // For WASM, we translate each module separately (like native) and then
    // merge the bitcode before emission to WASI binary format.
    var llvm_modules = std.ArrayListUnmanaged(llvm.Module).empty;
    for (module_order, per_module_grin) |mod_name, grin_prog| {
        const llvm_mod = translator.translateModuleGrin(mod_name, grin_prog) catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: LLVM codegen failed for WASM module '{s}': {}\n", .{ mod_name, err });
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, llvm_mod);
    }

    // Emit the shared __rhc_force module (same as native backend).
    {
        const force_mod = translator.emitForceModule() catch |err| {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: failed to emit __rhc_force module: {}\n", .{err});
            try stderr.flush();
            std.process.exit(1);
        };
        try llvm_modules.append(arena_alloc, force_mod);
    }

    // ── In-process bitcode linking ──────────────────────────────────────
    // Merge all per-module LLVM modules into one for WASM emission.
    const linked_mod: llvm.Module = if (llvm_modules.items.len == 1)
        llvm_modules.items[0]
    else blk: {
        const dest = llvm_modules.items[0];
        for (llvm_modules.items[1..]) |src| {
            llvm.linkModules(dest, src) catch |err| {
                var stderr_buf: [4096]u8 = undefined;
                var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
                const stderr = &stderr_fw.interface;
                try stderr.print("rhc: LLVM bitcode linking failed: {}\n", .{err});
                try stderr.flush();
                std.process.exit(1);
            };
        }
        break :blk dest;
    };

    // ── Create target machine for WebAssembly ───────────────────────────
    const machine = llvm.createWasmTargetMachine(opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to create WebAssembly target machine: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };
    defer llvm.disposeTargetMachine(machine);

    // Set module target triple and data layout for WASM
    llvm.setModuleTargetTriple(linked_mod, "wasm32-wasi");
    llvm.setModuleDataLayout(linked_mod, machine);

    // ── Run the LLVM mid-level optimiser (no-op at -O0) ────────────────
    llvm.runOptimizationPasses(linked_mod, machine, opt_level) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: LLVM optimisation pipeline failed: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // ── Emit bitcode and link with wasm-ld ─────────────────────────────────
    // We use wasm-ld instead of direct emission to get proper WASI-compliant
    // memory exports. Direct LLVM emission creates `env::__linear_memory`
    // imports which WASI runtimes don't provide.
    // tracked in: https://github.com/adinapoli/rusholme/issues/474
    const bc_path = try std.fmt.allocPrint(arena_alloc, "{s}.bc", .{output_name});
    llvm.writeBitcodeToFile(linked_mod, bc_path) catch |err| {
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to emit LLVM bitcode: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // ── Link with wasm-ld for WASI-compliant output ───────────────────────
    // Key flags:
    //   --export-memory: Export linear memory instead of importing it (issue #474)
    //   --no-entry: The RTS provides _start() which serves as the WASM start function
    //   --export-all: Export all symbols for runtime access
    //
    // The WASM RTS (librts_wasm.a) is linked explicitly so that rts_alloc,
    // rts_putStrLn, etc. are compiled into the module rather than imported
    // from an external host.  This removes the env::* undefined imports that
    // prevented WASI runtimes from instantiating the module.  (Issue #477.)
    const wasm_rts_lib_path = getWasmRtsLibPath();
    const wasm_compiler_rt_lib_path = getWasmCompilerRtLibPath();
    const wasm_ld_args = [_][]const u8{
        "wasm-ld",
        "--export-memory",
        "--no-entry",
        "--export-all",
        "-o",
        output_name,
        bc_path,
        wasm_rts_lib_path,
        wasm_compiler_rt_lib_path,
    };

    // Use std.process.run to execute wasm-ld
    const result = std.process.run(arena_alloc, io, .{
        .argv = &wasm_ld_args,
    }) catch |err| {
        Dir.deleteFile(.cwd(), io, bc_path) catch {};
        var stderr_buf: [4096]u8 = undefined;
        var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
        const stderr = &stderr_fw.interface;
        try stderr.print("rhc: failed to run wasm-ld: {}\n", .{err});
        try stderr.flush();
        std.process.exit(1);
    };

    // Clean up temp bitcode file
    Dir.deleteFile(.cwd(), io, bc_path) catch {};

    switch (result.term) {
        .exited => |code| if (code != 0) {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: wasm-ld failed with exit code {d}\n", .{code});
            if (result.stderr.len > 0) {
                try stderr.writeAll(result.stderr);
            }
            try stderr.flush();
            std.process.exit(1);
        },
        else => {
            var stderr_buf: [4096]u8 = undefined;
            var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
            const stderr = &stderr_fw.interface;
            try stderr.print("rhc: wasm-ld terminated unexpectedly\n", .{});
            try stderr.flush();
            std.process.exit(1);
        },
    }
}

/// Render a CLI usage error through the structured diagnostic pipeline.
///
/// CLI argument errors have no source file, so use a synthetic position and
/// the source-less renderer shared with multi-file compilation.
fn emitCliErrorFmt(
    allocator: std.mem.Allocator,
    io: Io,
    comptime fmt: []const u8,
    args: anytype,
) !void {
    const message = try std.fmt.allocPrint(allocator, fmt, args);
    defer allocator.free(message);

    var diags = DiagnosticCollector.init();
    defer diags.deinit(allocator);
    const pos = SourcePos.init(0, 1, 1);
    try diags.emit(allocator, .{
        .severity = .@"error",
        .code = .parse_error,
        .span = SourceSpan.init(pos, pos),
        .message = message,
    });
    try renderMultiFileDiagnostics(allocator, io, &diags, null);
}

/// Render diagnostics from a multi-file compilation.
///
/// Used by `cmdCheck`/`cmdCore`/`cmdGrin`/`cmdLl`/`cmdBuild` after
/// `compileProgram`, which accumulates diagnostics across multiple source
/// files. When `source_modules` is supplied, each diagnostic is rendered
/// through `TerminalRenderer` with its file path, source line, and snippet
/// (using `display_path` to map `file_id` back to the user-facing path). If
/// no source map is available for a diagnostic's file we fall back to the
/// plain message-only format.
fn renderMultiFileDiagnostics(
    allocator: std.mem.Allocator,
    io: Io,
    diags: *DiagnosticCollector,
    source_modules: ?[]const rusholme.modules.compile_env.SourceModule,
) !void {
    var stderr_buf: [4096]u8 = undefined;
    var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
    const stderr = &stderr_fw.interface;

    var path_lookup = std.AutoHashMap(FileId, []const u8).init(allocator);
    defer path_lookup.deinit();
    var file_contents = std.AutoHashMap(FileId, []const u8).init(allocator);
    defer file_contents.deinit();
    var have_sources = false;
    if (source_modules) |mods| {
        for (mods) |mod| {
            try path_lookup.put(mod.file_id, mod.display_path orelse mod.module_name);
            try file_contents.put(mod.file_id, mod.source);
        }
        have_sources = mods.len > 0;
    }
    const renderer = TerminalRenderer.init(&path_lookup, &file_contents);

    const sorted = diags.getAll(allocator) catch diags.diagnostics.items;
    defer if (sorted.ptr != diags.diagnostics.items.ptr) allocator.free(sorted);

    for (sorted) |diag| {
        if (have_sources and
            diag.span.start.isValid() and diag.span.end.isValid() and
            path_lookup.contains(diag.span.start.file_id) and
            file_contents.contains(diag.span.start.file_id))
        {
            try renderer.render(stderr, diag);
        } else {
            const sev = switch (diag.severity) {
                .@"error" => "error",
                .warning => "warning",
                .info => "info",
                .hint => "hint",
            };
            try stderr.print("{s}[{s}]: {s}\n", .{ sev, diag.code.code(), diag.message });
        }
    }

    const err_count = diags.errorCount();
    if (err_count > 0) {
        try stderr.print("rhc: aborting due to {d} error{s}\n", .{
            err_count,
            if (err_count == 1) "" else "s",
        });
    }
    try stderr.flush();
}

/// Render all collected diagnostics to stderr using the terminal renderer.
fn renderDiagnostics(
    allocator: std.mem.Allocator,
    io: Io,
    diags: *DiagnosticCollector,
    file_id: FileId,
    file_path: []const u8,
    source: []const u8,
) !void {
    // Build the lookup tables needed by the terminal renderer.
    var path_lookup = std.AutoHashMap(FileId, []const u8).init(allocator);
    defer path_lookup.deinit();
    try path_lookup.put(file_id, file_path);

    var file_contents = std.AutoHashMap(FileId, []const u8).init(allocator);
    defer file_contents.deinit();
    try file_contents.put(file_id, source);

    const renderer = TerminalRenderer.init(&path_lookup, &file_contents);

    var stderr_buf: [4096]u8 = undefined;
    var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
    const stderr = &stderr_fw.interface;

    // Sort diagnostics by location for deterministic output.
    const sorted = diags.getAll(allocator) catch diags.diagnostics.items;
    defer if (sorted.ptr != diags.diagnostics.items.ptr) allocator.free(sorted);

    for (sorted) |diag| {
        try renderer.render(stderr, diag);
    }

    // Print error count summary.
    const err_count = diags.errorCount();
    if (err_count > 0) {
        try stderr.print("rhc: aborting due to {d} error{s}\n", .{
            err_count,
            if (err_count == 1) "" else "s",
        });
    }
    try stderr.flush();
}

/// Read a source file from disk into an owned allocation.
/// Compute the per-module store path stem (without extension).  Dots in the
/// module name become path separators so `Data.Maybe` lands under a
/// `Data/` subdir.  Canonical boot package modules additionally land under
/// `<pkg>-<version>/`; all other modules stay flat.  Caller owns the
/// returned slice.
fn artifactStem(
    alloc: std.mem.Allocator,
    artifact_dir: []const u8,
    module_name: []const u8,
    package: ?boot_packages.Package,
) ![]u8 {
    const sep = std.fs.path.sep;
    const rel = try alloc.dupe(u8, module_name);
    for (rel) |*c| if (c.* == '.') {
        c.* = sep;
    };
    defer alloc.free(rel);
    if (package) |pkg| {
        const pkg_dir = try pkg.dirName(alloc);
        defer alloc.free(pkg_dir);
        return std.fs.path.join(alloc, &.{ artifact_dir, pkg_dir, rel });
    }
    return std.fs.path.join(alloc, &.{ artifact_dir, rel });
}

/// Return the baked-in source path for a boot module, or `null` if the name
/// is not one of the driver's auto-prepended boot modules.
fn bootPathForModule(module_name: []const u8) ?[]const u8 {
    for (boot_modules) |boot| {
        if (std.mem.eql(u8, boot.module_name, module_name)) return boot.pathFn();
    }
    return null;
}

/// Return the boot package that owns `module_name` only when the module came
/// from its canonical boot source.  A user file that shadows a boot module
/// name (e.g. a local `Prelude.hs`) keeps flat artifact placement.
fn bootPackageForSourceModule(
    source_modules: []const rusholme.modules.compile_env.SourceModule,
    module_name: []const u8,
) ?boot_packages.Package {
    const package = boot_packages.packageForModule(module_name) orelse return null;
    const boot_path = bootPathForModule(module_name) orelse return null;
    // Match `compileProgram`'s `src_map.put` semantics: when duplicate
    // source-module names exist, the last entry is the one compiled.
    var matched: ?rusholme.modules.compile_env.SourceModule = null;
    for (source_modules) |m| {
        if (std.mem.eql(u8, m.module_name, module_name)) matched = m;
    }
    const m = matched orelse return null;
    const source_path = m.source_path orelse m.display_path orelse return null;
    return if (std.mem.eql(u8, source_path, boot_path)) package else null;
}

/// Create all intermediate directories above `file_path`.  No-op if they
/// already exist.
fn ensureParentDirs(io: Io, file_path: []const u8) !void {
    if (std.fs.path.dirname(file_path)) |dir| {
        try Dir.cwd().createDirPath(io, dir);
    }
}

/// Write `iface` to `<artifact_dir>/<Module/Path>.rhi` (or under the boot
/// package directory for canonical boot modules), creating intermediate
/// directories as needed.
fn writeArtifactRhi(
    alloc: std.mem.Allocator,
    io: Io,
    artifact_dir: []const u8,
    module_name: []const u8,
    iface: rusholme.modules.mod_iface.ModIface,
    package: ?boot_packages.Package,
) !void {
    const stem = try artifactStem(alloc, artifact_dir, module_name, package);
    defer alloc.free(stem);
    const rhi_path = try std.fmt.allocPrint(alloc, "{s}.rhi", .{stem});
    defer alloc.free(rhi_path);
    try ensureParentDirs(io, rhi_path);
    try rusholme.modules.mod_iface.writeRhiToDisk(alloc, io, rhi_path, iface);
}

test "assembleSourceModules: read-only mode leaves boot cache paths unset" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const modules = try assembleSourceModules(alloc, testing.io, &.{}, false, false);
    try testing.expect(modules.len > 0);
    for (modules) |mod| {
        try testing.expect(mod.file_id != 0);
        try testing.expect(mod.source_path == null);
        try testing.expect(mod.display_path != null);
    }
}

test "artifactStem: dots become path separators under artifact_dir" {
    const testing = std.testing;
    const sep = std.fs.path.sep;
    const got = try artifactStem(testing.allocator, "/tmp/store", "Data.Maybe", null);
    defer testing.allocator.free(got);
    const expected = try std.fmt.allocPrint(
        testing.allocator,
        "/tmp/store{c}Data{c}Maybe",
        .{ sep, sep },
    );
    defer testing.allocator.free(expected);
    try testing.expectEqualStrings(expected, got);
}

test "extractSourceModuleName: basic header" {
    const got = extractSourceModuleName("module Foo.Bar where\n").?;
    try std.testing.expectEqualStrings("Foo.Bar", got);
}

test "extractSourceModuleName: pragma + comments before header" {
    const src =
        \\{-# LANGUAGE NoImplicitPrelude #-}
        \\-- top of file
        \\{- block comment -}
        \\
        \\module Data.List
        \\    ( map, filter
        \\    ) where
        \\
    ;
    const got = extractSourceModuleName(src).?;
    try std.testing.expectEqualStrings("Data.List", got);
}

test "extractSourceModuleName: missing header returns null" {
    try std.testing.expect(extractSourceModuleName("x = 42\n") == null);
}

test "artifactStem: top-level module name has no subdir" {
    const testing = std.testing;
    const got = try artifactStem(testing.allocator, "/tmp/store", "Main", null);
    defer testing.allocator.free(got);
    const sep = std.fs.path.sep;
    const expected = try std.fmt.allocPrint(testing.allocator, "/tmp/store{c}Main", .{sep});
    defer testing.allocator.free(expected);
    try testing.expectEqualStrings(expected, got);
}

test "artifactStem: boot modules land under <pkg>-<version>" {
    const testing = std.testing;
    const sep = std.fs.path.sep;

    const prim_pkg = boot_packages.packageForModule("RHC.Prim") orelse return error.TestUnexpectedResult;
    const prim_stem = try artifactStem(testing.allocator, "/tmp/store", "RHC.Prim", prim_pkg);
    defer testing.allocator.free(prim_stem);
    const expected_prim = try std.fmt.allocPrint(
        testing.allocator,
        "/tmp/store{c}rhc-prim-0.1.0{c}RHC{c}Prim",
        .{ sep, sep, sep },
    );
    defer testing.allocator.free(expected_prim);
    try testing.expectEqualStrings(expected_prim, prim_stem);

    const maybe_pkg = boot_packages.packageForModule("Data.Maybe") orelse return error.TestUnexpectedResult;
    const maybe_stem = try artifactStem(testing.allocator, "/tmp/store", "Data.Maybe", maybe_pkg);
    defer testing.allocator.free(maybe_stem);
    const expected_maybe = try std.fmt.allocPrint(
        testing.allocator,
        "/tmp/store{c}base-0.1.0{c}Data{c}Maybe",
        .{ sep, sep, sep },
    );
    defer testing.allocator.free(expected_maybe);
    try testing.expectEqualStrings(expected_maybe, maybe_stem);

    const foo_stem = try artifactStem(testing.allocator, "/tmp/store", "Foo", null);
    defer testing.allocator.free(foo_stem);
    const expected_foo = try std.fmt.allocPrint(testing.allocator, "/tmp/store{c}Foo", .{sep});
    defer testing.allocator.free(expected_foo);
    try testing.expectEqualStrings(expected_foo, foo_stem);
}

test "bootPackageForSourceModule: last entry wins when user shadows boot module" {
    const testing = std.testing;
    const compile_env = rusholme.modules.compile_env;

    const modules = [_]compile_env.SourceModule{
        .{
            .module_name = "Prelude",
            .source = "",
            .file_id = 1,
            .source_path = getPreludePath(),
            .display_path = getPreludePath(),
        },
        .{
            .module_name = "Prelude",
            .source = "",
            .file_id = 2,
            .display_path = "/tmp/user/Prelude.hs",
        },
    };

    // `compileProgram` keys source modules last-wins, so artifact routing
    // must inspect the same entry rather than the first boot-source match.
    try testing.expect(bootPackageForSourceModule(&modules, "Prelude") == null);
}

test "assembleSourceModules: absolute-path Prelude shadow suppresses boot Prelude" {
    const testing = std.testing;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = testing.io;

    try tmp.dir.writeFile(io, .{
        .sub_path = "Prelude.hs",
        .data = "module Prelude (shadowAnswer) where\nshadowAnswer :: Char\nshadowAnswer = 'x'\n",
    });
    const tmp_root = try std.Io.Dir.realPathFileAlloc(tmp.dir, io, ".", alloc);
    const shadow_path = try std.fs.path.join(alloc, &.{ tmp_root, "Prelude.hs" });

    const modules = try assembleSourceModules(alloc, io, &.{shadow_path}, false, false);

    var prelude_count: usize = 0;
    var shadow_seen = false;
    var data_maybe_seen = false;
    for (modules) |m| {
        if (std.mem.eql(u8, m.module_name, "Prelude")) {
            prelude_count += 1;
            if (m.display_path) |p| {
                if (std.mem.eql(u8, p, shadow_path)) shadow_seen = true;
            }
        }
        if (std.mem.eql(u8, m.module_name, "Data.Maybe")) data_maybe_seen = true;
    }

    // The header-declared `module Prelude` must suppress the boot Prelude
    // even when the file path is absolute (path inference would yield
    // `.tmp....Prelude`), leaving the user module as the only Prelude.
    try testing.expectEqual(@as(usize, 1), prelude_count);
    try testing.expect(shadow_seen);
    try testing.expect(data_maybe_seen);
    try testing.expect(bootPackageForSourceModule(modules, "Prelude") == null);
    const maybe_pkg = bootPackageForSourceModule(modules, "Data.Maybe") orelse
        return error.TestUnexpectedResult;
    try testing.expectEqualStrings("base", maybe_pkg.name);
}

test "bootPackageForSourceModule: only canonical boot sources get package placement" {
    const testing = std.testing;
    const compile_env = rusholme.modules.compile_env;

    const modules = [_]compile_env.SourceModule{
        .{
            .module_name = "RHC.Prim",
            .source = "",
            .file_id = 1,
            .display_path = getRhcPrimPath(),
        },
        .{
            .module_name = "Data.Maybe",
            .source = "",
            .file_id = 2,
            .display_path = getDataMaybePath(),
        },
        .{
            .module_name = "GHC.Base",
            .source = "",
            .file_id = 3,
            .source_path = getGhcBasePath(),
            .display_path = "/some/other/display/path.hs",
        },
        .{
            .module_name = "Prelude",
            .source = "",
            .file_id = 4,
            .display_path = "/tmp/user/Prelude.hs",
        },
        .{
            .module_name = "Foo",
            .source = "",
            .file_id = 5,
            .display_path = "/tmp/user/Foo.hs",
        },
    };

    const prim = bootPackageForSourceModule(&modules, "RHC.Prim") orelse
        return error.TestUnexpectedResult;
    try testing.expectEqualStrings("rhc-prim", prim.name);

    const maybe_pkg = bootPackageForSourceModule(&modules, "Data.Maybe") orelse
        return error.TestUnexpectedResult;
    try testing.expectEqualStrings("base", maybe_pkg.name);

    const ghc_base = bootPackageForSourceModule(&modules, "GHC.Base") orelse
        return error.TestUnexpectedResult;
    try testing.expectEqualStrings("rhc-internal", ghc_base.name);

    // A user file shadowing a boot module name must not get package placement.
    try testing.expect(bootPackageForSourceModule(&modules, "Prelude") == null);
    try testing.expect(bootPackageForSourceModule(&modules, "Foo") == null);
}

/// Lexical scan of `source` for the first `module Foo.Bar` declaration.
/// Returns a borrowed sub-slice of `source` containing the dotted name, or
/// null if no module header is present (top-level `Main` style file).
///
/// Skips `--` line comments and `{- … -}` block comments before each
/// non-whitespace token, mirroring the lexer's prefix scanner.  Does not
/// validate that the identifier is well-formed beyond the first-character
/// class; the downstream parser will diagnose any malformed header.
fn extractSourceModuleName(source: []const u8) ?[]const u8 {
    var i: usize = 0;
    while (i < source.len) {
        // Skip whitespace.
        while (i < source.len and (source[i] == ' ' or source[i] == '\t' or source[i] == '\n' or source[i] == '\r')) i += 1;
        if (i >= source.len) return null;

        // Skip `-- …` line comments.
        if (i + 1 < source.len and source[i] == '-' and source[i + 1] == '-') {
            while (i < source.len and source[i] != '\n') i += 1;
            continue;
        }
        // Skip `{- … -}` block comments (no nesting — Haskell allows
        // nesting but for the header scan we don't bother).
        if (i + 1 < source.len and source[i] == '{' and source[i + 1] == '-') {
            i += 2;
            while (i + 1 < source.len and !(source[i] == '-' and source[i + 1] == '}')) i += 1;
            if (i + 1 < source.len) i += 2;
            continue;
        }
        // Skip `{-# … #-}` pragmas — caught by the block-comment branch above.
        break;
    }

    // Expect literal "module" followed by whitespace.
    const kw = "module";
    if (i + kw.len > source.len) return null;
    if (!std.mem.eql(u8, source[i .. i + kw.len], kw)) return null;
    i += kw.len;
    if (i >= source.len) return null;
    if (!(source[i] == ' ' or source[i] == '\t' or source[i] == '\n' or source[i] == '\r')) return null;
    while (i < source.len and (source[i] == ' ' or source[i] == '\t' or source[i] == '\n' or source[i] == '\r')) i += 1;

    // Read dotted identifier: start with [A-Z], continue with [A-Za-z0-9_'.].
    if (i >= source.len or !std.ascii.isUpper(source[i])) return null;
    const start = i;
    while (i < source.len) : (i += 1) {
        const c = source[i];
        if (std.ascii.isAlphanumeric(c) or c == '_' or c == '\'' or c == '.') continue;
        break;
    }
    if (i == start) return null;
    return source[start..i];
}

fn readSourceFile(allocator: std.mem.Allocator, io: Io, path: []const u8) ![]u8 {
    const file = try Dir.openFile(.cwd(), io, path, .{});
    defer file.close(io);

    var read_buf: [8192]u8 = undefined;
    var rdr = file.reader(io, &read_buf);
    return try rdr.interface.allocRemaining(allocator, .limited(10 * 1024 * 1024));
}

fn printVersion(io: Io) !void {
    var stdout_buf: [4096]u8 = undefined;
    var stdout_fw: File.Writer = .init(.stdout(), io, &stdout_buf);
    const stdout = &stdout_fw.interface;
    try stdout.print("rhc {s}\n", .{VERSION});
    try stdout.flush();
}

fn writeStderr(io: Io, msg: []const u8) !void {
    var stderr_buf: [4096]u8 = undefined;
    var stderr_fw: File.Writer = .init(.stderr(), io, &stderr_buf);
    const stderr = &stderr_fw.interface;
    try stderr.writeAll(msg);
    try stderr.flush();
}

test "simple test" {
    const gpa = std.testing.allocator;
    var list: std.ArrayList(i32) = .empty;
    defer list.deinit(gpa);
    try list.append(gpa, 42);
    try std.testing.expectEqual(@as(i32, 42), list.pop());
}

test "shouldUseGhcCompatDriver routes GHC invocations and preserves clap paths" {
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"build"}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"parse"}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"--help"}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"-h"}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"--version"}));
    try std.testing.expect(!shouldUseGhcCompatDriver(&.{"-v"}));
    try std.testing.expect(shouldUseGhcCompatDriver(&.{"--numeric-version"}));
    try std.testing.expect(shouldUseGhcCompatDriver(&.{"--make"}));
    try std.testing.expect(shouldUseGhcCompatDriver(&.{"-package-env=-"}));
    try std.testing.expect(shouldUseGhcCompatDriver(&.{ "-v", "--make", "Main.hs" }));
    try std.testing.expect(shouldUseGhcCompatDriver(&.{ "-v0", "--make", "Main.hs" }));
}
