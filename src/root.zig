//! Rusholme - A toy Haskell compiler in Zig.
//!
//! This is the root module that exports all public APIs.

// Diagnostics
pub const diagnostics = struct {
    pub const span = @import("diagnostics/span.zig");
    pub const diagnostic = @import("diagnostics/diagnostic.zig");
    pub const terminal = @import("diagnostics/terminal.zig");
    pub const json = @import("diagnostics/json.zig");
};

// CLI helpers (rendering only; not part of the compiler pipeline)
pub const cli = struct {
    pub const color = @import("cli/color.zig");
    pub const highlight = @import("cli/highlight.zig");
    pub const ghc_compat = @import("cli/ghc_compat.zig");
};

// Frontend
pub const frontend = struct {
    pub const lexer = @import("frontend/lexer.zig");
    pub const parser = @import("frontend/parser.zig");
    pub const layout = @import("frontend/layout.zig");
    pub const unicode = @import("frontend/unicode.zig");
    pub const ast = @import("frontend/ast.zig");
    pub const pretty = @import("frontend/pretty.zig");
};

// Naming
pub const naming = struct {
    pub const unique = @import("naming/unique.zig");
};

// Renamer
pub const renamer = struct {
    pub const renamer = @import("renamer/renamer.zig");
};

// Deriving pass (runs between parser and renamer)
pub const deriving = struct {
    pub const deriving = @import("deriving/deriving.zig");
    pub const shape = @import("deriving/shape.zig");
    pub const builder = @import("deriving/builder.zig");
    pub const eq = @import("deriving/eq.zig");
    pub const ord = @import("deriving/ord.zig");
    pub const show = @import("deriving/show.zig");
    pub const bounded = @import("deriving/bounded.zig");
    pub const enum_class = @import("deriving/enum_class.zig");
};

// Type checking
pub const typechecker = @import("typechecker.zig");

pub const tc = struct {
    pub const htype = @import("typechecker/htype.zig");
    pub const unify = @import("typechecker/unify.zig");
    pub const env = @import("typechecker/env.zig");
    pub const solver = @import("typechecker/solver.zig");
    pub const infer = @import("typechecker/infer.zig");
    pub const class_env = @import("typechecker/class_env.zig");
    pub const decl_groups = @import("typechecker/decl_groups.zig");
};

// IR representations
pub const core = struct {
    pub const ast = @import("core/ast.zig");
    pub const pretty = @import("core/pretty.zig");
    pub const desugar = @import("core/desugar.zig");
    pub const lint = @import("core/lint.zig");
    pub const lift = @import("core/lift.zig");
    pub const specialise = @import("core/specialise.zig");
    pub const demand = @import("core/demand.zig");
    pub const match_check = @import("core/match_check.zig");
    pub const simplify = @import("core/simplify.zig");
    pub const seq_identity = @import("core/seq.zig");
};

pub const grin = struct {
    pub const ast = @import("grin/ast.zig");
    pub const pretty = @import("grin/pretty.zig");
    pub const primop = @import("grin/primop.zig");
    pub const translate = @import("grin/translate.zig");
    pub const evaluator = @import("grin/evaluator.zig");
};

// Module system
pub const modules = struct {
    pub const mod_iface = @import("modules/mod_iface.zig");
    pub const module_graph = @import("modules/module_graph.zig");
    pub const import_filter = @import("modules/import_filter.zig");
    pub const compile_env = @import("modules/compile_env.zig");
};

// Package system
pub const packages = struct {
    pub const boot_packages = @import("packages/boot_packages.zig");
    pub const descriptor = @import("packages/descriptor.zig");
    pub const store = @import("packages/store.zig");
    pub const pkg_cmd = @import("packages/pkg_cmd.zig");
    pub const ghc_pkg = @import("packages/ghc_pkg.zig");
    pub const package_db = @import("packages/package_db.zig");
};

// Backend
pub const backend = @import("backend.zig");

// REPL
pub const repl = struct {
    const builtin = @import("builtin");

    pub const pipeline = @import("repl/pipeline.zig");
    pub const session = @import("repl/session.zig");
    pub const engine = @import("repl/engine.zig");
    pub const protocol = @import("repl/protocol.zig");
    // JIT engine requires LLVM — only available on native targets.
    pub const jit_engine = if (builtin.target.os.tag != .wasi) @import("repl/jit_engine.zig") else struct {};
    pub const cli = @import("repl/cli.zig");
    pub const server = @import("repl/server.zig");
};

// Runtime
pub const runtime = @import("runtime/mod.zig");

// Re-export commonly used types
pub const SourceSpan = diagnostics.span.SourceSpan;
pub const SourcePos = diagnostics.span.SourcePos;
pub const FileId = diagnostics.span.FileId;
pub const Diagnostic = diagnostics.diagnostic.Diagnostic;
pub const DiagnosticCode = diagnostics.diagnostic.DiagnosticCode;
pub const Severity = diagnostics.diagnostic.Severity;
pub const Name = naming.unique.Name;
pub const Unique = naming.unique.Unique;
pub const UniqueSupply = naming.unique.UniqueSupply;

// ── Test discovery ─────────────────────────────────────────────────────
// Zig's test runner only discovers test blocks in transitively-referenced
// files. Imports inside struct wrappers above are not automatically
// traversed for tests. This block ensures all submodule tests are found.
test {
    const testing = @import("std").testing;
    // Top-level re-exports and direct imports
    testing.refAllDecls(@This());
    // Nested struct modules need explicit referencing
    testing.refAllDecls(diagnostics);
    testing.refAllDecls(cli);
    testing.refAllDecls(frontend);
    testing.refAllDecls(naming);
    testing.refAllDecls(renamer);
    testing.refAllDecls(core);
    testing.refAllDecls(grin);
    testing.refAllDecls(backend);
    testing.refAllDecls(tc);
    testing.refAllDecls(runtime);
    testing.refAllDecls(modules);
    testing.refAllDecls(repl);
    testing.refAllDecls(packages);
}
