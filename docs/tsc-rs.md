# Integrating tsc-rs

ShakeITS uses the pinned tsc-rs parser, binder and checker for the optional
[typed front end](typed-frontend.md). The default build still uses oxc
alone. Both modes lower contracts and supported bodies to the same proof IR.

## Which mode to use

| Command | What the compiler sees | Types used for verification |
| --- | --- | --- |
| `check` | No compiler process | Local TypeScript annotations and JSDoc |
| `check --typecheck-contracts` | An isolated temporary copy with predicate checks | Local annotations and JSDoc |
| `check --typed` | The original module with imports, then a predicate overlay | Checked signatures, local types, value references and bodies |
| `check --project tsconfig.json` | One strict project with aliases and all selected roots in memory | Same as `--typed` |

A successful type check leaves proof obligations for Z3 or Lean. For
example, TypeScript accepts an out-of-range array access in many projects.
ShakeITS still asks for evidence that the index is in bounds.


## What tsc-rs is

[tsc-rs / ts-rust](https://github.com/pingdotgg/ts-rust) (v0.8.0, vendored as
`third_party/tsc-rs`) is a machine-written Rust port of the Go TypeScript
compiler (typescript-go, now `microsoft/TypeScript` `tsc/`), pinned to a
TypeScript 7.1.0-dev commit. It aims at byte-equal `tsc` output.

| Fact | Value |
| --- | --- |
| Licence | MIT (T3 Tools) plus Apache-2.0 for the ported Go code (`license = "MIT AND Apache-2.0"`); compatible with our Apache-2.0 |
| Edition / toolchain | edition 2024, builds with current stable (1.97 here); no `rust-version` or toolchain file |
| Size | about 862k lines of Rust in `crates/` (scanner, parser ~17k, binder ~7k, checker ~123k, language service ~67k, LSP ~67k, emitter, `tsc` command line) |
| Crate layout | Not a set of small libraries. `ts_goport` is one big crate with three split-off parts (`goport_core`: everything below the language service, `goport_lsproto`, `goport_util`). Parser, binder and checker are modules of `goport_core` (`ts_goport::frontend`, `::binder`, `::checker`), not crates |
| Public API | It is a port: the API is Go's internal API (`ts_goport::execute::execute_tsc::command_line`, `ts_goport::api`, `ts_goport::ls`), with Go-style names, a process-global "program" (`core::set_prog`), "unported" stubs that panic or are reported on stderr, and `#![allow(dead_code, ...)]` at the crate root. There is no documented embedding API; the wasm crate embeds it by calling the `tsc` command line with an in-memory file system |
| LSP | Yes: `tsc-rs --lsp` (port of `internal/lsp` and `internal/ls`). It is a stock TypeScript LSP; contracts would need to be added to the parser/checker for it to understand them |
| Dependencies | 44 crates in the tree, every one pinned with `=` (`smallvec = "=1.15.1"`, `bumpalo = "=3.20.3"`, ...) |
| Stability | Pre-1.0, a new pin of upstream TypeScript every few weeks, "100% compatibility on real projects" is the claim but unported paths exist. Treat the internals as unstable |

## What I measured

Linux x86-64, 4 cores, rust 1.97, `cargo build --release`, no jemalloc
(`--no-default-features`).

| | |
| --- | --- |
| Cold build of `ts_goport` + all its bins | 2 min 38 s wall, 8.6 min CPU |
| Cold build of only our `shakeits-tsc` helper | the same (the helper links the whole crate) |
| `shakeits-tsc` binary, release, stripped (`strip`, `lto`, `codegen-units = 1`, the profile in `crates/shakeits_tscheck/Cargo.toml`) | 29.8 MB (28.4 MiB), 10.4 MB as `.tar.gz`; cold build with LTO 5 min 4 s |
| `shakeits-tsc` binary, release, unstripped, no LTO | 42 MB (the `goport` bin is 59 MB; lib `.d.ts` files are embedded) |
| `target/` after building | 849 MB |
| Type-checking one small file | about 0.08 s, including the TypeScript lib `.d.ts` files |
| Default ShakeITS build (oxc) for comparison | about 15 s cold for the parser crate (debug) |

## Checking contracts

`shakeits check --typecheck-contracts FILE` asks a TypeScript compiler whether
each `@requires`, `@ensures` and class or loop `@invariant` expression is assignable to
`boolean`. For example, `@requires xs.length` fails because it is numeric.
Use `@requires xs.length > 0` to express a nonempty array.

The checker also understands named functions exported by default, top-level
variables initialized with an arrow or function expression, and identifier-named
class methods, constructors and function fields. A well-typed clause can still be false.
Only the separate verification pass generates proof obligations, and only
for functions in its supported subset.

```
$ shakeits check --typecheck-contracts examples/typo_contract.ts
  ✗ examples/typo_contract.ts:6:17: @requires of pick: TS2551: Property 'lenght'
    does not exist on type 'number[]'. Did you mean 'length'? (in `xs.lenght > 0`)
```

Set `typecheck_contracts = true` under `[check]` in `shakeits.toml` for the CLI
and `shakeits lsp`. The CLI and JSON use one-based lines and UTF-16 columns.
Editor diagnostics use zero-based UTF-16 positions. Missing or broken checkers
produce an error in the editor and exit status 2 on the CLI.

### How it works

1. Oxc finds the clauses in each file. The type checker gets a temporary
   copy. Native `.sts` annotations are blanked, and JavaScript files stay
   JavaScript so `--allowJs --checkJs` can read their JSDoc.
2. ShakeITS inserts uncalled arrows at function entry or in a loop test,
   preserving the types of parameters, generic variables, `this` and loop
   counters. In the temporary checks, a precondition acts as a TypeScript
   assertion for later clauses. Each postcondition binds `result` in its own
   scope using the return annotation, `ReturnType`, or the constructed instance
   type. Each class invariant is checked once in its own instance scope,
   away from constructor parameters and method locals. The copy also supplies
   signatures for `forall`, `exists`, `implies` and `isAscii`.
3. ShakeITS runs `$SHAKEITS_TSC` if set, or looks for `shakeits-tsc` beside
   the CLI and on PATH. A command such as `tsc` should accept standard
   TypeScript flags and print plain-text diagnostics. The compiler runs
   with `--strict --noEmit` and the ES2022 library.
4. The copy ends with a deliberately missing property on a number. ShakeITS
   requires the corresponding TS2339 diagnostic as evidence that the checker
   ran and checked the file. It hides that diagnostic, maps clause errors back
   to the original source, and reports errors in generated helpers or checker
   options. A no-op command or a file suppressed by `@ts-nocheck` fails this
   check. The temporary code never runs.

`scripts/check-examples.sh` runs the type-check examples when a checker
is available. `crates/shakeits_tscheck` builds the optional `shakeits-tsc`
wrapper around tsc-rs.

### Why a separate binary, not a library dependency

tsc-rs pins exact versions of its dependencies. Cargo cannot resolve it
together with oxc (`smallvec = "=1.15.1"` against oxc's `^1.15.2`), so
`shakeits_tscheck` cannot depend on `shakeits_syntax`, and the CLI cannot
depend on `ts_goport`, in one graph. The subprocess boundary also keeps a
42 MB checker out of the verifier and keeps `cargo build` working for
people who clone without `--recursive`: `third_party` and
`crates/shakeits_tscheck` are in the workspace `exclude` list, and the crate
declares its own `[workspace]`.

Build it (needs the submodule):

```sh
git submodule update --init third_party/tsc-rs
cargo build --release --manifest-path crates/shakeits_tscheck/Cargo.toml
cp crates/shakeits_tscheck/target/release/shakeits-tsc ~/.local/bin/   # or set SHAKEITS_TSC
```

### Limits

- Run the project's own `tsc` too. The copy is checked in an isolated
  directory without the project's tsconfig. Imported types may be unavailable.
  Diagnostics in the original implementation are outside this check.
- TypeScript permits `any` where a boolean is expected. Use ShakeITS
  `--strict` to catch explicit uses of `any` and other escape hatches.
- Nested closures, multiple bindings in a single variable declaration,
  computed properties and accessors are outside site discovery.
  Loop invariants are checked on `while` and `for` loops with a test expression.
  The verifier checks `@decreases` separately.
- The compiler can see additional names in the surrounding TypeScript
  scope. The verifier enforces its own rules on names, including entry
  values and references to local variables.

## Options

| Option | Contracts are real syntax | Type-checked | LSP | Cost / risk |
| --- | --- | --- | --- | --- |
| A. Stay on oxc, use tsc-rs (or `tsc`/`tsgo`) to type-check contracts | doc comments and the `.sts` pre-pass | yes | contract diagnostics in `shakeits lsp` | Low. Optional helper or compatible checker |
| B. Depend on tsc-rs as a library | no | yes | no | High. 862k-line pinned port with no stable API; the dependency pins conflict with oxc, so oxc would have to go too |
| C. Fork tsc-rs, add contract nodes to the scanner/parser/checker | yes | yes | yes, inherited | Highest. We would own a 17k-line parser inside an 862k-line machine-written port that rebases onto TypeScript every few weeks; verification then needs a new lowering from the Go-style AST (`ast`, `astdata`) instead of oxc's |
| D. Fork or extend oxc's parser for contracts | yes | no (still needs A) | no | Medium. Parser is small and Rust-native, but oxc has no checker |

## Current approach

The verifier now consumes compiler output across the process boundary.
We use tsc-rs as a library inside the optional helper and pin its source
revision. Its internal API gives access to actual checker identities and
identifier spans. Parsing diagnostic text or matching the printed spelling
of a type cannot distinguish a local alias from a built-in declaration.

For [module literals](typed-frontend.md#resolve-a-value-at-its-point-of-use),
tsc-rs identifies the declaration behind each reference. The verifier also
matches the nearest lexical binding in the oxc tree and decodes the original
initializer. This works even when the same identifier names two different
values in one function. Project checks use the same input buffers for all
requested modules. Contracts of imported functions remain outside the proof.

The release workflow builds `shakeits-tsc` separately for Linux x64/arm64
musl, macOS arm64/x64 and Windows x64. Each archive includes its licenses,
third-party notices and a matching SHA-256 sidecar. A missing build does
not block publication of the core verifier. Install it with `shakeits update
--with-tsc` or set `SHAKEITS_WITH_TSC=1` for the platform installers.
The npm launcher fetches the matching compiler for an explicit `--typed`
or `--project` request. To use the standalone `--typecheck-contracts` mode
with npm, run `shakeits doctor` with `SHAKEITS_WITH_TSC=1` once or point
`SHAKEITS_TSC` at a compatible checker.

## Comparing runtime syntax

Both parsers now produce a [common representation](../crates/shakeits_body/src/lib.rs)
of the runtime syntax in function bodies. In typed mode, a proof needs
agreement on statement structure, expression order, literal values and
token positions. The compiler reads the pristine input. Contract checks
in a separate overlay cannot provide any of these nodes.

The [compiler translation](../crates/shakeits_syntax/src/lower/checked.rs)
builds the proof IR directly from that sequence. It handles both expressions
and statements, including class constructors, loop steps and switch arms.
The existing oxc path translates its own tree independently. Only when
the resulting instructions agree does the verifier use the compiler
translation. The two paths share contract extraction, resolved types and
the binding checks. This keeps the ordinary parser useful as a reference
while compiler coverage evolves.

## Next steps

1. Verification across modules will need to bind calls to the exact
   declarations whose contracts were proved and invalidate stale dependencies.
2. Measure repeated checks in large editor projects. Each typed request
   currently creates a fresh program for each pass. Reusing a compiler
   service would require invalidation for every changed dependency.
3. Evaluate a stable embedding API or a parser fork when upstream dependency
   constraints and the cost of maintaining contract syntax are better understood.


## Risks

- tsc-rs is young, machine-written (its README says its author has not read
  the code) and moves with TypeScript 7 dev builds; behaviour and flags can
  change under us. The subprocess boundary and the `SHAKEITS_TSC` escape
  hatch limit the blast radius.
- The compiler adds significant binary size and build time. It has a
  separate workspace and a dedicated integration workflow for relevant PRs.
- Exact dependency pins make any in-process integration with other crates
  fragile.
- The checker may report errors in synthetic code for reasons that have
  nothing to do with the clause (shadowed names, `noImplicitAny` in lambdas
  passed to `forall`). The ambient declarations handle the known cases.
