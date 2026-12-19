# Evaluating tsc-rs as the front end

Status: feasibility spike (research preview). This answers the open question
"Fork tsc-rs or tsrs for the front end?" in [DESIGN.md](DESIGN.md) and README
roadmap item 1. Nothing here changes how ShakeITS verifies code: the default
workspace still parses with oxc.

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

## Recommendation

**Stay on oxc for parsing and verification, and use option A for type
checking.** Concretely:

1. Keep `--typecheck-contracts` as an experimental flag; it gives the most
   valuable part of "contracts are type-checked like any expression" for a
   few hundred lines of code and no fork.
2. Do not fork tsc-rs yet. The parts we would need (a contract node in the
   parser, `result` binding in the checker) are small, but the maintenance
   cost of carrying a patch set against a fast-moving 862k-line port is not,
   and nothing in the verifier needs checker output today.
3. Revisit a fork only if one of these becomes true: we need types from the
   checker inside the verifier (for example to prove things about generics or
   narrowing instead of requiring annotations), or users ask for editor
   support strong enough that a proper LSP is worth owning.

## Next steps

1. ~~Make the helper easy to get.~~ Done: the release workflow builds
   `shakeits-tsc` in separate, best-effort jobs (Linux x64/arm64 musl, macOS
   arm64/x64, Windows x64) and uploads `shakeits-tsc-<target>.tar.gz` (`.zip` on
   Windows) plus `.sha256` to the release; a failure there does not block the
   release. `shakeits update --with-tsc` (or `SHAKEITS_WITH_TSC=1` for
   `install.sh` / `install.ps1`) puts it next to `shakeits`, and `shakeits doctor`
   reports whether it is found. Stripped and with LTO it is 29.8 MB (was 42 MB).
   Open: build it on a schedule against upstream to notice breakage early.
2. Resolve imported types using the project's module resolution settings.
3. Measure latency for repeated checks from the editor before considering a
   persistent TypeScript language service.
4. Ask upstream (pingdotgg/ts-rust) whether a stable embedding API and
   relaxed dependency pins are planned; both would turn option B into a
   realistic path.
5. Track upstream: re-run the spike when tsc-rs reaches 1.0 or when TypeScript
   gets a native contracts/assertions proposal.

## Risks

- tsc-rs is young, machine-written (its README says its author has not read
  the code) and moves with TypeScript 7 dev builds; behaviour and flags can
  change under us. The subprocess boundary and the `SHAKEITS_TSC` escape
  hatch limit the blast radius.
- A 42 MB binary and a 2.5 minute cold build for one feature. Mitigated by
  keeping it optional and out of the default workspace and CI.
- Exact dependency pins make any in-process integration with other crates
  fragile.
- The checker may report errors in synthetic code for reasons that have
  nothing to do with the clause (shadowed names, `noImplicitAny` in lambdas
  passed to `forall`). The ambient declarations handle the known cases.
