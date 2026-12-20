# Changelog

ShakeITS is a research preview: expect breaking changes between minor versions.

## Unreleased

## 0.7.0

- **Recheck earlier proofs involving block-local names.** A declaration
  inside a block, switch arm or loop could incorrectly affect a later
  read of the same name. Locals and array ownership now expire on scope
  exit, including loop exits and updates.
- In typed bodies, the compiler identifies each variable's declaration.
  ShakeITS checks both ends of the reference and the original initializer
  before using a primitive module constant. In [fees.sts](examples/typed/fees.sts)
  the inner fee is 7 and the outer fee is 3. Expecting 14 instead of 10
  now produces a counterexample. Verified calls assume the module has
  finished initializing.
- Run `shakeits check --project tsconfig.json` to verify TypeScript and
  checked JavaScript roots. Pass explicit paths to check selected files
  together, including native files that import types from each other.
- The editor checks unsaved buffers in the same project together. The MCP
  check and Lean tools accept additional project `buffers`. Diagnostics
  track the affected source even when only one file was selected.
- Project errors in the implementation, predicates or module lowering
  block proof work and Lean/SMT exports for the selection. See the
  [project examples and limits](docs/typed-frontend.md).

## 0.6.0

- `check --typed` and `check --project tsconfig.json` use a pinned TypeScript
  compiler to check the implementation, imports and contracts before proof.
  Supported types include imported records, arrays of records, tagged unions
  and optional values. The compiler supplies function signatures, class
  members and local annotations, including JSDoc. The CLI, Lean commands,
  editor and MCP use the same typed front end.
- The npm launcher downloads the matching compiler when explicitly requested
  and checks it against the digest shipped in the package. Ordinary checks
  still need only the core download.
- Named top-level `const` arrows can have contracts. Unsupported contract
  targets now produce diagnostics. A postcondition can follow a JSDoc
  parameter or return tag on the same line. Inferred return types work even when a
  parameter shadows the function name.
- Recheck earlier proofs. Class invariants now use their own scope, constructor
  fields are evaluated in order and conditional unions match fields by name.
  Shadowed built-ins, generic aliases and quantifier variables can no longer
  change the meaning of a proof. Strict mode also flags unchecked class fields
  and definite assignment assertions.
- `null` and `undefined` remain distinct in strict comparisons, nullish
  coalescing, optional chains and Lean export. String literal types preserve
  individual UTF-16 code units, including unpaired surrogates.
- Lean and SMT exports keep case-only name differences separate on Windows.
  Lean can find numbered proof files beyond the ninth occurrence.
- CI checks the standalone examples with the pinned compiler and Z3.
  The Lean workflow generates and rechecks 12 proofs with Mathlib.

## 0.5.0

- Verification now fails when an opted-in function is skipped. CLI, JSON,
  editor and MCP diagnostics distinguish skips from refuted obligations.
- Native annotations follow TypeScript token and expression spans across
  lines. Misplaced annotations block builds and context edits. A standalone
  function-level `@decreases` opts the function in.
- Contract type checking validates boolean predicates in TypeScript and
  JavaScript, including class invariants and loops. Errors point to the
  original UTF-16 source positions.
- `shakeits lean prove` and `shakeits_lean_prove` try tactics on untouched
  placeholders and only save checked proofs. The Lean exporter now models
  a subset of UTF-16 string operations, including split offsets.
- Termination checks follow calls inside array literals and constructors.
  Typed aliases and nullish coalescing preserve array identity. Helpers at
  reference boundaries must opt in. Circular contract expansion is rejected.
- In `--float` mode, rounding and the sign of zero are preserved in index
  arithmetic and termination checks. Proofs requiring exact counters now
  include range obligations.
- The npm package pins the five release digests and installs atomically.
  The platform installers and `shakeits update` verify every requested archive
  before replacing binaries. Releases use Z3 5.5.0. Building from source
  requires Rust 1.97 or newer.
- Contracts on class methods, instance and static (DESIGN A29): `this.field`
  in contracts (fields typed by the class's declared properties), params and
  `result`; an optional class-level `@invariant`, assumed on entry and checked
  on exit of every instance method and at the end of the constructor. Calls
  between methods, field assignment, `extends`, generics, accessors and private
  fields are rejected with an error.
- `xs.slice(a, b?)` on arrays and `s.split(sep)` / `s.split()` on strings, with
  integer indices, clamping, negative offsets and UTF-16 separators (`"".split(",")` evaluates
  to `[""]` and `"".split("")` to `[]`). Both return fresh arrays usable with `.length`,
  indexing and `forall` in contracts (DESIGN A28). `split` with a limit or a
  regular expression is rejected.

## 0.4.0

- Recursive and mutually recursive functions can prove termination with a
  function-level `@decreases` measure (DESIGN A25).
- Optional values (`T | undefined`, `T | null`, `x?: T`, `??`, `?.`),
  string/integer literal unions and discriminated unions of objects, with
  narrowing by `if`, `switch`, `typeof` and `@requires` (DESIGN A26).
- More string methods with JS semantics (DESIGN A27): negative `slice`,
  `substring`, `at`, `lastIndexOf`, `repeat`, `padStart`/`padEnd`, `trim*`,
  ASCII `toUpperCase`/`toLowerCase` (`isAscii`), `replace`, `replaceAll`, and
  integer `String(n)` / `${n}`.
- A contract with a string literal containing brackets no longer makes the
  function silently disappear; a malformed contract is now an error.
- CI tests with Z3 5.5 (older solvers answer "unknown" on some string goals).

## 0.3.0

- `shakeits lsp`: Language Server with diagnostics, counterexamples,
  `@context` stamping and "N proved" code lenses; editor snippets and a
  VS Code client skeleton in `editors/vscode/`.
- Arrays of `boolean`, `string` and objects; mutation of locally created
  arrays (`xs[i] = v`, `push`, `pop`) with aliasing rejected (DESIGN A22).
- `break` / `continue`, `%`, `Math.abs/min/max/floor/ceil/trunc` (DESIGN A23).
- Termination: `@decreases` on loops, `--require-termination` (DESIGN A24).
- `shakeits context --fill` and `build --fill-context`: fill stale `@context`
  blocks with any model command (`[context] command = "claude -p"`).
- `shakeits-tsc` helper shipped as an optional release asset;
  `shakeits update --with-tsc`, `SHAKEITS_WITH_TSC=1` in the installers.

## 0.2.0

- `--float`: opt-in IEEE 754 double mode (`NaN`, `Infinity`, `-0`, rounding),
  with `Number.isNaN` / `Number.isFinite` in contracts (DESIGN A20).
- `shakeits lean check` and `check --lean-proofs`: exported Lean 4 proofs are
  checked back (statement unchanged, no `sorry`/axioms, `lake` build).
- `--typecheck-contracts`: contracts are type-checked as TypeScript through the
  optional `shakeits-tsc` helper built on tsc-rs (see `docs/tsc-rs.md`).
- Research-preview notice everywhere; the Portuguese README now matches the
  English one.

## 0.1.0

- Contracts (`@requires`, `@ensures`, `@invariant`, `@context`) in `.sts`,
  `.ts` (JSDoc) and `.js`, proved with Z3: numbers, booleans, `number[]`,
  strings and immutable objects; loops, `forall`/`exists`/`implies`.
- `--strict`, `--emit-lean`, `--json`, `shakeits init|doctor|update|build|context`,
  MCP server, agent skill, installers and npm launcher.
