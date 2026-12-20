# Verify with the TypeScript compiler

The optional `--typed` mode uses two in-memory compiler runs. The first
checks your implementation and its imports and supplies types for the proof.
The second checks the contract expressions in the same module. Only a
successful check of both inputs lets ShakeITS generate proof obligations.

## Try it

Install the matching `shakeits-tsc` with `shakeits update --with-tsc`. With a
source checkout, you can also build the helper below and set `SHAKEITS_TSC`
to its absolute path. A stock `tsc` works for `--typecheck-contracts` alone.

```sh
shakeits check --typed examples/typed/measure.sts
shakeits check --project examples/typed/tsconfig.json examples/typed/measure.sts
```

In the [example](../examples/typed/measure.sts), `Readings` is a type alias
declared in [another module](../examples/typed/units.ts). The compiler
resolves it to `readonly number[]` and infers a numeric return type. Change
`samples[0]` in the function body to `samples[1]`. The type still checks,
but Z3 finds that the precondition permits an array of length one.

Use the same options with `shakeits lean check` and `shakeits lean prove`
when regenerating statements for exported proofs. In `shakeits.toml`, choose
`typed = true` for standalone files or select a project as follows.

```toml
[check]
project = "tsconfig.json"
```

The config path is relative to `shakeits.toml`. On the command line, paths
are relative to the working directory. The editor uses the file's nearest
ShakeITS config. The MCP tools `shakeits_check`, `shakeits_lean_check` and
`shakeits_lean_prove` accept `typed` and `project`. When sending unsaved
`source`, include its `path` to anchor imports. A project requires a path.
Only one buffer per request is replaced. Dependencies come from disk.

## Boundaries

* TypeScript checks the whole selected program. ShakeITS verifies functions
  that opt in within the requested file. Imported types work, but imported
  function bodies and their contracts do not become proof assumptions.
* The proof engine uses compiler signatures for named top-level functions
  and single `const` arrows. It also understands explicit local annotations
  for the existing proof subset. Class methods still need explicit types.
  Destructuring, rest and default parameter values are unsupported.
* Keep the project's own TypeScript checks. The helper has a pinned compiler
  version, checks a single strict project and uses the virtual name
  `file.sts.ts` for `file.sts`. Its configured root files must include this
  name. Project references and incremental builds are unsupported.
* TypeScript strictness and ShakeITS `--strict` check different things.
  Combine them to catch additional trust assumptions such as casts.
  Type checking alone does not prove contracts or array bounds.

## Compiler interface

`shakeits-tsc --shakeits-facts` reads signatures from the compiler after
parsing, binding and checking. The syntax crate uses oxc to recognize
native contracts and lower the supported subset to the verifier's IR.

The [tsc-rs investigation](tsc-rs.md) explains why this helper has its own
Cargo workspace. The pinned compiler exposes internal Rust APIs that can
change on upgrade. Keep the integration tests in the helper workspace.

```sh
git submodule update --init --depth 1 third_party/tsc-rs
cargo build --locked --manifest-path crates/shakeits_tscheck/Cargo.toml
cargo test --locked --manifest-path crates/shakeits_tscheck/Cargo.toml
cargo build --locked -p shakeits_cli -p shakeits_mcp
node --test scripts/check-typed.mjs scripts/check-typed-editors.mjs
cd crates/shakeits_tscheck/target/debug
printf 'function f(x: number) { return x; }\n' | ./shakeits-tsc --shakeits-facts --stdin f.ts
```

## Inputs

| Invocation after `shakeits-tsc` | Compiler input |
| --- | --- |
| `--shakeits-facts FILE.ts` | One file and its imports. Ignores nearby configs, uses strict ES2022, ES2022 and DOM libraries (including `console.assert`), skips declaration-file checking and uses an empty ambient types list. |
| `--shakeits-facts --stdin FILE.ts` | Same settings with the exact UTF-8 text on stdin replacing one path in memory. The path can be new. Its directory anchors relative imports. |
| `--shakeits-facts --project tsconfig.json` | A single strict project with its own libraries, root files and module resolution, including `paths`. |
| `--shakeits-facts --project tsconfig.json --stdin FILE.ts` | Same project with one unsaved UTF-8 buffer. The root files selected by the configuration must include its path. |

Explicit files accept `.ts`, `.mts`, `.cts`, `.js`, `.mjs` and `.cjs`.
Standalone JavaScript inputs enable `allowJs` and `checkJs`. Projects retain
their JavaScript settings. For a native `.sts` buffer,
blank its annotations with the syntax crate and send the resulting text to
`--stdin path/to/file.sts.ts`. Keep every byte offset and line ending aligned.
Ordinary invocation without `--shakeits-facts` keeps tsc's text diagnostics
and exit codes.

Project mode reads the named configuration explicitly. A virtual path
such as `src/example.sts.ts` can match an `include` glob in an existing
directory. The helper never appends the buffer to the root list. An
excluded file reached through an import is still ineligible as the requested
target. A project error in any file, including an unused local or parameter
when those checks are enabled, prevents returning facts for the whole query.

Each query creates one compiler program per process. A read-only filesystem
overlay is shared across parser workers. Compiler hooks reject project
references, incremental builds, plugins, content mappers, disabled strict
checks and `noCheck`. Unchecked project sources and TypeScript error
suppression directives also prevent a successful query. Facts mode accepts
no extra compiler flags and forces `noEmit`.

## JSON protocol v1

For the sample above, the response looks like this with an illustrative
absolute path.

```json
{
  "version": 1,
  "files": [{
    "path": "/example/f.ts",
    "byteLength": 36,
    "fnv1a64": "6364acd54e3ff07c",
    "functions": [{
      "name": "f", "start": 9, "end": 10,
      "parameters": [{"name": "x", "start": 11, "end": 12, "ty": "number"}],
      "returnType": "number"
    }]
  }],
  "diagnostics": []
}
```

* `start` and `end` delimit an identifier token using zero-based UTF-8 byte
  offsets, inclusive start and exclusive end. A leading UTF-8 BOM and CRLF
  both count toward these offsets. The compiler supplies the decoded name.
* Select the file by absolute path. Local imports can precede it. Before
  matching a function and its parameters by names and positions, check the
  length and the 16 lowercase hex digits of 64-bit FNV-1a over the exact
  input bytes. This detects accidental stale data. For `.sts` use the
  preprocessed bytes. Do not reuse a response across edits to dependencies.
* `ty` and `returnType` come from checker type identities. The vocabulary
  covers `number`, `string`, `boolean`, `void`, and mutable or readonly arrays
  of the three primitives, for example `string[]` or `readonly number[]`.
  A JSON `null` means the type is unsupported. Never assign a default type.
  This includes `any`, `unknown`, literal types, tuples, object types and
  unions outside the vocabulary. Optional and rest parameters report
  `null`. Defaulted parameters can have a concrete inferred type. A consumer
  must check the semantics of the initializer separately.
* Records cover named top-level function implementations and single
  top-level `const` arrow bindings with identifier parameters. For
  `export const f = (x: Count) => x`, the name span covers `f` and the
  compiler resolves the arrow's parameters and return type. Classes,
  function expressions, mutable or multiple bindings, destructured parameters
  and nested functions are outside this interface. Declaration files, JSON modules and
  external library sources are excluded from the output.
* A diagnostic carries `path`, `start`, `end`, `code` and `message`. Positions
  follow the same byte convention. When a source location is available,
  `line` and `column` are one-based, counting columns in UTF-16 code units
  from the start of the line. These coordinates come from the compiler's
  buffer for that file, including imports. A global diagnostic can have a
  null path and a missing location has null offsets. Numeric code 2322
  denotes TS2322. Code 0 identifies a helper restriction.

| Exit | Consumer action |
| --- | --- |
| 0 | Validate protocol version, empty diagnostics and source match before using facts. |
| 1 | Display the JSON diagnostics. The files array is empty. |
| 2 | Report an invalid invocation or unreadable stdin. |
| 70 | Treat the compiler or worker failure as an internal error. |

Reject malformed responses, unsupported versions and missing matches. A
successful signature query alone establishes neither contract validity nor
support for a function body in the verifier.
