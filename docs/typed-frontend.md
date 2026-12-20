# Verify with the TypeScript compiler

The optional `--typed` mode checks your implementation and imports before
it checks contract expressions in memory. The verifier gets both types
and function bodies from the original program. It translates the checked
body into proof instructions and compares them with an independent
translation by the ordinary parser. A disagreement blocks the proof.

## Try it

The npm launcher fetches the matching helper on an explicit `--typed` or
`--project` command. For an existing native installation, run
`shakeits update --with-tsc`. With a source checkout, you can also
build the helper below and set `SHAKEITS_TSC`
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

The [points example](../examples/typed/points.sts) uses imported records,
an array of records, a return type inferred from an object literal and a
tagged union. The [bounds class](../examples/typed/bounds.sts) uses a pair
of imported field types, a constructor, an instance invariant and inferred
method return types. Run both with the same project.

```sh
shakeits check --project examples/typed/tsconfig.json examples/typed/points.sts examples/typed/bounds.sts
```

In [`track.sts`](../examples/typed/track.sts), a local variable starts with
an empty array. Only the annotation `Point[]` gives the element type. The
compiler resolves the imported name and the proof engine checks each write
and the returned coordinates. A second function declares an optional local
before assigning it on one branch.

### Resolve a value at its point of use

In [fees.sts](../examples/typed/fees.sts), an inner block adds a fee of
7 to a subtotal. The final line adds the module's fee of 3. Run
`shakeits check --typed examples/typed/fees.sts` and then change the
expected 10 to 14. The counterexample is `premium = true`. Without the
compiler, the verifier cannot resolve the module value and reports a
skipped function.

The compiler binds each ordinary variable read or write to its declaration.
The verifier checks the source locations and lexical scope independently.
It can use an earlier top-level module `const` in a function body when
the initializer is a direct string, boolean or nonnegative safe integer
literal. That rule excludes imports, aliases, type assertions, ambient
declarations and global scripts. It does not substitute values into
contract text. As with other module-level assumptions, call verified
functions after module initialization. Calls during initialization,
including cycles, can encounter an uninitialized binding.

## Check a project

With no file arguments, the compiler selects the root implementations
from the configuration's `files`, `include` and `exclude` settings. This
includes checked JavaScript when enabled. Roots are processed in path order.
An imported dependency outside the root set contributes types and can
report errors. Its own contracts are outside the selected proof targets.

```sh
shakeits check --project examples/typed/tsconfig.json
```

This checks [translate.ts](../examples/typed/translate.ts) and its type
definitions in [units.ts](../examples/typed/units.ts). Two postconditions
prove that a horizontal translation changes only the x coordinate.

Pass explicit paths to limit the targets or include native `.sts` files.
They retain the order you supply. TypeScript sees `range.sts` as
`range.sts.ts` in memory, so [cap.sts](../examples/typed/cap.sts) can
import a type from [range.sts](../examples/typed/range.sts) using
`import type { Range } from "./range.sts"`. Supply both native files.

```sh
shakeits check --project examples/typed/tsconfig.json examples/typed/range.sts examples/typed/cap.sts
```

The two files produce three proved obligations. Replacing the final
return in `cap` with `return low;` violates the upper bound. No generated
TypeScript is written to disk. Every supplied path must match a project
root, even if it could also be reached through an import.

One program supplies the types of all selected files. The next pass checks
the predicates of all modules together, with one diagnostic probe per
instrumented file. Each global script with contracts needs a separate
predicate pass to keep helper declarations local to that check. Any source
or predicate diagnostic blocks proofs for the selected group.

Use the same options with `shakeits lean check` and `shakeits lean prove`
when regenerating statements for exported proofs. In `shakeits.toml`, choose
`typed = true` for standalone files or select a project as follows.

```toml
[check]
project = "tsconfig.json"
```

The config path is relative to `shakeits.toml`. On the command line, paths
are relative to the working directory.

### Unsaved editor and MCP inputs

The editor uses each file's nearest ShakeITS config. Open documents in
the same TypeScript project share their current text. Editing an imported
type triggers a new check of the group. Diagnostics from an older revision
are discarded. Closing a document restores the version on disk.

The MCP tools `shakeits_check`, `shakeits_lean_check` and `shakeits_lean_prove`
accept `typed` and `project`. For a project, supply the main file's `path`.
Add `source` to replace its contents and `buffers` for other unsaved files.
For example, these arguments check the saved `cap.sts` against an in-memory
definition of `Range`.

```json
{
  "project": "examples/typed/tsconfig.json",
  "path": "examples/typed/cap.sts",
  "buffers": [
    {
      "path": "examples/typed/range.sts",
      "source": "export type Range = { lo: number; hi: number };"
    }
  ]
}
```

Each additional buffer needs a distinct path selected by the project.
The compiler checks the supplied sources together. A type error in any
of them blocks verification. Only the main file produces proofs or Lean
exports. Other dependencies are read from disk.

## Boundaries

* TypeScript checks the whole selected program. ShakeITS verifies functions
  that opt in within the selected files. Importing a function never makes
  its contract a proof assumption in another module.
* The proof engine uses compiler signatures for named top-level functions,
  single `const` arrows and the fields, constructors and methods of simple
  named classes. An unsupported type cannot be replaced by a similar-looking
  type name or comment. Generic classes and heritage clauses are unsupported.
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
node --test scripts/check-typed*.mjs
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
| `--shakeits-facts --project tsconfig.json --buffers` | The same project with a nonempty JSON array of UTF-8 source buffers on stdin. Each entry has string properties `path` and `source`. Every path must be a distinct root. |

Explicit files accept `.ts`, `.mts`, `.cts`, `.js`, `.mjs` and `.cjs`.
Standalone JavaScript inputs enable `allowJs` and `checkJs`. Projects retain
their JavaScript settings. For a native `.sts` buffer,
blank its annotations with the syntax crate and send the resulting text to
`--stdin path/to/file.sts.ts`. Keep every byte offset and line ending aligned.
Ordinary invocation without `--shakeits-facts` keeps tsc's text diagnostics
and exit codes.

Project mode reads the named configuration explicitly. A virtual path
such as `src/example.sts.ts` can match an `include` glob even when the
directory exists only in memory. The helper respects the root list. An
excluded file reached through an import is still ineligible as the requested
target. A project error in any file, including an unused local or parameter
when those checks are enabled, prevents returning facts for the whole query.

Each query creates one compiler program per process. A read-only filesystem
overlay is shared across parser workers. Compiler hooks reject project
references, incremental builds, plugins, content mappers, disabled strict
checks and `noCheck`. Unchecked project sources and TypeScript error
suppression directives also prevent a successful query. Facts mode accepts
no extra compiler flags and forces `noEmit`.

## JSON protocol v2

Use a matching compiler helper. Version 2 adds runtime syntax for each
implementation and requires the reference list. An older helper produces
an explicit version error before verification begins. The ordinary
`--typecheck-contracts` mode still accepts a compatible standalone checker.

For the sample above, the response looks like this with an illustrative
absolute path.

```json
{
  "version": 2,
  "files": [{
    "path": "/example/f.ts",
    "byteLength": 36,
    "fnv1a64": "6364acd54e3ff07c",
    "functions": [{
      "name": "f", "start": 9, "end": 10,
      "parameters": [{"name": "x", "start": 11, "end": 12, "ty": "number"}],
      "returnType": "number",
      "body": {"Parsed": [
        {"at": 22, "op": {"Block": 1}},
        {"at": 24, "op": {"Return": true}},
        {"at": 31, "op": {"Name": ["x", 32]}}
      ]}
    }],
    "classes": [],
    "locals": [],
    "references": [{
      "name": "x", "start": 31, "end": 32,
      "declaration": {"name": "x", "start": 11, "end": 12}
    }]
  }],
  "diagnostics": []
}
```

* `start` and `end` delimit an identifier token using zero-based UTF-8 byte
  offsets, inclusive start and exclusive end. A leading UTF-8 BOM and CRLF
  both count toward these offsets. The compiler supplies the decoded name.
* Project file records also include `root` and `isModule` booleans.
  The compiler determines root membership and module scope. Files reached
  only through imports have `root: false`.
* Select the file by absolute path. Local imports can precede it. Before
  matching a function and its parameters by names and positions, check the
  length and the 16 lowercase hex digits of 64-bit FNV-1a over the exact
  input bytes. This detects accidental stale data. For `.sts` use the
  preprocessed bytes. Do not reuse a response across edits to dependencies.
* `ty` and `returnType` come from checker type identities. Simple values
  use `number`, `string`, `boolean`, `void` and mutable or readonly primitive
  arrays such as `string[]` or `readonly number[]`. For a complex type,
  the simple field is null and `shape` or `returnShape` contains the
  structure below. A missing structure and null simple type mean the type
  is unsupported. Never fill in a default. Defaulted parameters can have
  a checked type even though the verifier rejects the initializer.
* Records cover named top-level function implementations and single
  top-level `const` arrow bindings with identifier parameters. For
  `export const f = (x: Count) => x`, the name span covers `f` and the
  compiler resolves the arrow's parameters and return type. Function
  expressions, mutable or multiple bindings, destructured parameters and
  nested functions are outside this interface. Declaration files, JSON
  modules and external library sources are excluded from the output.
* Each file also has a `classes` array. Each class records its name and
  identifier span, `fields` in the parameter format and `methods` in the
  function format with an additional `static` flag. A constructor's span
  covers the `constructor` keyword. Its result is the object assembled by
  the verifier from the instance fields. The consumer checks each member's
  owner, spelling and span before using its type. An unsupported or absent
  signature on a verified method stops the check.
* The file's `locals` array records identifier bindings in supported
  function, arrow and method bodies in source order. Each entry uses the
  parameter format with an `annotated` boolean. Explicit TypeScript types
  and JavaScript `@type` declarations supply the declared type, including
  for an empty array or a variable initialized with just one union variant.
  For unannotated variables the verifier evaluates the initializer. It
  never assumes that a type narrowed at one use holds at all other uses.
  Use `let` and `const`. Destructuring and `var` are unsupported here.
* `references` records value uses in the original file. Each use carries
  `name`, `start`, `end` and a `declaration` with those same fields for
  a simple variable or parameter in this file. Other symbols have a null
  declaration. A reference may include a `constant` taken from an eligible
  module initializer, for example `{"number":3}`, `{"boolean":false}` or
  `{"string":[65,55357,56832]}` with UTF-16 code units. Positions from the
  predicate overlay never supply values for proofs.
* A function, arrow, method or constructor has a `body`. Its `Parsed`
  sequence lists each runtime operation before its children in source
  order. Each `at` marks the first token in UTF-8 bytes. Counts and flags
  distinguish branches, omitted values and argument lists. Numeric
  literals use the 64 bits of the JavaScript double as an unsigned integer.
  Decode them losslessly. Strings and template chunks use UTF-16 code units.
  See the [operation definitions](../crates/shakeits_body/src/lib.rs).
  The value `"Unsupported"` indicates an unrepresentable body or a tree
  deeper than 128 operations. It can never authorize a proof.
* The proof parser independently projects the original body into this
  format. Both the runtime sequences and their translations to proof
  instructions must agree. The compiler-derived instructions then go to
  the verifier. The comparison covers parentheses around optional chains,
  assignment order, loop updates, signed zero and diagnostic lines.
  Agreement cannot establish that the proof model is a complete account
  of JavaScript execution.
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

### Structural types

The helper reads properties from the checker. A `Point` parameter, for example,
can carry the following structure. Nested primitives keep the simple spelling.

```json
{"object":[
  {"name":"x","ty":"number","optional":false},
  {"name":"y","ty":"number","optional":false}
]}
```

| Shape | Meaning |
| --- | --- |
| `{"array":T,"readonly":true}` | An array of records with element shape T. Both array forms are immutable as parameters. |
| `{"integer":2}` | A representable integer literal in the verifier's range. |
| `{"string":[55296]}` | A literal expressed as UTF-16 code units, preserving unpaired surrogates. |
| `{"union":[T,"undefined"]}` | An optional value. A nullable value uses `"null"` instead. |
| `{"union":[A,B]}` | A homogeneous literal union or records with distinct constant tags. |

Eligible records include plain interfaces, object literals and finite
string-keyed `Record` types. The helper rejects incomplete or recursive
shapes, methods, accessors, unbounded index signatures, classes, tuples and
unsupported generic types. Traversal is bounded to 16 levels, 256 nodes
and 64 fields or variants per group. The verifier rechecks each shape
against its own array and union rules. Array elements cannot themselves
contain arrays or optional or union fields.
