# ShakeITS

**Machine-checked contracts for TypeScript and JavaScript.** Write down what a
function requires and what it must return. ShakeITS turns those claims into
proof obligations and asks Z3 to prove them or find a counterexample.

> [!WARNING]
> **Research preview.** Known modelling gaps can lead to incorrect proofs.
> Syntax and APIs may change. Read the [limits](#limits) and
> [assumptions](docs/DESIGN.md) before relying on a result.

[Leia em português](README.pt-BR.md) · [Latest release](https://github.com/mateustozoni/shakeits/releases/latest) · [Changelog](CHANGELOG.md)

## Try it

```sh
npx --yes @gadoscript/shakeits init shakeits-demo
npx --yes @gadoscript/shakeits check shakeits-demo/hello.sts
```

The first run downloads the CLI, MCP server and Z3 for your platform. The npm
launcher checks the archive against the SHA-256 digest shipped in the package.
In `hello.sts`, change `return low > hi ? hi : low;` to `return low;` and run the
second command again. The verifier finds a value above the upper bound.

Inspired by [Rattle](https://github.com/anthropics/rattle), ShakeITS is
designed for reviewing code written by people and agents. Review the contract
itself first. A proof only covers what that contract asks for.

```ts
// get.sts
@requires Number.isInteger(index) && index >= 0 && index < xs.length
@ensures result === xs[index]
export function get(xs: readonly number[], index: number): number {
  return xs[index]!; // no runtime check: every caller must prove the index is valid
}
```

```console
$ shakeits check get.sts
get.sts
  ✓ get (3 obligations)

3 proved, 0 failed, 0 unknown, 0 functions skipped
```

If ShakeITS cannot verify an opted-in function, it reports `skipped` with
the reason, continues checking the other functions and exits with status 1.
The CLI JSON and MCP reports both set `ok` to `false`. A skipped function
has its own count in `summary.skipped`. Functions without contracts or
`@verify` remain outside the check.

When Z3 refutes an obligation you get a concrete counterexample:

```console
$ shakeits check examples/bugs.sts
  ✗ last (1 obligations)
      ✗ examples/bugs.sts:13: array index is an integer within bounds — counterexample: xs.length = 0
```

## Three ways to write a contract

| File | Contract form | Valid without ShakeITS? |
| --- | --- | --- |
| `.sts` (ShakeITS dialect) | `@requires` / `@ensures` lines above the function | No: `shakeits build` turns it into `.ts` |
| `.ts` | the same tags inside a `/** ... */` doc comment | Yes, good for gradual adoption |
| `.js` / `.mjs` | doc comment, with types from `@param {T}` / `@returns {T}` | Yes, runs on Node, Bun or Deno as is |

```js
/**
 * @param {number[]} xs
 * @param {number} index
 * @returns {number}
 * @requires Number.isInteger(index) && index >= 0 && index < xs.length
 * @ensures result === xs[index]
 */
export function get(xs, index) {
  return xs[index];
}
```

All three become the same internal representation and the same proofs.

In JSDoc, prefer one tag per line. A postcondition can also follow a
parameter or return tag on the same line. Keep `@verify` and one-word
predicates on their own lines when they follow a description, since a
mention in prose can be ambiguous.

You can also annotate a single top-level `const` arrow function with an
expression or block body. See [native contracts](examples/arrows.sts) and
[JavaScript with JSDoc](examples/arrows.js). Use a separate declaration
for each function. An unsupported binding with a contract produces an error.

## `@context`: the "why", kept in sync with the code

Contracts say *what* a function guarantees. A `@context` block says *why* it
exists and what it relies on, for the next person or model that changes it:

```ts
@context #67e33ddc
Discounts are in percent (0..100), never as a fraction. Checkout calls this
after the coupon was validated, so `percent` is already in range.
@end
@requires price >= 0 && percent >= 0 && percent <= 100
@ensures result >= 0 && result <= price
export function applyDiscount(price: number, percent: number): number { ... }
```

In `.ts` and `.js` files the same block goes in the doc comment
(`@context` ... `@end`, or until the next tag). It works on any function,
even one outside the subset ShakeITS can prove.

The `#67e33ddc` stamp is a fingerprint of the function's code and contracts
(whitespace changes don't count). When the code changes and the context
doesn't, the stamp stops matching and the context is **stale**:

```console
$ shakeits check examples/context.sts
  ✓ applyDiscount (2 obligations)
      ⚠ examples/context.sts:4: @context is stale (stamped #67e33ddc, code is now #6a0361fd): update it, then `shakeits context --stamp examples/context.sts`
```

| Command | What it does |
| --- | --- |
| `shakeits context FILE...` | Lists each function's context as missing, unstamped, fresh or stale; exits non-zero if any is missing or stale |
| `shakeits context --prompt FILE...` | Prints a ready-to-send prompt per missing or stale function (code, contracts and old context) asking an LLM to write the new block |
| `shakeits context --stamp FILE...` | After you (or the agent) reviewed the text, records the current fingerprint |
| `shakeits context --fill FILE...` | Writes each missing or stale context with a command you configure, then stamps it (see below) |
| `shakeits check --require-context` | Makes a missing, unstamped or stale context fail the build, for CI |

`shakeits build` keeps each context as a `/** @context ... */` comment in the
`.ts` output, so editors show it on hover.

### Filling contexts with a model

`--fill` is provider-agnostic: you name a command, ShakeITS feeds it one
function's prompt on stdin and reads the new context text from stdout. Any
CLI that works that way will do (`claude -p`, `llm`, `ollama run ...`, your own
script).

```toml
# shakeits.toml
[context]
command = "claude -p"   # or $SHAKEITS_CONTEXT_CMD, or --command "..."
timeout = 120           # seconds per function
```

```console
$ shakeits context --fill --dry-run src/price.sts   # show the diff, change nothing
$ shakeits context --fill src/price.sts             # write and stamp
$ shakeits build --fill-context src/price.sts -o price.ts
```

The command line is split into arguments (quotes and backslashes work) and run
directly, with no shell. ShakeITS puts the text in as a native `@context ... @end`
block in `.sts`, or inside the function's `/** */` comment in `.ts` and `.js`,
stamps it, and prints a `-`/`+` summary of what changed. It only touches
functions whose context is **missing or stale**: fresh and hand-written
unstamped ones are left alone. It refuses (and keeps going with the next
function) when the command fails, times out, prints nothing, or prints text
that would break the comment (`*/`, an `@end` line, a line starting with `@`).
Review the diff like any other change; `--fill` stamps what the model wrote.

Without a command, `shakeits context --prompt` prints the prompts to answer
yourself, and an agent can use the MCP tools `shakeits_context_prompt` and
`shakeits_stamp` (see [below](#use-with-claude-code--mcp-clients)).

## Strings and objects

Supported types: `number`, `boolean`, `string`, arrays `T[]` / `readonly T[]` /
`Array<T>` / `ReadonlyArray<T>` (see [Arrays](#arrays)), `void`, and immutable objects: a type literal, or a `type` / `interface`
declared in the same file, whose fields are `number`, `boolean`, `string`,
arrays or nested objects (`readonly` is accepted and ignored; methods,
`extends` and generics are not; optional fields are, see
[Unions and optional values](#unions-and-optional-values)). In `.js`, write objects
inline in JSDoc: `@param {{x: number, name: string}} p`.

```ts
type Point = { readonly x: number; readonly y: number };

@ensures result.x === p.y && result.y === p.x
export function swap(p: Point): Point {
  return { x: p.y, y: p.x };
}

@requires s.length > 0
@ensures result.length === 1 && s.startsWith(result)
export function firstChar(s: string): string {
  return s[0];
}
```

Strings: literals, template literals, `===`/`!==`, `+`, `< <= > >=`, `.length`,
`s[i]` and `s.charAt(i)` (the index must be provably in bounds, like arrays;
the result is a one-character string), `startsWith`, `endsWith`, `includes`,
`indexOf`, and, with JavaScript semantics (DESIGN A17, A27):

- `slice(a, b?)` and `substring(a, b?)`: negative `slice` indices count from the
  end, `substring` clamps and swaps its arguments. Arguments must be integers.
- `at(i)`: negative `i` counts from the end; out of range is `undefined` in JS,
  so it is an obligation that the index is in range.
- `lastIndexOf(t)` (`-1` when absent, `s.length` for `""`), `repeat(n)` (integer
  literal `n` up to 256), `padStart(n, pad?)` / `padEnd` (literal non-empty `pad`).
- `trim`, `trimStart`, `trimEnd` with the exact ECMAScript white space and line
  terminator set (U+0009-000D, U+0020, U+00A0, U+1680, U+2000-200A, U+2028,
  U+2029, U+202F, U+205F, U+3000, U+FEFF).
- `toUpperCase`, `toLowerCase` for **ASCII only**: the string must be provably
  ASCII (`@requires isAscii(s)`), otherwise there is an obligation that fails.
- `replace(a, b)` (first match, string pattern) and `replaceAll(a, b)` (the
  pattern must be provably non-empty). `$` patterns in `b` are not modelled: a
  literal `b` with `$` is rejected and any other `b` needs `!b.includes("$")`.
- `String(n)` and `` `${n}` ``: strings are themselves, booleans are `"true"` /
  `"false"`, integers print their decimal digits (`|n| <= 2^53`, an obligation
  that `n` is such an integer). Fractions, `"a" + 1` and implicit conversions are
  errors; regular expressions are rejected.
- `split(sep)` / `split()` (DESIGN A28): a string array with JS semantics
  (`"".split(",")` is `[""]`, `"".split("")` is `[]`, an empty separator splits
  into UTF-16 units). `.length` and `result[i]` work in contracts. A separator
  must be a string and a `limit` is rejected; refuting a symbolic goal about a
  split may time out (reported as unknown, never as proved).

Strings are sequences of UTF-16 code units, as in JavaScript (see DESIGN A16).
Z3 handles ground and length/inclusion reasoning well; deep equational facts
about `trim`, `replaceAll` or case conversion of symbolic strings can time out.

Objects are not SMT values: each one is flattened into one solver constant per
field, so `p.x`, `result.x`, object literals (also nested) and `c ? p : q`
work, and an object can be passed to and returned from other verified
functions. `===` on objects is reference equality in JS, so it is rejected:
compare fields. Assigning to a field is rejected: build a new object.

## Classes

Methods of a `class` declaration take contracts like functions (`export class`
too). Inside an instance method, `this.field` is an immutable object
parameter whose fields are the class's declared properties (`x: number;` in
TS, `/** @type {number} */ x;` in JS), next to the parameters and `result`.
Static methods have no `this`. A function is reported as `Class.method`.

```ts
@invariant this.lo <= this.hi
export class Range {
  lo: number;
  hi: number;

  @requires lo <= hi
  constructor(lo: number, hi: number) { this.lo = lo; this.hi = hi; }

  @ensures result >= 0
  width(): number { return this.hi - this.lo; }
}
```

A class-level `@invariant` is assumed on entry and checked on exit of every
instance method and checked at the end of the constructor (which may only
declare locals and assign each field once, `this.f = e;`). With an invariant,
every instance method is verified, even without a contract. Not supported
(and an error, never a silent skip, when a contract is present): calls between
methods, assigning to a field outside the constructor, `extends`, generic
classes, getters/setters, private `#x` fields. See `examples/classes.sts`,
`.ts` and `.js`, `examples/bad_classes.sts`, and
[DESIGN A29](docs/DESIGN.md).

## Unions and optional values

Three of the most common TypeScript type shapes beyond records, all in `.sts`,
`.ts` and `.js` (in JSDoc: `@param {number | undefined} x`,
`{"a" | "b"}`, `{{kind: "a", n: number} | {kind: "b"}}`).

- **`T | undefined`, `T | null`, `x?: T` (parameters and fields).** Before
  using `x` as a plain `T`, prove `x !== undefined` for an optional value or
  `x !== null` for a nullable one. A branch or an `@requires` can establish
  this. Only optional parameters and fields may be omitted. Strict equality
  distinguishes the two values, and `typeof null === "object"`. The check
  `x != null` rules out both, and `x ?? d` uses the default for either.
  If `p` is nullish, `p?.a.b` evaluates to `undefined`. If `p` is present,
  `a` must also be present for `.b` to be safe. Use `p?.a?.b` to guard both.
- **Discriminated unions** of object types with a literal tag field:
  `type Shape = { kind: "circle"; r: number } | { kind: "rect"; w: number; h: number }`.
  `s.kind` is always readable; reading `s.r` is an obligation that the tag is
  `"circle"`, discharged by `if (s.kind === "circle")`, an `else` after it, a
  `switch (s.kind)` or a `@requires`. Build one from an object literal with a
  literal tag (`{ kind: "rect", w: 1, h: 2 }`).
  `switch` is supported as long as every case ends in `break` or `return` (or
  several `case` labels share a body) and `default` comes last.
- **Literal unions**, `"fast" | "slow"` and `0 | 1 | 2` (integers only):
  assumed for parameters and fields, proved for results, arguments and
  `const m: Mode = ...`, with the counterexample when a value can fall outside.

```ts
@ensures result >= 0
export function orZero(x: number | undefined): number {
  if (x === undefined) { return 0; }
  return x > 0 ? x : 0;
}

export function area(s: Shape): number {
  switch (s.kind) {
    case "circle": return 3 * s.r * s.r;
    case "rect": return s.w * s.h;
  }
}
```

A returned `number | undefined` is written with `return undefined`; the
postcondition can say `result === undefined`. An optional local is declared
with its type: `let best: number | undefined;`. See `examples/unions.sts` and
`examples/unions.js`, and the case in `examples/bugs.sts`. Design in
[DESIGN A26](docs/DESIGN.md).

## Arrays

Elements may be `number`, `boolean`, `string` or immutable objects of those
(no arrays of arrays; in `.js` write `@param {string[]} xs` or
`{{x: number}[]}`). An array of objects is one SMT array per field, sharing a
length, like the flattened objects above. Arrays can be indexed (in bounds),
measured, quantified over, passed to and returned from verified functions.

You can build and mutate arrays you **created in the function**: `[]` (write
the type: `const xs: number[] = []`), `[1, 2]`, `new Array(n).fill(v)`,
`xs.slice()` (a copy), `xs.slice(a, b?)` (a fresh sub-array with JS index
semantics: negative indices count from the end, out-of-range ones are clamped,
`from >= to` gives `[]`; integer arguments, DESIGN A28), `s.split(sep)` (a
`string[]`), or a call that returns an array. On those:
`xs[i] = v` (the index must be in bounds: JS would grow the array, which is
not modelled), `xs.push(v)` (one argument, statement only) and
`xs.pop()` / `const x = xs.pop()` (needs `xs.length > 0`). Arrays are values
in the model, so aliasing is rejected instead of modelled: parameters are
never mutated (copy first with `.slice()`), `const b = a` of a mutable local
is an error, and a returned array must be freshly built (not a parameter).
Object fields still cannot be assigned. See `examples/arrays.sts` and
`examples/arrays.js`.

## Loops and quantifiers

A loop needs an `@invariant`: what is true every time the loop condition is
tested. In `.sts` it goes on the lines right above the `while` or `for`; in
`.ts` and `.js`, in `// @invariant ...` comments there. Contracts can say
things about whole ranges with `forall(lo, hi, k => ...)` and
`exists(lo, hi, k => ...)` (integers `lo <= k < hi`) and `implies(a, b)`:

```ts
@requires xs.length > 0
@ensures forall(0, xs.length, k => xs[k] <= result)
@ensures exists(0, xs.length, k => xs[k] === result)
export function max(xs: readonly number[]): number {
  let m = xs[0];
  @invariant Number.isInteger(i) && 1 <= i && i <= xs.length
  @invariant forall(0, i, k => xs[k] <= m)
  @invariant exists(0, i, k => xs[k] === m)
  for (let i = 1; i < xs.length; i++) {
    if (xs[i] > m) {
      m = xs[i];
    }
  }
  return m;
}
```

ShakeITS checks that each invariant holds when the loop is reached and that
one more iteration keeps it true; after the loop it knows only the invariants
and that the condition is false. Say `Number.isInteger(i)` for counters: it
lets the solver reason about them as integers, which is much faster.

`break` and `continue` work in `while` and `for`. `continue` (in a `for`, after
the update runs) must re-establish the invariants, like the end of the body.
`break` leaves with the state it has: only the invariants of the iteration
that *started* are known, not that the condition is false, so a `break` can
make an after-loop claim fail that held without it.

### Termination: `@decreases`

A loop may also state why it stops, a `@decreases` measure (in `.sts` beside the
`@invariant` lines; `// @decreases ...` in `.ts`/`.js`):

```ts
@requires Number.isInteger(n) && n >= 0
export function count(n: number): number {
  let i = 0;
  @invariant Number.isInteger(i) && 0 <= i && i <= n
  @decreases n - i
  while (i < n) { i = i + 1; }
  return i;
}
```

The measure must be an integer expression. ShakeITS proves it is `>= 0` while
the loop runs and strictly smaller after every iteration (including after
`continue`), and then prints `terminates` next to the function. Loops without
`@decreases` are still partial correctness only. `shakeits check
--require-termination` (or `require_termination = true` under `[check]`) fails
functions with a loop that has no measure, that recurse, or that call a
function that may not terminate. See `examples/loops.sts` and DESIGN.md A24.

Recursive functions state a function-level `@decreases` next to `@requires` (in
JSDoc for `.ts`/`.js`). At each recursive call ShakeITS proves the measure at the
call's arguments is `>= 0` and strictly smaller than the measure at entry:

```ts
@requires Number.isInteger(n) && n >= 0
@ensures result === n * (n + 1) / 2
@decreases n
export function sum(n: number): number {
  if (n === 0) { return 0; }
  return n + sum(n - 1);
}
```

For mutual recursion every function in the cycle must declare a `@decreases`;
each call compares the callee's measure (at its arguments) with the caller's
measure at entry, so the measures must be comparable. Without a measure,
recursion is still verified modularly (the callee's `@ensures` is the induction
hypothesis) but is not reported as terminating. See `examples/recursion.sts`
and DESIGN.md A25.

## `%` and `Math`

`%` has JavaScript semantics (the sign follows the dividend: `-7 % 3 === -1`).
It is only modelled on integers: both operands must be provably integers
(`Number.isInteger(x)` in `@requires`, or an invariant), and the divisor must be
non-zero; both are proof obligations. `Math.abs`, `Math.min`, `Math.max` (two
or more arguments), `Math.floor`, `Math.ceil` and `Math.trunc` are supported;
the last three return an integer. In `--float` mode `min`/`max` follow
JavaScript (`NaN` wins, `-0 < 0`) and `floor`/`ceil`/`trunc` round as doubles;
`%` there needs exact-integer operands (literals, lengths, counters). Other
`Math.*` functions are rejected. See `examples/math.sts` and DESIGN.md A23.

In `@ensures`, a parameter always means the value the caller passed, even if
the body reassigns it.

## Strict mode

A proof is only as good as what the code relies on. TypeScript lets code opt
out of its own type system, so a proof can rest on a value nobody checked.
`shakeits check --strict` reports those holes in the whole file, not only in
functions with a contract:

| Rule | Flags |
| --- | --- |
| `no-any` | an `any` type annotation |
| `no-cast` | an `as` cast (except `as const`) or a `<T>x` assertion |
| `no-non-null` | a definite assignment assertion on a field or variable (`items!: string[]`, `let n!: number`), or a non-null assertion except directly on an index (`xs[i]!`) |
| `no-ts-ignore` | `@ts-ignore`, `@ts-expect-error` or `@ts-nocheck` comments |
| `no-eval` | `eval(...)`, `Function(...)` or `new Function(...)` |
| `no-declare` | a `declare` class, field, function, variable or ambient module |

```console
$ shakeits check --strict examples/strict.ts
examples/strict.ts
  ✗ examples/strict.ts:3: [no-any] `any` disables type checking: use a precise type, or `unknown` and narrow it
  ✗ examples/strict.ts:9: [no-non-null] non-null `!` is trusted without a check: only `xs[i]!` is allowed, because ShakeITS proves the bounds
  ...
```

Each finding counts as a failure (exit status 1, `ok: false` in `--json`,
`strict` lists them per file). `xs[i]!` is allowed because ShakeITS proves the
bounds of `xs[i]` itself. To turn strict mode on for a project, set
`strict = true` under `[check]` in `shakeits.toml`. The MCP tool
`shakeits_check` takes `"strict": true` for the same result.

What strict mode guarantees: within the file it checks, none of the holes
above appear, so the types ShakeITS reads from annotations are the types the
code was written against. What it does not guarantee: see
[DESIGN.md, A15](docs/DESIGN.md). In particular, imported modules are not
checked, and `tsc` still has to pass.

## Floating point (IEEE 754)

By default a `number` is a mathematical real, so `(a + b) - b === a` and
`x + 1 > x` are provable. In JavaScript they are not (`1e16 + 1 === 1e16`).
Opt in to IEEE 754 doubles for a whole run:

```sh
shakeits check --float examples/floats.sts
```

or put `float = true` under `[check]` in `shakeits.toml`, or pass
`"float": true` to the MCP `shakeits_check` tool. It is a per-run switch, not a
per-function tag, so a file is always checked under one model.

In float mode `number` is `Float64` (round to nearest, ties to even), `+ - * /`
round, `<`, `<=`, `===` follow JavaScript (`NaN !== NaN`, `0 === -0`), and
contracts can use `Number.isNaN(x)`, `Number.isFinite(x)`, `NaN`, `Infinity`.
Counterexamples print as JavaScript would (`NaN`, `-Infinity`, `-0`,
`1.0000000000000002`). Division by zero is no longer an obligation (it gives
`Infinity` or `NaN`, which are now in the model). An array index that is a
float must be proved to be an integer in range. A proof over reals often
fails here (see `examples/floats.sts`). The usual fix is a contract like
`Number.isFinite(x) && -1e6 <= x && x <= 1e6`. Floating-point solving is
slower: multiplication-heavy goals can time out (raise `--timeout`). See
[DESIGN.md, A20](docs/DESIGN.md) for exactly what is and is not modelled.
`--emit-lean` does not translate float obligations.

In `--float`, `1 / (0 * -1)` is `-Infinity` and
`(9007199254740992 + 1) - 9007199254740992` is `0`. An increment can
leave a loop counter unchanged. To keep bounded loops fast, ShakeITS
uses exact integers for lengths and some counters. In this representation
it checks that symbolic sums and differences stay within ±2^53 and that
assignments preserve the representation, including the sign of zero.
These checks can reject a correct program. Floating-point termination
measures must be finite integers and decrease after rounding.

## What gets checked

For every function with a contract (or tagged `@verify`), ShakeITS proves:

- each `@ensures` holds on every `return`, assuming the `@requires`;
- every array read `xs[i]` uses an integer index within bounds (in JS an
  out-of-bounds read silently gives `undefined`);
- no division by zero, also for `%` (in JS it silently gives `Infinity` or
  `NaN`); not in [float mode](#floating-point-ieee-754), where `/` yields those
  values;
- every loop with a `@decreases` terminates (the measure is `>= 0` and goes
  down every iteration), and so does every recursive function with a
  `@decreases` (the measure shrinks at each recursive call);
- every `console.assert(...)` holds (as a proof, not a runtime check);
- every call to another function satisfies that function's `@requires`, and
  then only that function's `@ensures` is assumed about the result. Bodies are
  never inlined, so each function is proved once, on its own;
- every path returns a value.

## Install

Pick one. Each puts `shakeits`, `shakeits-mcp` and (for the first two) a
bundled [Z3](https://github.com/Z3Prover/z3) in place, so there is nothing else
to set up.

```console
$ curl -fsSL https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.sh | sh   # Linux, macOS
$ irm https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.ps1 | iex         # Windows (PowerShell)
$ npm i -g @gadoscript/shakeits                                                             # or: npx @gadoscript/shakeits check file.sts
$ cargo install --git https://github.com/mateustozoni/shakeits shakeits_cli shakeits_mcp    # from source; needs z3 on PATH (tested with Z3 5.5; older versions, such as the 4.8 in Ubuntu's apt, answer "unknown" on some string goals)
```

The script installs into `~/.shakeits/bin` and tells you if that needs to be
on your `PATH`. Set `SHAKEITS_VERSION=v0.7.0` to pick a version.

Then:

```console
$ shakeits doctor            # version, z3 and config; says what is missing
$ shakeits init my-project   # shakeits.toml, hello.sts, AGENTS.md, CLAUDE.md
$ cd my-project && shakeits check hello.sts
$ shakeits update            # later: replace the binary with the latest release
$ shakeits update --version v0.7.0
$ shakeits update --with-tsc # also install the optional shakeits-tsc helper (about 10 MB)
```

`shakeits check --typecheck-contracts FILE` checks that `@requires`,
`@ensures` and class or loop `@invariant` expressions are assignable to `boolean`.
It uses TypeScript annotations or JavaScript JSDoc and reports the line and
column of each error. Set `[check] typecheck_contracts = true` to enable it
in the CLI and editor. This experimental check needs `shakeits-tsc`
(`SHAKEITS_WITH_TSC=1` during installation) or a compatible command such as
`SHAKEITS_TSC=tsc`. A release may lack the optional helper. See
[how this differs from verification](docs/tsc-rs.md#checking-contracts).

### Verify with TypeScript project types

Try the [two-file example](examples/typed/measure.sts) from the repository
root. The npm launcher fetches the matching compiler the first time you
explicitly request `--typed` or `--project`. With a native installation, add
it using `shakeits update --with-tsc`.

```sh
npx --yes @gadoscript/shakeits check --typed examples/typed/measure.sts
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json examples/typed/track.sts
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json
npx --yes @gadoscript/shakeits check --project examples/typed/tsconfig.json examples/typed/range.sts examples/typed/cap.sts
```

The compiler resolves `Readings` from another module and infers the return
types. ShakeITS checks the contracts in memory, then asks Z3 to prove the
array access is safe and both results meet their specifications. Type errors
stop verification. `--project` implies `--typed` and uses the project's
strict settings, module resolution and path aliases.

Omit the file names to verify the TypeScript and checked JavaScript roots
selected by the config. Supply several paths to verify those files together.
In the last command, [cap.sts](examples/typed/cap.sts) imports a type from
[range.sts](examples/typed/range.sts). Both files stay in memory.

In `shakeits.toml`, set `typed = true` or `project = "tsconfig.json"` under
`[check]`. The CLI, Lean commands and editor understand these settings. The
MCP check and Lean tools accept `typed` or `project` as input. This experimental
mode needs ShakeITS's own compiler helper. See [supported types, project
limits and unsaved files](docs/typed-frontend.md).
Try [imported records and tagged unions](examples/typed/points.sts), a
[class with inferred method results](examples/typed/bounds.sts) or
[local variables with imported types](examples/typed/track.sts).

`shakeits build` blanks the contract lines out instead of deleting them, so line
numbers in the `.ts` output match the `.sts` source and no source map is needed.

Options for `check`: `--z3 <path>` (or `SHAKEITS_Z3`), `--timeout <seconds>`,
`--json` (machine-readable output for tools and agents), `--emit-lean <dir>`
(see [Lean 4](#hard-obligations-lean-4)), `--emit-smt <dir>`
to keep each proof obligation as an SMT-LIB file, `--require-context` and
`--strict` (see [Strict mode](#strict-mode)). They can also be set in
`shakeits.toml` (found from the current directory upward):

```toml
[z3]
path = "z3"        # default: $SHAKEITS_Z3, a z3 next to shakeits, then PATH
timeout = 10

[check]
require_context = false
require_termination = false
strict = false
```

### Agent skill

For Claude Code and other agents that read [Agent Skills](https://agentskills.io),
install the skill in your project:

```console
$ shakeits init --skill        # writes .claude/skills/shakeits/
```

or copy it by hand: `cp -r skills/shakeits <your project>/.claude/skills/`
(use `~/.claude/skills/` for all projects). It teaches the write-check-fix
loop, how to read counterexamples and how to keep `@context` current. Re-run
`shakeits init --skill` after `shakeits update` to refresh it. `AGENTS.md` in
this repo and the one `shakeits init` creates point agents to it.

## Use with Claude Code / MCP clients

`shakeits-mcp` is a Model Context Protocol server (stdio) that lets an agent
check, build and maintain `@context` without shelling out:

The install methods above already include it:

```console
$ claude mcp add shakeits -- shakeits-mcp
$ claude mcp add shakeits -- npx -y -p @gadoscript/shakeits shakeits-mcp   # npm, without a global install
```

Other MCP clients take the same command in their JSON config:

```json
{
  "mcpServers": {
    "shakeits": { "command": "shakeits-mcp" }
  }
}
```

Tools (each takes `path`, or `source` plus `lang` of `sts`, `ts` or `js`):
`shakeits_check` (verdict, line, description and counterexample per
obligation, plus `@context` staleness; optional `z3`, `timeout` and `strict`),
`shakeits_build`, `shakeits_context_status`, `shakeits_context_prompt`, and
`shakeits_stamp` (`path` only; rewrites the file). It finds the bundled Z3, or
one on `PATH` (or set `SHAKEITS_Z3`).

## Editor (LSP)

`shakeits lsp` is a Language Server over stdio. It runs the same check as
`shakeits check` on the text in your editor (settings from the `shakeits.toml`
above the file, including `[z3]` and the `[check]` options `strict`, `float`,
`require_context`, `typed`, `project` and `typecheck_contracts`) and publishes diagnostics on
open, on save, and, after a pause, while you type:

- a failed obligation is an Error on its line, with the counterexample in the
  message; `?` (undecided) is a Warning; proved obligations show nothing
- a stale `@context` is a Warning; missing or unstamped ones on verified
  functions are Information (Errors with `require_context`)
- `--strict` findings and contract type errors are Errors
- a code lens above each verified function: `✓ 3 proved`, or `2 of 3 proved`
- a quick fix, "Stamp @context of `f`", that makes the edit of
  `shakeits context --stamp` for that function (plus one to stamp the whole file)
- the command `shakeits.contextPrompt` (arguments: document URI, optional
  function name) returns the prompt text of `shakeits context --prompt`, since
  a server cannot reach the clipboard

Z3 runs on a worker thread; a result for a document that has changed since is
dropped. Options (as `initializationOptions`): `debounceMs` (default 400),
`checkOnChange` (default true; false checks only on open and save), `codeLens`
(default true). `.sts` files use the language id `shakeits`; `.ts` and `.js`
work as they are. `shakeits` and `z3` must be on `PATH` (or next to
`shakeits`, as in the release archives).

**VS Code**: an unpublished client skeleton is in
[`editors/vscode`](editors/vscode) (`npm install`, then
`code --extensionDevelopmentPath=editors/vscode .`).

**Neovim** (0.8+, no plugin):

```lua
vim.filetype.add({ extension = { sts = "shakeits" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = { "shakeits", "typescript", "javascript" },
  callback = function(args)
    vim.lsp.start({
      name = "shakeits",
      cmd = { "shakeits", "lsp" },
      root_dir = vim.fs.root(args.buf, { "shakeits.toml", ".git" }),
    })
  end,
})
```

**Helix** (`languages.toml`):

```toml
[language-server.shakeits]
command = "shakeits"
args = ["lsp"]

[[language]]
name = "shakeits"
scope = "source.sts"
file-types = ["sts"]
roots = ["shakeits.toml"]
comment-token = "//"
language-servers = ["shakeits"]
grammar = "typescript"

# To also check .ts files, add it next to the TypeScript server:
# [[language]]
# name = "typescript"
# language-servers = ["typescript-language-server", "shakeits"]
```

**Zed** (`settings.json`; Zed has no generic language-server entry, so a
server for `.sts` needs an extension. For `.ts`/`.js`, which Zed already
knows, point a custom binary at it through `lsp`):

```json
{ "lsp": { "shakeits": { "binary": { "path": "shakeits", "arguments": ["lsp"] } } } }
```

This is a research preview: Zed and Helix snippets are untested.

## Hard obligations: Lean 4

When Z3 answers `unknown` or times out (nonlinear arithmetic, tricky
quantifiers), the obligation does not have to stay open. Export it as a Lean 4
theorem and prove it there:

```sh
shakeits check --emit-lean lean/ src/mathy.sts   # unproved and refuted obligations
shakeits check --emit-lean lean/ --lean-all ...  # every obligation
```

`lean/` becomes a [Lake](https://github.com/leanprover/lean4/tree/master/src/lake)
project that depends on [Mathlib](https://github.com/leanprover-community/mathlib4)
(needed for `ℝ`). Each obligation is `lean/Obligations/<function>_<n>.lean`: a
theorem whose hypotheses `h1`, `h2`, ... are the assumed facts and whose goal is
the claim, with proof `sorry`. `number` becomes `ℝ`, integers `ℤ`, arrays
`ℤ → ℝ`, `Number.isInteger(x)` becomes `∃ k : ℤ, x = k`. Replace `sorry` with a
proof (a person or an agent: see
[`skills/shakeits/references/lean.md`](skills/shakeits/references/lean.md)),
then run `lake build`. Obligations Z3 *refuted* are exported too, marked in
their doc comment: they are false, so fix the code instead. Re-exporting keeps
proofs whose statement did not change. A changed statement replaces the file
on export. When upgrading, use a fresh directory to migrate hand-written
proofs, especially for decimals and integer subtraction, which now carry
explicit types where inference could change their meaning.

The MCP tool `shakeits_check` takes `lean: true` (and `lean_all: true`) and
returns the theorems in `structuredContent.lean`.

### Trying automatic proofs

Use a **trusted** Lake project. Lake and Lean execute project code. New exports
pin Lean and Mathlib to `v4.24.0`. Existing project files are left alone.
This example includes three arithmetic obligations Z3 can already prove.

```sh
shakeits check --lean-all --emit-lean lean examples/lean.sts
(cd lean && lake update && lake exe cache get)     # once, to prepare Mathlib
shakeits lean prove --json lean examples/lean.sts
shakeits lean check --require-lean lean examples/lean.sts
```

`lean prove` tries a fixed sequence of tactics including `omega`, `linarith`
and `nlinarith`. It replaces an untouched exported `sorry` only after Lean
accepts the proof and its axioms pass the checks below. Reruns recheck generated
proofs. It leaves hand-written proofs for `lean check`, skips absent files
and refuses goals marked `REFUTED`. Without Lake it writes nothing.
Exit 1 means an attempt failed, an input was rejected, or no automatic proof
passed. Successful proofs are kept even if others fail. JSON reports how many
proofs were saved in `summary.generated`. Through MCP, `shakeits_lean_prove`
takes `dir` and `path` or `source` and requires exports already saved on disk.

For your own file, omit `--lean-all` to work on unresolved obligations, then
rerun `shakeits check --lean-proofs lean FILE` for the overall verdict.

### Checking the proofs back

```sh
shakeits lean check lean/ src/mathy.sts          # report per obligation
shakeits lean check --require-lean --json lean/ src/mathy.sts
shakeits check --lean-proofs lean/ src/mathy.sts # Lean-proved obligations count as proved
```

Pass the same source files you exported from. For each obligation `lean check`:

1. regenerates the theorem and requires `Obligations/<name>.lean` to state
   exactly that (the text from `theorem NAME` to `:=`, comments and whitespace
   ignored), so a proof of a different statement is rejected;
2. rejects `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`,
   `implemented_by` and similar (a textual scan of the file minus comments:
   a guard against mistakes, not against an adversary);
3. if `lake` is on `PATH`, runs `lake env lean` inside `lean/`, checks that
   the declaration has the regenerated type and reads `#print axioms`.
   Only `propext`, `Classical.choice` and `Quot.sound` are
   allowed. Without `lake` the textual checks still run, nothing counts as
   proved, and `--require-lean` turns that into a non-zero exit.

Each obligation is reported as proved in Lean, still `sorry`, statement
mismatch, forbidden, Lean error, or no proof file. The exit code is 1 on a
mismatch, forbidden construct or Lean error. With `--lean-proofs`, an obligation
Z3 left `unknown` becomes proved when its Lean proof passes (JSON:
`"proved_by": "lean"`); refuted obligations are never overridden. The MCP tool
`shakeits_lean_check` (`path` or `source`, `dir`) does the same.

For [string examples](examples/lean_strings.sts), each Lean list element
represents one JavaScript UTF-16 code unit. This preserves emoji indexing
and lone surrogates. The exporter supports concatenation, length, indexing,
substrings and first-match search. It rejects unsupported terms, including
string replacement and arbitrary regular expressions.

The SMT-to-Lean translation itself is still trusted (DESIGN.md, A19).

## How it works

```
.sts / .ts / .js ──oxc parser──▶ AST ──lower──▶ ShakeITS IR ──symbolic execution──▶ obligations ──▶ Z3
                   (contracts                     (owned,                           (SMT-LIB 2)
                    pulled out first)              tiny subset)
```

| Crate | Role |
| --- | --- |
| [`shakeits_syntax`](crates/shakeits_syntax) | Reads contracts (native syntax and doc comments), parses TS/JS with [oxc](https://oxc.rs), lowers the supported subset to the IR |
| [`shakeits_verify`](crates/shakeits_verify) | Symbolic execution of the IR into proof obligations, and the Z3 runner |
| [`shakeits_cli`](crates/shakeits_cli) | The `shakeits` command |
| [`shakeits_mcp`](crates/shakeits_mcp) | The `shakeits-mcp` server: the same checks as [MCP](https://modelcontextprotocol.io) tools |

## Limits

Check these assumptions when reviewing a proof.

- **`number` is modelled as a mathematical real** unless you pass `--float`.
  In the default mode floating-point rounding, `NaN`, `Infinity` and `-0` are
  ignored, so a proof about `0.1 + 0.2` can be wrong. Float mode
  ([above](#floating-point-ieee-754)) is slower, models only `Math.abs/min/max/
  floor/ceil/trunc` and `%` on exact-integer operands, omits `**` and `toFixed`,
  and has no Lean export.
- Only `number`, `boolean`, `string`, arrays of those or of immutable
  objects, `void`, immutable objects, `T | undefined` / `T | null` (and
  optional fields), string/integer literal unions and discriminated unions of
  objects, and the methods of simple classes (above). No inheritance, generics, other unions (`number | string`), arrays of
  arrays or of optional/union elements, or object/array equality. A declared
  type cannot include both `null` and `undefined` (including `x?: T | null`).
  Optional chaining works on fields only (no `f?.()` or `xs?.[i]`), and
  `switch` cases cannot fall through.
- Strings: no `split` with a limit or regular-expression separator, regular expressions, `localeCompare`, non-ASCII case
  conversion, `$` replacement patterns, a symbolic `repeat` count, a
  non-literal `padStart` pad, or non-integer number-to-string conversion.
- Loops: `while` and `for (init; cond; update)` only (`break`/`continue` work,
  labels do not). Termination is proved only for loops with a `@decreases` and
  for recursion where every function of the cycle has a function-level
  `@decreases` (an integer measure; no lexicographic tuples). `%` is only modelled on integers and `Math` on
  `abs/min/max/floor/ceil/trunc`. Only arrays you created locally can be
  mutated (`xs[i] = v` in bounds, `push`, `pop`); no mutation of parameters or
  object fields.
- Start each `.sts` tag on its own line. [The oxc pre-pass](docs/DESIGN.md)
  follows multiline expressions and ignores tag text in strings, template
  literals and comments. `build` rejects malformed or misplaced annotations.
- Run the project's own TypeScript compiler too. `--typecheck-contracts`
  checks predicates in isolation. For imports, use [typed mode](#verify-with-typescript-project-types).
- A skipped function makes the check fail. A helper that handles arrays or
  objects must also opt in so the verifier can check for aliasing and mutation.
- Without `@decreases`, the postcondition holds *if* the function returns.
  Use `--require-termination` to require a termination proof.

## Roadmap

1. Continue the [typed front end](docs/typed-frontend.md). The compiler
   resolves imports, signatures, class members, local declarations and
   [references to module constants](examples/typed/fees.sts). Checked
   function bodies now supply the proof instructions. A second translation
   checks that they agree with the ordinary parser. The [design notes](docs/tsc-rs.md)
   cover cross-module contracts and editor performance.
2. ~~Strict mode that rejects `any`, casts and other holes in TypeScript's types.~~
   Done: see [Strict mode](#strict-mode).
3. ~~Strings, objects and immutable records; IEEE 754 numbers.~~ Done: see
   [Strings and objects](#strings-and-objects) and
   [Floating point](#floating-point-ieee-754) (opt-in, `--float`).
4. ~~Lean 4 back end for obligations Z3 can't do.~~ Export, automatic
   arithmetic proofs and checking finished proofs are available in the
   [CLI and MCP](#hard-obligations-lean-4). Harder goals still need manual tactics.
5. ~~Agent Skills and an MCP server so Claude can write and fix proofs.~~ Done:
   the skill is in [`skills/shakeits`](skills/shakeits) and the server in
   [`crates/shakeits_mcp`](crates/shakeits_mcp). Stale `@context` blocks can be
   filled in by a command you configure: see
   [Filling contexts with a model](#filling-contexts-with-a-model).
6. ~~`npm` package with prebuilt binaries.~~ Done: see [Install](#install).

See [docs/DESIGN.md](docs/DESIGN.md) for the reasoning and the open questions.

## Related work

- [Rattle](https://github.com/anthropics/rattle): the inspiration; verifies a
  Rust-like language all the way to x86 bytes.
- [LemmaScript](https://github.com/midspiral/LemmaScript): translates
  annotated TypeScript to Dafny or Lean.
- [Dafny](https://dafny.org), [Verus](https://github.com/verus-lang/verus),
  [Prusti](https://github.com/viperproject/prusti-dev): contract-based
  verifiers for other languages.

## Upstream projects

[Rattle](https://github.com/anthropics/rattle) and
[tsc-rs](https://github.com/pingdotgg/ts-rust) are tracked as pinned git
submodules under `third_party/`, so moving to a new upstream version, or
back to an old one, is one command: `scripts/upstream.sh use tsc-rs v0.8.0`.
They are optional and not needed to build. See
[third_party/README.md](third_party/README.md).

## License

[Apache License 2.0](LICENSE), the same license as Rattle and TypeScript.
See [CONTRIBUTING.md](CONTRIBUTING.md).
