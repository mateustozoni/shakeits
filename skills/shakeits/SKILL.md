---
name: shakeits
description: Write, check and fix TypeScript and JavaScript with @requires/@ensures contracts proved by Z3 (.sts files, or .ts/.js with contracts in doc comments). Use for contracts, loop invariants, proof failures, counterexamples and stale @context blocks.
license: Apache-2.0
---

# Writing and proving with ShakeITS

ShakeITS is a research preview: experimental, unsound in known ways (see
docs/DESIGN.md), and its syntax and APIs may change.

ShakeITS proves that a function meets its contract. You write `@requires`
(what callers must guarantee) and `@ensures` (what the function promises), and
`shakeits check` asks Z3 to prove it for every input. A failed proof comes with
a counterexample: concrete values that break the contract. A human reviews the
contracts; the machine checks the code. Read `shakeits --help` once.

| File | Where the contract goes |
| --- | --- |
| `.sts` | `@requires` / `@ensures` lines directly above the function. `shakeits build` makes plain `.ts`. |
| `.ts` | the same tags inside the function's `/** ... */` comment |
| `.js`, `.mjs` | the same, plus `@param {number[]} xs` and `@returns {number}` for types |

Prerequisite: `shakeits doctor` must show z3. If not, tell the user to run
`shakeits update` or install z3; do not try to work around it.

## The loop

1. Write the contract first: `@requires` for what the function assumes,
   `@ensures` for what it promises, then the code, then a `@context` block.
2. Run `shakeits check FILE` after every edit. Add `--json` if you parse the
   output (`ok`, `summary`, per function `obligations` with `verdict` and
   `counterexample`). Go by the exit status: 0 only when everything proved.
3. Read the counterexample. Never guess: `x = -1` is an input that breaks it.
   Decide which side is wrong, the code or the contract (see "Reading
   counterexamples").
4. Fix, and re-run until exit status 0. Expect several rounds.
5. Run `shakeits context FILE`. Update each stale or missing `@context`, then
   stamp it only after you read it again (see the guardrails).
6. Done when `shakeits check --require-context FILE` exits 0.

With the MCP server (`shakeits-mcp`) the same steps are the tools
`shakeits_check`, `shakeits_context_status`, `shakeits_context_prompt` and
`shakeits_stamp`.

Use a named function or one top-level `const` arrow per declaration.
For imported types or inferred return types, use `shakeits check --typed FILE`
with the matching `shakeits-tsc` helper. Use `--project tsconfig.json` when
the strict project supplies aliases or custom resolution. It includes
predicate checking. Fix any compiler errors before interpreting proof
results. The MCP check and Lean tools take `typed` or `project` and use
`path` as the location of an unsaved `source` buffer.

## Guardrails

Never get a pass by:

- weakening an `@ensures` (for example `result >= 0` into `true`);
- adding to `@requires` only to hide a counterexample, unless the user wants
  that precondition and every caller can meet it;
- deleting a function, a `console.assert` or an obligation-producing line
  (an array read, a division) to make the proof go away;
- turning the file into one ShakeITS skips (a skipped function proves nothing);
- adding `any`, `as` or `<T>` casts, `!` (other than `xs[i]!`), `@ts-ignore`,
  `eval`, `new Function` or `declare` to verified code: `shakeits check --strict`
  reports each as a failure, and the proof trusts what they assert.

If a contract is truly unprovable, stop and report the failing obligation, the
counterexample and why, instead of changing the contract.

A contract can also be too weak and still prove. Break the body on purpose
(return the wrong value) and check that the proof then fails.

`@context` says why a function exists and what it relies on. Keep it current:
whenever you change a function, rewrite its context to match. The stamp
(`#1a2b3c4d`) is a fingerprint of code and contracts; run
`shakeits context --stamp FILE` only after you reviewed the text against the
new code. Stamping unreviewed text defeats the check. If the project sets
`[context] command` in `shakeits.toml`, `shakeits context --fill FILE` (add
`--dry-run` first) writes and stamps the missing or stale ones for you: read
the diff afterwards. See `references/context.md`.

## A whole file

`price.sts`, from first draft to proof.

```ts
// Prices are in cents. Discounts are whole percents.
@context
Applies a coupon discount. Checkout validates the coupon first, so percent is
already in 0..100; the contract still says so, because the next caller may not.
@end
@requires price >= 0 && percent >= 0 && percent <= 100
@ensures result >= 0 && result <= price
export function applyDiscount(price: number, percent: number): number {
  return price - (price * percent) / 100;
}

@requires price >= 0 && percent >= 0 && percent <= 100 && lo <= hi
@ensures result >= lo && result <= hi
export function discountedWithin(price: number, percent: number, lo: number, hi: number): number {
  const d = applyDiscount(price, percent);
  return d < lo ? lo : d > hi ? hi : d;
}
```

```console
$ shakeits check price.sts
price.sts
  ✓ applyDiscount (2 obligations)
  ✓ discountedWithin (2 obligations)

4 proved, 0 failed, 0 unknown, 0 functions skipped
```

Now a bug: change the last line of `discountedWithin` to `return d < lo ? lo : d;`
and run again.

```console
  ✗ discountedWithin (2 obligations)
      ✗ price.sts:16: postcondition on line 13 (returning at line 16) — counterexample: price = 0, percent = 0, lo = -1, hi = -1
```

The counterexample has `d` = 0 above `hi` = -1, so the code forgot the upper
bound. The fix is in the code (restore `d > hi ? hi : d`), not in the
`@ensures`. Calls are proved against the callee's contract only: the call to
`applyDiscount` adds an obligation that `price` and `percent` meet its
`@requires`, and afterwards only its `@ensures` is known about `d`.

## How clauses see values

| In code | In a clause |
| --- | --- |
| `number` | a mathematical real (floating point rounding, `NaN` and `Infinity` are ignored); with `shakeits check --float` (or `"float": true` over MCP) an IEEE 754 double, where `Number.isNaN(x)`, `Number.isFinite(x)`, `NaN` and `Infinity` are available and division by zero is not an obligation |
| `boolean` | a boolean |
| `T[]`, `readonly T[]`, `Array<T>` (`T` = number, boolean, string or an object) | an array; `xs.length`, `xs[i]`, `forall`/`exists` over indices. Local arrays only: `xs[i] = v` (in bounds), `xs.push(v)`, `xs.pop()` (non-empty), `xs.slice()` copy, `xs.slice(a, b)` (JS indices), `s.split(sep)` (string array), `new Array(n).fill(v)`, `[a, b]`, `const xs: T[] = []` |
| `string` | an SMT string of UTF-16 code units; `s.length`, `s[i]`, `s.charAt(i)`, `s.at(i)`, `startsWith`, `endsWith`, `includes`, `indexOf`, `lastIndexOf`, `slice(a, b)` (negative ok), `substring`, `repeat(literal)`, `padStart`/`padEnd(n, literal)`, `trim*`, `toUpperCase`/`toLowerCase` (need `isAscii(s)`), `replace`/`replaceAll`, `String(n)`/`${n}` for integers, `+`, `===`, `<`. `s.split(sep)` (no limit); no regex |
| object type (literal, or `type`/`interface` in the file) | one value per field; `p.x`, `{ x: 1, y: 2 }`, `result.x` |
| `T \| undefined`, `T \| null`, `x?: T` | prove `x !== undefined` for optional values or `x !== null` for nullable ones. `x != null` excludes both and `x ?? d` defaults either. A skipped `p?.x` yields `undefined`. `typeof null === "object"` |
| `"a" \| "b"`, `0 \| 1 \| 2` | the value, assumed to be one of them for parameters and fields, proved for returns, arguments and `const x: T = e` |
| `{ kind: "a", ... } \| { kind: "b", ... }` | a tag plus the fields of every variant; `s.kind` always, `s.r` needs the tag proved (`if`/`else`, `switch` ending each case in `return`/`break`, or `@requires`); build with `{ kind: "a", ... }` |
| the return value | `result` (only in `@ensures`) |
| a parameter | its value on entry |
| `Number.isInteger(x)` | true when `x` is a whole number |

Points that surprise people:

- Strings: `s[i]`/`charAt`/`at` need a proven in-range integer index; `slice`/
  `substring` arguments must be integers (negative ones follow JS);
  `toUpperCase`/`toLowerCase` need `@requires isAscii(s)`; `replaceAll`
  needs a non-empty pattern and `replace*` a `b` without `$`; `"a" + 1`
  is an error, `String(n)`/`${n}` need an integer with `|n| <= 2^53`. Astral characters
  count as 2, as in JS.
- Objects: `===` on objects is rejected (JS compares references); compare
  fields. Fields cannot be assigned: build a new object. Number fields are
  reals, so add `Number.isInteger(p.x)` when you need whole numbers. Fields
  may be `number`, `boolean`, `string`, arrays, nested objects, optionals
  (`x?: T`) or unions, not methods. In `.js` write `@param {{x: number}} p`.
- `@ensures` mentions parameters by the values the caller passed, even if the
  body reassigns them.
- `@requires` cannot mention `result`.
- An index `xs[i]` needs `Number.isInteger(i) && i >= 0 && i < xs.length` in
  scope, because in JS `xs[0.5]` and `xs[-1]` silently give `undefined`.
  Division needs a divisor provably non-zero.
- Several `@ensures` lines are all required. Use `||` inside one for a choice.
- Operators in clauses: `&& || !`, `=== !==`, `< <= > >=`, `+ - * /`, `?:`.
  Use `===`, never `==`.
- Ranges and implications: `forall(lo, hi, k => body)` and
  `exists(lo, hi, k => body)` (integers `lo <= k < hi`), `implies(a, b)`.
  No function calls inside `forall`/`exists` yet.

## Loops and invariants

A loop needs an `@invariant`: a boolean fact that is true before the loop,
stays true after each iteration, and, together with the loop condition being
false, implies what you need afterwards. In `.sts` write `@invariant ...`
lines directly above the `while` / `for`; in `.ts` and `.js` use
`// @invariant ...` comments there. Only `while` and
`for (init; cond; update)` loops are supported; `break` and `continue` are too
(`continue` must keep the invariants; after a `break` the loop condition is not
known to be false).
Start from the postcondition: if the result is "the sum of the first `i`
items", the invariant is `s === sum of the first i items` plus the range of
`i` (`0 <= i && i <= xs.length`). Without the range of the counter, index
reads inside the loop will fail. Always state `Number.isInteger(i)` for
counters: integer facts let Z3 treat `i` as an integer, without them many
obligations time out. Without `@decreases`, only that the result is
right if the function returns. To prove it also stops, add `@decreases EXPR`
above the loop (`// @decreases ...` in `.ts`/`.js`): an integer that is `>= 0`
while the loop runs and strictly smaller every iteration, e.g. `n - i`. The
output then says `terminates`; `shakeits check --require-termination` demands
it. Failures say "loop measure ... is non-negative" or "strictly decreases".
Recursive functions (also mutually recursive ones) take a function-level
`@decreases EXPR` beside `@requires`: every function in the cycle needs one, and
each recursive call must keep it `>= 0` and strictly below the caller's measure at
entry ("recursive call to `f` decreases the measure").
`%` needs `Number.isInteger` on both operands and a non-zero divisor; `Math.abs`,
`min`, `max`, `floor`, `ceil`, `trunc` are supported.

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

If a loop fails, find which part broke: the invariant does not hold on entry
(initialize differently), is not preserved (strengthen it with a fact the
body relies on), or is too weak to give the postcondition (add the missing
fact). The messages say which: "holds on entry", "is preserved", or a
postcondition after the loop.

## Reading counterexamples

| You see | It means |
| --- | --- |
| `x = -1` on a postcondition | with that input the code returns something the `@ensures` forbids; fix the code if the contract is right |
| `xs.length = 0` on an index | the code reads `xs[...]` of an empty array; add a guard or an `@requires xs.length > 0` the callers can meet |
| `index = 0.25` | the index is not an integer; require `Number.isInteger(index)` |
| `recursive call to `f` decreases the measure` fails | the argument is not smaller than the parameter in the `@decreases` measure; fix the argument or the measure |
| a name you do not recognise | a callee's result; the callee's `@ensures` is too weak for what you need |
| `?` instead of `✗` | Z3 gave up: see `references/errors.md` (timeouts, nonlinear arithmetic) |

Values are reals, so a counterexample like `x = 0.5` is legitimate unless the
contract demands an integer. Add `Number.isInteger(x)` to `@requires` if the
function is meant for whole numbers.

## TypeScript habits that fail

- Types other than `number`, `boolean`, `string`, arrays of those or of
  immutable objects, `void`, immutable objects, `T | undefined`, `T | null`, literal
  unions and discriminated unions. Class instances as parameters, generics, other unions
  (`number | string`, object unions without a literal tag field) and arrays of
  arrays or of optionals are unsupported. Simple classes can have contracts
  on constructors and methods. Use `this.field` for their instance state.
  A declaration cannot mix `null` and `undefined`, including `x?: T | null`.
- Destructuring, spread, optional calls `f?.()`, `xs?.[i]`, loose `==` (only
  `==` / `!=` against `null` or `undefined` work), `switch` cases that fall through.
- Shadowing a variable (a `let` with the name of a parameter or earlier local).
- `xs[i]` without a proven integer in-bounds index; `/` without a non-zero
  divisor.
- Mutating a parameter array or aliasing a mutable local (`const b = a`); returning a parameter array. Copy with `xs.slice()` first.
- Methods other than the ones above and calls to functions not in the same file.
- Assigning object fields outside a constructor. Avoid regular expressions,
  a limit argument to `split` and replacement strings with `$` patterns.

## What to copy

| Task | Start from |
| --- | --- |
| first file | `shakeits init`, then `hello.sts` |
| numeric functions and calls between them | `examples/abs_clamp.sts` |
| array indexing | `examples/safe_index.sts`, `examples/safe_index.js` |
| arrays of other types, building arrays with `push` | `examples/arrays.sts`, `examples/arrays.js` |
| contracts in a plain `.ts` doc comment | `examples/safe_index_jsdoc.ts` |
| `@context` | `examples/context.sts` |
| what failure looks like | `examples/bugs.sts` |
| live diagnostics in an editor | `shakeits lsp` (README, "Editor (LSP)") |

## Where to read more

| For | Read |
| --- | --- |
| a message from `shakeits check` | `references/errors.md` |
| writing and refreshing `@context` | `references/context.md` |
| a `?` obligation Z3 cannot close: proving it in Lean 4 | `references/lean.md` |
| design, assumptions and what is not proved | `docs/DESIGN.md` in the ShakeITS repo |
