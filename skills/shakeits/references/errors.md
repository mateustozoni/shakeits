# Messages from `shakeits check`

Search this page for a few plain words of what you see. Replace names and
numbers in your head: `xs` stands for your array, `f` for your function.

## Verdicts

| Seen | Cause | Write |
| --- | --- | --- |
| `✗ ... postcondition on line N (returning at line M) — counterexample: ...` | On the path to the `return` at line M, the `@ensures` at line N can be false for the printed inputs | Fix the code if the contract is right. Fix the contract only if it was wrong to begin with, and tell the user. |
| `✗ ... array index is an integer within bounds — counterexample: xs.length = 0` | An `xs[i]` can run when `i` is out of range or not whole | `@requires Number.isInteger(i) && i >= 0 && i < xs.length`, or an `if` that guards the read |
| `index = 0.25` (or any fraction) in that counterexample | `Number.isInteger(i)` is missing | Add `Number.isInteger(i)` to `@requires` or to the guard |
| `✗ ... division by zero` (a divisor can be 0) | the divisor is not provably non-zero | `@requires d !== 0`, or branch on `d === 0` first |
| `✗ ... console.assert` | the asserted fact can be false | the assert is a proof goal; make it follow from `@requires`/branches, or fix the code. Do not delete it. |
| `✗ ... precondition of \`g\` (line N)` | a call to `g` may violate `g`'s `@requires` | prove it first (a guard or your own `@requires`), do not loosen `g` |
| `✗ ... every path returns a value` (or a missing return) | some path ends without `return` | add the missing `return` |
| `? ... solver said unknown` / timeout | Z3 gave up, usually nonlinear arithmetic (`x * y`) or a big formula | `--timeout 60`; split the function; add intermediate `console.assert` facts; bound the numbers in `@requires` |
| `? ... could not run z3` / `solver failed` | z3 missing or broken | `shakeits doctor`; install z3 or pass `--z3 PATH` |
| `⚠ ... @context is stale` | code or contract changed since the stamp | rewrite the context, then `shakeits context --stamp FILE` (see `context.md`) |
| `✗ ... no @context block` / `@context was never stamped` | `--require-context` is on | write the block; review; stamp |

## Skips and syntax (the function is not checked)

A skipped function prints `- name skipped: file:line: reason`. A skip proves
nothing and makes the check exit with status 1 (`ok: false`, `summary.skipped`
in JSON and MCP). Rewrite the code into the supported subset or report it.

| Seen | Cause | Write |
| --- | --- | --- |
| `syntax error: ...` | the file does not parse | fix the syntax; `.sts` contract lines must start with `@` at the line start |
| `empty contract clause` | `@requires` or `@ensures` with no expression | write the expression or delete the line |
| `contract is not followed by a top-level function declaration` | a contract sits above something that is not a function | move it directly above `export function` |
| `use \`===\` / \`!==\`; loose equality is not supported` | `==` or `!=` | use `===` / `!==` |
| `\`name\` shadows another variable; rename it (not supported yet)` | a `let`/`const` reuses a name | pick a new name |
| `assignment to unknown variable \`x\`` | assigning before declaring | declare it with `let` |
| `unknown variable \`x\`` | a name in code or a contract is not a parameter or local | check spelling; contracts can only use parameters and `result` |
| `call to unknown function \`g\`` | `g` is not in the same file, or has no body | put it in the file, or inline it |
| `\`g\` expects N arguments` | wrong argument count | fix the call |
| `\`result\` used where there is no return value` | `result` in a `void` function | drop it |
| `\`.length\` is only supported on number[]` / `indexing is only supported on number[]` | a string or object | use `number[]` or leave the function unchecked |
| `JSDoc type \`T\` is not supported in v0` | a `@param {T}` outside number, boolean, number[] | restrict the types |
| `destructuring is not supported yet`, `spread arguments are not supported`, `optional calls are not supported`, `\`??\` not supported` | unsupported syntax | rewrite with plain assignments and `if` |
| `statement not supported in v0` / `expression not supported in v0` | loops (until your version supports them), `switch`, `try`, templates and so on | rewrite with `if` and recursion, or report |
| `operands have unsupported types for this operator`, `expected a number`, `expected a boolean` | mixed types in an operator | make both sides the same type |
| `both branches of \`?:\` must be number or boolean` | a ternary returns something else | return numbers or booleans |
| `functions returning arrays cannot be called yet` | a call to an array-returning function | compute inline |
| `function has no body` | an overload or declare | give it a body |
