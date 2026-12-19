# Writing `@context`

A contract says what a function guarantees. `@context` says why it exists and
what it relies on, so the next person or model who edits it does not break an
assumption the contract cannot express. It works on any function, even one
ShakeITS cannot prove.

## Where it goes

`.sts`: lines above the function, closed by `@end`.

```ts
@context
Discounts are in percent (0..100), never a fraction. Checkout validates the
coupon before calling, so percent is already in range.
@end
@requires price >= 0 && percent >= 0 && percent <= 100
@ensures result >= 0 && result <= price
export function applyDiscount(price: number, percent: number): number { ... }
```

`.ts` / `.js`: the same text inside the doc comment, from `@context` to
`@end`, or to the next tag.

## What to write

Two to five sentences. Cover what the contract cannot say:

- why the function exists and who calls it;
- units, ranges and conventions (percent vs fraction, cents vs dollars);
- assumptions about callers or data the code relies on;
- surprising choices ("rounds toward zero on purpose: finance asked for it").

Do not restate the code or the contract line by line. Do not write what you
changed (that is for commit messages).

## The stamp

`@context #1a2b3c4d` is a fingerprint of the function's code and contracts;
whitespace and comments do not count. When the function changes and the
context does not, the stamp stops matching and the context is stale.

| Status | Meaning | Do |
| --- | --- | --- |
| missing | no block | write one |
| unstamped | a block without a stamp | read it against the code, then stamp |
| fresh | matches the code | nothing |
| stale | code changed after the stamp | rewrite it, then stamp |

## Workflow

1. `shakeits context FILE` lists the status of every function.
2. For each stale or missing one, `shakeits context --prompt FILE` prints a
   ready prompt with the code, contracts and old text. Read the function and
   write the new block yourself or answer that prompt.
3. Re-read the block against the final code. Is every claim still true?
4. Only then `shakeits context --stamp FILE`. Stamping tells the next reader
   that a human or model checked the text, so do not stamp unreviewed text.
5. `shakeits check --require-context FILE` must exit 0.

Never edit the stamp by hand and never stamp just to silence a warning.

## Letting the CLI call a model

If `shakeits.toml` has `[context] command = "..."` (or `SHAKEITS_CONTEXT_CMD`
is set), `shakeits context --fill [--dry-run] FILE` runs that command once per
missing or stale function (prompt on stdin, text on stdout), writes the block
in the right place and stamps it. Fresh contexts are never touched. As an
agent you usually do not need it: you are the model, so use steps 1 to 5 above.
Use `--fill` for bulk refreshes, then review the diff it prints before
committing. `shakeits build --fill-context FILE.sts` does the same before building.
