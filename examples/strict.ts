// Strict mode: one violation per rule. `shakeits check --strict examples/strict.ts` must fail.

const loose: any = 1; // no-any

const asCast = loose as number; // no-cast
const angle = <number>asCast; // no-cast

const xs: number[] = [1, 2, 3];
const found = xs.find((x) => x > 1)!; // no-non-null

// @ts-ignore
const wrong: string = 1; // no-ts-ignore

// @ts-expect-error
const alsoWrong: string = 2; // no-ts-ignore

const computed = eval("1 + 1"); // no-eval
const built = new Function("x", "return x"); // no-eval

declare function trusted(x: number): number; // no-declare
declare const limit: number; // no-declare

export { angle, found, wrong, alsoWrong, computed, built, trusted, limit };
