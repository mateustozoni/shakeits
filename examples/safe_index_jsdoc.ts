// Plain .ts: contracts in a doc comment, so tsc and editors are unaffected.
// Useful for adopting ShakeITS gradually in an existing project.

/**
 * @requires Number.isInteger(index) && index >= 0 && index < xs.length
 * @ensures result === xs[index]
 */
export function at(xs: readonly number[], index: number): number {
  return xs[index]!;
}

/**
 * The design doc's example without `Number.isInteger`: ShakeITS rejects it,
 * because `xs[0.5]` is `undefined` in JavaScript.
 * @requires index >= 0 && index < xs.length
 * @ensures result === xs[index]
 */
export function atMissingIntegerCheck(xs: readonly number[], index: number): number {
  return xs[index]!;
}
