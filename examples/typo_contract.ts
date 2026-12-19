// A contract with a typo. `shakeits check --typecheck-contracts` type-checks
// every clause as a TypeScript expression in the function's scope and reports
// it (needs the experimental `shakeits-tsc` helper, see docs/tsc-rs.md).

/**
 * @requires xs.lenght > 0
 * @ensures result >= 0 && result < xs.length
 */
export function pick(xs: number[]): number {
  return 0;
}
