// JavaScript flavour: invariants go in a comment right above the loop.

/**
 * @param {number[]} xs
 * @returns {number}
 * @ensures result >= 0
 */
export function countPositive(xs) {
  let count = 0;
  // @invariant Number.isInteger(i) && 0 <= i && i <= xs.length
  // @invariant 0 <= count && count <= i
  // @decreases xs.length - i
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] > 0) {
      count++;
    }
  }
  return count;
}
