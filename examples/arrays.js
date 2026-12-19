/**
 * Arrays in plain JavaScript: element types come from JSDoc.
 * @param {string[]} xs
 * @param {string} suffix
 * @returns {string[]}
 * @ensures result.length === xs.length
 * @ensures forall(0, xs.length, i => result[i] === xs[i] + suffix)
 */
export function addSuffix(xs, suffix) {
  const out = xs.slice();
  /** @invariant Number.isInteger(i) && 0 <= i && i <= xs.length */
  /** @invariant out.length === xs.length */
  /** @invariant forall(0, i, k => out[k] === xs[k] + suffix) */
  /** @invariant forall(i, xs.length, k => out[k] === xs[k]) */
  for (let i = 0; i < xs.length; i++) {
    out[i] = xs[i] + suffix;
  }
  return out;
}

/**
 * @param {{ok: boolean, n: number}[]} rs
 * @returns {number}
 * @requires rs.length > 0
 * @ensures result === rs[0].n
 */
export function firstN(rs) {
  return rs[0].n;
}
