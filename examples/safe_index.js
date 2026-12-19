// JavaScript flavour: types and contracts live in JSDoc, so the file runs as is.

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

/**
 * @param {number[]} xs
 * @returns {number}
 * @requires xs.length > 0
 * @ensures result === xs[0]
 */
export function head(xs) {
  return get(xs, 0);
}
