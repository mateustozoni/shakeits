// JavaScript flavour: objects and strings typed in JSDoc, runs as is.

/**
 * @param {{x: number, y: number}} p
 * @param {string} label
 * @returns {{x: number, y: number}}
 * @requires label.length > 0
 * @ensures result.x === p.y && result.y === p.x
 */
export function swap(p, label) {
  return { x: p.y, y: p.x };
}

/**
 * @param {string} first
 * @param {string} last
 * @returns {string}
 * @ensures result.length === first.length + last.length + 1
 * @ensures result.startsWith(first) && result.endsWith(last)
 */
export function fullName(first, last) {
  return first + " " + last;
}
