// JavaScript flavour: unions and optionals typed in JSDoc.

/**
 * @param {number | undefined} x
 * @returns {number}
 * @ensures result >= 0
 */
export function orZero(x) {
  return x === undefined || x < 0 ? 0 : x;
}

/**
 * @param {"on" | "off"} state
 * @returns {1 | 0}
 * @ensures result === (state === "on" ? 1 : 0)
 */
export function toBit(state) {
  return state === "on" ? 1 : 0;
}

/**
 * @param {{kind: "a", n: number} | {kind: "b", s: string}} v
 * @returns {number}
 * @ensures v.kind === "b" ? result === v.s.length : result === v.n
 */
export function size(v) {
  if (v.kind === "a") {
    return v.n;
  }
  return v.s.length;
}
