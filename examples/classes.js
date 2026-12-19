// Class contracts in plain JavaScript: field types come from `@type` (DESIGN A29).

export class Box {
  /** @type {number} */
  w;
  /** @type {number} */
  h;

  /**
   * @param {number} w
   * @param {number} h
   * @requires w > 0 && h > 0
   * @ensures this.w === w && this.h === h
   */
  constructor(w, h) {
    this.w = w;
    this.h = h;
  }

  /**
   * @returns {number}
   * @ensures result === this.w * this.h
   */
  area() {
    return this.w * this.h;
  }
}
