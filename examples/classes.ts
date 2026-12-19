// The same contracts in JSDoc, for a plain .ts file (DESIGN A29).

/**
 * @invariant this.cents >= 0
 */
export class Price {
  cents: number;

  /**
   * @requires cents >= 0
   */
  constructor(cents: number) {
    this.cents = cents;
  }

  /**
   * @requires Number.isInteger(pct) && 0 <= pct && pct <= 100
   * @ensures result <= this.cents
   */
  discounted(pct: number): number {
    return (this.cents * (100 - pct)) / 100;
  }
}
