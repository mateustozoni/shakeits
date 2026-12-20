export type Reading = number;
export type Readings = readonly Reading[];

export interface Point {
  readonly x: Reading;
  readonly y: Reading;
}

export type Sample =
  | { kind: "ok"; point: Point }
  | { kind: "empty" };
