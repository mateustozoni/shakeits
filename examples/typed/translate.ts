// Run: shakeits check --project examples/typed/tsconfig.json
import type { Point } from "./units";

/**
 * @ensures result.x === p.x + dx
 * @ensures result.y === p.y
 */
export function translateX(p: Point, dx: number): Point {
  return { x: p.x + dx, y: p.y };
}
