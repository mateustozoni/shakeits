#!/usr/bin/env bash
# End-to-end check: the good examples must prove, every function in
# examples/bugs.sts must fail. Needs z3 on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --quiet -p shakeits_cli
bin=target/debug/shakeits

$bin check examples/safe_index.sts examples/abs_clamp.sts examples/safe_index.js examples/loops.sts examples/loops.js examples/strings.sts examples/strings2.sts examples/objects.sts examples/objects.js examples/arrays.sts examples/arrays.js examples/math.sts examples/unions.sts examples/unions.js examples/classes.sts examples/classes.ts examples/classes.js

# A contract on a const arrow must reach Z3, including in a .js file.
out=$($bin check examples/arrows.sts examples/arrows.js)
echo "$out"
for name in magnitudeOf capped successor; do
  echo "$out" | grep -q "✓ $name (" || { echo "missing arrow check for $name"; exit 1; }
done

# Strict mode: every rule must fire on strict.ts, and the file must fail.
out=$($bin check --strict examples/strict.ts || true)
echo "$out"
for rule in no-any no-cast no-non-null no-ts-ignore no-eval no-declare; do
  echo "$out" | grep -q "\[$rule\]" || { echo "strict.ts: $rule should fire"; exit 1; }
done
if $bin check --strict examples/strict.ts > /dev/null; then echo "strict.ts: --strict should fail"; exit 1; fi
$bin check --strict examples/safe_index.sts

out=$($bin check examples/bugs.sts || true)
echo "$out"
echo "$out" | grep -q " 11 failed" || { echo "bugs.sts: expected 11 failures"; exit 1; }

# Class methods: all of bad_classes.sts must fail (DESIGN A29).
out=$($bin check examples/bad_classes.sts || true)
echo "$out"
echo "$out" | grep -q " 3 failed" || { echo "bad_classes.sts: expected 3 failures"; exit 1; }

# Termination: every loop in these has a @decreases; one without fails --require-termination.
$bin check --require-termination examples/loops.js examples/math.sts examples/recursion.sts
out=$($bin check examples/loops.sts)
echo "$out" | grep -q "✓ allNonNegative .*terminates" || { echo "loops.sts: allNonNegative should be reported as terminating"; exit 1; }
tmp=$(mktemp -d)
cat > "$tmp/nodec.sts" <<'EOS'
@requires Number.isInteger(n) && n >= 0
@ensures result === n
export function count(n: number): number {
  let i = 0;
  @invariant Number.isInteger(i) && 0 <= i && i <= n
  while (i < n) { i = i + 1; }
  return i;
}
EOS
$bin check "$tmp/nodec.sts"
if $bin check --require-termination "$tmp/nodec.sts" > /dev/null; then echo "--require-termination should fail without @decreases"; exit 1; fi
rm -rf "$tmp"

# Floats: every property holds over reals; in --float mode the first two fail
# (rounding) and the bounded ones are still proved.
$bin check examples/floats.sts
out=$($bin check --float examples/floats.sts || true)
echo "$out"
echo "$out" | grep -q " 2 failed" || { echo "floats.sts: expected 2 failures with --float"; exit 1; }
echo "$out" | grep -q "✗ addThenSubtract" || { echo "floats.sts: addThenSubtract should fail with --float"; exit 1; }
echo "$out" | grep -q "✓ clamp" || { echo "floats.sts: clamp should prove with --float"; exit 1; }

out=$($bin check examples/safe_index_jsdoc.ts || true)
echo "$out" | grep -q "✓ at " || { echo "safe_index_jsdoc.ts: at should prove"; exit 1; }
echo "$out" | grep -q "✗ atMissingIntegerCheck" || { echo "safe_index_jsdoc.ts: missing integer check should fail"; exit 1; }

# @context: stamp a copy, edit the code, and the context must turn stale.
tmp=$(mktemp -d)
cp examples/context.sts "$tmp/ctx.sts"
$bin context --stamp "$tmp/ctx.sts" > /dev/null
$bin check --require-context "$tmp/ctx.sts" > /dev/null
sed -i 's#/ 100;#/ 100 + 0;#' "$tmp/ctx.sts"
if $bin check --require-context "$tmp/ctx.sts" > /dev/null; then echo "edited code should make @context stale"; exit 1; fi
$bin context --prompt "$tmp/ctx.sts" | grep -q "applyDiscount" || { echo "prompt should cover the stale function"; exit 1; }
rm -rf "$tmp"

# Lean export: --lean-all writes one theorem per obligation, plus the Lake stubs.
lean=$(mktemp -d)
$bin check --emit-lean "$lean" --lean-all examples/loops.sts > /dev/null
test -f "$lean/lakefile.lean" && test -f "$lean/lean-toolchain" && test -f "$lean/README.md"
grep -q "theorem max_8" "$lean/Obligations/max_8.lean"
# Lean check-back (no lake needed): a sorry file is "still sorry", a changed statement is rejected.
out=$($bin lean check "$lean" examples/loops.sts)
echo "$out" | grep -q "max obligation 8.*still sorry" || { echo "lean check: sorry file should be reported"; exit 1; }
sed -i 's/^    : .* := by$/    : True := by/; s/^  sorry/  trivial/' "$lean/Obligations/max_8.lean"
out=$($bin lean check "$lean" examples/loops.sts || true)
echo "$out" | grep -q "max obligation 8.*statement mismatch" || { echo "lean check: changed statement should be rejected"; exit 1; }
if $bin lean check "$lean" examples/loops.sts > /dev/null; then echo "lean check: mismatch should exit non-zero"; exit 1; fi
rm -rf "$lean"

$bin build examples/safe_index.sts > /dev/null
echo "examples OK"

# Contract type-checking (experimental): only when a checker is available
# (SHAKEITS_TSC, or the shakeits-tsc helper built from crates/shakeits_tscheck).
if [ -n "${SHAKEITS_TSC:-}" ] || command -v shakeits-tsc > /dev/null; then
  $bin check --typecheck-contracts examples/safe_index.sts examples/abs_clamp.sts examples/loops.sts examples/strings.sts examples/strings2.sts examples/objects.sts examples/unions.sts examples/loops.js examples/arrays.js
  $bin check --typecheck-contracts examples/classes.sts examples/classes.ts examples/classes.js
  $bin check --typecheck-contracts examples/arrows.sts examples/arrows.js
  out=$($bin check --typecheck-contracts examples/typo_contract.ts || true)
  echo "$out"
  echo "$out" | grep -q "typo_contract.ts:6:17: .*TS2551" || { echo "typo_contract.ts: expected TS2551 on the property"; exit 1; }
  tmp=$(mktemp -d)
  cat > "$tmp/predicates.mjs" <<'EOS'
/** @param {number[]} xs
 * @returns {number}
 * @requires xs.length
 * @ensures result
 */
export function bad(xs) {
  // @invariant i
  for (let i = 0; i < xs.length; i++) {}
  return xs.length;
}
/** @invariant this.coutn >= 0 */
export class Counter {
  /** @type {number} */
  count;
  /** @param {number} n
   * @ensures this.coutn === n */
  constructor(n) { this.count = n; }
}
EOS
  out=$($bin check --typecheck-contracts "$tmp/predicates.mjs" || true)
  rm -f "$tmp/predicates.mjs"
  rmdir "$tmp"
  for tag in requires ensures invariant; do
    echo "$out" | grep -q "@$tag of bad: TS.*boolean" || { echo "predicates.mjs: expected boolean error for @$tag"; exit 1; }
  done
  echo "$out" | grep -q "@invariant of Counter: TS2551" || { echo "expected class invariant typo"; exit 1; }
  echo "$out" | grep -q "@ensures of Counter.constructor: TS2551" || { echo "expected constructor typo"; exit 1; }
  if SHAKEITS_TSC=true $bin check --typecheck-contracts examples/safe_index.sts > /dev/null 2>&1; then
    echo "a no-op checker must not pass"; exit 1
  fi
else
  echo "skipping --typecheck-contracts examples (no shakeits-tsc helper)"
fi
