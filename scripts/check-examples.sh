#!/usr/bin/env bash
# End-to-end check: the good examples must prove, every function in
# examples/bugs.sts must fail. Needs z3 on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --quiet -p shakeits_cli
bin=target/debug/shakeits

$bin check examples/safe_index.sts examples/abs_clamp.sts examples/safe_index.js

out=$($bin check examples/bugs.sts || true)
echo "$out"
echo "$out" | grep -q " 3 failed" || { echo "bugs.sts: expected 3 failures"; exit 1; }

out=$($bin check examples/safe_index_jsdoc.ts || true)
echo "$out" | grep -q "✓ at " || { echo "safe_index_jsdoc.ts: at should prove"; exit 1; }
echo "$out" | grep -q "✗ atMissingIntegerCheck" || { echo "safe_index_jsdoc.ts: missing integer check should fail"; exit 1; }

$bin build examples/safe_index.sts > /dev/null
echo "examples OK"
