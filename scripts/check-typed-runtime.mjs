// Compare the two checked JS bodies with Node, then replay a solver model.
// Run from the repository root after building the debug CLI and helper.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target/debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);

// Node runs these functions directly. Send their exact source to the checker
// so the implementation under test cannot drift from the one we execute.
const negative = x => x < 0 || x === 0 && 1 / x === -Infinity;
const reversed = x => x < 0 || x === 0 && 1 / x === Infinity;
const crab = s => s.length >= 2 && s[0] === '\uD83E' && s[1] === '\uDD80';

function check(cwd, implementation, status) {
  const source = [
    '/** @param {number} x',
    ' * @returns {boolean}',
    ' * @requires Number.isFinite(x)',
    ' * @ensures result === (x === 0 ? 1 / x === -Infinity : x < 0) */',
    'export const negative = ' + implementation.toString() + ';',
    '/** @param {string} s',
    ' * @returns {boolean}',
    ' * @ensures result === s.startsWith("🦀") */',
    'export const crab = ' + crab.toString() + ';',
  ].join('\n');
  writeFileSync(join(cwd, 'runtime.mjs'), source);
  const out = spawnSync(cli, ['check', '--typed', '--float', '--json', 'runtime.mjs'], {
    cwd, encoding: 'utf8', timeout: 30000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, status, out.stdout + out.stderr);
  const report = JSON.parse(out.stdout);
  assert.equal(report.ok, status === 0, out.stdout);
  assert.equal(report.summary.unknown + report.summary.skipped, 0, out.stdout);
  const [file] = report.files;
  assert.deepEqual(file.errors, []);
  assert.deepEqual(file.functions.map(f => f.name), ['negative', 'crab']);
  for (const f of file.functions) {
    assert.ok(f.obligations.some(o => o.what.includes('postcondition')), JSON.stringify(f));
  }
  return file.functions;
}

test('typed floating-point proofs agree with Node and a counterexample reproduces', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'shakeits runtime '));
  t.after(() => rmSync(cwd, { recursive: true, force: true, maxRetries: 3 }));
  const expected = x => x < 0 || Object.is(x, -0);
  for (const x of [-Number.MAX_VALUE, -1, -Number.MIN_VALUE, -0, 0, Number.MIN_VALUE, 1, Number.MAX_VALUE]) {
    assert.equal(negative(x), expected(x));
  }
  for (const s of ['', '🦀', '🦀x', 'x🦀', '😀', '\uD83E', '\uDD80', '\uD83E!']) {
    assert.equal(crab(s), s.startsWith('🦀'));
  }
  for (const f of check(cwd, negative, 0)) {
    assert.ok(f.obligations.every(o => o.verdict === 'proved'), JSON.stringify(f));
  }

  // Flip the sign test on the reciprocal and keep both contracts unchanged.
  const [bad, unchanged] = check(cwd, reversed, 1);
  assert.equal(unchanged.status, 'ok');
  const failures = bad.obligations.filter(o => o.verdict === 'refuted');
  assert.equal(failures.length, 1, JSON.stringify(bad));
  assert.match(failures[0].what, /postcondition/);
  const { x: model } = failures[0].counterexample;
  assert.equal(typeof model, 'string');
  assert.notEqual(model.trim(), '');
  const x = Number(model); // Keep the sign of a reported -0.
  assert.ok(Number.isFinite(x), model);
  assert.equal(negative(x), expected(x), model);
  assert.notEqual(reversed(x), expected(x), model);
});
