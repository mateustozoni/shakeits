// Run from the repository root with the debug CLI, shakeits-tsc and Z3.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target/debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const good = '/** @ensures result === n */\nexport function echo(n: number) { return n; }\n';
const invalid = '/** @ensures result === n */\nexport default (n: number) => n;\n';

function fixture(t) {
  const cwd = mkdtempSync(join(tmpdir(), 'shakeits blocked '));
  t.after(() => rmSync(cwd, { recursive: true, force: true, maxRetries: 3 }));
  writeFileSync(join(cwd, 'tsconfig.json'), JSON.stringify({
    compilerOptions: { strict: true, target: 'ES2022', types: [], lib: ['ES2022'] },
    include: ['*.ts'],
  }));
  writeFileSync(join(cwd, 'a.ts'), good);
  return cwd;
}

function run(cwd, args, status = 1) {
  const out = spawnSync(cli, [...args, '--project', 'tsconfig.json', '--json'], {
    cwd, encoding: 'utf8', timeout: 120000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, status, out.stdout + out.stderr);
  const report = JSON.parse(out.stdout);
  assert.equal(report.ok, status === 0, out.stdout);
  return report;
}

function blocked(cwd, files, message, line) {
  const report = run(cwd, ['check', '--lean-all', '--emit-lean', 'lean', '--emit-smt', 'smt', ...files]);
  assert.equal(report.summary.proved, 0);
  assert.deepEqual(report.files.flatMap(f => f.functions), []);
  const errors = report.files.flatMap(f => f.errors.map(e => [basename(f.path), e]));
  assert.equal(errors.length, 1, JSON.stringify(report));
  const [[path, error]] = errors;
  assert.deepEqual([path, error.line], ['b.ts', line]);
  assert.match(error.message, message);
  for (const dir of ['lean', 'smt']) assert.equal(existsSync(join(cwd, dir)), false, dir);
}

test('a lowering error blocks siblings, peer files, exports and Lean replay', t => {
  const cwd = fixture(t);
  writeFileSync(join(cwd, 'b.ts'), invalid + good.replace('echo', 'sibling'));
  for (const files of [['a.ts', 'b.ts'], ['b.ts', 'a.ts'], [], ['b.ts']]) {
    blocked(cwd, files, /default exports/, 1);
  }
  const replay = run(cwd, ['lean', 'check', 'lean', 'a.ts', 'b.ts']);
  assert.deepEqual(replay.obligations, []);
  assert.match(replay.errors.join('\n'), /b\.ts:1: .*default exports/);
  // An unselected contract does not participate in the proof.
  assert.equal(run(cwd, ['check', 'a.ts'], 0).summary.proved, 1);
  writeFileSync(join(cwd, 'b.ts'), good.replace('echo', 'sibling'));
  assert.equal(run(cwd, ['check', 'a.ts', 'b.ts'], 0).summary.proved, 2);
});

test('source and predicate errors keep their original project diagnostics', t => {
  const cwd = fixture(t);
  const file = join(cwd, 'b.ts');
  writeFileSync(file, good + 'const invalid: number = "wrong";');
  blocked(cwd, ['a.ts', 'b.ts'], /TS2322/, 3);
  writeFileSync(file, good.replace('result === n', 'result.missing'));
  blocked(cwd, ['a.ts', 'b.ts'], /TS2339.*missing/, 1);
});
