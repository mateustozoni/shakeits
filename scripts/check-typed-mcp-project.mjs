// From the repository root, with shakeits-mcp, the matching helper and Z3.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const mcp = resolve('target/debug', 'shakeits-mcp' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const target = 'src/main.sts';
const dependency = 'src/count.sts';
const source = [
  'import type {Count} from "./count.sts";',
  '@ensures result === n + 1',
  'export function inc(n: Count) {return n + 1;}',
].join('\n');
const types = 'export type Count = number;';
const args = {
  project: 'config/tsconfig.json', path: target, source,
  buffers: [
    { path: dependency, source: [
      'import type {Whole} from "./units";',
      'export type Count = Whole;',
      // This postcondition would fail if an extra file became a proof target.
      '@ensures false',
      'export function other(n: Count) {return n;}',
    ].join('\n') },
    { path: 'src/units.ts', source: 'export type Whole = number;' },
  ],
};

function project(t) {
  const cwd = mkdtempSync(join(tmpdir(), 'shakeits MCP 🧪 '));
  t.after(() => rmSync(cwd, { recursive: true, force: true, maxRetries: 3 }));
  mkdirSync(join(cwd, 'config'));
  mkdirSync(join(cwd, 'src'));
  writeFileSync(join(cwd, args.project), JSON.stringify({
    compilerOptions: { strict: true, target: 'ES2022', lib: ['ES2022'], types: [], noEmit: true },
    include: ['../src/**/*.ts'],
  }));
  writeFileSync(join(cwd, target), 'stale disk content');
  return cwd;
}

function call(cwd, requests) {
  const input = requests.map(([name, params], id) => JSON.stringify({
    jsonrpc: '2.0', id, method: 'tools/call', params: { name, arguments: params },
  })).join('\n') + '\n';
  const out = spawnSync(mcp, [], {
    cwd, input, encoding: 'utf8', timeout: 120000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, 0, out.stderr);
  const replies = out.stdout.trim().split('\n').map(line => JSON.parse(line));
  assert.equal(replies.length, requests.length);
  return replies.map((reply, id) => {
    assert.equal(reply.id, id);
    assert.ok(reply.result, JSON.stringify(reply));
    return reply.result;
  });
}

function report(result) {
  assert.equal(result.isError, false, JSON.stringify(result));
  assert.equal(result.structuredContent.file, target);
  return result.structuredContent;
}

test('resolve an unsaved native type, then export and check only the target theorem', t => {
  const cwd = project(t);
  const [checked] = call(cwd, [['shakeits_check', { ...args, lean: true, lean_all: true }]]);
  const r = report(checked);
  assert.ok(r.ok, JSON.stringify(r));
  assert.equal(r.summary.proved, 1);
  assert.deepEqual(r.functions.map(f => f.name), ['inc']);
  assert.deepEqual(r.lean.map(ob => ob.function), ['inc']);
  const [proof] = r.lean;
  assert.equal(proof.name, 'inc_1');
  const dir = join(cwd, 'proofs', 'Obligations');
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, 'inc_1.lean'), proof.text);
  const [lean] = call(cwd, [['shakeits_lean_check', { ...args, dir: 'proofs' }]]);
  const verified = report(lean);
  assert.ok(verified.ok, JSON.stringify(verified));
  assert.equal(verified.summary.sorry, 1);
  assert.deepEqual(verified.obligations.map(ob => ob.function), ['inc']);
  assert.deepEqual(readdirSync(join(cwd, 'src')), ['main.sts']);
  assert.equal(readFileSync(join(cwd, target), 'utf8'), 'stale disk content');
});

test('compiler and contract diagnostics identify the unsaved dependency and block all proof work', t => {
  const cwd = project(t);
  const invalid = 'export const invalid: Count = "wrong";';
  const typo = '@ensures "😀" === "😀" && result.lenght === s.length';
  const withSource = text => ({ ...args, buffers: [{ path: dependency, source: types + '\n' + text }] });
  const bad = withSource(invalid);
  const replies = call(cwd, [
    ['shakeits_check', { ...bad, lean: true, lean_all: true }],
    ['shakeits_lean_check', { ...bad, dir: 'proofs', require_lean: true }],
    ['shakeits_lean_prove', { ...bad, dir: 'proofs' }],
    ['shakeits_check', { ...withSource(typo + '\nexport function echo(s: string) {return s;}'), lean: true }],
  ]);
  for (const [i, result] of replies.entries()) {
    const r = report(result);
    assert.equal(r.ok, false);
    assert.equal(r.summary.proved, 0);
    assert.equal(r.errors.length, 1, JSON.stringify(r));
    const [error] = r.errors;
    const col = (i === 3 ? typo.indexOf('lenght') : invalid.indexOf('invalid')) + 1;
    assert.deepEqual([error.path, error.line, error.column], [dependency, 2, col]);
    assert.match(error.message, i === 3 ? /TS2551/ : /TS2322/);
    assert.ok(result.content[0].text.includes(dependency + ':2:' + col + ':'));
    if (i === 0 || i === 3) {
      assert.deepEqual(r.functions, []);
      assert.deepEqual(r.lean, []);
    } else {
      assert.deepEqual(r.obligations, []);
      assert.equal(r.summary.generated, 0);
    }
  }
  assert.deepEqual(readdirSync(cwd).sort(), ['config', 'src']);
});

test('a project with only the main buffer reports the location of errors on disk', t => {
  const cwd = project(t);
  writeFileSync(join(cwd, dependency + '.ts'), types + '\nexport const broken: Count = "bad";');
  const [result] = call(cwd, [['shakeits_check', { project: args.project, path: target, source }]]);
  const r = report(result);
  assert.equal(r.ok, false);
  assert.deepEqual(r.functions, []);
  const [error] = r.errors;
  assert.deepEqual([basename(error.path), error.line, error.column], ['count.sts.ts', 2, 14]);
  assert.match(error.message, /^TS2322/);
  assert.match(result.content[0].text, /count\.sts\.ts:2:14: TS2322/);
});

test('buffers require a project, an explicit target path and distinct compiler paths', t => {
  const cwd = project(t);
  const cases = [
    [{ ...args, project: undefined }, /project/],
    [{ ...args, path: undefined }, /path/],
    [{ ...args, buffers: [] }, /nonempty/],
    [{ ...args, buffers: [{ path: dependency }] }, /source/],
    [{ ...args, buffers: [{ path: 'src/main.sts.ts', source: '' }] }, /duplicate project input/],
    [{ ...args, buffers: [...args.buffers, { path: 'src/./count.sts', source: '' }] }, /duplicate project input/],
  ];
  const results = call(cwd, cases.map(([params]) => ['shakeits_check', params]));
  for (const [i, result] of results.entries()) {
    assert.equal(result.isError, true, JSON.stringify(result));
    assert.match(result.content[0].text, cases[i][1]);
  }
});
