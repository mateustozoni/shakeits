// Run from the repository root with the debug CLI, shakeits-tsc and Z3.
// Imports in these projects only carry types. Each body is proved locally.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target/debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const config = ['--project', 'tsconfig.json'];

function project(t, files, roots = { include: ['*.ts'] }) {
  const dir = mkdtempSync(join(tmpdir(), 'shakeits project 🧪 '));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const compilerOptions = {
    strict: true, target: 'ES2022', lib: ['ES2022'], types: [], noEmit: true,
    allowJs: true, checkJs: true, moduleDetection: 'legacy',
  };
  writeFileSync(join(dir, 'tsconfig.json'), JSON.stringify({ compilerOptions, ...roots }));
  for (const [file, text] of Object.entries(files)) {
    mkdirSync(dirname(join(dir, file)), { recursive: true });
    writeFileSync(join(dir, file), text);
  }
  return dir;
}

function run(cwd, args, code = 0) {
  const out = spawnSync(cli, [...args, '--json'], {
    cwd, encoding: 'utf8', timeout: 120000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, code, out.stdout + out.stderr);
  const report = JSON.parse(out.stdout);
  assert.equal(report.ok, code === 0, out.stdout);
  return report;
}

function proved(report, expected) {
  assert.equal(report.summary.proved, Object.keys(expected).length);
  assert.deepEqual(report.files.map(f => basename(f.path)).sort(), Object.keys(expected).sort());
  for (const file of report.files) {
    assert.deepEqual(file.functions.map(f => f.name), [expected[basename(file.path)]]);
    assert.deepEqual(file.functions[0].obligations.map(o => o.verdict), ['proved']);
  }
}

function blocked(dir, files = []) {
  const report = run(dir, ['check', ...config, ...files], 1);
  assert.equal(report.summary.proved, 0);
  assert.deepEqual(report.files.flatMap(f => f.functions), []);
  assert.ok(report.files.some(f => f.errors.length), 'expected a project diagnostic');
  return report.files;
}

function leanRoundTrip(dir, expected, files = []) {
  proved(run(dir, ['check', '--lean-all', '--emit-lean', 'proofs', ...config, ...files]), expected);
  const lean = run(dir, ['lean', 'check', ...config, 'proofs', ...files]);
  assert.equal(lean.summary.sorry, Object.keys(expected).length);
  assert.equal(lean.summary.proved, 0);
  assert.deepEqual(lean.obligations.map(o => basename(o.file)).sort(), Object.keys(expected).sort());
  for (const ob of lean.obligations) assert.equal(ob.function, expected[basename(ob.file)]);
}

test('implicit targets are the TS and JS glob roots, excluding imported dependencies', t => {
  const dir = project(t, {
    'types.ts': 'export type Count = number;\n/** @ensures false */\nexport function outside() {return 0;}',
    'src/inc.ts': 'import type {Count} from "../types";\n/** @ensures result === n + 1 */\nexport function inc(n: Count) {return n + 1;}',
    'src/nested/copy.js': '/** @param {number} n\n * @ensures result === n */\nexport function copy(n) {return n;}',
    'src/ignored.ts': 'export const broken: number = "excluded";',
  }, { include: ['src/**/*.ts', 'src/**/*.js'], exclude: ['src/ignored.ts'] });
  const expected = { 'inc.ts': 'inc', 'copy.js': 'copy' };
  proved(run(dir, ['check', ...config]), expected);
  proved(run(dir, ['check', ...config, 'src/inc.ts']), { 'inc.ts': 'inc' });
  leanRoundTrip(dir, expected);
});

const native = {
  'a.sts': 'export type Count = number;\n@ensures result === n + 1\nexport function inc(n: Count) {return n + 1;}',
  'b.sts': 'import type {Count as Amount} from "./a.sts";\n@ensures result === n\nexport const copy = (n: Amount) => n;',
};

test('virtual .sts roots resolve types in either order without writing generated TS', t => {
  const dir = project(t, native);
  const expected = { 'a.sts': 'inc', 'b.sts': 'copy' };
  for (const files of [['a.sts', 'b.sts'], ['b.sts', 'a.sts']]) {
    const report = run(dir, ['check', ...config, ...files]);
    proved(report, expected);
    assert.deepEqual(report.files.map(f => basename(f.path)), files);
    assert.deepEqual(readdirSync(dir).sort(), ['a.sts', 'b.sts', 'tsconfig.json']);
    for (const file of files) assert.equal(readFileSync(join(dir, file), 'utf8'), native[file]);
  }
  leanRoundTrip(dir, expected, ['a.sts', 'b.sts']);
});

test('an excluded target or a source error in the second root blocks the whole batch', t => {
  // The excluded file is still reachable through the type import in b.sts.
  const excluded = project(t, native, { include: ['*.ts'], exclude: ['a.sts.ts'] });
  const errors = blocked(excluded, ['b.sts', 'a.sts']).flatMap(f => f.errors);
  assert.match(errors.map(e => e.message).join('\n'), /outside|exclud|root files|not included/i);

  const invalid = project(t, { ...native, 'b.sts': native['b.sts'] + '\nexport const bad: Amount = "wrong";' });
  const files = blocked(invalid, ['a.sts', 'b.sts']);
  const second = files.find(f => basename(f.path) === 'b.sts');
  assert.ok(second?.errors.some(e => /TS2322/.test(e.message) && e.line === 4), JSON.stringify(files));
});

test('same-named functions use their own types and report contract errors in UTF-16', t => {
  const clause = ' * @ensures "😀" === "😀" && result.length === s.length';
  const words = '\uFEFF/**\r\n' + clause + '\r\n */\r\nexport function echo(s: string) {return s;}';
  const dir = project(t, {
    'numbers.ts': '/** @ensures result === n */\nexport function echo(n: number) {return n;}',
    'words.ts': words,
  });
  proved(run(dir, ['check', ...config]), { 'numbers.ts': 'echo', 'words.ts': 'echo' });
  writeFileSync(join(dir, 'words.ts'), words.replace('length', 'lenght'));
  const files = blocked(dir);
  const diagnostics = files.flatMap(f => f.errors.map(e => [basename(f.path), e]));
  assert.equal(diagnostics.length, 1, JSON.stringify(files));
  const [[file, error]] = diagnostics;
  assert.equal(file, 'words.ts');
  assert.match(error.message, /TS2551.*lenght/);
  assert.deepEqual([error.line, error.column], [2, clause.indexOf('length') + 1]);
});

test('global scripts share type declarations without colliding compiler probes', t => {
  const dir = project(t, {
    'first.ts': 'type Steps = number;\n/** @ensures result === n */\nfunction first(n: Steps) {return n;}',
    'next.ts': '/** @ensures result === n + 1 */\nfunction nextStep(n: Steps) {return n + 1;}',
  });
  proved(run(dir, ['check', ...config]), { 'first.ts': 'first', 'next.ts': 'nextStep' });
});

test('a project without implementations cannot succeed as an empty verification', t => {
  const dir = project(t, { 'only.d.ts': 'declare function f(): number;' });
  const errors = blocked(dir).flatMap(f => f.errors);
  assert.match(errors[0].message, /no checked source implementations/);
});

test('parent paths normalize and aliases of the same input fail closed', t => {
  const dir = project(t, { ...native, 'scratch/unused.txt': 'no source here' });
  const files = ['scratch/../a.sts', 'b.sts'];
  proved(run(dir, ['check', ...config, ...files]), { 'a.sts': 'inc', 'b.sts': 'copy' });
  const errors = blocked(dir, ['a.sts', files[0]]).flatMap(f => f.errors);
  assert.match(errors[0].message, /duplicate project input/);
});

test('an error in an imported dependency still blocks a project selected by config', t => {
  const dir = project(t, {
    'shared.ts': 'export type Count = number;\nexport const invalid: Count = "bad";',
    'app.ts': 'import type {Count} from "./shared";\n/** @ensures result === n */\nexport function echo(n: Count) {return n;}',
    'shakeits.toml': '[check]\nproject = "tsconfig.json"\n',
  }, { files: ['app.ts'] });
  for (const cmd of [['check'], ['check', 'app.ts']]) {
    const r = run(dir, cmd, 1);
    assert.equal(r.summary.proved, 0);
    assert.equal(basename(r.files[0].path), 'shared.ts');
    const [error] = r.files[0].errors;
    assert.deepEqual([error.line, error.column], [2, 14]);
    assert.match(error.message, /^TS2322/);
  }
  const lean = run(dir, ['lean', 'check', 'proofs', 'app.ts'], 1);
  assert.match(lean.errors[0], /shared\.ts:2:14: TS2322/);
  assert.doesNotMatch(lean.errors[0], /app\.ts/);
  assert.deepEqual(lean.obligations, []);

  const app = join(dir, 'app.ts');
  writeFileSync(app, readFileSync(app, 'utf8') + '\nexport const bad: number = "bad";');
  const both = blocked(dir, ['app.ts']);
  assert.deepEqual(both.map(f => [basename(f.path), f.errors[0].line]).sort(),
    [['app.ts', 4], ['shared.ts', 2]]);
  assert.ok(both.some(f => f.path === 'app.ts'));
});

test('native input errors retain the path and line of every malformed source', t => {
  const bad = '@ensures true\nconst unsupported = 1;';
  const dir = project(t, { 'a.sts': '\n' + bad, 'b.sts': '\n\n' + bad });
  for (const targets of [['a.sts'], ['a.sts', 'b.sts']]) {
    const files = blocked(dir, targets);
    assert.deepEqual(files.map(f => f.path), targets);
    assert.deepEqual(files.map(f => f.errors[0].line), targets.map((_, i) => i + 2));
  }
});

test('case-insensitive compiler paths preserve caller spelling and identify duplicates', t => {
  const src = '/** @ensures result === n */\nexport function echo(n: number) {return n;}';
  const dir = project(t, { 'Alpha.ts': src, 'other.ts': src });
  if (!['win32', 'darwin'].includes(process.platform) || !existsSync(join(dir, 'alpha.ts'))) {
    return t.skip('requires a case-insensitive compiler and filesystem');
  }
  for (const targets of [['alpha.ts'], ['alpha.ts', 'other.ts']]) {
    const r = run(dir, ['check', ...config, ...targets]);
    assert.deepEqual(r.files.map(f => f.path), targets);
    assert.equal(r.summary.proved, targets.length);
  }
  const duplicate = blocked(dir, ['Alpha.ts', 'alpha.ts']);
  assert.match(duplicate[0].errors[0].message, /duplicate project input/);
  for (const [text, line, code] of [
    [src.replace('result ===', 'result.missing ==='), 1, /TS2339/],
    [src + '\nexport const broken: number = "bad";', 3, /TS2322/],
  ]) {
    writeFileSync(join(dir, 'Alpha.ts'), text);
    const file = blocked(dir, ['alpha.ts', 'other.ts']).find(f => f.path === 'alpha.ts');
    assert.equal(file.errors[0].line, line);
    assert.match(file.errors[0].message, code);
  }
});
