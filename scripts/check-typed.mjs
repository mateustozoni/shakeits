// End-to-end tests with the actual optional compiler and Z3. Run from the
// project root after building the CLI and crates/shakeits_tscheck.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target', 'debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);

function run(cwd, args, code = 0, checker = helper) {
  const out = spawnSync(cli, [...args, '--json'], {
    cwd, encoding: 'utf8', timeout: 120000,
    env: { ...process.env, SHAKEITS_TSC: checker },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, code, out.stdout + out.stderr);
  const report = JSON.parse(out.stdout);
  assert.equal(report.ok, code === 0, out.stdout);
  return report;
}

function project(t, files) {
  const dir = mkdtempSync(join(tmpdir(), 'shakeits typed 🧪 '));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  for (const [file, text] of Object.entries(files)) writeFileSync(join(dir, file), text);
  return dir;
}

test('a same-line JavaScript postcondition after @param is actually checked', t => {
  const dir = project(t, {
    'identity.js': '/** @param {number} x @ensures result === x + 1 */\nexport function f(x) { return x; }',
  });
  const r = run(dir, ['check', '--typed', 'identity.js'], 1);
  assert.equal(r.files[0].functions[0].name, 'f');
  assert.deepEqual(r.files[0].errors, []);
  assert.equal(r.summary.failed, 1);
  assert.equal(r.summary.skipped, 0);
});

test('native contracts resolve imported types and infer function and arrow returns', () => {
  for (const mode of [['--typed'], ['--project', 'examples/typed/tsconfig.json']]) {
    const r = run('.', ['check', ...mode, 'examples/typed/measure.sts']);
    assert.deepEqual(r.files[0].functions.map(f => f.name), ['firstReading', 'magnitude']);
    assert.ok(r.summary.proved >= 3);
    assert.equal(r.summary.skipped, 0);
  }
});

test('the documented points example proves every contract and index check', () => {
  const r = run('.', ['check', '--strict', '--project', 'examples/typed/tsconfig.json', 'examples/typed/points.sts']);
  assert.deepEqual(r.files[0].functions.map(f => f.name), ['firstX', 'swap', 'readX']);
  assert.ok(r.summary.proved >= 8);
  assert.equal(r.summary.skipped, 0);
});

test('imported types on empty arrays and optional locals reach verification', () => {
  const r = run('.', ['check', '--project', 'examples/typed/tsconfig.json', 'examples/typed/track.sts']);
  assert.deepEqual(r.files[0].functions.map(f => f.name), ['startTrack', 'positiveOrZero']);
  assert.ok(r.summary.proved >= 4);
  assert.equal(r.summary.skipped, 0);
});

test('a checked local can take an imported JSDoc type', t => {
  const dir = project(t, {
    'units.ts': 'export type Readings = number[];',
    'pair.js': [
      '/** @param {number} n',
      ' * @ensures result.length === 2 && result[1] === n */',
      'export function pair(n) {',
      '  /** @type {import("./units").Readings} */',
      '  const xs = [];',
      '  xs.push(n); xs.push(n);',
      '  return xs;',
      '}',
    ].join('\n'),
  });
  const r = run(dir, ['check', '--typed', 'pair.js']);
  assert.equal(r.summary.skipped, 0);
  assert.ok(r.summary.proved >= 2);
});

test('an unsupported annotated local stops the function instead of losing its type', t => {
  const dir = project(t, {
    'units.ts': 'export type Mixed = number | string;',
    'mixed.ts': [
      'import type {Mixed} from "./units";',
      '/** @ensures result === x */',
      'export function f(x: number) {const local: Mixed = x; return local;}',
    ].join('\n'),
  });
  const r = run(dir, ['check', '--typed', 'mixed.ts'], 1);
  assert.equal(r.summary.proved, 0);
  assert.equal(r.summary.skipped, 1);
  assert.match(r.files[0].functions[0].skipped.message, /unsupported compiler type.*local/);
});

test('class contracts use imported fields, checked parameters and inferred method results', () => {
  const r = run('.', ['check', '--strict', '--project', 'examples/typed/tsconfig.json', 'examples/typed/bounds.sts']);
  assert.deepEqual(r.files[0].functions.map(f => f.name),
    ['Bounds.constructor', 'Bounds.width', 'Bounds.containsX', 'Bounds.y']);
  assert.ok(r.summary.proved >= 6);
  assert.equal(r.summary.skipped, 0);
  const ordinary = run('.', ['check', '--typed', 'examples/classes.sts', 'examples/classes.ts', 'examples/classes.js']);
  assert.ok(ordinary.files.every(f => f.functions.length >= 2));
  assert.equal(ordinary.summary.skipped, 0);
});

test('a method with an imported parameter and an inferred result can be refuted', t => {
  const dir = project(t, {
    'units.ts': 'export type Count = number;',
    'count.ts': [
      'import type {Count} from "./units";',
      'export class Counted {',
      '  /** @ensures result === n + 1 */',
      '  static echo(n: Count) {return n;}',
      '}',
    ].join('\n'),
  });
  const r = run(dir, ['check', '--typed', 'count.ts'], 1);
  assert.equal(r.summary.failed, 1);
  const [fn] = r.files[0].functions;
  assert.equal(fn.name, 'Counted.echo');
  assert.equal(fn.obligations[0].verdict, 'refuted');
  assert.ok('n' in fn.obligations[0].counterexample);
});

test('imported nullable types remain distinct from omitted values in both number models', t => {
  const dir = project(t, {
    'types.ts': 'export type Name = string | null; export type Row = {name: Name};',
    'wrong.sts': [
      'import type {Name, Row} from "./types";',
      '@requires s === null',
      '@ensures result === true',
      'export const isMissing = (s: Name) => typeof s === "undefined";',
      '@requires row !== undefined && row.name === null',
      '@ensures result === true',
      'export function absentField(row?: Row) {return row?.name === undefined;}',
    ].join('\n'),
  });
  for (const mode of [[], ['--float']]) {
    const r = run(dir, ['check', '--typed', '--strict', ...mode, 'wrong.sts'], 1);
    assert.equal(r.summary.failed, 2);
    assert.equal(r.summary.skipped, 0);
    assert.ok(r.files[0].functions.every(f => f.obligations.some(ob => ob.verdict === 'refuted')));
  }
});

test('JavaScript classes resolve imported JSDoc fields and parameters', t => {
  const dir = project(t, {
    'units.ts': 'export type Count = number;',
    'count.mjs': [
      '/** @invariant this.n >= 0 */',
      'export class Counter {',
      '  /** @type {import("./units").Count} */',
      '  n;',
      '  /** @param {import("./units").Count} n',
      '   * @requires n >= 0 */',
      '  constructor(n) { this.n = n; }',
      '  /** @ensures result >= 0 */',
      '  read() {return this.n;}',
      '}',
    ].join('\n'),
  });
  const r = run(dir, ['check', '--typed', 'count.mjs']);
  assert.deepEqual(r.files[0].functions.map(f => f.name), ['Counter.constructor', 'Counter.read']);
  assert.ok(r.summary.proved >= 3);
});

test('an imported alias on a const arrow reaches Z3', t => {
  const dir = project(t, {
    'types.ts': 'export type Count = number;',
    'bad.ts': 'import type {Count} from "./types";\n/** @ensures result === n + 1 */\nexport const echo = (n: Count) => n;',
  });
  const report = run(dir, ['check', '--typed', 'bad.ts'], 1);
  assert.equal(report.summary.failed, 1);
  const [f] = report.files[0].functions;
  assert.equal(f.name, 'echo');
  assert.equal(f.obligations[0].verdict, 'refuted');
  assert.ok('n' in f.obligations[0].counterexample);
  assert.deepEqual(readdirSync(dir).sort(), ['bad.ts', 'types.ts']);
});

test('inferred record returns resolve outside the result parameter and other shadowing bindings', t => {
  const dir = project(t, {
    'types.ts': 'export type Point = {x: number};',
    'copy.ts': [
      'import type {Point} from "./types";',
      'export type ReturnType<T> = {wrong: T};',
      '/** @ensures result.x === 0 */',
      'export function result(\\u005f_shakeits_fn_0: Point) {return {x: 0};}',
      '/** @ensures result.x === echo.x */',
      'export const echo = (echo: Point) => ({x: echo.x});',
    ].join('\n'),
    'annotations.ts': [
      'import type {Point} from "./types";',
      'const result = {x: 0};',
      '/** @ensures result.x === p.x */',
      'export function copy(p: Point): typeof result {return {x: p.x};}',
      '/** @ensures result.x === p.x */',
      'export const wider: (p: Point) => unknown = (p: Point): typeof result => ({x: p.x});',
    ].join('\n'),
    'copy.mjs': [
      '/** @param {import("./types").Point} p',
      ' * @ensures result.x === p.x */',
      'export function result(p) {return {x: p.x};}',
    ].join('\n'),
    'typo.js': [
      '/** @param {import("./types").Point} echo',
      ' * @ensures result.missing === echo.x */',
      'export function echo(echo) {return {x: echo.x};}',
    ].join('\n'),
  });
  const good = run(dir, ['check', '--typed', 'copy.ts', 'copy.mjs', 'annotations.ts']);
  assert.equal(good.summary.proved, 5);
  assert.equal(good.summary.skipped, 0);
  const bad = run(dir, ['check', '--typed', 'typo.js'], 1);
  const { errors, functions } = bad.files[0];
  assert.equal(errors.length, 1);
  assert.match(errors[0].message, /TS2339.*missing/);
  assert.deepEqual([errors[0].line, errors[0].column], [2, 20]);
  assert.deepEqual(functions, []);
});

test('report the contract typo in UTF-16 without running proofs against it', t => {
  const clause = ' * @ensures "😀" === "😀" && result.lenght === s.length';
  const dir = project(t, {
    'types.ts': 'export type Label = string;',
    'words.ts': '\uFEFFimport type {Label} from "./types";\r\n/**\r\n' + clause +
      '\r\n */\r\nexport function identity(s: Label) { return s; }',
  });
  const report = run(dir, ['check', '--typed', 'words.ts'], 1);
  const { errors, functions } = report.files[0];
  assert.equal(errors.length, 1);
  assert.match(errors[0].message, /TS2551/);
  assert.deepEqual([errors[0].line, errors[0].column], [3, clause.indexOf('lenght') + 1]);
  assert.deepEqual(functions, []);
  assert.equal(report.summary.proved, 0);
});

test('typed JavaScript uses JSDoc imports and narrows ordered preconditions', t => {
  const dir = project(t, {
    'units.ts': 'export type Label = string;',
    'measure.mjs': [
      '/** @param {import("./units").Label} s',
      ' * @ensures result === s.length */',
      'export function size(s) {return s.length;}',
    ].join('\n'),
    'narrow.ts': [
      '/** @requires s !== undefined',
      ' * @requires s.length > 0',
      ' * @ensures result === s.length */',
      'export function length(s: string | undefined) { return s === undefined ? 0 : s.length; }',
    ].join('\n'),
  });
  const report = run(dir, ['check', '--typed', 'measure.mjs', 'narrow.ts']);
  assert.equal(report.files.length, 2);
  assert.ok(report.files.every(f => f.functions.length === 1));
});

test('compiler diagnostics in a dependency stop the entire program', t => {
  const dir = project(t, {
    'broken.ts': 'export type N = number;\nexport const z: N = "wrong";',
    'entry.ts': 'import type {N} from "./broken";\n/** @verify */\nexport function identity(x: N) {return x;}',
  });
  const report = run(dir, ['check', '--typed', 'entry.ts'], 1);
  assert.match(report.files[0].errors[0].message, /broken\.ts:2:\d+: TS2322/);
  assert.deepEqual(report.files[0].functions, []);
});

test('a contextual type cannot be replaced by an incompatible JSDoc array', t => {
  const dir = project(t, {
    'size.ts': '/** @param {number[]} xs\n * @ensures result >= 0 */\n' +
      'export const size: (value: {length: number}) => number = xs => xs.length;',
  });
  // A record with length -1 satisfies the contextual type. Treating xs
  // as a real array would silently assume a nonnegative length.
  const report = run(dir, ['check', '--typed', '--strict', 'size.ts'], 1);
  assert.equal(report.summary.proved, 0);
  const [obligation] = report.files[0].functions[0].obligations;
  assert.equal(obligation.verdict, 'refuted');
  assert.equal(report.summary.skipped, 0);
});

test('records, arrays of records and tagged unions are checked across a module boundary', t => {
  const dir = project(t, {
    'types.ts': [
      'export interface Point { readonly x: number; readonly y: number; }',
      'export type Pair = Record<"a" | "b", number>;',
      'export type Sample = {kind: "ok", value: number} | {kind: "empty"};',
      'export type Maybe = {amount?: number};',
    ].join('\n'),
    'use.sts': [
      'import type {Point, Pair, Sample, Maybe} from "./types";',
      '@requires points.length > 0',
      '@ensures result === points[0].x',
      'export function left(points: readonly Point[]) {return points[0].x;}',
      '@ensures result.x === p.y && result.y === p.x',
      'export const swap = (p: Point) => ({x: p.y, y: p.x});',
      '@ensures result === pair.a + pair.b',
      'export const total = (pair: Pair) => pair.a + pair.b;',
      '@ensures s.kind !== "empty" || result === 0',
      'export function value(s: Sample) {return s.kind === "ok" ? s.value : 0;}',
      '@ensures result === (m.amount ?? 0)',
      'export function amount(m: Maybe) {return m.amount ?? 0;}',
      '@ensures result === (n ?? 0)',
      'export function optional(n?: number) {return n ?? 0;}',
    ].join('\n'),
  });
  const report = run(dir, ['check', '--typed', '--strict', 'use.sts']);
  assert.equal(report.files[0].functions.length, 6);
  assert.ok(report.summary.proved >= 7);
  assert.equal(report.summary.skipped, 0);
});

test('unsupported types never get replaced with a matching name or a comment', t => {
  const dir = project(t, {
    'bad.ts': [
      'type Array<T> = {length:number, first?:T, get(): T};',
      '/** @ensures result >= 0 */',
      'export function size(xs: Array<number>): number {return xs.length;}',
    ].join('\n'),
  });
  const report = run(dir, ['check', '--typed', 'bad.ts'], 1);
  assert.equal(report.summary.proved, 0);
  assert.match(report.files[0].errors[0].message, /unsupported compiler type|shadow/i);
});

test('compiler type checking cannot turn a locally defined Math.abs into a built-in', t => {
  const dir = project(t, {
    'local.ts': [
      'const Math = { abs: (x: number) => x };',
      '/** @ensures result >= 0 */',
      'export function bad(x: number): number { return Math.abs(x); }',
    ].join('\n'),
  });
  const report = run(dir, ['check', '--typed', '--strict', 'local.ts'], 1);
  assert.equal(report.summary.proved, 0);
  assert.equal(report.summary.skipped, 1);
  assert.match(report.files[0].functions[0].skipped.message, /shadows.*Math/);
});

test('a lone surrogate literal imported as a type keeps its code unit in proofs', t => {
  const dir = project(t, {
    'types.ts': 'export type High = "\\uD800";',
    'bad.ts': 'import type {High} from "./types";\n/** @ensures result === "\\uFFFD" */\n' +
      'export function wrong(x: High): string {return x;}',
  });
  const report = run(dir, ['check', '--typed', 'bad.ts'], 1);
  assert.equal(report.summary.failed, 1);
  assert.equal(report.files[0].functions[0].obligations[0].verdict, 'refuted');
});

test('noUnused checks real sources without rejecting synthetic declarations', t => {
  const dir = project(t, {
    'tsconfig.json': JSON.stringify({compilerOptions: {
      strict: true, types: [], lib: ['ES2022'], target: 'ES2022', allowJs: true, checkJs: true,
      noUnusedLocals: true, noUnusedParameters: true,
    }}),
    'yes.ts': '/** @requires x >= 0\n * @ensures x >= 0 */\nexport function yes(x: number) { return x; }',
    'size.js': '/** @param {string} s\n * @ensures result === s.length */\nexport function size(s) {return s.length;}',
    'box.ts': '/** @invariant this.x >= 0 */\nexport class Box { x: number; constructor() { this.x = 0; } }',
  });
  const check = ['check', '--project', 'tsconfig.json'];
  const good = run(dir, [...check, 'yes.ts', 'size.js', 'box.ts']);
  assert.equal(good.summary.proved, 3);
  writeFileSync(join(dir, 'extra.ts'), 'export function broken(x: number) { return 0; }');
  const bad = run(dir, [...check, 'yes.ts'], 1);
  assert.equal(basename(bad.files[0].path), 'extra.ts');
  const [error] = bad.files[0].errors;
  assert.deepEqual([error.line, error.column], [1, 24]);
  assert.match(error.message, /TS6133/);
  assert.deepEqual(bad.files[0].functions, []);
});

test('a missing compiler cannot silently select the ordinary parser', t => {
  const dir = project(t, { 'f.ts': '/** @verify */ function f(): number {return 0;}' });
  const report = run(dir, ['check', '--typed', 'f.ts'], 1, join(dir, 'missing'));
  assert.match(report.files[0].errors[0].message, /shakeits-tsc/);
  assert.deepEqual(report.files[0].functions, []);
});

test('project aliases work in config mode and Lean reads the same signatures', t => {
  const dir = project(t, {
    'shakeits.toml': '[check]\nproject = "tsconfig.json"\n',
    'tsconfig.json': JSON.stringify({compilerOptions: {
      strict: true, types: [], lib: ['ES2022'], target: 'ES2022',
      paths: {'@units': ['./units.ts']},
    }, include: ['*.ts']}),
    'units.ts': 'export type Count = number;',
    'entry.sts': 'import type { Count } from "@units";\n@ensures result === n + 1\nexport function inc(n: Count) {return n + 1;}',
  });
  const report = run(dir, ['check', '--lean-all', '--emit-lean', 'proofs', 'entry.sts']);
  assert.equal(report.summary.proved, 1);
  const lean = run(dir, ['lean', 'check', 'proofs', 'entry.sts']);
  assert.equal(lean.summary.sorry, 1);
  assert.equal(lean.summary.proved, 0);
});

test('verify the standalone examples with the pinned compiler and Z3', () => {
  const files = [
    'abs_clamp.sts', 'arrays.js', 'arrays.sts', 'arrows.js', 'arrows.sts',
    'classes.js', 'classes.sts', 'classes.ts', 'context.sts', 'floats.sts',
    'lean.sts', 'lean_strings.sts', 'lean_nullish.sts', 'loops.js', 'loops.sts',
    'math.sts', 'objects.js', 'objects.sts', 'recursion.sts', 'safe_index.js',
    'safe_index.sts', 'strings.sts', 'strings2.sts', 'unions.js', 'unions.sts',
  ].map(s => 'examples/' + s);
  // Keep each compiler invocation below the per-command test timeout even
  // on a cold or shared runner. Every file must contribute a checked goal.
  let proved = 0;
  for (let i = 0; i < files.length; i += 5) {
    const group = files.slice(i, i + 5);
    const r = run('.', ['check', '--typed', ...group]);
    assert.equal(r.summary.skipped + r.summary.unknown, 0);
    assert.equal(r.files.length, group.length);
    for (const file of r.files) {
      assert.ok(file.functions.some(f => f.obligations.length > 0), file.path);
    }
    proved += r.summary.proved;
  }
  assert.ok(proved >= 439, 'unexpected loss of example obligations: ' + proved);
  const mixed = run('.', ['check', '--typed', 'examples/safe_index_jsdoc.ts'], 1);
  const [good, bad] = mixed.files[0].functions;
  assert.equal(good.status, 'ok');
  assert.equal(bad.name, 'atMissingIntegerCheck');
  const failures = bad.obligations.filter(o => o.verdict === 'refuted');
  assert.equal(failures.length, 2);
  for (const { counterexample } of failures) {
    const index = Number(counterexample.index);
    assert.ok(Number.isFinite(index) && !Number.isInteger(index));
  }
});
