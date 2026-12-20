// Run from the repository root after building shakeits_cli and shakeits-tsc.
// One compiler query inspects the prefix representation. One CLI invocation
// compares the same sources with oxc and checks the contracts with Z3.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { test } from 'node:test';
import { isDeepStrictEqual } from 'node:util';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target/debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const project = ['--project', 'tsconfig.json'];

const ts = [
  '// Café 🦀 — offsets below are UTF-8 bytes.',
  '/** @ensures result.x === x && result.y === -(x + 1) */',
  'export const pair = (x: number) => ({x, y: -(x + 1)});',
  '/** @ensures result === (p === null ? 3 : p.child.value) */',
  'export function fallback(p: {child: {value: number}} | null): number {',
  '  return /* trivia */ (p?.child.value) ?? 3;',
  '}',
  '/** @ensures result === n + 1 */',
  'export function edit(n: number): number {',
  '  const xs: number[] = new Array<number>(2).fill(n);',
  '  xs[0] += 1;',
  '  return xs[0]!;',
  '}',
  'export class Amount {',
  '  value: number;',
  '  /** @ensures result.value === value */',
  '  constructor(value: number) { this.value = value; }',
  '  /** @ensures result === (positive ? this.value : -this.value) */',
  '  signed(positive: boolean): number {return positive ? this.value : -this.value;}',
  '}',
].join('\r\n');

const js = [
  '/** @param {string} name',
  ' * @returns {string}',
  ' * @ensures result === "🦀[" + name + "]\\n" */',
  'export function caption(name) { return `🦀[${name}]\\n`; }',
  '/** @param {boolean} ok',
  ' * @returns {boolean}',
  ' * @ensures result === ok */',
  'export function choose(ok) {',
  '  const flags = [true, false];',
  '  if (ok) { return flags[0]; } else { return flags[1]; }',
  '}',
].join('\n');

const sts = [
  '@ensures result === 0',
  'export function drain(): number {',
  '  let n = 0;',
  '  @invariant Number.isInteger(i) && 0 <= i && i <= 2 && n === i',
  '  for (let i = 0; i < 2; i++) { n += 1; }',
  '  @invariant Number.isInteger(n) && n >= 0',
  '  while (n > 0) { --n; }',
  '  return n;',
  '}',
  '@ensures result === (mode === "on" ? 2 : 1)',
  'export function toggle(mode: "on" | "off"): number {',
  '  let value = 0;',
  '  switch (mode) {',
  '    case "on": value = 2; break;',
  '    default: value = 1;',
  '  }',
  '  return value;',
  '}',
].join('\n');

function fixture(t) {
  const cwd = mkdtempSync(join(tmpdir(), 'shakeits bodies 🧪 '));
  t.after(() => rmSync(cwd, { recursive: true, force: true, maxRetries: 3 }));
  const compilerOptions = {
    strict: true, allowJs: true, checkJs: true, target: 'ES2022',
    lib: ['ES2022'], types: [], noEmit: true,
  };
  const files = {
    'tsconfig.json': JSON.stringify({ compilerOptions, include: ['*.ts', '*.js'] }),
    'typed.ts': ts, 'plain.js': js, 'flow.sts': sts,
    'other.ts': 'export function exceptional(): number { throw 1; }',
  };
  for (const [path, source] of Object.entries(files)) writeFileSync(join(cwd, path), source);
  return cwd;
}

function run(cwd, tool, args, input) {
  const out = spawnSync(tool, args, {
    cwd, input, encoding: 'utf8', timeout: 120000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, 0, out.stdout + out.stderr);
  return JSON.parse(out.stdout);
}

function facts(t) {
  // The native fixture has only single-line directives. Blank them for
  // tsc-rs while preserving byte positions, just as the CLI overlay does.
  const source = sts.replace(/^[ \t]*@[^\r\n]*/gm, s => ' '.repeat(Buffer.byteLength(s)));
  const input = JSON.stringify([{ path: 'flow.sts.ts', source }]);
  return run(fixture(t), helper, ['--shakeits-facts', ...project, '--buffers'], input);
}

function parsed(fn, source) {
  const steps = fn.body?.Parsed;
  assert.ok(Array.isArray(steps) && steps.length > 0, JSON.stringify(fn));
  const bytes = Buffer.from(source);
  let previous = 0;
  for (const { at, op } of steps) {
    assert.ok(Number.isInteger(at) && at >= previous && at < bytes.length, JSON.stringify({ at, op }));
    previous = at;
    // In these fixtures names have no escapes. End offsets must exclude
    // both the following punctuation and any TypeScript annotation.
    if (op.Name || op.Binding) {
      const [name, end] = op.Name || [op.Binding.name, op.Binding.end];
      assert.equal(bytes.subarray(at, end).toString('utf8'), name);
    }
  }
  return steps;
}

function expectStep(steps, source, marker, expected) {
  // A contract may mention the same expression earlier in the source.
  const index = source.lastIndexOf(marker);
  assert.notEqual(index, -1, marker);
  const at = Buffer.byteLength(source.slice(0, index));
  const ops = steps.filter(s => s.at === at).map(s => s.op);
  assert.ok(ops.some(op => isDeepStrictEqual(op, expected)),
    JSON.stringify({ marker, at, expected, actual: ops }));
}

test('the compiler emits ordered runtime operations and exact UTF-8 token positions', t => {
  const report = facts(t);
  assert.equal(report.version, 2);
  assert.deepEqual(report.diagnostics, []);
  const files = new Map(report.files.map(f => [basename(f.path), f]));
  const typed = files.get('typed.ts');
  const plain = files.get('plain.js');
  const flow = files.get('flow.sts.ts');
  const named = (file, name) => file.functions.find(f => f.name === name);
  assert.equal(named(files.get('other.ts'), 'exceptional').body, 'Unsupported');

  const pair = parsed(named(typed, 'pair'), ts);
  assert.equal(pair[0].op, 'Paren');
  expectStep(pair, ts, '{x, y:', { Object: 2 });
  expectStep(pair, ts, 'x, y:', { Property: 'x' });
  expectStep(pair, ts, '-(x + 1)}', { Prefix: '-' });

  const access = parsed(named(typed, 'fallback'), ts);
  assert.deepEqual(access.map(s => s.op).slice(0, 6), [
    { Block: 1 }, { Return: true }, { Binary: '??' }, 'Paren',
    { Member: ['value', false] }, { Member: ['child', true] },
  ]);
  expectStep(access, ts, '(p?.child.value)', { Binary: '??' });
  // The binary64 bit pattern of 3 is also an exactly representable JSON number.
  expectStep(access, ts, '3;', { Number: 0x4008000000000000 });

  const edit = parsed(named(typed, 'edit'), ts);
  expectStep(edit, ts, 'const xs:', { Vars: { constant: true, count: 1 } });
  expectStep(edit, ts, 'new Array', { Call: 1 });
  expectStep(edit, ts, 'new Array', { New: 1 });
  expectStep(edit, ts, 'xs[0] +=', { Binary: '+=' });
  expectStep(edit, ts, 'xs[0]!', 'NonNull');
  expectStep(edit, ts, 'xs[0]!', 'Index');

  const { methods } = typed.classes.find(c => c.name === 'Amount');
  const ctor = parsed(methods.find(m => m.name === 'constructor'), ts);
  expectStep(ctor, ts, 'this.value =', { Binary: '=' });
  expectStep(ctor, ts, 'this.value =', 'This');
  const method = parsed(methods.find(m => m.name === 'signed'), ts);
  expectStep(method, ts, 'positive ?', 'Conditional');
  expectStep(method, ts, '-this.value;', { Prefix: '-' });

  const caption = parsed(named(plain, 'caption'), js);
  expectStep(caption, js, '`🦀[', { Template: [[0xd83e, 0xdd80, 91], [93, 10]] });
  const choose = parsed(named(plain, 'choose'), js);
  expectStep(choose, js, '[true, false]', { Array: 2 });
  expectStep(choose, js, 'false]', { Bool: false });
  expectStep(choose, js, 'if (ok)', { If: true });

  const drain = parsed(named(flow, 'drain'), sts);
  expectStep(drain, sts, 'for (', { For: { init: true, test: true, update: true } });
  expectStep(drain, sts, 'i++', { Postfix: '++' });
  expectStep(drain, sts, 'while (', 'While');
  expectStep(drain, sts, '--n', { Prefix: '--' });
  const toggle = parsed(named(flow, 'toggle'), sts);
  expectStep(toggle, sts, 'switch (', { Switch: 2 });
  expectStep(toggle, sts, 'case "on"', { Case: { test: true, count: 2 } });
  expectStep(toggle, sts, '"on":', { String: [111, 110] });
  expectStep(toggle, sts, 'break;', 'Break');
  expectStep(toggle, sts, 'default:', { Case: { test: false, count: 1 } });
});

test('the checked project reaches proofs for every selected body', t => {
  const report = run(fixture(t), cli, ['check', ...project, '--json', 'typed.ts', 'plain.js', 'flow.sts']);
  assert.equal(report.ok, true, JSON.stringify(report));
  assert.equal(report.summary.skipped + report.summary.unknown, 0);
  const functions = report.files.flatMap(f => f.functions);
  assert.deepEqual(functions.map(f => f.name).sort(), [
    'Amount.constructor', 'Amount.signed', 'caption', 'choose', 'drain', 'edit', 'fallback', 'pair', 'toggle',
  ]);
  for (const f of functions) {
    assert.equal(f.status, 'ok', JSON.stringify(f));
    assert.ok(f.obligations.length && f.obligations.every(o => o.verdict === 'proved'), f.name);
  }
});
