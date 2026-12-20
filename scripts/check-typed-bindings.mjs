// Run from the repository root after building shakeits_cli and shakeits-tsc.
// Exercise checked value bindings through the real CLI, compiler and Z3.
import { strict as assert } from 'node:assert';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { test } from 'node:test';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target/debug', 'shakeits' + ext);
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const project = ['--project', 'tsconfig.json'];

function fixture(t, files) {
  const dir = mkdtempSync(join(tmpdir(), 'shakeits bindings 🧪 '));
  t.after(() => rmSync(dir, { recursive: true, force: true, maxRetries: 3 }));
  // Keep plain scripts global even when a compiler defaults to module detection.
  const compilerOptions = {
    strict: true, target: 'ES2022', lib: ['ES2022'], types: [], noEmit: true,
    allowJs: true, checkJs: true, moduleDetection: 'legacy',
  };
  writeFileSync(join(dir, 'tsconfig.json'), JSON.stringify({ compilerOptions, include: ['*.ts', '*.js'] }));
  for (const [name, source] of Object.entries(files)) writeFileSync(join(dir, name), source);
  return dir;
}

function check(cwd, args, code = 0) {
  const out = spawnSync(cli, ['check', '--json', ...args], {
    cwd, encoding: 'utf8', timeout: 120000, env: { ...process.env, SHAKEITS_TSC: helper },
  });
  if (out.error) throw out.error;
  assert.equal(out.status, code, out.stdout + out.stderr);
  const report = JSON.parse(out.stdout);
  assert.equal(report.ok, code === 0, out.stdout);
  assert.equal(report.summary.unknown, 0, out.stdout);
  return report;
}

function functions(report) {
  assert.deepEqual(report.files.flatMap(f => f.errors), []);
  return report.files.flatMap(f => f.functions);
}

function proved(report, names) {
  const checked = functions(report);
  assert.deepEqual(checked.map(f => f.name).sort(), [...names].sort());
  for (const f of checked) {
    assert.equal(f.status, 'ok', JSON.stringify(f));
    assert.ok(f.obligations.length > 0 && f.obligations.every(o => o.verdict === 'proved'), f.name);
  }
  return checked;
}

function skipped(report, names) {
  const checked = functions(report);
  assert.equal(report.summary.proved, 0);
  assert.equal(report.summary.skipped, names.length);
  assert.deepEqual(checked.map(f => f.name).sort(), [...names].sort());
  for (const f of checked) assert.equal(f.status, 'skipped', JSON.stringify(f));
}

test('the block fee expires before the final read of the module fee', t => {
  const charge = amount => [
    'const fee = 3;',
    '/** @ensures result === (premium ? ' + amount + ' : 0) */',
    'export function charge(premium: boolean): number {',
    '  let subtotal = 0;',
    '  if (premium) { const fee = 7; subtotal += fee; } else { return 0; }',
    '  return subtotal + fee;',
    '}',
  ].join('\n');
  const dir = fixture(t, { 'fee.ts': charge(14) });
  skipped(check(dir, ['fee.ts'], 1), ['charge']);

  const modes = [['--typed'], ['--typed', '--float']];
  for (const flags of modes) {
    const bad = check(dir, [...flags, 'fee.ts'], 1);
    assert.equal(bad.summary.failed, 1);
    assert.equal(bad.summary.skipped, 0);
    const [f] = functions(bad);
    assert.equal(f.name, 'charge');
    const failures = f.obligations.filter(o => o.verdict === 'refuted');
    assert.equal(failures.length, 1);
    assert.equal(failures[0].counterexample.premium, 'true');
  }
  writeFileSync(join(dir, 'fee.ts'), charge(10));
  for (const flags of modes) proved(check(dir, [...flags, 'fee.ts']), ['charge']);
});

test('module literals preserve shorthand values, parameter bindings and UTF-16 code units', t => {
  const dir = fixture(t, {
    'bill.sts': [
      'export const fee: number = 0x1_0;',
      'const enabled = true;',
      'const disabled = false;',
      '@ensures result.fee === 16 && result.enabled && !result.disabled',
      'export function receipt(): {fee: number; enabled: boolean; disabled: boolean} {',
      '  return {fee, enabled, disabled};',
      '}',
      '@requires fee === 4',
      '@ensures result === 4',
      'export const echo = (fee: number): number => fee;',
    ].join('\n'),
    'label.js': [
      'const label = "🦀\\uD800";',
      '/** @returns {string}',
      ' * @ensures result.length === 3 && result.startsWith("🦀")',
      ' * @ensures result.charAt(2) === "\\uD800"',
      ' * @ensures result.charAt(2) !== "\\uFFFD" */',
      'export function readLabel() { return label; }',
    ].join('\r\n'),
  });
  const report = check(dir, [...project, 'bill.sts', 'label.js']);
  const checked = proved(report, ['receipt', 'echo', 'readLabel']);
  assert.ok(checked.find(f => f.name === 'readLabel').obligations.length >= 3);
});

test('only preceding, directly initialized module constants may supply values', t => {
  const reads = {
    readMutable: 'mutable', readDeclared: 'declared', readImported: 'imported',
    readAssertion: 'asserted', readCast: 'cast', readAlias: 'alias', readLater: 'later',
  };
  const dir = fixture(t, {
    'values.ts': 'export const price = 3;',
    'unsupported.ts': [
      'import {price as imported} from "./values";',
      'let mutable = 3;',
      'declare const declared: 3;',
      'const asserted = 3 as const;',
      'const cast = 3 as 4;',
      'const amount = 3;',
      'const alias = amount;',
      ...Object.entries(reads).map(([name, value]) =>
        '/** @ensures result === ' + (value === 'cast' ? 4 : 3) + ' */\n' +
        'export function ' + name + '(): number {return ' + value + ';}'),
      'const later = 3;',
    ].join('\n'),
    'global.ts': 'const globalFee = 3;\n/** @ensures result === 3 */\nfunction readGlobal(): number {return globalFee;}',
  });
  skipped(check(dir, [...project, 'unsupported.ts', 'global.ts'], 1), [...Object.keys(reads), 'readGlobal']);
});

test('a module constant in a predicate cannot become a proof assumption', t => {
  const dir = fixture(t, {
    'predicate.ts': 'const fee = 3;\n/** @ensures result === fee */\nexport function read(): number {return 3;}',
  });
  const report = check(dir, ['--typed', 'predicate.ts'], 1);
  assert.equal(report.summary.proved, 0);
  const [file] = report.files;
  const messages = [...file.errors.map(e => e.message), ...file.functions.map(f => f.skipped?.message)];
  assert.match(messages.join('\n'), /fee/);
  assert.ok(file.functions.every(f => f.status === 'skipped'));
});
