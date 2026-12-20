// Integration tests for the typed editor entry points. Build shakeits_cli,
// shakeits_mcp and the optional shakeits-tsc helper before running from root.
import { strict as assert } from 'node:assert';
import { spawn, spawnSync } from 'node:child_process';
import { once } from 'node:events';
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import { pathToFileURL } from 'node:url';

const ext = process.platform === 'win32' ? '.exe' : '';
const cli = resolve('target', 'debug', 'shakeits' + ext);
const mcp = resolve('target', 'debug', 'shakeits-mcp' + ext);
const helper = resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
const options = { env: { ...process.env, SHAKEITS_TSC: helper }, timeout: 120000 };

const file = 'café 🦀.ts';
const disk = 'export const onDisk: number = "out of date";';
const clause = ' * @ensures "😀" === "😀" && result.lenght === s.length';
const column = clause.indexOf('lenght'); // JS string indices and LSP positions count UTF-16 units.
const bad = [
  '\uFEFFimport type { Label } from "@units";',
  '/**',
  clause,
  ' */',
  'export function identity(s: Label) { return s; }',
].join('\r\n');
const fixed = bad.replace('lenght', 'length');

function project(t) {
  const cwd = mkdtempSync(join(tmpdir(), 'shakeits editors 🧪 '));
  t.after(() => rmSync(cwd, { recursive: true, force: true, maxRetries: 3 }));
  const files = {
    'shakeits.toml': '[check]\nproject = "tsconfig.json"\n',
    'tsconfig.json': JSON.stringify({ compilerOptions: {
      strict: true, types: [], lib: ['ES2022'], target: 'ES2022',
      paths: { '@units': ['./units.ts'] },
    }, include: ['*.ts'] }),
    'units.ts': 'export type Label = string;',
    [file]: disk,
  };
  for (const [name, text] of Object.entries(files)) writeFileSync(join(cwd, name), text);
  return cwd;
}

test('MCP checks project overlays before solving, exporting or working on Lean proofs', t => {
  const cwd = project(t);
  const before = readdirSync(cwd).sort();
  const args = { project: 'tsconfig.json', path: file, source: bad };
  const calls = [
    ['shakeits_check', { ...args, lean: true, lean_all: true }],
    ['shakeits_lean_check', { ...args, dir: 'proofs', require_lean: true }],
    ['shakeits_lean_prove', { ...args, dir: 'proofs' }],
    ['shakeits_check', { ...args, source: fixed }],
    ['shakeits_check', { typed: true, lang: 'ts', source: fixed.replace('@units', './units') }],
  ];
  const input = calls.map(([name, args], id) => JSON.stringify({
    jsonrpc: '2.0', id, method: 'tools/call', params: { name, arguments: args },
  })).join('\n') + '\n';
  const out = spawnSync(mcp, [], { ...options, cwd, input, encoding: 'utf8' });
  if (out.error) throw out.error;
  assert.equal(out.status, 0, out.stderr);
  const replies = out.stdout.trim().split('\n').map(line => JSON.parse(line));
  assert.equal(replies.length, calls.length);
  for (const [id, { id: replyId, result }] of replies.entries()) {
    assert.equal(replyId, id);
    assert.equal(result.isError, false, JSON.stringify(result));
    const report = result.structuredContent;
    if (id < 3) {
      assert.equal(report.ok, false);
      assert.equal(report.summary.proved, 0);
      assert.equal(report.errors.length, 1);
      const [error] = report.errors;
      assert.match(error.message, /TS2551/);
      assert.deepEqual([error.line, error.column], [3, column + 1]);
      assert.ok(result.content[0].text.includes(file + ':3:' + (column + 1) + ':'));
      if (id === 0) {
        assert.deepEqual(report.functions, []);
        assert.deepEqual(report.lean, []);
      } else {
        assert.deepEqual(report.obligations, []);
        assert.equal(report.summary.generated, 0);
      }
    } else {
      assert.equal(report.ok, true, JSON.stringify(report));
      assert.deepEqual(report.errors, []);
      assert.equal(report.functions[0].name, 'identity');
      assert.ok(report.summary.proved > 0);
    }
  }
  assert.equal(readFileSync(join(cwd, file), 'utf8'), disk);
  assert.deepEqual(readdirSync(cwd).sort(), before);
});

function frame(method, params, id) {
  const body = JSON.stringify({ jsonrpc: '2.0', id, method, params });
  return 'Content-Length: ' + Buffer.byteLength(body) + '\r\n\r\n' + body;
}

// Frames can be split across reads, even in the middle of a UTF-8 character.
async function* readFrames(stream) {
  let buffer = Buffer.alloc(0);
  for await (const chunk of stream) {
    buffer = Buffer.concat([buffer, chunk]);
    while (buffer.includes('\r\n\r\n')) {
      const split = buffer.indexOf('\r\n\r\n');
      const header = buffer.toString('ascii', 0, split);
      const length = Number(header.match(/Content-Length: (\d+)/i)[1]);
      const end = split + 4 + length;
      if (buffer.length < end) break;
      yield JSON.parse(buffer.toString('utf8', split + 4, end));
      buffer = buffer.subarray(end);
    }
  }
}

test('LSP replaces stale diagnostics after an unsaved change in a typed project', async t => {
  const cwd = project(t);
  const uri = pathToFileURL(join(cwd, file)).href;
  const server = spawn(cli, ['lsp'], { ...options, stdio: ['pipe', 'pipe', 'inherit'] });
  const closed = once(server, 'close');
  const frames = readFrames(server.stdout);
  const next = async () => {
    const { done, value } = await frames.next();
    assert.equal(done, false, 'LSP server stopped before replying');
    return value;
  };
  const diagnostics = async version => {
    const { method, params } = await next();
    assert.equal(method, 'textDocument/publishDiagnostics');
    assert.equal(params.uri, uri);
    assert.equal(params.version, version);
    return params.diagnostics.filter(d => d.severity === 1);
  };
  const change = (version, text) => frame('textDocument/didChange', {
    textDocument: { uri, version }, contentChanges: [{ text }],
  });
  try {
    server.stdin.write(frame('initialize', { initializationOptions: { debounceMs: 100 } }, 1));
    assert.equal((await next()).id, 1);
    server.stdin.write(frame('initialized', {}) + frame('textDocument/didOpen', {
      textDocument: { uri, version: 1, languageId: 'typescript', text: bad },
    }));
    const errors = await diagnostics(1);
    assert.equal(errors.length, 1);
    assert.equal(errors[0].code, 'typed');
    assert.match(errors[0].message, /TS2551/);
    assert.deepEqual(errors[0].range, {
      start: { line: 2, character: column }, end: { line: 2, character: column + 'lenght'.length },
    });

    // A queued intermediate version must never replace the corrected buffer.
    server.stdin.write(change(2, disk) + change(3, fixed));
    assert.deepEqual(await diagnostics(3), []);
    server.stdin.write(frame('textDocument/codeLens', { textDocument: { uri } }, 2));
    const lenses = await next();
    assert.equal(lenses.id, 2);
    assert.match(lenses.result[0].command.title, /✓ \d+ proved/);
    server.stdin.write(frame('shutdown', null, 3));
    assert.equal((await next()).id, 3);
    server.stdin.end(frame('exit', {}));
    assert.equal((await closed)[0], 0);
    assert.equal(readFileSync(join(cwd, file), 'utf8'), disk);
  } finally {
    if (server.exitCode === null) server.kill();
    await closed;
  }
});
