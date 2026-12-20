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
const helper = process.env.SHAKEITS_TSC || resolve('crates/shakeits_tscheck/target/debug', 'shakeits-tsc' + ext);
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

async function withServer(run) {
  const server = spawn(cli, ['lsp'], { ...options, stdio: ['pipe', 'pipe', 'inherit'] });
  const closed = once(server, 'close');
  const frames = readFrames(server.stdout);
  const next = async () => {
    const { done, value } = await frames.next();
    assert.equal(done, false, 'LSP server stopped before replying');
    return value;
  };
  const send = (...messages) => server.stdin.write(messages.join(''));
  const diagnostics = async (...expected) => {
    const versions = new Map(expected);
    const found = new Map();
    while (versions.size) {
      const { method, params } = await next();
      assert.equal(method, 'textDocument/publishDiagnostics');
      assert.ok(versions.has(params.uri), 'Unexpected or stale publication: ' + JSON.stringify(params));
      assert.equal(params.version, versions.get(params.uri));
      versions.delete(params.uri);
      found.set(params.uri, params.diagnostics);
    }
    return found;
  };
  let request = 1;
  const lenses = async uri => {
    send(frame('textDocument/codeLens', { textDocument: { uri } }, ++request));
    const response = await next();
    assert.equal(response.id, request, JSON.stringify(response));
    return response.result;
  };
  try {
    send(frame('initialize', { initializationOptions: { debounceMs: 100 } }, 1));
    assert.equal((await next()).id, 1);
    send(frame('initialized', {}));
    await run({ send, diagnostics, lenses });
    send(frame('shutdown', null, ++request));
    assert.equal((await next()).id, request);
    server.stdin.end(frame('exit', {}));
    assert.equal((await closed)[0], 0);
  } finally {
    if (server.exitCode === null) server.kill();
    await closed;
  }
}

const open = (uri, version, text) => frame('textDocument/didOpen', {
  textDocument: { uri, version, languageId: 'typescript', text },
});
const change = (uri, version, text) => frame('textDocument/didChange', {
  textDocument: { uri, version }, contentChanges: [{ text }],
});
const errorsOf = list => list.filter(d => d.severity === 1);

test('LSP replaces stale diagnostics after an unsaved change in a typed project', async t => {
  const cwd = project(t);
  const uri = pathToFileURL(join(cwd, file)).href;
  await withServer(async ({ send, diagnostics, lenses }) => {
    send(open(uri, 1, bad));
    const errors = errorsOf((await diagnostics([uri, 1])).get(uri));
    assert.equal(errors.length, 1);
    assert.equal(errors[0].code, 'typed');
    assert.match(errors[0].message, /TS2551/);
    assert.deepEqual(errors[0].range, {
      start: { line: 2, character: column }, end: { line: 2, character: column + 'lenght'.length },
    });

    // A queued intermediate version must never replace the corrected buffer.
    send(change(uri, 2, disk), change(uri, 3, fixed));
    assert.deepEqual(errorsOf((await diagnostics([uri, 3])).get(uri)), []);
    assert.match((await lenses(uri))[0].command.title, /✓ \d+ proved/);
  });
  assert.equal(readFileSync(join(cwd, file), 'utf8'), disk);
});

test('LSP rechecks unsaved imports together and restores disk types on close', async t => {
  const cwd = project(t);
  const uri = pathToFileURL(join(cwd, file)).href;
  const units = pathToFileURL(join(cwd, 'units.ts')).href;
  const other = pathToFileURL(join(project(t), file)).href;
  const label = 'export type Label = string;';
  const number = 'export type Label = number;';
  const source = fixed.replace('result.length === s.length', 'result.length >= 0');
  const lengthColumn = source.split('\n')[2].indexOf('length');

  await withServer(async ({ send, diagnostics, lenses }) => {
    const pair = version => diagnostics([uri, 7], [units, version]);
    const proved = async target => assert.match((await lenses(target))[0].command.title, /✓ \d+ proved/);
    const invalidLength = async version => {
      const result = await pair(version);
      const errors = errorsOf(result.get(uri));
      assert.equal(errors.length, 1, JSON.stringify(result.get(uri)));
      assert.match(errors[0].message, /TS2339.*length/);
      assert.deepEqual(errors[0].range.start, { line: 2, character: lengthColumn });
      assert.deepEqual(errorsOf(result.get(units)), []);
      assert.deepEqual(await lenses(uri), []);
    };
    for (const target of [uri, other]) {
      send(open(target, 7, source));
      assert.deepEqual(errorsOf((await diagnostics([target, 7])).get(target)), []);
      await proved(target);
    }
    // Only the dependency changes. Its importer keeps version 7 throughout.
    send(open(units, 1, number));
    await invalidLength(1);
    await proved(other);
    send(change(units, 2, disk), change(units, 3, label));
    const good = await pair(3);
    assert.deepEqual(errorsOf(good.get(uri)), []);
    assert.deepEqual(errorsOf(good.get(units)), []);
    await proved(uri);

    // Original compiler errors can return only the affected file. A stale
    // proof for its importer must disappear as soon as the edit is accepted.
    send(change(units, 4, label + '\n' + disk));
    assert.deepEqual(await lenses(uri), []);
    const broken = await pair(4);
    const [error] = errorsOf(broken.get(units));
    assert.match(error.message, /TS2322/);
    assert.equal(error.range.start.line, 1);
    assert.ok(broken.get(uri).some(d => d.message.includes('units.ts')));
    assert.deepEqual(await lenses(uri), []);
    await proved(other);

    // A predicate error in an otherwise well-typed dependency also prevents
    // claiming that the other open file was proved.
    send(change(units, 5, label + '\n/** @ensures result.missing */\nexport function id(n: number) {return n;}'));
    const predicate = await pair(5);
    assert.match(errorsOf(predicate.get(units))[0].message, /TS2339.*missing/);
    assert.deepEqual(await lenses(uri), []);
    // This export type-checks but cannot be lowered. Preserve the owning
    // document's error and tell its peer why its proof lenses disappeared.
    send(change(units, 6, label + '\n/** @ensures result === n */\nexport default (n: number) => n;'));
    const unsupported = await pair(6);
    const [problem] = errorsOf(unsupported.get(units));
    assert.equal(problem.code, 'unsupported');
    assert.match(problem.message, /default exports/);
    assert.equal(problem.range.start.line, 1);
    assert.ok(unsupported.get(uri).some(d => d.message.includes('units.ts:2')));
    assert.deepEqual(await lenses(uri), []);
    assert.deepEqual(await lenses(units), []);
    send(change(units, 7, number));
    await invalidLength(7);

    const close = frame('textDocument/didClose', { textDocument: { uri: units } });
    send(close);
    assert.deepEqual((await diagnostics([units, undefined])).get(units), []);
    assert.deepEqual(errorsOf((await diagnostics([uri, 7])).get(uri)), []);
    await proved(uri);

    // Reopening with a reused client version starts a new snapshot.
    send(open(units, 1, number));
    await invalidLength(1);
    await proved(other);
  });
  assert.equal(readFileSync(join(cwd, file), 'utf8'), disk);
  assert.equal(readFileSync(join(cwd, 'units.ts'), 'utf8'), label);
});
