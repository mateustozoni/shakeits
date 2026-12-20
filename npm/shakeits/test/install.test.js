'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const { createHash } = require('node:crypto');
const { platforms, filename, digestFor, complete, install, helper } = require('../lib/install');
const { binaries, target: host, wantsHelper } = require('../lib/launcher');
const { checksums } = require('../scripts/checksums');
const pkg = require('../package.json');

const linux = platforms['linux-x64'];
const contents = 'test release';
const digest = createHash('sha256').update(contents).digest('hex');
const entry = target => digest + '  ' + filename(target) + '\n';
const compilerEntry = target => digest + '  ' + filename(target, helper) + '\n';
const version = '0.0.0-test';

function fixture(t, target = linux, tool = 'shakeits', release = version) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'shakeits installation '));
  t.after(() => fs.rmSync(root, { recursive: true, force: true }));
  const dir = path.join(root, target);
  const binaries = tool === helper ? [helper] : ['shakeits', 'shakeits-mcp', 'z3'];
  const notices = tool === helper ? ['LICENSE', 'LICENSE-tsc-rs.txt', 'NOTICE-tsc-rs.txt'] : [];
  const calls = [];
  function extract(folder, text) {
    fs.mkdirSync(folder);
    for (const bin of binaries) {
      const file = bin + (target.includes('windows') ? '.exe' : '');
      fs.writeFileSync(path.join(folder, file), text);
    }
    for (const file of notices) fs.writeFileSync(path.join(folder, file), text);
  }
  function run(command, args) {
    calls.push(command);
    if (command === 'curl') {
      assert.equal(args.at(-1), 'https://github.com/mateustozoni/shakeits/releases/download/v' + release + '/' + filename(target, tool));
      fs.writeFileSync(args[args.indexOf('-o') + 1], contents);
    } else {
      assert.equal(command, 'tar');
      extract(path.join(args[args.indexOf('-C') + 1], tool + '-' + target), 'new');
    }
  }
  return { root, dir, run, calls, binaries, notices, extract };
}

test('checksums match the exact asset name and must be unambiguous', () => {
  const name = filename(linux);
  const sums = entry(linux);
  for (const bad of ['', sums + sums, sums.replace(name, 'bad-' + name), sums.slice(1)]) {
    assert.throws(() => digestFor(bad, name), /expected one SHA-256/);
  }
  assert.equal(digestFor(digest + ' *' + name + '\r\n', name), digest);
});

for (const target of Object.values(platforms)) {
  test('installs a verified ' + target + ' bundle and removes staging', t => {
    const { root, dir, run, calls } = fixture(t, target);
    const sums = Object.values(platforms).map(entry).join('');
    install(target, dir, version, sums, run);
    assert.equal(complete(dir, target), true);
    assert.deepEqual(calls, ['curl', 'tar']);
    assert.deepEqual(fs.readdirSync(root), [target]);
  });

  test('installs a verified ' + target + ' helper with notices', t => {
    const { dir, run, notices } = fixture(t, target, helper);
    install(target, dir, version, compilerEntry(target), run, helper);
    assert.equal(complete(dir, target, helper), true);
    assert.equal(complete(dir, target), false);
    for (const file of notices) assert.equal(fs.readFileSync(path.join(dir, file), 'utf8'), 'new');
  });
}

test('a checksum mismatch stops before extraction and cleans up', t => {
  const { root, dir, run, calls } = fixture(t);
  assert.throws(() => install(linux, dir, version, entry(linux).replace(digest, '0'.repeat(64)), run), /mismatch/);
  assert.deepEqual(calls, ['curl']);
  assert.deepEqual(fs.readdirSync(root), []);
});

test('an incomplete archive cannot populate the cache', t => {
  const { root, dir, run, binaries } = fixture(t);
  binaries.pop();
  assert.throws(() => install(linux, dir, version, entry(linux), run), /archive layout/);
  assert.deepEqual(fs.readdirSync(root), []);
});

test('a concurrent installer can finish first without being overwritten', t => {
  const { root, dir, run, extract } = fixture(t);
  install(linux, dir, version, entry(linux), (command, args) => {
    run(command, args);
    if (command === 'tar') extract(dir, 'first');
  });
  assert.equal(fs.readFileSync(path.join(dir, 'shakeits'), 'utf8'), 'first');
  assert.deepEqual(fs.readdirSync(root), [linux]);
});

test('download errors preserve unrelated files', t => {
  const { root, dir } = fixture(t);
  fs.writeFileSync(path.join(root, 'keep'), 'test');
  assert.throws(() => install(linux, dir, version, entry(linux), () => { throw new Error('offline'); }), /offline/);
  assert.deepEqual(fs.readdirSync(root), ['keep']);
});

test('only explicit CLI options or a process opt-in request the helper', () => {
  for (const args of [
    ['check', 'app.ts', '--typed'], ['check', '--project', 'tsconfig.json', 'app.ts'],
    ['lean', 'check', '--typed'], ['lean', 'prove', '--project', 'tsconfig.json'],
  ]) {
    assert.equal(wantsHelper('shakeits', args, {}), true);
    assert.equal(wantsHelper('shakeits-mcp', args, {}), false);
  }
  for (const args of [
    ['check', 'app.ts'], ['check', '--typecheck-contracts'], ['doctor'], ['build', '--typed'],
    ['check', '--project'], ['check', '--project', '--json'], ['check', '--', '--typed'],
    ['check', '--emit-lean', '--typed'], ['check', '--z3', '--project', 'other'],
    ['lean', '--typed'], ['lsp', '--typed'], ['context', '--project', 'config'],
  ]) {
    assert.equal(wantsHelper('shakeits', args, { SHAKEITS_WITH_TSC: '0' }), false);
  }
  assert.equal(wantsHelper('shakeits-mcp', [], { SHAKEITS_WITH_TSC: '1' }), true);
});

function launcher(t) {
  const f = fixture(t, host(), helper, pkg.version);
  const core = path.join(f.root, 'vendor', pkg.version, host());
  fs.mkdirSync(path.dirname(core), { recursive: true });
  fixture(t, host()).extract(core, 'core');
  return {
    ...f, core, manifest: path.join(f.root, 'SHA256SUMS'),
    launch(args, env = {}, name = 'shakeits') {
      return binaries(name, args, { root: f.root, env, execute: f.run });
    },
  };
}

test('typed checks populate a separate same-version cache and reuse it for MCP', t => {
  const { launch, core, manifest, root, calls } = launcher(t);
  fs.writeFileSync(path.join(root, 'shakeits.toml'), '[check]\ntyped = true\n');
  fs.writeFileSync(manifest, entry(host()) + compilerEntry(host()));
  assert.equal(launch(['check', 'app.ts']).env.SHAKEITS_TSC, undefined);
  assert.deepEqual(calls, []);
  const env = { EXAMPLE: 'preserved' };
  const result = launch(['check', '--typed', 'app.ts'], env);
  assert.deepEqual(calls, ['curl', 'tar']);
  assert.equal(result.dir, core);
  assert.equal(env.SHAKEITS_TSC, undefined);
  assert.equal(result.env.EXAMPLE, 'preserved');
  const exe = process.platform === 'win32' ? 'shakeits-tsc.exe' : helper;
  assert.equal(result.env.SHAKEITS_TSC, path.join(path.dirname(core), helper + '-' + host(), exe));
  assert.equal(launch([], {}, 'shakeits-mcp').env.SHAKEITS_TSC, result.env.SHAKEITS_TSC);
  assert.equal(launch(['doctor']).env.SHAKEITS_TSC, result.env.SHAKEITS_TSC);
  assert.equal(launch(['check', '--typed'], { SHAKEITS_TSC: 'manual' }).env.SHAKEITS_TSC, 'manual');
  assert.deepEqual(calls, ['curl', 'tar']);
});

test('explicit helper and manual offline installations bypass helper downloads', t => {
  const { launch, root, calls } = launcher(t);
  const args = ['check', '--typed', 'app.ts'];
  const offline = { SHAKEITS_BINARY_DIR: root, SHAKEITS_WITH_TSC: '1' };
  assert.deepEqual(launch(args, offline), { dir: root, env: offline });
  const manual = { SHAKEITS_TSC: 'my tsc', SHAKEITS_WITH_TSC: '1' };
  assert.deepEqual(launch(args, manual).env, manual);
  assert.deepEqual(calls, []);
});

test('missing, ambiguous or mismatched helper checksums cannot install a helper', t => {
  const { launch, manifest, calls } = launcher(t);
  const request = () => launch(['doctor'], { SHAKEITS_WITH_TSC: '1' });
  assert.throws(request, /SHA256SUMS.*SHAKEITS_TSC/);
  for (const sums of [entry(host()), compilerEntry(host()).repeat(2)]) {
    fs.writeFileSync(manifest, sums);
    assert.throws(request, /expected one SHA-256.*shakeits-tsc.*SHAKEITS_TSC/);
    assert.equal(launch(['doctor']).env.SHAKEITS_TSC, undefined);
  }
  assert.deepEqual(calls, []);
  fs.writeFileSync(manifest, compilerEntry(host()).replace(digest, '0'.repeat(64)));
  assert.throws(request, /SHA-256 mismatch/);
  assert.deepEqual(calls, ['curl']);
});

test('a helper missing a notice cannot replace the working core', t => {
  const { launch, notices, manifest, core } = launcher(t);
  fs.writeFileSync(manifest, compilerEntry(host()));
  notices.pop();
  assert.throws(() => launch(['check', '--project', 'tsconfig.json', 'app.ts']), /archive layout/);
  assert.deepEqual(fs.readdirSync(path.dirname(core)), [host()]);
  assert.equal(complete(core, host()), true);
});

test('release checksums require all core pairs and allow only exact helper pairs', t => {
  const { root } = fixture(t);
  assert.throws(() => checksums(root, 'shakeits'), /missing/);
  for (const target of Object.values(platforms)) {
    const asset = filename(target);
    fs.writeFileSync(path.join(root, asset), contents);
    fs.writeFileSync(path.join(root, asset + '.sha256'), digest + ' *' + asset + '\r\n');
  }
  assert.equal(checksums(root, 'shakeits'), Object.values(platforms).map(entry).join(''));

  const optional = fixture(t).root;
  assert.equal(checksums(optional, helper), '');
  const asset = filename(linux, helper);
  const file = path.join(optional, asset);
  fs.writeFileSync(file, contents);
  assert.throws(() => checksums(optional, helper), /missing/);
  fs.writeFileSync(file + '.sha256', entry(linux));
  assert.throws(() => checksums(optional, helper), /expected one/);
  fs.writeFileSync(file + '.sha256', compilerEntry(linux) + entry(linux));
  assert.throws(() => checksums(optional, helper), /one checksum line/);
  fs.writeFileSync(file + '.sha256', compilerEntry(linux));
  assert.equal(checksums(optional, helper), compilerEntry(linux));
  fs.writeFileSync(file, 'wrong');
  assert.throws(() => checksums(optional, helper), /mismatch/);
  fs.writeFileSync(file, contents);
  fs.writeFileSync(file + '.extra', 'unexpected');
  assert.throws(() => checksums(optional, helper), /unexpected/);
});
