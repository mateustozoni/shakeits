'use strict';

const test = require('node:test');
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const { createHash } = require('node:crypto');
const { platforms, filename, digestFor, complete, install } = require('../lib/install');

const linux = platforms['linux-x64'];
const contents = 'test release';
const digest = createHash('sha256').update(contents).digest('hex');
const entry = target => digest + '  ' + filename(target) + '\n';
const version = '0.0.0-test';

function fixture(t, target = linux) {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'shakeits installation '));
  t.after(() => fs.rmSync(root, { recursive: true, force: true }));
  const dir = path.join(root, target);
  const binaries = ['shakeits', 'shakeits-mcp', 'z3'];
  const calls = [];
  function extract(folder, text) {
    fs.mkdirSync(folder);
    for (const bin of binaries) {
      const file = bin + (target.includes('windows') ? '.exe' : '');
      fs.writeFileSync(path.join(folder, file), text);
    }
  }
  function run(command, args) {
    calls.push(command);
    if (command === 'curl') {
      assert.equal(args.at(-1), 'https://github.com/mateustozoni/shakeits/releases/download/v' + version + '/' + filename(target));
      fs.writeFileSync(args[args.indexOf('-o') + 1], contents);
    } else {
      assert.equal(command, 'tar');
      extract(path.join(args[args.indexOf('-C') + 1], 'shakeits-' + target), 'new');
    }
  }
  return { root, dir, run, calls, binaries, extract };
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
