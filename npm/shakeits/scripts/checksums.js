'use strict';

// Release-time only. Consume the files produced by actions/download-artifact,
// never checksums fetched from the public release being installed.
const fs = require('node:fs');
const path = require('node:path');
const { createHash } = require('node:crypto');
const { platforms, filename, digestFor, helper } = require('../lib/install');

function checksums(dir, name) {
  if (name !== 'shakeits' && name !== helper) throw new Error('unknown release bundle');
  const files = new Set(fs.readdirSync(dir));
  const lines = [];
  function take(file) {
    const full = path.join(dir, file);
    if (!files.delete(file) || !fs.lstatSync(full).isFile()) throw new Error('missing file ' + file);
    return fs.readFileSync(full);
  }
  for (const target of Object.values(platforms)) {
    const asset = filename(target, name);
    if (name === helper && !files.has(asset)) continue;
    const sidecar = take(asset + '.sha256').toString('utf8').replace(/\r?\n$/, '');
    if (/[\r\n]/.test(sidecar)) throw new Error('expected one checksum line for ' + asset);
    const expected = digestFor(sidecar, asset);
    const actual = createHash('sha256').update(take(asset)).digest('hex');
    if (actual !== expected) throw new Error('SHA-256 mismatch for ' + asset);
    lines.push(actual + '  ' + asset + '\n');
  }
  if (files.size) throw new Error('unexpected release files: ' + [...files].join(', '));
  return lines.join('');
}

if (require.main === module) process.stdout.write(checksums(process.argv[2], process.argv[3]));
module.exports = { checksums };
