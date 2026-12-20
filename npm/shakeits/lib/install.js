'use strict';

const fs = require('fs');
const path = require('path');
const { createHash } = require('crypto');
const { spawnSync } = require('child_process');

const platforms = {
  'linux-x64': 'x86_64-unknown-linux-musl',
  'linux-arm64': 'aarch64-unknown-linux-musl',
  'darwin-x64': 'x86_64-apple-darwin',
  'darwin-arm64': 'aarch64-apple-darwin',
  'win32-x64': 'x86_64-pc-windows-msvc',
};

const helper = 'shakeits-tsc';

function filename(target, name = 'shakeits') {
  return name + '-' + target + (target.includes('windows') ? '.zip' : '.tar.gz');
}

// The release workflow includes SHA256SUMS in the published npm package.
// Never take the expected digest from the archive download itself.
function digestFor(sums, asset) {
  const matches = sums.split(/\r?\n/)
    .map(line => /^([a-f0-9]{64}) [ *](\S+)$/.exec(line))
    .filter(match => match && match[2] === asset);
  if (matches.length !== 1) throw new Error('expected one SHA-256 checksum for ' + asset);
  return matches[0][1];
}

function complete(dir, target, name = 'shakeits') {
  if (!fs.lstatSync(dir, { throwIfNoEntry: false })?.isDirectory()) return false;
  const ext = target.includes('windows') ? '.exe' : '';
  const files = name === helper
    ? [helper + ext, 'LICENSE', 'LICENSE-tsc-rs.txt', 'NOTICE-tsc-rs.txt']
    : ['shakeits' + ext, 'shakeits-mcp' + ext, 'z3' + ext];
  return files.every(file =>
    fs.lstatSync(path.join(dir, file), { throwIfNoEntry: false })?.isFile()
  );
}

function run(cmd, args) {
  const r = spawnSync(cmd, args, { stdio: ['ignore', 'inherit', 'inherit'] });
  if (r.error) throw new Error('could not run ' + cmd + ' (' + r.error.message + ')');
  if (r.status !== 0) throw new Error(cmd + ' failed while installing ShakeITS');
}

function install(target, dir, version, sums, execute = run, name = 'shakeits') {
  const asset = filename(target, name);
  const expected = digestFor(sums, asset);
  if (execute === run) {
    process.stderr.write(`shakeits: downloading ${name} v${version} for ${target} (first run only)...\n`);
  }
  const url = 'https://github.com/mateustozoni/shakeits/releases/download/v' + version + '/' + asset;
  const parent = path.dirname(dir);
  fs.mkdirSync(parent, { recursive: true });
  // Staging on the destination volume allows an atomic rename even if the
  // system temp directory and npm cache are on different drives.
  const tmp = fs.mkdtempSync(path.join(parent, '.install-'));
  try {
    const archive = path.join(tmp, asset);
    execute('curl', ['-fsSL', '--retry', '2', '--proto', '=https', '-o', archive, url]);
    const actual = createHash('sha256').update(fs.readFileSync(archive)).digest('hex');
    if (actual !== expected) throw new Error('SHA-256 mismatch for ' + asset);
    execute('tar', ['-xf', archive, '-C', tmp]);
    const unpacked = path.join(tmp, name + '-' + target);
    if (!complete(unpacked, target, name)) {
      throw new Error('unexpected archive layout for ' + asset);
    }
    try {
      fs.renameSync(unpacked, dir);
    } catch (e) {
      // Another CLI or MCP process can finish installing this same version
      // while we download. Never remove a directory in use by another process.
      if (!complete(dir, target, name)) throw e;
    }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

module.exports = { platforms, helper, filename, digestFor, complete, install };
