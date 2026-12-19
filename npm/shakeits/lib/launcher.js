'use strict';
// Launcher shared by the `shakeits` and `shakeits-mcp` commands.
//
// Design choice: one small package that downloads the release archive for the
// current platform the first time it runs, instead of one optionalDependencies
// package per platform (the esbuild/biome way). Per-platform packages need five
// extra npm packages to publish and keep in sync, and each one would have to
// carry Z3 as well. The GitHub release archive already has the binaries and Z3,
// is built by the release workflow, and is the same file install.sh and
// `shakeits update` use. The cost is a network call on first run; set
// SHAKEITS_BINARY_DIR to a folder with the binaries to skip it (offline use).

const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawnSync } = require('child_process');

const REPO = 'mateustozoni/shakeits';
const pkg = require('../package.json');

function target() {
  const key = `${process.platform}-${process.arch}`;
  const map = {
    'linux-x64': 'x86_64-unknown-linux-musl',
    'linux-arm64': 'aarch64-unknown-linux-musl',
    'darwin-x64': 'x86_64-apple-darwin',
    'darwin-arm64': 'aarch64-apple-darwin',
    'win32-x64': 'x86_64-pc-windows-msvc',
  };
  const t = map[key];
  if (!t) {
    fail(
      `no prebuilt ShakeITS for ${key}.\n` +
        `Build from source: cargo install --git https://github.com/${REPO} shakeits_cli`
    );
  }
  return t;
}

function fail(msg) {
  process.stderr.write(`shakeits: ${msg}\n`);
  process.exit(1);
}

function exeName(name) {
  return process.platform === 'win32' ? `${name}.exe` : name;
}

function run(cmd, args) {
  return spawnSync(cmd, args, { stdio: ['ignore', 'inherit', 'inherit'] });
}

function download(t, dir) {
  const ext = t.includes('windows') ? 'zip' : 'tar.gz';
  const asset = `shakeits-${t}.${ext}`;
  const url = `https://github.com/${REPO}/releases/download/v${pkg.version}/${asset}`;
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'shakeits-'));
  try {
    const archive = path.join(tmp, asset);
    process.stderr.write(`shakeits: downloading ${asset} (first run only)...\n`);
    const c = run('curl', ['-fsSL', '-o', archive, url]);
    if (c.error) fail('curl is required to download the binaries; install it and retry');
    if (c.status !== 0) {
      fail(
        `could not download ${url}\n` +
          `Release v${pkg.version} may not exist yet. Install another way:\n` +
          `  curl -fsSL https://raw.githubusercontent.com/${REPO}/main/install.sh | sh`
      );
    }
    const x = run('tar', ['-xf', archive, '-C', tmp]);
    if (x.error || x.status !== 0) fail('could not unpack the archive (is `tar` installed?)');
    const inner = fs
      .readdirSync(tmp, { withFileTypes: true })
      .find((e) => e.isDirectory() && e.name.startsWith('shakeits-'));
    if (!inner) fail('unexpected archive layout');
    fs.rmSync(dir, { recursive: true, force: true });
    fs.mkdirSync(path.dirname(dir), { recursive: true });
    fs.renameSync(path.join(tmp, inner.name), dir);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}

function binaryDir() {
  if (process.env.SHAKEITS_BINARY_DIR) return process.env.SHAKEITS_BINARY_DIR;
  const t = target();
  const dir = path.join(__dirname, '..', 'vendor', t);
  if (!fs.existsSync(path.join(dir, exeName('shakeits')))) download(t, dir);
  return dir;
}

function main(name) {
  const dir = binaryDir();
  const bin = path.join(dir, exeName(name));
  if (!fs.existsSync(bin)) fail(`${bin} not found`);
  // A z3 shipped next to the binaries is found by shakeits itself.
  const r = spawnSync(bin, process.argv.slice(2), { stdio: 'inherit' });
  if (r.error) fail(`could not run ${bin}: ${r.error.message}`);
  process.exit(r.status === null ? 1 : r.status);
}

module.exports = { main, target };
