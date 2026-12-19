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
const { platforms, complete, install } = require('./install');
const path = require('path');
const { spawnSync } = require('child_process');

const REPO = 'mateustozoni/shakeits';
const pkg = require('../package.json');

function target() {
  const key = `${process.platform}-${process.arch}`;
  const t = platforms[key];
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

function binaryDir() {
  if (process.env.SHAKEITS_BINARY_DIR) return process.env.SHAKEITS_BINARY_DIR;
  const t = target();
  const dir = path.join(__dirname, '..', 'vendor', pkg.version, t);
  if (!complete(dir, t)) {
    const sums = fs.readFileSync(path.join(__dirname, '..', 'SHA256SUMS'), 'utf8');
    process.stderr.write(`shakeits: downloading v${pkg.version} for ${t} (first run only)...\n`);
    install(t, dir, pkg.version, sums);
  }
  return dir;
}

function main(name) {
  let dir;
  try {
    dir = binaryDir();
  } catch (e) {
    fail(e.message);
  }
  const bin = path.join(dir, exeName(name));
  if (!fs.existsSync(bin)) fail(`${bin} not found`);
  // A z3 shipped next to the binaries is found by shakeits itself.
  const r = spawnSync(bin, process.argv.slice(2), { stdio: 'inherit' });
  if (r.error) fail(`could not run ${bin}: ${r.error.message}`);
  process.exit(r.status === null ? 1 : r.status);
}

module.exports = { main, target };
