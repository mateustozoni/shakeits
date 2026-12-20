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
const { platforms, helper, complete, install } = require('./install');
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

// Never consult the working directory, project configuration or MCP messages
// for permission to download an optional tool.
function wantsHelper(name, args, env) {
  if (env.SHAKEITS_WITH_TSC === '1') return true;
  if (name !== 'shakeits') return false;
  const check = args[0] === 'check';
  if (!check && !(args[0] === 'lean' && ['check', 'prove'].includes(args[1]))) return false;
  for (let i = check ? 1 : 2; i < args.length; i++) {
    const flag = args[i];
    if (flag === '--typed') return true;
    if (flag === '--project') return !!args[i + 1] && !args[i + 1].startsWith('--');
    if (flag === '--') return false;
    // A flag-looking argument can be the value of a different option.
    if (check && ['--z3', '--timeout', '--emit-smt', '--emit-lean', '--lean-proofs'].includes(flag)) i++;
  }
  return false;
}

function binaries(name, args, {
  env = process.env, root = path.join(__dirname, '..'), execute,
} = {}) {
  // An explicit installation is entirely offline. The native binary can
  // still find a helper next to itself or via SHAKEITS_TSC.
  if (env.SHAKEITS_BINARY_DIR) return { dir: env.SHAKEITS_BINARY_DIR, env };
  const t = target();
  const cache = path.join(root, 'vendor', pkg.version);
  const dir = path.join(cache, t);
  function fetch(folder, tool) {
    const sums = fs.readFileSync(path.join(root, 'SHA256SUMS'), 'utf8');
    install(t, folder, pkg.version, sums, execute, tool);
  }
  if (!complete(dir, t)) fetch(dir, 'shakeits');
  if (env.SHAKEITS_TSC !== undefined) return { dir, env };
  const compiler = path.join(cache, helper + '-' + t);
  if (!complete(compiler, t, helper)) {
    if (!wantsHelper(name, args, env)) return { dir, env };
    try {
      fetch(compiler, helper);
    } catch (e) {
      throw new Error(`${e.message}. Set SHAKEITS_TSC to a matching shakeits-tsc executable to use a manual installation.`);
    }
  }
  return { dir, env: { ...env, SHAKEITS_TSC: path.join(compiler, exeName(helper)) } };
}

function main(name) {
  const args = process.argv.slice(2);
  let dir, env;
  try {
    ({ dir, env } = binaries(name, args));
  } catch (e) {
    fail(e.message);
  }
  const bin = path.join(dir, exeName(name));
  if (!fs.existsSync(bin)) fail(`${bin} not found`);
  // A z3 shipped next to the binaries is found by shakeits itself.
  const r = spawnSync(bin, args, { stdio: 'inherit', env });
  if (r.error) fail(`could not run ${bin}: ${r.error.message}`);
  process.exit(r.status === null ? 1 : r.status);
}

module.exports = { main, target, binaries, wantsHelper };
