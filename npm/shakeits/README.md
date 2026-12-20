# shakeits

> **Research preview.** Experimental and unsound in known ways (see
> [docs/DESIGN.md](https://github.com/mateustozoni/shakeits/blob/main/docs/DESIGN.md)).
> Syntax and APIs may change; not for production assurance.

Machine-checked contracts for TypeScript and JavaScript. Write `@requires` /
`@ensures` above a function; `shakeits check` proves the code meets them with
Z3 and prints a counterexample when it doesn't.

```console
$ npm i -g @gadoscript/shakeits
$ shakeits init my-project && cd my-project
$ shakeits check hello.sts
```

Or run it without installing: `npx @gadoscript/shakeits check file.sts`.

This package is a thin launcher. On first run it downloads the release archive
for your platform (Linux, macOS, Windows x86_64; Linux and macOS arm64) from
GitHub. It checks the archive against the SHA-256 digest shipped in this
npm package before extracting it. The archive contains `shakeits`, `shakeits-mcp` and the official Z3
binary, so there is nothing else to install. It needs `curl` and `tar`, which
ship with current Linux, macOS and Windows 10+.

Commands:

- `shakeits` is the CLI (`check`, `context`, `build`, `init`, `doctor`).
- `shakeits-mcp` is the Model Context Protocol server for AI agents:
  `claude mcp add shakeits -- npx -y -p @gadoscript/shakeits shakeits-mcp`, or with a global
  install, `claude mcp add shakeits -- shakeits-mcp`.

## Optional TypeScript compiler

Use `--typed` to resolve imported types and inferred signatures, or
`--project` to select a strict TypeScript project.

```console
$ shakeits check --typed src/example.ts
$ shakeits check --project tsconfig.json
$ shakeits check --project tsconfig.json src/example.ts
```

Without file names, the project command verifies the TypeScript and checked
JavaScript roots selected by the config. Pass one or more paths to select
targets explicitly. Include any local `.sts` files that supply imported types.

These flags on `check`, `lean check` or `lean prove` download `shakeits-tsc`
on first use when available for your platform. The launcher verifies the
matching release archive against the checksum in this npm package and
caches it separately with its licenses and notices.

To prefetch the compiler for the same installation, set `SHAKEITS_WITH_TSC=1`
when running `shakeits doctor` or starting `shakeits-mcp`. Later calls reuse
the cached compiler. A project setting, an MCP request or
`--typecheck-contracts` alone never triggers a compiler download.

Set `SHAKEITS_TSC` to your own matching `shakeits-tsc` executable to override
the compiler and skip its download. For a fully offline installation, set
`SHAKEITS_BINARY_DIR` to the folder containing the unpacked trusted core
binaries. Put the compiler beside them or point `SHAKEITS_TSC` at it.
`SHAKEITS_BINARY_DIR` bypasses all launcher downloads and checksum checks.

The package version matches the ShakeITS release it downloads. To update, run
`npm i -g @gadoscript/shakeits@latest` (`shakeits update` also works for a binary installed
with `install.sh`).

Docs, source and issues: https://github.com/mateustozoni/shakeits (Apache-2.0).
