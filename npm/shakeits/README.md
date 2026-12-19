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

For offline use, unpack a trusted release archive yourself and set
`SHAKEITS_BINARY_DIR` to the folder. This explicitly bypasses the download
and its checksum check.

The package version matches the ShakeITS release it downloads. To update, run
`npm i -g @gadoscript/shakeits@latest` (`shakeits update` also works for a binary installed
with `install.sh`).

Docs, source and issues: https://github.com/mateustozoni/shakeits (Apache-2.0).
