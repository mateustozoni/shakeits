# ShakeITS for VS Code (unpublished skeleton)

A minimal language client for `shakeits lsp`. It is not on the marketplace and
has no tests; use it to try the language server, or as a starting point.

```console
$ cd editors/vscode && npm install
$ code --extensionDevelopmentPath=$PWD /path/to/your/project
```

`shakeits` (and `z3`) must be on `PATH`, or set `shakeits.path`. The extension
registers the `shakeits` language id for `.sts` files and attaches to `.ts` and
`.js` files too. 
