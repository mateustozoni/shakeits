# Contributing to ShakeITS

Thanks for helping! ShakeITS is a research preview: experimental, with known
unsound corners (see [docs/DESIGN.md](docs/DESIGN.md)), and its syntax and
APIs may still change. Issues that describe a TypeScript pattern you want to
verify are as useful as code.

## Development

```console
$ cargo test --workspace          # unit tests (no solver needed)
$ ./scripts/check-examples.sh     # end-to-end, needs z3 on PATH
$ cargo fmt --all && cargo clippy --workspace -- -D warnings
```

When you add a construct to the verifiable subset:

1. Lower it in `crates/shakeits_syntax/src/lower.rs` (or report a clear
   "not supported" error).
2. Give it a meaning in `crates/shakeits_verify/src/lib.rs`, emitting every
   side condition JavaScript would otherwise hide (bounds, `undefined`,
   division by zero...).
3. Add an example under `examples/` that proves and one that fails.
4. If it relies on a new assumption, add it to `docs/DESIGN.md`.

The MCP server (`crates/shakeits_mcp`) wraps the same library calls as the CLI;
when you add a CLI feature, expose it as a tool there too.

## License

By contributing you agree that your work is licensed under Apache-2.0, as
described in the README.
