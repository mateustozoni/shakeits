# third_party

Upstream projects ShakeITS follows, as git submodules pinned to exact
versions (see `VERSIONS`). They are **not** needed to build or use ShakeITS:
`cargo build` and CI ignore them, and a normal clone leaves them empty.

| Name | Path | Upstream | Why |
| --- | --- | --- | --- |
| rattle | `third_party/rattle` | [anthropics/rattle](https://github.com/anthropics/rattle) | Reference for the contract language, docs and agent skills ShakeITS mirrors |
| tsc-rs | `third_party/tsc-rs` | [pingdotgg/ts-rust](https://github.com/pingdotgg/ts-rust) | Rust port of the TypeScript compiler; planned base for the ShakeITS front end |

```console
$ scripts/upstream.sh init            # fetch the pinned versions (shallow)
$ scripts/upstream.sh status          # what each one is pinned to
$ scripts/upstream.sh list tsc-rs     # versions available upstream
$ scripts/upstream.sh use tsc-rs v0.8.0   # pin a specific version
$ scripts/upstream.sh latest tsc-rs   # pin the newest tag
$ git commit -m "third_party: tsc-rs v0.8.0" third_party
```

Both are shallow submodules (`shallow = true` in `.gitmodules`), so `init`
downloads only the pinned commit. Rattle is large (about 850 MB checked out).
