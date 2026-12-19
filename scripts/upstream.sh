#!/usr/bin/env bash
# Manage the upstream projects ShakeITS tracks as git submodules:
#   rattle  -> third_party/rattle  (anthropics/rattle: reference for the
#              language design, docs and agent skills)
#   tsc-rs  -> third_party/tsc-rs  (pingdotgg/ts-rust: the Rust port of the
#              TypeScript compiler, planned base for the front end)
#
# Usage:
#   scripts/upstream.sh init [NAME]        fetch the pinned versions (shallow)
#   scripts/upstream.sh status             show what each one is pinned to
#   scripts/upstream.sh list NAME          list the versions (tags) available
#   scripts/upstream.sh use NAME REF       pin NAME to a tag, branch or commit
#   scripts/upstream.sh latest NAME        pin NAME to its newest tag (or main)
#
# After `use`/`latest`, review and commit the change, e.g.
#   git commit -m "third_party: tsc-rs v0.9.0" third_party/tsc-rs third_party/VERSIONS
set -euo pipefail
cd "$(dirname "$0")/.."

path_of() {
  case "$1" in
    rattle) echo third_party/rattle ;;
    tsc-rs) echo third_party/tsc-rs ;;
    *) echo "unknown upstream '$1' (expected rattle or tsc-rs)" >&2; exit 2 ;;
  esac
}

names="rattle tsc-rs"

write_versions() {
  local n p commit staged ref
  {
    echo "# Pinned upstream versions. Updated by scripts/upstream.sh; the"
    echo "# submodule commits are the source of truth."
    for n in $names; do
      p=$(path_of "$n")
      commit=$(git ls-tree HEAD "$p" 2>/dev/null | awk '{print $3}')
      staged=$(git ls-files -s "$p" | awk '{print $2}')
      commit=${staged:-$commit}
      ref=$(git -C "$p" describe --tags --exact-match "$commit" 2>/dev/null || echo "$commit")
      echo "$n $ref $commit"
    done
  } > third_party/VERSIONS
  git add third_party/VERSIONS
}

pin() {
  local name=$1 ref=$2 p
  p=$(path_of "$name")
  git submodule update --init --depth 1 "$p" >/dev/null
  git -C "$p" fetch --depth 1 origin "refs/tags/$ref:refs/tags/$ref" 2>/dev/null \
    || git -C "$p" fetch --depth 1 origin "$ref"
  if git -C "$p" rev-parse -q --verify "refs/tags/$ref^{commit}" >/dev/null; then
    git -C "$p" checkout -q "refs/tags/$ref"
  else
    git -C "$p" checkout -q FETCH_HEAD
  fi
  git add "$p"
  write_versions
  echo "$name pinned to $ref ($(git -C "$p" rev-parse --short HEAD)). Review and commit."
}

cmd=${1:-status}
case "$cmd" in
  init)
    if [ $# -ge 2 ]; then git submodule update --init --depth 1 "$(path_of "$2")"
    else git submodule update --init --depth 1; fi
    ;;
  status)
    for n in $names; do
      p=$(path_of "$n")
      commit=$(git ls-files -s "$p" | awk '{print $2}')
      ref=$(grep "^$n " third_party/VERSIONS 2>/dev/null | awk '{print $2}')
      echo "$n: ${ref:-?} ($commit)"
    done
    ;;
  list)
    p=$(path_of "${2:?name}")
    url=$(git config -f .gitmodules "submodule.$p.url")
    git ls-remote --tags --refs "$url" | sed 's#.*refs/tags/##' | sort -V
    ;;
  use)
    pin "${2:?name}" "${3:?ref}"
    ;;
  latest)
    p=$(path_of "${2:?name}")
    url=$(git config -f .gitmodules "submodule.$p.url")
    tag=$(git ls-remote --tags --refs "$url" | sed 's#.*refs/tags/##' | sort -V | tail -1)
    pin "$2" "${tag:-main}"
    ;;
  *)
    sed -n '2,20p' "$0"; exit 2 ;;
esac
