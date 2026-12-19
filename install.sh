#!/bin/sh
# ShakeITS installer for Linux and macOS.
#   curl -fsSL https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.sh | sh
# Environment:
#   SHAKEITS_VERSION  release tag to install (default: latest), e.g. v0.1.0
#   SHAKEITS_HOME     install root (default: ~/.shakeits); binaries go in $SHAKEITS_HOME/bin
set -eu

REPO="mateustozoni/shakeits"
HOME_DIR="${SHAKEITS_HOME:-$HOME/.shakeits}"
BIN_DIR="$HOME_DIR/bin"

say() { printf '%s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }

command -v curl >/dev/null 2>&1 || die "curl is required"
command -v tar >/dev/null 2>&1 || die "tar is required"

os=$(uname -s)
arch=$(uname -m)
case "$os" in
  Linux) os_part="unknown-linux-musl" ;;
  Darwin) os_part="apple-darwin" ;;
  *) die "unsupported OS: $os (on Windows use install.ps1)" ;;
esac
case "$arch" in
  x86_64 | amd64) arch_part="x86_64" ;;
  aarch64 | arm64) arch_part="aarch64" ;;
  *) die "unsupported CPU: $arch" ;;
esac
target="$arch_part-$os_part"
asset="shakeits-$target.tar.gz"

if [ -n "${SHAKEITS_VERSION:-}" ]; then
  case "$SHAKEITS_VERSION" in v*) tag="$SHAKEITS_VERSION" ;; *) tag="v$SHAKEITS_VERSION" ;; esac
  url="https://github.com/$REPO/releases/download/$tag/$asset"
else
  url="https://github.com/$REPO/releases/latest/download/$asset"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

say "Downloading $asset ..."
if ! curl -fsSL -o "$tmp/$asset" "$url"; then
  die "could not download $url
There may be no release yet for this version or platform.
See https://github.com/$REPO/releases, or build from source:
  cargo install --git https://github.com/$REPO shakeits_cli"
fi

# Verify the checksum when the release publishes one.
if curl -fsSL -o "$tmp/$asset.sha256" "$url.sha256" 2>/dev/null; then
  want=$(cut -d ' ' -f 1 "$tmp/$asset.sha256")
  if command -v sha256sum >/dev/null 2>&1; then
    got=$(sha256sum "$tmp/$asset" | cut -d ' ' -f 1)
  elif command -v shasum >/dev/null 2>&1; then
    got=$(shasum -a 256 "$tmp/$asset" | cut -d ' ' -f 1)
  else
    got=""
    say "warning: no sha256sum or shasum found; skipping checksum verification"
  fi
  if [ -n "$got" ] && [ "$got" != "$want" ]; then
    die "checksum mismatch for $asset (expected $want, got $got)"
  fi
fi

tar -xzf "$tmp/$asset" -C "$tmp"
src=$(echo "$tmp"/shakeits-*/)
[ -f "${src}shakeits" ] || die "archive does not contain the shakeits binary"

mkdir -p "$BIN_DIR"
# Copy every file of the archive: binaries, the bundled z3 and its library, licenses.
for f in "$src"*; do
  [ -f "$f" ] || continue
  cp "$f" "$BIN_DIR/.$(basename "$f").new"
  mv -f "$BIN_DIR/.$(basename "$f").new" "$BIN_DIR/$(basename "$f")"
done

say ""
"$BIN_DIR/shakeits" --version
say "Installed to $BIN_DIR (shakeits, shakeits-mcp, z3)."

case ":$PATH:" in
  *":$BIN_DIR:"*) ;;
  *)
    say ""
    say "Add it to your PATH:"
    say "  export PATH=\"$BIN_DIR:\$PATH\""
    say "Put that line in ~/.bashrc, ~/.zshrc or your shell's profile to keep it."
    ;;
esac
say ""
say "Next: shakeits doctor    then    shakeits init my-project"
say "Update later with: shakeits update"
