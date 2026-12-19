#!/bin/sh
# ShakeITS installer for Linux and macOS.
#   curl -fsSL https://raw.githubusercontent.com/mateustozoni/shakeits/main/install.sh | sh
# Environment:
#   SHAKEITS_VERSION  release tag to install (default: latest), e.g. v0.1.0
#   SHAKEITS_WITH_TSC=1  also install the optional shakeits-tsc helper
#                     (for `shakeits check --typecheck-contracts`)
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
stage=""
committing=0
cleanup() {
  if [ "$committing" = 1 ]; then rollback; fi
  rm -rf "$tmp"
  [ -z "$stage" ] || rm -rf "$stage"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

fetch() {
  file=$1
  address=$2
  say "Downloading $file ..."
  curl -q -fsSL --proto '=https' -o "$tmp/$file" "$address" ||
    die "could not download $address. See https://github.com/$REPO/releases"
  curl -q -fsSL --proto '=https' -o "$tmp/$file.sha256" "$address.sha256" ||
    die "could not download required checksum for $file"

  # Exactly one GNU checksum record for this archive, with either marker.
  want=$(LC_ALL=C awk -v file="$file" '
    { sub(/\r$/, "") }
    NR != 1 || length($1) != 64 || $1 ~ /[^0-9a-fA-F]/ ||
      ($0 != $1 "  " file && $0 != $1 " *" file) { exit 1 }
    { print tolower($1) }
    END { if (NR != 1) exit 1 }
  ' "$tmp/$file.sha256") || die "malformed checksum or wrong filename in $file.sha256"
  if command -v sha256sum >/dev/null 2>&1; then
    got=$(sha256sum < "$tmp/$file") || die "could not hash $file"
  elif command -v shasum >/dev/null 2>&1; then
    got=$(shasum -a 256 < "$tmp/$file") || die "could not hash $file"
  else
    die "SHA-256 verification requires sha256sum or shasum"
  fi
  [ "${got%% *}" = "$want" ] || die "checksum mismatch for $file"
  tar -xzf "$tmp/$file" -C "$tmp" || die "could not unpack $file"
}

require_file() {
  [ -f "$1" ] && [ ! -L "$1" ] || die "missing regular file $1"
}

fetch "$asset" "$url"
src="$tmp/shakeits-$target"
for name in shakeits shakeits-mcp z3 LICENSE LICENSE-z3.txt; do
  require_file "$src/$name"
done

if [ "${SHAKEITS_WITH_TSC:-}" = "1" ]; then
  tsc_asset="shakeits-tsc-$target.tar.gz"
  fetch "$tsc_asset" "${url%/*}/$tsc_asset"
  helper="$tmp/shakeits-tsc-$target"
  for name in shakeits-tsc LICENSE-tsc-rs.txt NOTICE-tsc-rs.txt; do
    # The consolidated notice was added after v0.4.0.
    if [ "$name" = NOTICE-tsc-rs.txt ] && [ ! -e "$helper/$name" ]; then continue; fi
    require_file "$helper/$name"
    cp "$helper/$name" "$src/$name"
  done
  chmod +x "$src/shakeits-tsc"
fi

# Keep all previous files until the entire verified set is in place. Staging
# in bin keeps each rename on one filesystem, even if /tmp is a different disk.
mkdir -p "$BIN_DIR"
stage=$(mktemp -d "$BIN_DIR/.shakeits.XXXXXX")
mkdir "$stage/new" "$stage/previous"
for f in "$src"/*; do
  require_file "$f"
  name=${f##*/}
  dest="$BIN_DIR/$name"
  cp "$f" "$stage/new/$name"
  if [ -e "$dest" ] || [ -L "$dest" ]; then
    require_file "$dest"
    ln "$dest" "$stage/previous/$name" || cp -p "$dest" "$stage/previous/$name"
  fi
done

rollback() {
  failed=0
  for f in "$src"/*; do
    name=${f##*/}
    # A rename that never happened still has its source in the staging area.
    if [ -f "$stage/new/$name" ]; then continue; fi
    if [ -f "$stage/previous/$name" ]; then
      mv -f "$stage/previous/$name" "$BIN_DIR/$name" || failed=1
    else
      rm -f "$BIN_DIR/$name" || failed=1
    fi
  done
  if [ "$failed" = 1 ]; then
    say "Could not restore every file. Check $stage/previous"
    stage=""
  fi
}

committing=1
for f in "$stage/new"/*; do
  name=${f##*/}
  mv -f "$f" "$BIN_DIR/$name" || die "could not install $name"
done

say ""
"$BIN_DIR/shakeits" --version
committing=0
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
