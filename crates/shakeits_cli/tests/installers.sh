#!/bin/sh
# Entirely local fixtures for install.sh. No real HOME, PATH or downloads.
set -eu
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
export SHAKEITS_HOME="$root/test install" SHAKEITS_WITH_TSC=1 SHAKEITS_VERSION=0.4.0
export FIXTURES="$root/fixtures" PATH="$root:$PATH"
mkdir -p "$FIXTURES" "$SHAKEITS_HOME/bin"
printf old > "$SHAKEITS_HOME/bin/shakeits"
cat > "$root/uname" <<'EOF'
#!/bin/sh
case "$1" in -s) echo Linux ;; -m) echo x86_64 ;; *) exit 1 ;; esac
EOF
cat > "$root/curl" <<'EOF'
#!/bin/sh
while [ "$1" != -o ]; do shift; done
cp "$FIXTURES/${3##*/}" "$2"
EOF
chmod +x "$root/uname" "$root/curl"

core=shakeits-x86_64-unknown-linux-musl
helper=shakeits-tsc-x86_64-unknown-linux-musl
mkdir "$FIXTURES/$core" "$FIXTURES/$helper"
printf '#!/bin/sh\necho "shakeits fixture"\n' > "$FIXTURES/$core/shakeits"
chmod +x "$FIXTURES/$core/shakeits"
for f in shakeits-mcp z3 LICENSE LICENSE-z3.txt; do echo "$f" > "$FIXTURES/$core/$f"; done
for f in shakeits-tsc LICENSE-tsc-rs.txt NOTICE-tsc-rs.txt; do echo "$f" > "$FIXTURES/$helper/$f"; done
(
  cd "$FIXTURES"
  for name in "$core" "$helper"; do
    tar -czf "$name.tar.gz" "$name"
    if command -v sha256sum >/dev/null; then sha256sum "$name.tar.gz"
    else shasum -a 256 "$name.tar.gz"; fi > "$name.sum"
  done
)

for name in "$core" "$helper"; do
  file="$FIXTURES/$name.tar.gz.sha256"
  for bad in missing malformed mismatch wrong-name; do
    case "$bad" in
      missing) rm -f "$file" ;;
      malformed) echo "bogus" > "$file" ;;
      mismatch) printf '%064d  %s.tar.gz\n' 0 "$name" > "$file" ;;
      wrong-name) sed 's/\.tar\.gz/other.tar.gz/' "$FIXTURES/$name.sum" > "$file" ;;
    esac
    if sh install.sh > "$root/log" 2>&1; then echo "accepted $name $bad"; exit 1; fi
    [ "$(cat "$SHAKEITS_HOME/bin/shakeits")" = old ]
    [ ! -e "$SHAKEITS_HOME/bin/z3" ]
  done
  cp "$FIXTURES/$name.sum" "$file"
done

# If an actual rename fails mid-install, restore earlier files as well.
cat > "$root/mv" <<'EOF'
#!/bin/sh
case "$2" in */new/z3) exit 1 ;; esac
exec /bin/mv "$@"
EOF
chmod +x "$root/mv"
if sh install.sh > "$root/log" 2>&1; then echo "ignored failed rename"; exit 1; fi
[ "$(cat "$SHAKEITS_HOME/bin/shakeits")" = old ]
[ ! -e "$SHAKEITS_HOME/bin/shakeits-tsc" ]
rm "$root/mv"

sh install.sh
for f in shakeits-tsc LICENSE-tsc-rs.txt NOTICE-tsc-rs.txt; do
  cmp "$FIXTURES/$helper/$f" "$SHAKEITS_HOME/bin/$f"
done
