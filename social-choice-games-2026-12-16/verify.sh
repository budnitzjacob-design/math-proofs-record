#!/bin/sh
set -eu
cd "$(dirname "$0")"
for d in t[01][0-9]; do (
 cd "$d"
 module=$(awk '/^import /{print $2; exit}' Audit.lean)
 tmp=$(mktemp -d)
 trap 'rm -f "$tmp/$module.olean" "$tmp/axioms" "$tmp/types"; rmdir "$tmp"' EXIT
 lean -o "$tmp/$module.olean" "$module.lean"
 LEAN_PATH="$tmp" lean Audit.lean > "$tmp/axioms"
 LEAN_PATH="$tmp" lean Types.lean > "$tmp/types"
 diff -u replay.txt "$tmp/axioms"
 diff -u types.txt "$tmp/types"
 echo "$d passed"
); done
python3 check.py
