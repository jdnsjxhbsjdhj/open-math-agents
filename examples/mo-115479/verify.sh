#!/usr/bin/env bash
# Run from a Linux Lean project with Mathlib using lake env bash /path/to/verify.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
mkdir OMAStatements
cp "$root/statements/mo-115479.lean" OMAStatements/S_mo_115479.lean
cp "$root/proofs/mo-115479.lean" MO115479.lean
cp "$here/Values.lean" .
lean --version
lean -o OMAStatements/S_mo_115479.olean OMAStatements/S_mo_115479.lean
lean -j1 -DElab.async=false -s65536 -o MO115479.olean MO115479.lean
# The kernel certificates have now been checked. Only N7 needs the following acceleration.
# Compile the exact dependency-free Fast namespace for faster evaluation.
# The checked proof above and the example both import the original definitions.
sed -n '/^namespace Fast$/,/^end Fast$/p' MO115479.lean > fragment
{
  echo 'namespace OMA.S_mo_115479.Tests.Calc'
  cat fragment
  echo 'end OMA.S_mo_115479.Tests.Calc'
} > Counter.lean
lean -c Counter.c Counter.lean
cc -I"$(lean --print-prefix)/include" -DLEAN_EXPORTING -O3 -fPIC -shared -o counter.so Counter.c
lean --load-dynlib=./counter.so -o Values.olean Values.lean
