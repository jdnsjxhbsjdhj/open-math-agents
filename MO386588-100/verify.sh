#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
lean -o Search.olean -c Search.c Search.lean
leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o libSearch.so Search.c
lean -j8 --load-dynlib=./libSearch.so -o Lower.olean Lower.lean
lean -o MO386588.olean MO386588.lean
lean -o Combined.olean Combined.lean
