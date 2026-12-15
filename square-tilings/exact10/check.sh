#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$src"/*.lean "$src"/../../lean-toolchain "$scratch"/
cd "$scratch"
export LEAN_PATH=.
lean_cmd=${LEAN:-lean}
"$lean_cmd" --version
check() {
  printf 'Checking %s\n' "$1"
  "$lean_cmd" -j 1 -s 65536 -o "$1.olean" "$1.lean"
}
check SweepCore
check CheckPositive
for i in $(seq 0 55); do check "SweepRow$i"; done
check SweepAll
for m in SizeBound JobPoly Profiles Transitions Sound Problem Geometry Arrange Witnesses Exact Axis Equiv Main Outer General10; do check "$m"; done
