#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
lean_cmd=${LEAN:-lean}
"$lean_cmd" --version
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$root"/lean-toolchain "$root"/stable-cycles/{Stable15,Lower15,Exact15,Ladder,Bridge,LadderLower,LadderExact}.lean "$scratch"/
(
  cd "$scratch"
  export LEAN_PATH="."
  for module in Stable15 Lower15 Exact15 Ladder Bridge LadderLower LadderExact; do
    echo "=== $module ==="
    "$lean_cmd" -j2 -o "$module.olean" "$module.lean"
  done
)
for module in square-tilings/{A365236,Tiling10,Tiling11,Tiling12,Tiling13,Tiling14}.lean; do
  echo "=== $module ==="
  "$lean_cmd" -j2 "$module"
done
