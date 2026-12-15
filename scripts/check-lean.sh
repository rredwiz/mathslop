#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root"
lean_cmd=${LEAN:-lean}
"$lean_cmd" --version
for module in stable-cycles/Stable15.lean square-tilings/{A365236,Tiling10,Tiling11,Tiling12,Tiling13,Tiling14}.lean; do
  echo "=== $module ==="
  "$lean_cmd" -j2 "$module"
done
