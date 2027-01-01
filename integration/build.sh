#!/usr/bin/env bash
# Rebuild the isolated bridge using already compiled dependencies.
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd .. && pwd)
(cd "$root" && lake build)
mathlib=${MATHLIB_DIR:-"$PWD/.lake/mathlib4"}
if [[ ! -d "$mathlib" ]]; then
  git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$mathlib"
fi
mathlib=$(cd "$mathlib" && pwd)
cmp "$root/lean-toolchain" lean-toolchain
cmp lean-toolchain "$mathlib/lean-toolchain"
if [[ ! -f "$mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean" || ! -f "$mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.olean" ]]; then
  (cd "$mathlib" && lake exe cache get Mathlib/Tactic.lean Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/Analysis/SpecialFunctions/Trigonometric/Inverse.lean)
fi
# Lake isolates LEAN_PATH. Link compiled namespaces in this package's private
# build directory and always rebuild the local modules against them.
dest=.lake/build/lib/lean
# Detach dependency links first. A recursive Lake clean can otherwise
# descend into linked namespaces and damage the upstream build.
for item in "$dest"/*; do
  if [[ -L "$item" ]]; then unlink "$item"; fi
done
lake clean
mkdir -p "$dest"
for dir in "$root/.lake/build/lib/lean" "$mathlib/.lake/build/lib/lean" "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  [[ -d "$dir" ]] || continue
  for item in "$dir"/*; do
    if [[ -d "$item" || "$item" == *.olean ]]; then
      ln -s "$item" "$dest/"
    fi
  done
done
lake build
