#!/usr/bin/env bash
# Lake fetches exactly the dependencies pinned in lake-manifest.json.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/prepare_spectral.py
if [[ ${1:-} != --from-lake ]]; then
  lake env lean --version
fi
pkg="$PWD/.lake/packages/lemmata"
patch="$PWD/vendor/openai-math/patches/lemmata-lean4341.patch"
test "$(git -C "$pkg" rev-parse HEAD)" = a2dd430f283febd755a6ee6932d0b0fdabfb330c
if ! git -C "$pkg" apply --check --reverse "$patch" 2>/dev/null; then
  git -C "$pkg" apply --check "$patch"
  git -C "$pkg" apply "$patch"
fi
git -C "$pkg" apply --check --reverse "$patch"
