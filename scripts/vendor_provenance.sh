#!/usr/bin/env bash
# Checks that each vendored snapshot is, byte for byte and with file modes, the tree of its
# pinned upstream commit. Needs only git. Run from anywhere in the repository.
#
#   bash scripts/vendor_provenance.sh           # the committed snapshots against the pins below
#   bash scripts/vendor_provenance.sh --remote  # also fetch each pinned commit (depth 1, into a
#                                               # temporary repository) and check its tree upstream
#
# To update a snapshot, see the vendor's README.md, then update its line below.
set -euo pipefail
repo="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
cd "$repo"
remote=0
[ "${1:-}" = "--remote" ] && remote=1

# path | upstream URL | commit | tree of that commit
pins=(
  "vendor/alpo/riemann-hypothesis|https://github.com/leanprover-community/riemann-hypothesis|450fa6a77a3526f227605c83aec24c1e6aa58de7|69ac8c25c55bbbffdb2f05d82406054de52c5d0d"
  "vendor/masullo/riemann-masullo|https://github.com/mccorvie/riemann-masullo|ef8ada3cd3b5ce8002f5f2d8bcbc20cec85752d7|283060f98b7e7157dcd8a94b81752b9787f79522"
)

status=0
for pin in "${pins[@]}"; do
  IFS='|' read -r path url commit tree <<< "$pin"
  committed="$(git rev-parse --verify --quiet "HEAD:$path" || echo missing)"
  if [ "$committed" = "$tree" ]; then
    echo "OK: $path at HEAD is the tree $tree of ${url#https://github.com/}@${commit:0:8}"
  else
    echo "FAILED: $path at HEAD has tree $committed, expected $tree"
    status=1
  fi
  if [ -n "$(git status --porcelain -- "$path")" ]; then
    echo "FAILED: $path has local changes:"
    git status --porcelain -- "$path" | head -5
    status=1
  fi
  if [ "$remote" -eq 1 ]; then
    tmp="$(mktemp -d)"
    git init -q --bare "$tmp"
    if git -C "$tmp" fetch -q --depth 1 --no-tags "$url" "$commit" \
        && [ "$(git -C "$tmp" rev-parse 'FETCH_HEAD^{tree}')" = "$tree" ]; then
      echo "OK: upstream commit ${commit:0:8} has tree $tree"
    else
      echo "FAILED: could not confirm upstream commit $commit has tree $tree"
      status=1
    fi
    rm -rf "$tmp"
  fi
done
exit "$status"
