#!/usr/bin/env bash
# Compiles vendor/alpo/Check.lean against the built community tree and checks the axioms.
#
# Run only after `lake build` has finished in vendor/alpo/riemann-hypothesis (CI job `build` of
# .github/workflows/alpo-verify.yml). Do not run locally: it needs the whole tree built.
#
# Fails unless there is one axiom report per `#print axioms` line of Check.lean, and every
# axiom reported is propext, Classical.choice or Quot.sound.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"   # vendor/alpo
check="$here/Check.lean"
cd "$here/riemann-hypothesis"

if ! res="$(lake env lean "$check" 2>&1)"; then
  printf '%s\n' "$res"
  echo "FAILED: Check.lean does not compile"
  exit 1
fi
printf '%s\n' "$res"

want="$(grep -c '^#print axioms' "$check")"
reports="$(printf '%s\n' "$res" | grep -E "depends on axioms|does not depend on any axioms" || true)"
n="$(printf '%s' "$reports" | grep -c . || true)"
bad=0
while IFS= read -r line; do
  [ -z "$line" ] && continue
  case "$line" in (*"does not depend on any axioms"*) continue ;; esac
  list="${line#*[}"; list="${list%]*}"
  IFS=',' read -ra axioms <<< "$list"
  for a in "${axioms[@]}"; do
    a="${a// /}"
    case "$a" in
      (propext|Classical.choice|Quot.sound) ;;
      (*) echo "non-standard axiom $a in: $line"; bad=$((bad + 1)) ;;
    esac
  done
done <<< "$reports"

if [ "$n" -eq "$want" ] && [ "$bad" -eq 0 ]; then
  echo "OK: vendor/alpo/Check.lean: $n theorems, standard axioms only"
else
  echo "FAILED: vendor/alpo/Check.lean: $n axiom reports (expected $want), $bad non-standard"
  exit 1
fi
