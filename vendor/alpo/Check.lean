/-
Checks the community proof vendored in `vendor/alpo/riemann-hypothesis` (see `README.md`).

Compiled by `vendor/alpo/tools/check.sh` after that tree is built, in CI only
(`.github/workflows/alpo-verify.yml`, job `build`). The script fails unless every
`#print axioms` line below reports a subset of `propext`, `Classical.choice` and `Quot.sound`.

The first `example` is the link to this repository: `RiemannHypothesis` is Mathlib's statement,
and this repository's `ZetaForm` is an `abbrev` for it (`RiemannHypothesis/Defs.lean`). The two
cannot meet in one file yet, because the tree and this repository's library use different
versions of Lean and Mathlib; task-board row `M2-UNCONDITIONAL` is about that.
-/
import Main

example : RiemannHypothesis := riemannHypothesis

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive
