# The Riemann Hypothesis in Lean

A Lean 4 / Mathlib library around the Riemann hypothesis. It contains the precise statement,
machine-checked equivalences between its standard formulations, and a large body of
unconditional theory: the prime number theorem, zero-free regions, zero counting, Hardy's
theorem, moments of `ζ`, and the proportion of zeroes on the critical line.

**Goal.** The hypothesis itself is now proved, externally (below). The repository works on
what comes after it, in four tracks:

1. **The consequences of RH, made unconditional.**
   * About a dozen theorems of the library assume RH directly: Lindelöf's bound away from the
     critical line, the zero counts in windows, and Weil positivity. With the external proof,
     they hold.
   * The larger part is still to be proved: `ZetaForm → X` for von Koch's bound inside the
     library, the Mertens, Liouville and Redheffer bounds, and Lindelöf on the line.
   * Then the proof and the library are joined in one Lean environment (task-board row
     `M2-UNCONDITIONAL`).
2. **The unconditional classical library, for Mathlib.** Before upstreaming, check what Mathlib,
   PrimeNumberTheoremAnd and the proof's own `Lib` already have.
3. **What RH does not settle.** Simple zeroes, pair correlation, moments.
4. **Reading the proof.** Use the community edition, with its guide and index.

## Status: the hypothesis has a machine-checked proof (Alpöge, 2026-11-20)

**The proof.**
* On 20 November 2026 L. Alpöge, with Claude, published at alpo.ge a Lean proof of the Riemann
  hypothesis and of GRH for Dirichlet `L`-functions.
* Its main theorem is `theorem riemannHypothesis : RiemannHypothesis`. That is Mathlib's
  statement, which this repository calls `ZetaForm`.
* The Lean community now maintains it as
  [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis),
  under Apache 2.0. Its `main` branch is a rewriting of the original, the "readable edition":
  about 300,000 lines, against the original's 175,187 modules. It keeps the original's five
  statements.
* The community's comparator checks that it proves exactly those statements, with only
  `propext`, `Classical.choice` and `Quot.sound`, and that the Lean kernel and nanoda accept it.

**Independent verification of the original.** A. Sutherland (MIT) reported the following on
`math.mit.edu/~drew/grh`, as of 2026-11-22:
* all 175,187 modules compile, and the five theorems use only the three standard axioms;
* `leanchecker` and `lean4lean` replay every module;
* the independent kernels nanoda and con-leche accept the full export;
* two statement comparisons pass against a challenge file that imports only Mathlib;
* a sandboxed rebuild reproduces the export byte for byte.

**What this repository has checked** ([`vendor/alpo`](vendor/alpo/README.md)).

The community edition:
* The vendored edition is, byte for byte, the tree of its pinned upstream commit. This is
  checked by [`scripts/vendor_provenance.sh`](scripts/vendor_provenance.sh), in CI as well.
* CI builds it from source, using only Mathlib's prebuilt cache (workflow
  [`alpo-verify`](.github/workflows/alpo-verify.yml), run 46272433556, 2026-11-29).
  * All 803 modules of the tree and 2,501 Tau Ceti modules compile, with no `sorry`.
  * The five theorems use only `propext`, `Classical.choice` and `Quot.sound`
    ([`vendor/alpo/Check.lean`](vendor/alpo/Check.lean)).
  * Details: [`docs/goal/evidence/2026-11-29-alpo-community-vendor.md`](docs/goal/evidence/2026-11-29-alpo-community-vendor.md).

The original tree, until commit `24db32d17`:
* The analytic half of the proof was compiled in CI.
* A one-sided window bound on the smoothed prime sum was shown to imply `ZetaForm`,
  `ZetaStripForm` and `EtaForm`. Unconditionally, no such bound holds with an exponent below
  `1/2`.
* Von Koch's theorem was proved from the tree's explicit formula: `ZetaForm →
  ChebyshevBoundForm`, hence `ChebyshevBoundForm ↔ ZetaForm`. That was CI run 45132180014; row
  `M2-VON-KOCH-LIBRARY` re-proves it inside the library.
* [`docs/alpo-proof-route.md`](docs/alpo-proof-route.md) traces where that tree's content lies.
  It answers the objection that the geometric layer is vacuous: that layer is never used, and
  the content is a prime-sum inequality proved from lattice estimates.

**The library itself.** The proof is external: this repository's own library contains no term
of type `ZetaForm`, and [`scripts/audit.sh`](scripts/audit.sh) checks that none appears.
Theorems below that assume a hypothesis are still recorded as conditional.

**A second claim, kept for reference** ([`vendor/masullo`](vendor/masullo/README.md)).
* *The claim.* A. M. Masullo's *The Music of the Primes* (20 November 2026, a 940-page human
  draft) claims GRH for the Hecke L-functions of every number field, by a trace formula in the
  line of Connes.
* *What the formalization found.* The crowdsourced formalization, `mccorvie/riemann-masullo`,
  has reduced the claim to one statement. In Lean that statement is proved equivalent to GRH
  itself.
* *What is kept here.* A snapshot of the formalization. The manuscript is recorded by hash,
  not copied. Nothing here depends on it, and nothing in it is compiled.

## The statement and its equivalent forms

```lean
/-- The Riemann hypothesis (zeta form, as in Mathlib). -/
abbrev ZetaForm : Prop := RiemannHypothesis

/-- The Riemann hypothesis restricted to the critical strip. -/
def ZetaStripForm : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- The Riemann hypothesis in terms of the Dirichlet eta function. -/
def EtaForm : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → dirichletEta s = 0 → s.re = 1 / 2

theorem zeta_iff_zeta_strip : ZetaForm ↔ ZetaStripForm
theorem zeta_iff_eta : ZetaForm ↔ EtaForm
```

The eta form is elementary: `η(s) = 1 − 2⁻ˢ + 3⁻ˢ − ⋯` needs no analytic continuation, and the
bridge is `η(s) = (1 − 2^(1−s)) ζ(s)`. Further equivalent forms include:

* `EtaLimitForm`, in which only the partial sums of the alternating series appear;
* `XiForm`;
* the upper-strip, right-strip, nonvanishing, self-reflective and every-height-verified forms;
* the reciprocal, log-branch, counting, supremum and logarithmic-derivative forms;
* the de Bruijn–Newman form `∀ z, H₀ z = 0 → z.im = 0`.

They are in [`Main.lean`](RiemannHypothesis/Main.lean),
[`Symmetry.lean`](RiemannHypothesis/Symmetry.lean),
[`Alternating.lean`](RiemannHypothesis/Alternating.lean), [`Xi.lean`](RiemannHypothesis/Xi.lean),
[`Criteria.lean`](RiemannHypothesis/Criteria.lean) and
[`FourierXi.lean`](RiemannHypothesis/FourierXi.lean).

## Highlights

Every result is `sorry`-free and uses only `propext`, `Classical.choice` and `Quot.sound`.

| Result | Where |
| --- | --- |
| **Five sufficient conditions.** Square-root cancellation in `M(N)`, `det(A_n)` (Redheffer), `ψ(N) − N`, `∑ μ(n)/n` or `L(N)` each implies `ZetaForm` | [`MoebiusCriterion`](RiemannHypothesis/MoebiusCriterion.lean), [`Redheffer`](RiemannHypothesis/Redheffer.lean), [`ChebyshevCriterion`](RiemannHypothesis/ChebyshevCriterion.lean), [`MoebiusOverNCriterion`](RiemannHypothesis/MoebiusOverNCriterion.lean), [`LiouvilleCriterion`](RiemannHypothesis/LiouvilleCriterion.lean) |
| **The prime number theorem** `π(x) ∼ x/log x`, Chebyshev's bounds, and Mertens' three theorems | [`PrimeNumberTheorem`](RiemannHypothesis/PrimeNumberTheorem.lean), [`PrimeCounting`](RiemannHypothesis/PrimeCounting.lean), [`Mertens`](RiemannHypothesis/Mertens.lean) |
| **The de la Vallée Poussin zero-free region** `re s > 1 − c/log\|im s\|` | [`ZeroFreeClassical`](RiemannHypothesis/ZeroFreeClassical.lean) |
| **Zero counting.** `N(T) = (T/2π) log T + O(T)`, `∑_ρ 1/(1+γ²) < ∞`, multiplicities `O(log \|γ\|)` | [`RvMCumulative`](RiemannHypothesis/RvMCumulative.lean), [`ZeroCount`](RiemannHypothesis/ZeroCount.lean), [`ZeroSum`](RiemannHypothesis/ZeroSum.lean) |
| **Hardy's theorem.** Infinitely many zeroes on the critical line | [`CriticalLine`](RiemannHypothesis/CriticalLine.lean), [`CriticalLineOrdinates`](RiemannHypothesis/CriticalLineOrdinates.lean) |
| **Proportions.** More than `2/3` of the zeroes are simple and on the line; `67 %` on the line `ε`-free; `80 %` of the distinct zeroes are simple; at most `1/3` lie off the line | [`Zeta23Bridge`](RiemannHypothesis/Zeta23Bridge.lean), [`SixtySevenPercent`](RiemannHypothesis/SixtySevenPercent.lean), [`EightyPercentSimple`](RiemannHypothesis/EightyPercentSimple.lean), [`OffLine`](RiemannHypothesis/OffLine.lean) |
| **The Bohr–Landau density theorem.** Almost all zeroes lie within `δ` of the critical line | [`BohrLandau`](RiemannHypothesis/BohrLandau.lean) |
| **Growth and moments.** The convexity bound; `‖ζ(1/2+it)‖ ≤ 254 t^(1/4)` through the approximate functional equation; `∫₀ᵀ \|ζ(1/2+it)\|² dt = T log T + O(T)` | [`ConvexityLogFree`](RiemannHypothesis/ConvexityLogFree.lean), [`AFECriticalLineProof`](RiemannHypothesis/AFECriticalLineProof.lean), [`HardyLittlewoodMeanSquare`](RiemannHypothesis/HardyLittlewoodMeanSquare.lean) |
| **The de Bruijn–Newman bridge.** `H₀(z) = Ξ(z/2)/8`, unconditionally | [`FourierXi`](RiemannHypothesis/FourierXi.lean), [`ThetaW`](RiemannHypothesis/ThetaW.lean) |
| **Weil's explicit formula**, and `ZetaForm → 0 ≤ Re W(k)` for positive test functions | [`ExplicitFormula`](RiemannHypothesis/ExplicitFormula.lean), [`WeilPositivity`](RiemannHypothesis/WeilPositivity.lean) |
| **The argument principle on rectangles**, and Littlewood's lemma | [`RectangleArgumentPrinciple`](RiemannHypothesis/RectangleArgumentPrinciple.lean), [`Littlewood`](RiemannHypothesis/Littlewood.lean) |

Each result is explained in [`docs/results.md`](docs/results.md), which also has the full
highlights table. Every module is listed in [`docs/layout.md`](docs/layout.md). Several
proportion results are restated from the vendored [`Zeta23`](vendor/zeta23) library, with
attribution module by module. The proportion results are `liminf`/`limsup` statements with no
effective `T₀`.

## Building and checking

```bash
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get   # Mathlib's prebuilt oleans
lake build
./scripts/audit.sh
```

`scripts/audit.sh` checks the following:

* it rebuilds the project;
* no `sorry` occurs outside [`Challenge.lean`](Challenge.lean), the statement of record;
* it prints the axioms of every headline theorem;
* the pinned statements still elaborate;
* every *conditional* theorem is listed in
  [`docs/goal/conditional-theorems.txt`](docs/goal/conditional-theorems.txt) (one whose
  hypotheses mention a `Prop` stated here but not proved).

Because of the last check, the line between conditional and unconditional results is enforced
by the machine, not by docstrings.

For the vendored proof, see [`vendor/alpo/README.md`](vendor/alpo/README.md):

```bash
bash scripts/vendor_provenance.sh --remote   # each vendored snapshot is its pinned upstream tree
gh workflow run alpo-verify                  # builds the proof from source in CI, then checks axioms
```

**Do not build anything under `vendor/alpo` or `vendor/masullo` locally.** These are large
builds. Lake cannot cap its parallelism, and an unthrottled build of the original tree crashed
the machine. They are built in CI only.

## Layout

| Path | Contents |
| --- | --- |
| [`RiemannHypothesis/`](RiemannHypothesis) | the library (236 modules); see [`docs/layout.md`](docs/layout.md) |
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean) | the statement of record and its solution (the three equivalences) |
| [`vendor/zeta23`](vendor/zeta23) | the Zeta23 library: more than two thirds of the zeroes are simple and on the critical line (Apache 2.0) |
| [`vendor/alpo`](vendor/alpo) | the proof of RH and GRH for Dirichlet L-functions: the community edition (Apache 2.0), and this repository's checks of it |
| [`vendor/masullo`](vendor/masullo) | a snapshot of the Lean formalization of Masullo's GRH draft (reference only; not built) |
| [`scripts/`](scripts) | audit, conditional-theorem manifest, task-board tools |
| [`docs/goal/`](docs/goal) | the goal prompt and the task board |

## Task board

[`docs/goal/task-board.yaml`](docs/goal/task-board.yaml) is the machine-readable work queue
(194 rows, milestones M0–M4). [`docs/current-goal-state.md`](docs/current-goal-state.md) is a
summary generated from it.

```bash
python3 scripts/goal_state.py validate   # board sanity
python3 scripts/goal_state.py next       # next dependency-ready task
python3 scripts/goal_state.py render     # regenerate docs/current-goal-state.md
```

## Provenance and credits

[`formalization.yaml`](formalization.yaml) and [`NOTICE`](NOTICE) record where every imported
result comes from, under [`LICENSES/`](LICENSES). The alpo.ge archive has no licence file. It is
kept in this private repository for verification only and must not be redistributed.

This project was edited by [Aristotle](https://aristotle.harmonic.fun).

To cite Aristotle:
- Tag @Aristotle-Harmonic on GitHub PRs/issues
- Add as co-author to commits:
```
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```
