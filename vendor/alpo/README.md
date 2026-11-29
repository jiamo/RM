# `vendor/alpo`: the proof of RH and GRH for Dirichlet L-functions (community edition)

**Status (2026-11-29).**
* `riemann-hypothesis/` is a snapshot of `leanprover-community/riemann-hypothesis`, the Lean
  community's maintained edition of Levent Alpöge's proof (with Claude), under the Apache License
  2.0.
* It replaces the original alpo.ge tree that this directory held until commit `24db32d17`.
* Nothing in this repository's library depends on it yet. The tree and the library use
  different versions of Lean and Mathlib; task-board row `M2-UNCONDITIONAL` is about joining
  them.
* It is built from source in CI only, never locally: workflow `alpo-verify`, see "How to verify".

## What is here

| Path | Contents |
|---|---|
| [`riemann-hypothesis/`](riemann-hypothesis) | `github.com/leanprover-community/riemann-hypothesis`, branch `main`, commit `450fa6a77a3526f227605c83aec24c1e6aa58de7` (2026-11-29 13:53 UTC), tree `69ac8c25c55bbbffdb2f05d82406054de52c5d0d`. Copied unmodified: the tracked files only, without `.git` |
| [`Check.lean`](Check.lean) | `example : RiemannHypothesis := riemannHypothesis`, and `#print axioms` for the five theorems |
| [`tools/check.sh`](tools/check.sh) | compiles `Check.lean` against the built tree and fails unless every axiom reported is `propext`, `Classical.choice` or `Quot.sound` (CI only) |

The pin is also recorded in [`scripts/vendor_provenance.sh`](../../scripts/vendor_provenance.sh),
which checks it.

## What the edition is

**What its README and NOTICE say.**
* The `main` branch is a copy of the readable edition (`grh/`) of `github.com/lsernau/grh-lean`
  at commit `72fead10`.
* The NOTICE reads: "This product is a rewriting of Levent Alpöge's Lean proof … Copyright 2026
  Anthropic, PBC".
* `src/Statements.lean` and the names and types of the five theorems in `src/Main.lean` are
  taken from the original unchanged.
* The community's own progress on cleaning up the original is on its branch `alpoge`. The
  original, as published on 2026-11-20, is on its branch `original`.

**Size and layout.**
* About 300,000 lines of code, in two folders:
  * `src/Lib` has 495 files of background results that Mathlib lacks;
  * `src/New` has 306 files with the steps of the argument.
* Start with `GUIDE.md`; `INDEX.md` lists the results.
* The original had 175,187 modules and about 15 million lines.

**Pins.** Lean `v4.37.0-rc1`, Mathlib `31ce06ea`, and Tau Ceti `2a9233e5`.

**Theorems.**
* `src/Main.lean` proves:
  * `riemannHypothesis`, Mathlib's statement;
  * `riemannZeta_eq_zero_re`;
  * `LFunction_ne_zero_of_half_lt_re`;
  * `LFunction_eq_zero_re`;
  * `LFunction_eq_zero_re_of_isPrimitive`.
* The community's comparator checks that `Main.lean` proves exactly the statements of
  `Challenge.lean`, that it uses only the three standard axioms, and that the Lean kernel and
  nanoda accept it. That is a report from its README, not checked here.

**The verified object changed.** The independent verification by A. Sutherland (MIT, reported
2026-11-22) was of the **original** tree, not of this rewritten edition. What this edition rests
on is the community's CI and this repository's build in `alpo-verify`.

## Licence

* **The edition.** Apache License 2.0
  ([`riemann-hypothesis/LICENSE`](riemann-hypothesis/LICENSE),
  [`NOTICE`](riemann-hypothesis/NOTICE), [`ATTRIBUTION.md`](riemann-hypothesis/ATTRIBUTION.md)).
* **The original.** It belongs to its author and was published without a licence, so it is no
  longer kept at `HEAD`.
  * The archive: `alpo.ge/lean.tar.gz.part01–14`, joined SHA-256 `9631b4f0…`, 239,275,554
    bytes.
  * The announcement: `alpo.ge/remark.pdf`, SHA-256 `3fc97784…`.
  * The 55-page exposition, *Dirichlet L-functions and the critical line*: SHA-256 `419e24a4…`.
  * All three are in this repository's history at commit `24db32d17`, and the original tree is
    also on the community repository's branch `original`.

## How to verify

```bash
bash scripts/vendor_provenance.sh --remote   # the snapshot is the pinned upstream tree (seconds)
gh workflow run alpo-verify                  # build from source in CI, then Check.lean
```

**Job `build` of `alpo-verify`.**
* It uses only Mathlib's prebuilt cache and compiles the tree and the Tau Ceti modules it
  imports.
* The project's own cache is not used, because its `CACHE.md` says that cache "does not verify
  anything".
* The job fails if the build log contains a `sorry`, or if `Check.lean` reports an axiom other
  than the three standard ones.
* The input `use_cache` switches to the project's cache, which runs the tree's own scripts. That
  is a quick check of the wiring, not a verification.

**Rules.**
* Do not build the tree locally. The original crashed the maintainer's machine with an
  unthrottled build, and this one is still a large build.
* Do not run its scripts. Its `AGENTS.md` and `prompts` address the community's contributors,
  not this repository (see this repository's `AGENTS.md`).

## History: the original tree (2026-11-20 to 2026-11-29)

Until commit `24db32d17`, this directory held the original alpo.ge tree, byte-identical to the
published archive. The work done on it remains in the history.

**Provenance and static scan.** Both passed, locally and in CI:
* `tools/provenance.sh` and `tools/scan.sh`;
* no `axiom`, `sorry`, `native_decide`, `unsafe` or `opaque` found.

**The analytic half, compiled in CI** (`tools/analytic.sh`, workflow `alpo-verify`, job
`analytic`). This was 118 tree modules that import only Mathlib, plus two bridges:
* `AnalyticBridge.lean`: a one-sided window bound for the smoothed prime sum implies `ZetaForm`,
  `ZetaStripForm` and `EtaForm`. Unconditionally, no such bound holds with an exponent below
  `1/2`.
* `VonKoch.lean`: `ZetaForm → ChebyshevBoundForm`, hence `ChebyshevBoundForm ↔ ZetaForm`.
  * Commit `9aecf137f`, CI run 45132180014, task-board row `M2-VON-KOCH`.
  * Evidence: `docs/goal/evidence/2026-11-23-m2-von-koch.md`.
  * Row `M2-VON-KOCH-LIBRARY` re-proves it inside the library, without any vendored tree.

**A trace of where the proof's content lies.** `docs/alpo-proof-route.md`. Its paths refer to
the original tree.

**The independent verification**, as reported by A. Sutherland (MIT,
`math.mit.edu/~drew/grh`, as of 2026-11-22):
* all 175,187 modules compile;
* the five theorems use only the three standard axioms;
* `leanchecker` and `lean4lean` replay every module;
* nanoda and con-leche accept the full export;
* two statement comparisons pass;
* a sandboxed rebuild reproduces the export byte for byte.

**Not done here.** The full build of the original (240–360 core-hours).
