# The community edition of the proof: vendored, and built from source in CI

Date: 2026-11-29
Task: `M3-ALPO-VERIFICATION` (`IN_PROGRESS` → `DONE_STRONG`)
Commit: `2f81b94cc` (vendor). CI: workflow `alpo-verify`, run 46272433556.

**Mode.** An external machine-checked proof, built here from source. It is not a theorem of
this repository's library: the library `RiemannHypothesis` still builds no term of type
`ZetaForm`, and joining the two is `M2-UNCONDITIONAL`.

## Claim

The snapshot is `vendor/alpo/riemann-hypothesis`:
* upstream: `leanprover-community/riemann-hypothesis`, commit
  `450fa6a77a3526f227605c83aec24c1e6aa58de7`;
* tree: `69ac8c25c55bbbffdb2f05d82406054de52c5d0d`;
* licence: Apache-2.0.

It builds from source under its own pins (Lean `v4.37.0-rc1`, Mathlib `31ce06ea`, Tau Ceti
`2a9233e5`), with only Mathlib's prebuilt cache.

Its five theorems are checked by the kernel and depend only on `propext`, `Classical.choice`
and `Quot.sound`:
* `riemannHypothesis`
* `riemannZeta_eq_zero_re`
* `LFunction_ne_zero_of_half_lt_re`
* `LFunction_eq_zero_re`
* `LFunction_eq_zero_re_of_isPrimitive`

`riemannHypothesis` has type `RiemannHypothesis`, Mathlib's statement, of which this repository's
`ZetaForm` is an `abbrev` (`RiemannHypothesis/Defs.lean:77`).

## Commands and output

**Locally**, using git only:

```text
$ bash scripts/vendor_provenance.sh --remote
OK: vendor/alpo/riemann-hypothesis at HEAD is the tree 69ac8c25c55bbbffdb2f05d82406054de52c5d0d of leanprover-community/riemann-hypothesis@450fa6a7
OK: upstream commit 450fa6a7 has tree 69ac8c25c55bbbffdb2f05d82406054de52c5d0d
OK: vendor/masullo/riemann-masullo at HEAD is the tree 283060f98b7e7157dcd8a94b81752b9787f79522 of mccorvie/riemann-masullo@ef8ada3c
OK: upstream commit ef8ada3c has tree 283060f98b7e7157dcd8a94b81752b9787f79522
```

**CI, `alpo-verify` run 46272433556** on commit `2f81b94cc`, `ubuntu-latest`, 2026-11-29 14:22–15:42 UTC.
Both jobs succeeded.

Job `provenance`: the same script with `--remote`, passed.

Job `build`:
* **Caches.** Step "Mathlib's prebuilt cache only" downloaded Mathlib's official cache. Step
  "The project's prebuilt cache" was skipped.
* **The build.** `lake build` ended with `Build completed successfully (24905 jobs)`. Its log has
  3,304 `Built` lines:
  * all 803 modules under `src`: `Lib` 497, `New` 304, `Statements` and `Main`;
  * 2,501 Tau Ceti modules.
* **Nothing reused.** The build step has no `Replayed` or `Fetched` line. Every module of the
  tree and of Tau Ceti was compiled in this run.
* **No `sorry`.** `declaration uses 'sorry'` does not occur in the build output. The only match in
  the job log is the workflow's own script, which Actions echoes.
* **Warnings.** Nine, all from the unused-section-variables linter.
* **Disk.** 57 GB used of 145 GB after the build.

Step "Statements and axioms" (`vendor/alpo/tools/check.sh`):

```text
'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'riemannZeta_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'LFunction_eq_zero_re_of_isPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound]
OK: vendor/alpo/Check.lean: 5 theorems, standard axioms only
```

`python3 scripts/goal_state.py validate` passes after the board update.

## What is not proven here

* **The library.** No term of type `ZetaForm` is built in the library. The proof and the library
  use different versions of Lean and Mathlib (`M2-UNCONDITIONAL`).
* **Four of the statements.** `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
  `LFunction_eq_zero_re` and `LFunction_eq_zero_re_of_isPrimitive` have types defined in the
  tree's `src/Statements.lean`.
  * Here they are checked for axioms only.
  * That they say what their names say rests on the community's comparator against
    `Challenge.lean`, which was not run here.
  * For RH itself the type is Mathlib's, and `Check.lean` checks it.
* **Dependencies.** Mathlib is trusted through its official cache, which is standard. Tau Ceti
  was compiled here from source, but its sources were not scanned. Both are covered by
  `#print axioms`, which would list `sorryAx` or `Lean.ofReduceBool` used anywhere in the
  closure.
* **Other kernels.** The independent kernels (nanoda, lean4lean) were not run here. Lean's own
  kernel checks every declaration during the build.
* **Sutherland's verification** was of the original alpo.ge tree, not of this rewritten edition.

## Adversarial revalidation: M3-ALPO-VERIFICATION

A second pass over the claim, looking for ways it could be wrong.

1. **Is the snapshot the upstream edition?**
   * The tree hash of the committed directory equals the tree of upstream commit `450fa6a7`. It
     was compared locally and in CI.
   * That commit was fetched from GitHub, and its tree was compared again.
   * Any change to any file, or to any file mode, would change the hash.
2. **Was it really compiled, or taken from a cache?**
   * The project's cache step was skipped, and the build step reports no `Replayed` or `Fetched`
     module.
   * The number of `Built` lines for `Lib`, `New`, `Statements` and `Main` (803) equals the
     number of `.lean` files under `src` (803).
   * The build took 77 minutes.
3. **Could the kernel or `#print axioms` have been bypassed?** A static scan of `src` and
   `Challenge.lean` found:
   * no `axiom` declaration;
   * no `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `opaque`, `skipKernelTC`,
     `ofReduceBool`, `trustCompiler`, `debug.` option, `#eval`, `run_cmd` or `addDecl`;
   * `sorry` only in `Challenge.lean`, the statement file, which is not a build target (the
     default targets are `Lib`, `New` and `Main`);
   * `admit` only in prose.

   The only `set_option`s are `warning.simp.varHead`, `synthInstance.maxHeartbeats` and
   `backward.isDefEq.respectTransparency`.
4. **Is it the statement `ZetaForm` names?**
   * `example : RiemannHypothesis := riemannHypothesis` elaborated against Mathlib `31ce06ea`.
   * In `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, the definitions of `RiemannHypothesis`
     (lines 185–186) and `riemannZeta` (line 121) are textually identical at `31ce06ea` and at
     this library's pin `0df444a3`.
   * The definitions they unfold to (`hurwitzZetaEven` and below) were not compared.
5. **Is the check script sound?**
   * `check.sh` requires exactly one axiom report per `#print axioms` line (5), and every axiom
     in `{propext, Classical.choice, Quot.sound}`.
   * A missing theorem fails the count, and `sorryAx` or `Lean.ofReduceBool` fails the set.
   * A theorem that depended on no axioms would also pass. That is harmless.
6. **What the pass does not cover:** the limits listed above.

This pass was made by the same agent that set up the build. It is not an independent human
review.
