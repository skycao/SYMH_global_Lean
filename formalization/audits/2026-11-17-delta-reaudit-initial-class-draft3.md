# Delta re-audit: candidate `InitialClass`, draft 2 → draft 3

Date: 2026-11-17. Role: independent statement auditor (read-only; not the author). Model: Opus 5.5.
Baseline: `formalization/audits/2026-11-16-preapproval-initial-class.md` (draft 2 PASS, EXCESS 0).

**Verdict: PASS.** Draft 3 differs from draft 2 only by the two requested cosmetic edits in
`covHolderNormOf`; all downstream definitions are definitionally equal (`rfl`) to their draft-2
versions; the uniqueness theorem is byte-identical; EXCESS stays 0.

## (a) Byte diff and hashes

`shasum -a 256`:
- draft 2 (`/Users/skycao/.claude/jobs/b5dd0604/tmp/draft2.lean.txt`):
  `89aba04074a3b7b34443c40e2389402a48dfe932be0073f70054624267b72b5d` (matches expected)
- draft 3 (`formalization/candidates/InitialClass.lean.txt`):
  `8e4271fb0c2014cdc0f239f66c0f36d418ef53f648aa1ca56290f4b9b6c15461` (matches expected)

`diff draft2 draft3` (exit 1, single hunk):
```
66,67c66,67
< noncomputable def covHolderNormOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
<     (D : ℝ → Fin 2 → (Torus2 → F) → Torus2 → F) (α T : ℝ) (v : ℝ → Torus2 → F) : ℝ≥0∞ :=
---
> noncomputable def covHolderNormOf {E : Type*} [NormedAddCommGroup E]
>     (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (α T : ℝ) (v : ℝ → Torus2 → E) : ℝ≥0∞ :=
```
Exactly the rename `F` → `E` (all four occurrences in the signature) and removal of
`[NormedSpace ℝ F]`. The body (L68–70) references no type variable by name and is untouched. No
docstring, import, or other declaration changed. `E` does not clash with section variables
(`n 𝔤 V`).

## (b) Elaboration against the project

Scratch copy `Draft3.lean` in a `mktemp -d` directory;
`nice -n 5 lake env lean Draft3.lean` → exit 0, sole output:
`Draft3.lean:108:8: warning: declaration uses 'sorry'` (the registered draft body of
`isInitialClassFlow_unique`). No other warnings or errors.

## (c) Meaning unchanged

Scratch file `Compare.lean` (module form, same six `public import`s) defining the full draft-2
declaration set in `YangMillsGlobal.D2` (with the draft-2 `covHolderNormOf {F} … [NormedSpace ℝ F]`)
and the draft-3 set in `YangMillsGlobal.D3`. `nice -n 5 lake env lean Compare.lean` → exit 0; only
two `unusedSectionVars` linter warnings on scratch comparison theorems. All of these close:

- `D2.covHolderNormOf D α T v = D3.covHolderNormOf D α T v := rfl`, for all
  `E` with `[NormedAddCommGroup E] [NormedSpace ℝ E]` and all `D α T v`.
- `D2.covHolderNorm act κ α T B v₀ = D3.covHolderNorm act κ α T B v₀ := rfl`.
- `D2.covHolderNormCurv S act κ α T B u₀ = D3.covHolderNormCurv S act κ α T B u₀ := rfl`.
- `D2.IsInitialClassFlow S κ T A₀ B = D3.IsInitialClassFlow S κ T A₀ B := rfl`.
- `D2.InitialClass S κ T A₀ Φ₀ = D3.InitialClass S κ T A₀ Φ₀ := rfl`.
- Syntactic check: `D3.covHolderNorm … = ⨅ v (_ : IsCovHeatPropagation …), D2.covHolderNormOf … v`
  by `unfold` + `simp only [← cmp_covHolderNormOf]`.

`#print` inspection: `D2.covHolderNormOf` and `D3.covHolderNormOf` have identical bodies; the only
difference in the elaborated term is the extra (unused) `[NormedSpace ℝ F]` lambda binder.
`D2/D3.covHolderNorm` and `D2/D3.covHolderNormCurv` have identical signatures (binders, instance
arguments, universe parameters) and bodies that differ only in the constant
`D2.covHolderNormOf` vs `D3.covHolderNormOf` (and `D2/D3.covDOneForm`). In draft 3 the call sites
simply no longer pass a `NormedSpace` instance. `#print axioms` on the comparison theorems:
`[propext, Classical.choice, Quot.sound]` only.

## (d) Other conclusions of the 2026-11-16 audit

- `isInitialClassFlow_unique` (L103–113) is byte-identical (outside the diff hunk); its binders,
  hypotheses and conclusion are unchanged.
- Signatures of all source-facing declarations (`IsYMFlowFrom`, `IsInitialClassFlow`,
  `covDOneForm`, `covHolderNorm`, `covHolderNormCurv`, `InitialClass`) are unchanged. The only
  signature change is in the helper `covHolderNormOf`, and it removes an instance argument; it adds
  no hypothesis. Bins unchanged: EXCESS 0.
- The nontriviality / degeneracy probes recorded for `covHolderNormOf` carry over, since the new
  constant is `rfl`-equal to the old one wherever the old one was defined, and is defined on a
  strictly larger class of `E`.
- No repository Lean module references `covHolderNormOf` (grep of `mathlib_project/YangMillsGlobal`
  is empty), so there are no consumers to re-check.

## Housekeeping

Scratch Lean files `Draft3.lean` and `Compare.lean` deleted after the run; this report is left in
the scratch directory for the orchestrator to copy. Nothing in the repository was edited.
