# Proof audit: Section 8 X-structure (#105)

One worker job (W29-J11), audited once by an independent Claude Opus 5.5 agent that did not write it (read-only). Verdict: **PASS WITH NOTES**, with no finding blocking the seal. It proves nine reviewed internal statements of scan S28-F and the two frozen anchors `paracontrolled_structure_localized_v1` and `paracontrolled_structure_v1` as internal theorems with thin providers. Its files are `LocalTheory/ParacontrolledStructure.lean` and `LocalTheory/ParacontrolledMap.lean` (pure appends) and the two providers under `Proofs/Section8/`.

---

# Audit W29-J11 (#105, §8 X-structure): seal readiness of `paracontrolled_structure_localized_v1` and `paracontrolled_structure_v1`

Auditor: independent Claude proof auditor. I did not write the audited code, and I edited nothing in the repository.
My scratch directory (`jobs/audit-J11-scratch/`) has been deleted.

**Verdict: PASS WITH NOTES.** No finding blocks the seal. The notes are cosmetic or concern things outside this job.

## Objects audited

- The snapshots `snap-W29/s8/{ParacontrolledStructure,ParacontrolledMap,Provider-ParacontrolledStructure,Provider-ParacontrolledStructureLocalized}.lean`.
  - `cmp` shows each one is byte-identical to its live file in `mathlib_project/YangMillsGlobal/`.
- The frozen anchors `Frozen/Section8/ParacontrolledStructureLocalized.lean` and `Frozen/Section8/ParacontrolledStructure.lean`.
  - Both are `DRAFT_SORRY` in the manifest, with empty `draft_allowlist`s.
  - Both providers are registered as `implementation` in the manifest.
- The reference texts: `scan28/F/review/Reviewed.lean` and `review.md`.

## 1. Statement fidelity

- **Nine helpers.** I extracted each statement from `theorem` to `:=`, collapsed the whitespace, and compared it with `Reviewed.lean`. All nine are textually EQUAL.
  - The only differences are the worker's line wraps, in `xStructure_expand_capped` and in a docstring.
- **Elaborated types of the helpers.** I copied the nine reviewed statements verbatim into a scratch namespace under the reviewed header (same `open`s, `variable`s, `Y`/`Y₂`/`d`/`Pt` notations). An `#eval` then compared `ConstantInfo.type` and `levelParams` with the landed `YangMillsGlobal.Proofs.*` constants. All nine gave `type eq = true, levels eq = true`.
  - This includes `xStructure_far_exponent_absorption`, which sits in `ParacontrolledMap.lean` under different `open`s.
- **Auxiliary definitions.** The six definitions and abbrevs (`xStructureReconstruct`, `xStructureLinearSum`, `xStructureLowSource`, `xStructureCappedBlocks`, `XStructureAdmissiblePairs`, `xStructureSectorTerm`) are textually EQUAL to the reviewed ones.
- **Internal theorems and providers, textually.** Both internal theorems (after renaming `_internal`) and both provider theorems are textually EQUAL to the frozen statements, up to whitespace.
- **Internal theorems and providers, elaborated.** A scratch file imported the two frozen anchor modules. For each pair below, the constant types are syntactically equal (`Expr ==` returned `true`):
  - `YangMillsGlobal.paracontrolled_structure_localized` and `Proofs.Section8.paracontrolled_structure_localized`
  - `YangMillsGlobal.paracontrolled_structure` and `Proofs.Section8.paracontrolled_structure`
  - each frozen anchor and its `Proofs.*_internal` theorem
- The extra `type_of% … = … := rfl` examples failed. This was only because the two `type_of%` sides got independent universe metavariables (`u_1`/`u_2` against `u_3`/`u_4`). It is not a type difference, and the syntactic check above is the stronger one.

## 2. Form, imports and guards

- **Pure append.**
  - `git diff origin/main` (`0714afb`) shows 0 deleted lines in both LocalTheory files.
  - `ParacontrolledMap.lean` gains one `public import …Params.LambdaOf` and one theorem before `end Proofs`.
  - `ParacontrolledStructure.lean` gains public and plain imports, one sentence in the module docstring, and new declarations inserted between the last existing theorem and `end YangMillsGlobal.Proofs`.
  - No existing declaration changed.
- **Providers.** Each provider changes only its docstring, `open`s, `variable`s, notations and the one theorem `:= by exact YangMillsGlobal.Proofs.<…>_internal S`.
  - The imports are `public import YangMillsGlobal.Frozen.Section8.EnhancedData` (already there) and a plain `import YangMillsGlobal.LocalTheory.ParacontrolledStructure`.
  - They import nothing from the anchors.
- **Size and line length.**
  - File lengths are 892, 1375, 70 and 76 lines, all within the 1500 limit.
  - No line exceeds 100 Unicode characters (checked with a UTF-8 aware `grep '.\{101,\}'`). The longest lines are exactly 100: provider line 15 and the `Q (Wsum t x) …` line, which is inherited from the frozen text.
- **Forbidden constructs.** None appear (`sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `set_option`, metaprogramming keywords, `extern`, `implemented_by`, `unsafe`). The one keyword hit is the word "constant" in a pre-existing docstring.
- **Predecessors.** The predecessors used are `Section78Draft.trichotomy_two` / `trichotomy_three` / `duhamel_approximation_no_F` and `Section7Draft.covariant_schauder_one`. All are `SEALED` in the manifest.
- **Checkers.** All three were run from `mathlib_project/`:
  - `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` printed `FROZEN-ANCHOR GUARD OK` (exit 0).
    - Its `check_draft_quarantine` checks transitive imports for every project file. A pass therefore also means that no LocalTheory file reaches a `DRAFT_SORRY` anchor or a registered provider, and that only the anchors import the providers.
  - `python3 scripts/lint_forbidden.py .` printed `FORBIDDEN-LINT OK (812 files)` (exit 0).
  - `python3 scripts/check_lean_modules.py --files <the 4 files>` printed `check_lean_modules: PASS (4 Lean files, 0 comparator configurations)` (exit 0).
- **Independent elaboration.** I copied all four snapshots into scratch and ran `nice -n 5 lake env lean` on each. All four finished with exit 0 and no diagnostics. The 1375-line structure file took 14 s wall-clock.

## 3. Soundness of the two assemblies

Both proofs are kernel-checked against the frozen types, so the quantifier order cannot be wrong. I checked each point below in the code anyway.

### Localized (`paracontrolled_structure_localized_internal`)

- **Eventual sets and quantifier order.**
  - In C₀, one `filter_upwards` intersects `xStructure_comparable_pieces`, `trichotomy_two` and `xStructure_noncomparable_comparator`.
  - In ϰ, it intersects those three with `xStructure_near_exponent_absorption` and `xStructure_far_exponent_absorption`.
  - `T₀ = min (1/128) (min Tn (min Tf Tc))` is chosen after χ and before η, c and Q.
  - `C = max (3·Cn·Cpieces) (max Cforce 1 + Ccomp·Cf)` is chosen after η, c and Q and before `intro T …`.
- **Scale case split.** The split is on `d j ≤ (d k)^(1−θ′) ∨ d k ≤ (d j)^(1−θ′)`.
  - Far case: the triangle inequality, with trichotomy_two `.1 q hq` and the comparator.
  - Near case: three pieces through `xStructure_three_piece_bound`.
- **Hypotheses.** Every hypothesis is used: `hq` in both branches, `c`/`hSupp` through trichotomy_two, `hQ`, and `hη₁`/`hη₂`.

### Summed (`paracontrolled_structure_internal`)

- **Eventual sets.**
  - In C₀: the localized internal theorem, `xStructure_near_comparator`, the noncomparable comparator and `xStructure_duhamel_regular_of_bounded`.
  - In ϰ: those four, `xStructure_sector_sums` and `Ioo 0 (1/2)` (which gives θ ≥ 0 and 1 − reg₁ > 0).
- **Uniform constant.** `T₀ = min (1/128) (min Tl Tf)` is fixed before η. `C·Cs` is fixed before `intro T A₀ B q p' p j W g J`. The constant is therefore uniform in `J` and in all the data.
- **Zero norms.** `Z = 0 ∨ X = 0` goes through `xStructure_capped_eq_zero_of_norm_eq_zero`, which shows the integrand is genuinely 0 on `Ioc 0 T`:
  - Z = 0 makes each admissible `W_l` vanish (`eq_zero_on_Ioc_of_solBlockNorm_eq_zero`), so the `tsum` of zeros is 0.
  - X = 0 makes each capped `g_k` and its `covD` vanish, so the Duhamel integral of a source that is zero on `(0,t]` is 0.
  - Neither case relies on `⊤ * 0 = 0`. This holds even when the other norm is ⊤.
- **Infinite norms.** These are handled only after the zero case. Z = ⊤ uses X ≠ 0 and a nonzero coefficient, and X = ⊤ uses Z ≠ 0, so the RHS is genuinely ⊤.
- **Finite branch.**
  - `Wsum` is a genuine sum: `xStructure_weighted_reconstruction_summable` uses `Z < ⊤`, and its `Z.toReal` is guarded by `hW`.
  - `xStructure_expand_capped` gives a genuine `HasSum` of the signed sector family to the LHS integrand at every `t ∈ Ioc 0 T`.
  - Its row, linear-row and C¹ guards are discharged by `xStructure_capped_sources_regular` together with `xStructure_duhamel_regular_of_bounded`.
  - `xStructure_tsum_weighted_le` bounds the LHS by the ENNReal `tsum` of the per-pair bounds.
- **Per-pair bounds.**
  - `k ≤ J` and low pair (`d l ≤ d k^(1−θ)`): the localized theorem applied to `W l`, `g k`, `hSupp l hl`.
  - High and near: `xStructure_near_comparator`.
  - High and far: the noncomparable comparator.
  - `k > J`: the sector term is identically 0.
  - The majorant sum is bounded by `xStructure_sector_sums`, with `Cs` chosen before χ and T.
  - The capped family `fun k => if k ≤ J then g k else 0` matches `xStructureCappedBlocks g J` definitionally (`change`), and each block bound uses `ite_eq_left hk`.

### Other junk values

- `rpow` is applied only to positive bases (T > 0, 2^j > 0).
- Every `toReal` is guarded by finiteness.
- Every `covD` linearity step carries an explicit differentiability hypothesis.
- Bochner integrals are split only under explicit integrability.
- No real `iSup` is used. All suprema are ENNReal.

## 4. Private helpers

There are six private helpers: `xStructure_essSup_le`, `xStructure_sol_le_mod`, `xStructure_bounded_finset_sum`, `xStructure_duhamel_finset_sum`, `xStructure_covD_finset_sum` and `xStructure_pointwise_sub_le`.

- All six are generic analytic utilities: an essSup bound by the pointwise sup, `solBlockNorm ≤ modSolBlockNorm`, finite sums of bounded continuous functions, linearity of Duhamel and of covD over finsets, and the triangle inequality.
- Their hypotheses are standing regularity conditions only. None is a source statement in disguise, and none smuggles a proof step.
- No public helper carries a predecessor's conclusion as a hypothesis.
- Hypotheses the review called unused are now used: in `xStructure_weighted_reconstruction_summable`, `hT`/`hTmax` go to `exists_lowDyadicScale_eq_two_pow`, and `ht` is used in `xStructure_expand_capped`.

## 5. Axioms

`#print axioms` (scratch file importing both frozen anchors) gives `[propext, Classical.choice, Quot.sound]` for all of the following:

- `Proofs.Section8.paracontrolled_structure_localized`
- `Proofs.Section8.paracontrolled_structure`
- `Proofs.paracontrolled_structure_localized_internal`
- `Proofs.paracontrolled_structure_internal`
- all nine helpers

As a control, `YangMillsGlobal.paracontrolled_structure` (the anchor itself, still `by sorry`) reports `sorryAx`. This confirms that the probe can detect `sorry`.

## Findings

1. **PASS.** All nine helper statements and the six auxiliary definitions match the reviewed text. The helpers' elaborated types are syntactically identical to the reviewed restatements.
2. **PASS.** Both internal theorems and both providers have types syntactically identical (`Expr ==`) to the frozen anchors.
3. **PASS.** The changes are a pure append. Imports, module form, line and file limits, and quarantine are all correct, and all three checkers pass.
4. **PASS.** Both assemblies are sound.
   - Zero norms are handled by genuine vanishing, with no reliance on `⊤ * 0`. Infinite norms are genuine ⊤.
   - `Wsum` is a genuine `HasSum` in the finite branch.
   - The constant is uniform in `J`, and every frozen hypothesis is used.
5. **PASS.** No smuggling in the private helpers. Axioms are standard only.
6. **Note (cosmetic).** Each provider has a doubled blank line before the theorem. Provider docstring line 15 is exactly at the 100-character limit.
7. **Note (environment).** The guard and lint ran on a working tree that also contains another worker's uncommitted §5/Deterministic files. A new untracked `LocalTheory/ParacontrolledTensors.lean` also appeared during this audit; I did not audit it. The landing queue's `check_all.sh` on the combined state remains the binding gate, and it must still replay with `leanchecker`, which I did not run.
8. **Note (sealing step).** The seal itself (replacing the anchors' `by sorry` body with the provider call, setting the manifest state, adding the root import) belongs to the orchestrator. Nothing in these files blocks it.
