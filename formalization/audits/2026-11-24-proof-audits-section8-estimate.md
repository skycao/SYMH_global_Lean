# Proof audit: Section 8 paracontrolled estimate (#105)

One worker job (W29-J12), audited once by an independent Claude Opus 5.5 agent that did not write it (read-only). Verdict: **PASS WITH NOTES**; no finding blocks the seal. The seal commit addresses findings 4–6: the root import, the provider docstring, and gating on the current `main`. Process note from finding 1: in statement-review scratch files, spell out the types in `variable` lines. A local notation there can silently elaborate the variables to `sorry`.

---

# Audit W29-J12: §8 paracontrolled estimate (issue #105), seal decision for `paracontrolled_estimate_v1`

Auditor: independent Claude proof auditor (Opus 5.5). I did not write the audited code. I edited nothing in the repository.

**Verdict: PASS WITH NOTES.** No finding blocks the seal. Notes 4–6 are landing actions for the orchestrator.

## Objects audited

Snapshots in `scratchpad/jobs/snap-W29/s8e/`. Each is byte-identical (`cmp`) to its live copy:

| File | Lines |
|---|---|
| `LocalTheory/ParacontrolledTensors.lean` | 372 |
| `LocalTheory/ParacontrolledReconstruction.lean` | 424 |
| `LocalTheory/ParacontrolledEstimate.lean` | 779 |
| `Proofs/Section8/ParacontrolledEstimate.lean` (provider) | 82 |

The frozen anchor `Frozen/Section8/ParacontrolledEstimate.lean` (sha256 `29714b58…f11b`) is identical to `origin/main`. Its manifest entry is also unchanged.

## 1. Statement fidelity

- **Text.** I extracted the docstring and statement of all 18 reviewed declarations (#9–#25 and R2 = #27) with a script, from the docstring through the first `:= by`/`:= sorry`, and normalized whitespace. All 18 match `scan28/F/review/Reviewed.lean` exactly, docstrings included. The four wrapped docstrings differ only in whitespace.
- **Internal theorem and provider.** `Proofs.paracontrolled_estimate_internal` and the provider `Proofs.Section8.paracontrolled_estimate` match the frozen text exactly from `theorem` to `:=` up to whitespace, apart from the name. The `open`s, `variable`s and the notations `Y`, `Y₂`, `d` are the same in all three. The extra `Pt` notation is not used in the statement.
- **Expr check** (scratch file, `lake env lean`, with the lakefile's `maxSynthPendingDepth 3` and `relaxedAutoImplicit false`):
  - `type ==` and level parameters agree, frozen = internal: **true**.
  - frozen = provider: **true**. Levels are `[u_1,u_2,u_3]` in all three.
- **Reviewed statements re-elaborated against the delivered definitions:**
  - 16 of 18 are `Expr`-identical.
  - `paracontrolledContraction_apply`: the types differ only in a `Module.Finite` instance path (`Module.Finite.prod` vs `Module.IsNoetherian.finite`). The class is a Prop, so the types are defeq by proof irrelevance; `isDefEq` returns true.
  - `paracontrolled_integrable_of_pointwise_bound`: `omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in` removes two unused instance binders. The delivered statement is therefore strictly more general, and the reviewed statement is closed by it directly (checked).
- **Structure input.** `Proofs.paracontrolled_structure_internal` has exactly the type of the frozen `YangMillsGlobal.paracontrolled_structure` (`Expr` equality true).

**Finding 1 (note, review process).** The delivered `section Estimate` writes its `variable` line as `(KF K0 : OperatorKernel (NoiseSpace 𝔤 V))`, `(Q : NoiseSpace 𝔤 V →ₗ[ℝ] …)` and `(W : … → NoiseSpace 𝔤 V)`. `Reviewed.lean` writes `OperatorKernel Y` and `Y →ₗ …`. The worker's change is a necessary repair, not drift:
- I found that `variable (KF : OperatorKernel Y)`, with the local notation `Y`, silently elaborates `KF : sorry`. Lean reports no error (`#check KF` prints `KF : sorry`). This happens with and without the project options.
- As a result, the six section-Estimate statements of `Reviewed.lean` (#15, #16, #18–#20 and the internal `rawField` users) were elaborated in the review run with `KF`, `K0`, `Q` and `W` replaced by `sorry`.
- The delivered statements have the intended types (`#check` shows `KF K0 : OperatorKernel (NoiseSpace 𝔤 V)`, and so on). Once the scratch copy of the reviewed variable line spells out `NoiseSpace 𝔤 V`, all six are `Expr`-identical.

No frozen file has a `variable` line that uses `Y` (grep). For a proved theorem this failure would show up as `sorryAx` in the axiom audit. Recommendation: statement scratch files should spell out types in `variable` lines, not use local notations.

## 2. Module, lint and quarantine checks (run from `mathlib_project/`)

Checker results:
- `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json` printed `FROZEN-ANCHOR GUARD OK` (exit 0).
- `python3 scripts/lint_forbidden.py .` printed `FORBIDDEN-LINT OK (815 files)` (exit 0).
- `python3 scripts/check_lean_modules.py --files <4 files>` printed `PASS (4 Lean files)` (exit 0).

Manual checks:
- **Forbidden constructs.** A grep of the four files finds no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `extern`, `unsafe`, metaprogramming, `set_option` or `instance`.
- **Line length.** Every line is ≤ 100 Unicode characters, counted with `perl -CSD`; all four files are ≤ 1500 lines.
- **Module form.** Each file starts with `module`, uses `public import` for interface imports and plain `import` for proof-only imports, and has a `public section`. The definitions are `@[expose]`.
- **Imports.**
  - The LocalTheory files import only non-provider LocalTheory modules, SEALED §7 anchors (`sol_different_regularities_weights_v1`, `weighted_covariant_schauder_one_v1`, `weighted_covariant_schauder_two_v1`), frozen definition modules and Mathlib.
  - The provider imports three frozen definition modules plus `LocalTheory.ParacontrolledEstimate`.
  - Only the anchor imports the provider, and only the provider imports `LocalTheory.ParacontrolledEstimate` (grep).
- **Quarantine in this checkout.** Here the manifest still marks `paracontrolled_structure(_localized)_v1` as DRAFT_SORRY, because the checkout's HEAD is behind `origin/main` (#534). The guard still passes, so the new files do not depend on those anchors even transitively.
- **Direct uses.** `paracontrolled_estimate_internal`'s proof term uses no anchor or provider constant directly (`getUsedConstants`).

## 3. Assembly soundness

**Quantifier order.** This matches the frozen statement:
1. `b` is fixed first.
2. `filter_upwards` over `C₀` combines the structure theorem, R1 and the weighted-Schauder inputs.
3. `filter_upwards` over `ϰ` adds the exponents and the resonant majorant.
4. `intro χ`.
5. `T₀` is the structure theorem's `T₀` (≤ 1/128), chosen before `c, Q`.

The final constant `Cfinal = Cw·(U·C² + U·Ch)` depends only on:
- `Cw` (from `C₀, ϰ, χ`);
- `U = 1 + ∑ⱼ(‖L j‖ + Cy j)`, where `Cy j` comes from `paracontrolled_p2_temporal_le_of_regular` and depends on `Q`, the basis vector, `θ` and `r`. `ι` is finite through `FiniteDimensional.fintypeBasisIndex b`;
- `C = max Cs R` (from `η₁, c, Q` and `ϰ`);
- `Ch` (from `c, η₁, θ, α`).

`Cfinal` is fixed before `T, A₀, B, q, p', p, ρ, m, input, W` and before `i, l`. The structure constant `Cs` is uniform in `i`, as the frozen structure statement provides.

**Case split** (`Z = solNorm W`, `X = enhancedDataSize`):
- **`Z = 0 ∨ X = 0` (tested first).** `paracontrolled_raw_eq_zero_of_norm_eq_zero` shows the field vanishes a.e. on the cylinder, and `tensorNlSeminorm_eq_zero_of_ae` then gives LHS = 0.
  - *X = 0 branch:* `modSolNorm g = 0` kills every admissible `∇_l g_k` on `(0,T]`. So on the positive cylinder `D.paracontrolled i l = −coeff•Cov`, a constant and hence integrable. Its `timeRegLrENorm ≤ X² = 0`, and `schauderAeZero_of_timeReg_eq_zero` (−1 < −θ ≤ 0, r ≥ 1) gives `coeff•Cov = 0`. Contracting this with `Wsum` kills the counterterm of `f` for every value of `Wsum`.
  - This branch takes no hypothesis on `Z`. The worker's claim that it holds with `Z = ⊤` (which would make the RHS the junk `⊤·0 = 0`) is **verified**: the LHS is genuinely 0.
  - *Z = 0 branch:* every admissible `W_j` vanishes on `(0,T]`, so `Wsum = 0` genuinely and `F`-Duhamel = 0 (via `xStructure_capped_eq_zero_of_norm_eq_zero`).
- **`Z = ⊤` or `X = ⊤`** (the other factor is now ≠ 0, and the coefficient `ofReal Cfinal · ofReal T^τ` is ≠ 0 because T > 0): the RHS is genuinely ⊤.
- **Finite branch:**
  - The raw field splits exactly as `p₁ + contraction(Wsum, D.paracontrolled i l)`. This is `paracontrolled_resonant_split` with `hdg`: `g_k = 0` for k > m+1 by `makeEnhancedData_linear_cap`.
  - Every resonant `∑'` is a genuine finite sum, by `tsum_eq_sum` over the rectangle `range(2J+1) × range(J+1)` from the resonance cap.
  - `Wsum` is genuinely summable because Z < ⊤ (`xStructure_weighted_reconstruction_summable` inside the Hölder lemma). Its continuity on `(0,T]` is obtained by dividing the weighted continuous extension by the positive weight.

**The `mollifierClass` premise (`_hρ`) is unused, and that is honest.**
- `f` and the frozen constructor `makeEnhancedData` contain the same scalar `(sigmaSq ρ ε + cRho ρ ε)/4` with ε = 2^{-m}: `b := σ + cRho ρ ε` and `(if i = l then b/4 else 0) • cov`.
- `contraction(u)(Cov) = ∑ₐ Q u eₐ ⊗ eₐ` (`paracontrolledContraction_apply`), so the counterterm of `f` is exactly the contraction of the counterterm in `D.paracontrolled`.
- The estimate therefore bounds the renormalized tensor by `X²`, which contains `timeRegLrENorm` of the renormalized `D.paracontrolled`. This is the deterministic content of L10078–10092.
- The statement is not vacuous: `X` is finite only for data whose renormalized resonant product is regular. The mollifier class matters only upstream, for the stochastic finiteness of `X`.

**Other checks:**
- `tensorNlSeminorm` is a genuine ENNReal `⨆ j` over the basis of `nlNorm` of the projected field. The proof treats it by `iSup_le` and `nlNorm_add_le` per basis vector, with no use of an empty-basis special case.
- **Weighted Schauder steps:**
  - p₁ uses `weighted_covariant_schauder_one` at α = 0. The regularity shift is `sol_different_regularities_weights` at (α+2, ν) → (α′+2, α+ν−α′) with c = 1/16 (the Duhamel output vanishes for t ≤ 1/(16K²)), and the loss is `N_lo^{ν−η}·lossFactor ≤ 128^{…}·T^{(η−ν)/2−δ}`.
  - p₂ uses `weighted_covariant_schauder_two` at β = −2θ with `K^{−θ+2/r} ≤ K^{3θ}`. Its input integrability is genuine: continuity plus a finite weighted supremum (`Pt Wsum < ⊤` from R2, and a uniform bound on `para` from R1 outputs).
  - `ContinuousOn f₁` comes from R1 rows and `Wsum` continuity. Measurability for `eLpNorm` is derived from it, never assumed.
- **Time exponents.** e₁ = (λ−κ)/2 − δ ≥ 0 and τ ≤ e₂ + (1−a−4θ)/2, both from `paracontrolled_estimate_exponents`. They are absorbed with T ≤ 1.
- **Junk values.**
  - `toReal` is used only on norms already shown finite.
  - `t^{−η/2}` at t = 0 is guarded by `if t = 0`.
  - `T^…` appears only with T > 0.
  - `eLpNorm` is applied only to continuous slices.
  - `covD` of the zero block is genuinely 0.
  - No branch derives the bound from a totalized value.

**Unused hypotheses:**
- In the internal theorem, only `_hρ` (discussed above).
- `Cp`'s positivity is unused, which is harmless.
- In #16, `hstructure` is a predecessor's conclusion. This is allowed only because #16 is an internal lemma with a distinct name, and the assembly discharges it with the sealed structure theorem's internal form (F4 route).

## 4. Private helpers and definitions

| Helper | What it is |
|---|---|
| `paracontrolledContraction` | `u ↦ (v ⊗ w ↦ Q u v ⊗ w)`, as `curry (map (lift Q) id ∘ assoc⁻¹)`. Faithful. |
| `paracontrolledEstimateSource` | Definitionally the frozen `f` (rfl check in the review; the assembly's `change` re-confirms it). |
| `estimateCoefficient` | The frozen coefficient, nothing more. |
| `paracontrolledResonantFinset` | The finite rectangle. |
| `paracontrolledStructureError`, `paracontrolledResonantTensor`, `paracontrolledRawTensor` | Pure definitions, identical in text to the reviewed ones. |

The private lemmas are bounded, true and mechanical:
- `admissible_dyadic_weight`, `continuousOn_weighted_init`, `point_norm_le_of_essSup`;
- `finite_modBlock_solBlock`, `continuousOn_block_covD`, `norm_block_covD_le`;
- `weighted_pointwise_at_le`, `small_power`, `nlBlockNorm_shift_uniform`, `weighted_essSup_le_Pt`, `schauder_loss_with_scale`;
- `tensorNlSeminorm_eq_zero_of_ae`, `pointwise_projection_le`, `bounded_contraction_projection`, `absorb_estimate_times`;
- `paracontrolled_raw_eq_zero_of_W_eq_zero/_data_eq_zero`.

None is a source-facing statement in disguise, and none carries a smuggled hypothesis.

## 5. Axioms

`#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for:
- the provider and `paracontrolled_estimate_internal`;
- `paracontrolledContraction` and `paracontrolledEstimateSource`;
- all 18 reviewed theorems;
- the consumed `paracontrolled_structure_internal` and `xStructure_duhamel_regular_of_bounded`.

The frozen anchor itself still shows `sorryAx`, as expected before the seal.

## Findings

1. **Note (review process).** Reviewed.lean's `variable (KF K0 : OperatorKernel Y) … (Q : Y →ₗ …) (W : … → Y)` silently elaborates to `sorry`, so the review run checked six section-Estimate statements with `KF`, `K0`, `Q`, `W` replaced by `sorry`. The delivered `NoiseSpace 𝔤 V` spelling is the correct repair. With it, all six are `Expr`-identical to the intended reviewed text. Not a defect of J12.
2. **Note.** `paracontrolledContraction_apply` differs from the re-elaborated reviewed type only in a Prop instance proof (`Module.Finite`); the two types are defeq. Not a defect.
3. **Note.** `paracontrolled_integrable_of_pointwise_bound` omits two unused `FiniteDimensional` instance binders, so it is strictly more general. Acceptable; record it as a whitelisted deviation from the reviewed text.
4. **Landing.** `YangMillsGlobal.lean` does not yet import `Frozen.Section8.ParacontrolledEstimate`, on `origin/main` or here. Guard rule 1 requires the sealed anchor to be in the root closure, so the seal must add that import.
5. **Landing.** The provider's docstring still says "QUARANTINED while the anchor is `DRAFT_SORRY`". It should be updated at the seal, as #534 did for the structure provider.
6. **Landing / environment.**
   - This checkout's HEAD (`dbe7278`) is behind `origin/main` (`d3e042c`, #534).
   - Its `LocalTheory/ParacontrolledStructure.lean` and `ParacontrolledMap.lean` equal `origin/main`, but its frozen structure files and manifest are still in the pre-seal DRAFT state.
   - My results transfer, because the estimate anchor, its manifest entry and every LocalTheory dependency are identical to `origin/main`. The seal gate (`check_all.sh`) must still run on the combined state with `origin/main`.
7. **Note.** The `mollifierClass` premise is unused. This is honest, because the counterterm scalars in `f` and in `makeEnhancedData` are identical by construction and cancel through the contraction. It does not indicate a vacuous statement (see §3).

## Commands run

- Checks: the three `python3 scripts/…` checkers above.
- Lean: `nice -n 5 lake env lean` on scratch files under `scratchpad/jobs/audit-J12-scratch/`, one process at a time. These were the statement re-elaboration with `Expr` comparison, the binder probes, and the axioms.
- Read-only: `cmp`, `grep` and `perl` (text extraction and Unicode line lengths), and `git diff`/`git log` against `origin/main`.

The scratch files were deleted afterwards. I ran no `lake build`, `leanchecker` or `check_all.sh`.
