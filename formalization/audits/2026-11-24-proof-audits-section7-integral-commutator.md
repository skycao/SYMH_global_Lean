# Proof audits: §7 integral Duhamel commutator, internal steps and provider (#105)

Seven worker jobs (W25-A to W25-G) prove `kernel:lem-commutator-integral` (TeX L8736–8772, A-025, R-040) and the derivative-commutator provider. Each job had one independent Claude Opus 5.5 audit by an agent that did not write it; auditors were read-only and compiled only probes or snapshots. All seven verdicts are PASS or PASS WITH NOTES, with no proof fixes needed.

| Job | Content | File | Verdict |
|---|---|---|---|
| W25-A | export pass; derivative-commutator provider (sealed in #516) | `LocalTheory/DuhamelCommutator.lean`, `Proofs/Section7/WeightedDyadicDuhamelCovDCommutator.lean` | PASS WITH NOTES |
| W25-B | C2b a priori bound | `LocalTheory/FrozenCutoffDuhamel.lean` | PASS WITH NOTES |
| W25-C | public smooth slab approximation | `Heat/SlabSmoothApproximation.lean` | PASS WITH NOTES |
| W25-D | C1 finite-regularity Duhamel representation | `YMFlow/RoughBackgroundScalarDuhamel.lean` | PASS |
| W25-E | C2 frozen-cutoff value and gradient bounds | `LocalTheory/FrozenCutoffDuhamel.lean` | PASS WITH NOTES |
| W25-F | C3 integral identity and trace | `LocalTheory/DuhamelBilinearCommutator.lean` | PASS WITH NOTES |
| W25-G | generic core and provider | `LocalTheory/DuhamelBilinearCommutator.lean`, `Proofs/Section7/WeightedDyadicDuhamelBilinearCommutator.lean` | PASS WITH NOTES |

## Audit W25-A: `LocalTheory/DuhamelCommutator.lean` export pass and the C5 provider (#105)

Auditor: independent Claude Opus 5.5 subagent (not the author; read-only). Date 2026-11-24.

**Verdict: PASS WITH NOTES.**

a. Diff hygiene (+45/−14): six helpers made public with "Internal (TeX …)" docstrings, one
   import, the majorant generalization. No pre-existing public statement changed
   (`exists_weighted_dyadicDuhamel_covD_commutator_le` untouched). `dyadicDuhamel_eq_iterated_integral`
   keeps its exact statement (probe restating the HEAD statement closes); its proof is now a
   one-line corollary of the new theorem. The majorant theorem is a true, non-vacuous
   generalization (probe: `g = s^(-1/2)` is admissible and unbounded). The added
   `public import YangMillsGlobal.Heat.CovariantRegularity` is needed by the public statement of
   `cutoff_heat_integral_gradient`, creates no cycle, and has no DRAFT_SORRY anchor or provider in
   its closure. No name collisions: PASS.
b. Provider exact type: the `Candidates.lean` type restated as an `example` is closed by
   `YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_covD_commutator_le S act hLie hSkew`: PASS.
c. A7 case analysis: `0 ≤ C₀` from `filter_upwards`; for `sup‖G‖ₑ = 0` both blocks vanish genuinely
   (integrand zero on `Ioo 0 t ×ˢ univ ⊆ Ioc 0 T × 𝕋²`, `covD` of zero is zero), not through a
   junk value; the `⊤` cases use `C > 0`, `Λ ≥ 1`, positive rpow factors; the finite case applies
   the landed theorem: PASS.
d. No forbidden constructs; module form; 1322 and 106 lines: PASS.
e. Plain `lake env lean` of both files exit 0 with no output; `#print axioms` for the provider
   and all new or newly public theorems: `[propext, Classical.choice, Quot.sound]`: PASS. The
   provider's closure contains `YMFlow/RoughBackgroundScalarDuhamel`, which another worker was
   editing during the audit; the landing gate re-verifies.
f. Notes: N1 `hg₀` is redundant given `hGg` (as the old `hU`); N2 the majorant asks
   `IntegrableOn g (Ioc 0 T)`, slightly more than used; N3 the provider imports
   `LocalTheory.WeightedSchauder` only for `one_le_lossFactor`. Cosmetic.

## Audit W25-B: C2b a priori bound in `LocalTheory/FrozenCutoffDuhamel.lean` (#105)

Auditor: independent Claude Opus 5.5 subagent (not the author; read-only), on the delivered snapshot
(432 lines, sha256 f981037b90e2dae5ee36fa741f0b09538d70ea2d4c886555a3a11faa66b9bbf9). Date 2026-11-24.

**Verdict: PASS WITH NOTES.**
1. Statement identical to Reviewed.lean L187–197 (diff empty): PASS.
2. True and non-vacuous (witness B = 0, act = 0, G = e^{-t} cos x₁); K = √(2e(E(T)+c)/m + (8πW)²)
   depends only on the data. Only `η ≤ 0` is used; spatial smoothness from `IsYMFlowOn`: PASS.
3. Backward energy estimate (integration by parts via `integral_inner_covD_eq_neg_of_skew`,
   monotone e^r(E(r)+δ)), oscillation and averaging bound, all five private helpers true and
   correctly used; no junk-value use (`derivWithin` only at interior points or via continuity): PASS.
4. Import closure of 29 modules; no `DuhamelCommutator`, `RoughBackgroundScalarDuhamel`, DRAFT_SORRY
   anchor or provider: PASS.
5. No forbidden constructs; module form; no line over 100 codepoints: PASS.
6. Snapshot compiles with no output; `#print axioms`: `[propext, Classical.choice, Quot.sound]`;
   a deliberate error in a copy is rejected (proofs really checked): PASS.
Notes: N1 `hη : −2 < η` unused (reviewed text, kept); N2 the docstring's sup-bound sketch differs
slightly from the squared-norm averaging used.

## Audit W25-C: `Heat/SlabSmoothApproximation.lean` (#105)

Auditor: independent Claude Opus 5.5 subagent (not the author; read-only). Date 2026-11-24.

**Verdict: PASS WITH NOTES.**

1. Statement of `exists_smooth_lift_uniform_approx_on_slab` identical to the private original in
   `Stochastic/SlabTestDensity.lean` (only `private` differs; proof body identical too): PASS.
2. `exists_smooth_lift_uniform_approx_on_Icc_slab`: genuine generalization, clamping by
   `projIcc a σ haσ` in time is continuous and the identity on `Icc a σ`: PASS. Note (optional):
   `haσ` could be dropped by treating the empty case separately.
3. Import hygiene: project closure is `Frozen.Setting.{Torus2, TorusPartial, TorusProj}`,
   `YMFlow.TorusCalculus`; no `Stochastic` module; stays upstream of `SlabTestDensity`: PASS.
4. Module form, 120 lines, no line over 100 codepoints, no forbidden constructs
   (`lint_forbidden.py` OK, `check_lean_modules.py --files` PASS): PASS.
5. `nice -n 5 lake env lean` exit 0 with no output; a probe importing both this module and
   `Stochastic.SlabTestDensity` compiles (no name clash); `#print axioms` for both theorems:
   `[propext, Classical.choice, Quot.sound]`: PASS.
6. No soundness red flags (`choose` only inside the proof; all hypotheses used; the subalgebra
   separates points; final `N·η ≤ ε` bound correct).

## Audit W25-D: C1 finite-regularity Duhamel representation in `YMFlow/RoughBackgroundScalarDuhamel.lean` (#105)

Auditor: independent Claude Opus 5.5 subagent (not the author; read-only). Date 2026-11-24.

**Verdict: PASS.**
1. Diff +34/−0; no existing declaration changed; statement identical to Reviewed.lean L168–179
   with `E₃ → E`; namespace `YangMillsGlobal`: PASS.
2. Standard positive-time variation-of-constants identity on `[a, b] ⊂ (0, T]`; consistent,
   non-vacuous hypotheses; the time integral is a genuine integral (`intervalIntegral_comp_comm`
   via `ContinuousMap.evalCLM` on an interval-integrable continuous-map integrand): PASS.
3. Correct use of `scalarDuhamel_forcing_path_on_Icc` and `scalarDuhamel_positive_window`, the
   `A := v − G s` pattern, and `integral_congr_Ioo_of_le`: PASS.
4. No forbidden constructs; 1093 lines: PASS.
5. Plain `lake env lean` exit 0 with no output; exact-type `example` closes; `#print axioms`:
   `[propext, Classical.choice, Quot.sound]`: PASS.

## Audit W25-E: C2 frozen-cutoff value and gradient bounds in `LocalTheory/FrozenCutoffDuhamel.lean` (#105)

Auditor: independent Claude Opus 5.5 subagent (not the author; read-only), on the delivered snapshot
(680 lines, sha256 2fe60f7f9e1b92765ecf2b18f5971618063cb59c3e570a04d1244b4551c502d3). Date 2026-11-24.

**Verdict: PASS WITH NOTES.**
1. Only additions relative to the audited W25-B version (header imports and the block after L438);
   statement identical to Reviewed.lean L204–226; exact-type check elaborates: PASS.
2. `C = 8·C₀·(1+2‖act‖)` is fixed before `χ` (uniform over `dyadicCutoffClass`: `χ ∈ [0,1]`,
   support in `[1/16,16]`); value bound with constant 1 via kernel contraction and
   `integral_chi_lag_le_min`; gradient bound via `cutoff_heat_integral_gradient` (w = 1 and 0),
   `ofReal_sqrt_weightedCurvature01L2Sq_le_curvNorm`; `T ≤ 1/128` used for the lag; exact
   vanishing; differentiability by dominated differentiation. `ψ` is a genuine integral
   (integrability proved), not a junk value: PASS.
3. Both private differentiability helpers use `hasFDerivAt_integral_of_dominated_of_fderiv_le` with
   all side conditions proved; direct differentiation on `(0, r)` is legitimate (`0 ≤ a` admitted,
   integrable majorant from `weighted_cutoff_gradient_integral`): PASS.
4. Import closure of 248 project modules; no `Frozen/Main`, `Proofs/Main`, `Section8`, DRAFT_SORRY
   anchor or provider: PASS.
5. No forbidden constructs; module form; longest line 97 codepoints: PASS.
6. Snapshot compiles with no output; `#print axioms` for both public theorems:
   `[propext, Classical.choice, Quot.sound]`: PASS.
Note: the reviewed docstring says "Differentiate on positive source truncations, then take the
limit", but the proof differentiates directly on `(0, r)` (documentation only).

## Audit W25-F: C3 integral identity and trace (#105)

Auditor: independent Claude Opus 5.5 subagent (read-only), on snapshot snap-F (DuhamelBilinearCommutator.lean 969 lines; FrozenCutoffDuhamel.lean 681 lines). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Statement identical to Reviewed.lean minus comments; FrozenCutoffDuhamel change is only private→public of parabolic_word_slice_contDiff_one. (2) No junk values: φ, ψ genuine integrals, derivWithin only at interior points, trace bound CR r^{η/2+1}/(η/2+1) uniform in x; hV drives the dominated convergence near s = 0; smooth cutoff forcings F_k vanish below a_k → 0. (3) Route: Icc-slab smooth approximation, C1 twice (act₂ for ψ, act₃ for Q(G,u)), hasDerivAt_bilin_heat with hQ, kernel contraction. (4) Closure 250 modules, no DRAFT_SORRY anchor/provider. (5) No forbidden constructs, ≤100 codepoints. (6) Compiles clean; exact-type example; axioms [propext, Classical.choice, Quot.sound]. Notes: N1 depends on the other uncommitted #105 steps (land together); N3 trace proved from the R majorant alone.

## Audit W25-G: integral commutator core and provider (#105)

Auditor: independent Claude Opus 5.5 subagent (read-only), on snapshot snap-G (DuhamelBilinearCommutator.lean 1286 lines; provider 105 lines). 2026-11-24.

**Verdict: PASS WITH NOTES.** (1) Core statement = AdapterCheck generic_core with exactly the three specified weighting rewrites; C = J·(‖Q‖+1)·(16+2D) fixed before the data; provider text byte-identical to the frozen anchor; provider does not import the anchor; prior lines unchanged. (2) Case splits genuine (sup H = 0 gives zero blocks via the frozen integral; ⊤ cases with positive factors); toReal only after finiteness; rpow only at s > 0; blocks identified via the integrable-majorant iterated integral; C2b, C3, C2 used as intended; window estimate gives M⁻⁴, M⁻³; 1 + 𝓕₀ ≤ Λ with 0 ≤ C₀. (3) Adapter: yAct_bracket_and_skew, yAct_bilin_of_equivariant, isCovHeatKernel_yKernel; curvature-free kernel on both sides. (4) Closures 251/308 modules, no DRAFT_SORRY anchor or provider; the provider is imported only by its anchor. (5) Lints and guard OK; ≤100 codepoints. (6) Both files compile clean; exact-type examples close; axioms [propext, Classical.choice, Quot.sound]. Notes: leanchecker per module still due; lands together with the other #105 steps; C independent of χ (stronger than required).

