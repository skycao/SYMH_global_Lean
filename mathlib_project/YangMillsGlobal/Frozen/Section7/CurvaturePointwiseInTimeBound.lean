/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `curvature_pointwise_in_time_bound_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.LossFactor
import YangMillsGlobal.Proofs.Section7.CurvaturePointwiseInTimeBound

/-!
# Section 7 statement (lemma:curvature-pointwise-in-time-bound)

Source: `Yang-Mills_Global.tex` L8414–8432.
Approval: `formalization/RULINGS.md#A-019`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

section Background

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `lemma:curvature-pointwise-in-time-bound` (L8414–8432). For a Yang–Mills flow
`B` on `(0, T] × 𝕋²` (the `B` of `local:eq-B`, S7-5), `0 < T ≤ 1/128` (L8207, S7-6), every
`t ∈ (0, T]` and `k ≥ 0`:
`‖∇_x^{(k)} F(t)‖_{L^∞_x} ≤ C 𝓕_{T,0}(F) (1 + 𝓕_{T,(k−1)∨0}(F))^k t^{−(1+k/2)}`, `F = F_B`,
`C = C(k)` (and the setting `S`). `∇_x^{(k)}` is the sum over the ordered words of length `k`
(L2540–2546) of the componentwise adjoint covariant derivative (`twoFormDerivativeWord`), the
`L^∞_x` norm the supremum of the two-form norm (L2606), in `ℝ≥0∞`. `(k − 1) ∨ 0` is the
truncated `k - 1 : ℕ`.
Helpers: `k = 0` (with `C = 1`) is `iSup_twoFormNorm_curvature_le_inv_mul_curvNorm`
(`LocalTheory/WeightedSchauder.lean`; assembled in `Assembly7.lean`). Missing for `k ≥ 1`: the
representation `F^{12}(t) = ∫ 𝔭_B(t/2, y; t, ·) F^{12}(t/2, y) dy` (`lemma:curvature-equation`,
`(∂_t − Δ_B) F^{12} = 0`, kernel uniqueness), the kernel bound `eq:higher-order-pB-ptwise-bd`
(L4343) for every `k` with base point `t/2` (only `k ≤ 2` exist,
`Heat/HigherCovariantKernelGradients.lean`, `Heat/HigherCurvatureKernelGradients.lean`),
the base-point transfer `𝓕_{[t/2,t],k−1} ≤ 𝓕_{T,k−1}` (L4462), and the Gaussian integral. -/
theorem curvature_pointwise_in_time_bound (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → t ∈ Ioc (0 : ℝ) T →
      ((covariantDerivativeWords k).map fun w =>
          ⨆ x : Torus2, ENNReal.ofReal
            (twoFormNorm (twoFormDerivativeWord S B (fun s => curvature S (B s)) w t x))).sum ≤
        ENNReal.ofReal C * curvNorm S B (fun s => curvature S (B s)) 0 T 0 *
          (1 + curvNorm S B (fun s => curvature S (B s)) 0 T (k - 1)) ^ k *
          ENNReal.ofReal (t ^ (-(1 + (k : ℝ) / 2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.curvature_pointwise_in_time_bound S k
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Background

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
