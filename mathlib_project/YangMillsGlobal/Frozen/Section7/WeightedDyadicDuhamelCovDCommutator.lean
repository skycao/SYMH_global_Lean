/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `weighted_dyadicDuhamel_covD_commutator_le_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
import YangMillsGlobal.Proofs.Section7.WeightedDyadicDuhamelCovDCommutator

/-!
# WeightedDyadicDuhamelCovDCommutator

Statement of `kernel:lem-commutator-derivative` in `Yang-Mills_Global.tex` L8793–8798.
Approved in `formalization/RULINGS.md#A-025`; interpretation `formalization/RULINGS.md#R-040`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section7Draft

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem weighted_dyadicDuhamel_covD_commutator_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ in atTop, ∀ ϰ : ℝ, 0 ≤ roughDataWeightOf ϰ → roughDataWeightOf ϰ ≤ 1 →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
          {G : ℝ → Torus2 → E} {j : ℕ} (i : Fin 2),
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          IsParabolicC10On act B T G →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖covD act (B t) i (G t) x‖ₑ) < ⊤ →
          let M : ℝ := (2 : ℝ) ^ j
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖covD act (B t) i (dyadicDuhamel p χ M G t) x -
              dyadicDuhamel p χ M (fun s => covD act (B s) i (G s)) t x‖ₑ) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2)) *
              ENNReal.ofReal (M ^ (-(2 - roughDataWeightOf ϰ))) *
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_covD_commutator_le
      S act hLie hSkew
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
