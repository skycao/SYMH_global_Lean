/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `weighted_dyadicDuhamel_bilinear_commutator_le_v1`.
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
import YangMillsGlobal.Proofs.Section7.WeightedDyadicDuhamelBilinearCommutator

/-!
# WeightedDyadicDuhamelBilinearCommutator

Statement of `kernel:lem-commutator-integral` in `Yang-Mills_Global.tex` L8736–8742.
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


theorem weighted_dyadicDuhamel_bilinear_commutator_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ ϰ η : ℝ, -2 < η → η ≤ 0 →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {G H : ℝ → Torus2 → NoiseSpace 𝔤 V} {j : ℕ},
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          lossFactor S C₀ ϰ T B < ⊤ →
          IsParabolicC10On (yAct S) B T G →
          ContinuousOn (Function.uncurry H) (Ioc 0 T ×ˢ univ) →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) < ⊤ →
          ∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          let M : ℝ := (2 : ℝ) ^ j
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ENNReal.ofReal (t ^ (-η / 2)) *
              ‖dyadicDuhamel (yKernel p' p) χ M (fun s y => Q (G s y) (H s y)) t x -
                Q (G t x) (dyadicDuhamel (yKernel p' p) χ M H t x)‖ₑ) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              (ENNReal.ofReal (M ^ (-4 : ℝ)) *
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                  ENNReal.ofReal (t ^ (-η / 2)) *
                    ‖derivWithin (fun s => G s x) (Ioc 0 T) t -
                      covLap (yAct S) (B t) (G t) x‖ₑ) +
                ENNReal.ofReal (M ^ (-3 : ℝ)) * ∑ i : Fin 2,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                    ENNReal.ofReal (t ^ (-η / 2)) * ‖covD (yAct S) (B t) i (G t) x‖ₑ)) *
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖H t x‖ₑ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section7.weighted_dyadicDuhamel_bilinear_commutator_le S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section7Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
