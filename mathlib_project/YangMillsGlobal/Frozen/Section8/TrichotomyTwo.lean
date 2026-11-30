/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `trichotomy_two_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.IsYRepRelated
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
import YangMillsGlobal.Proofs.Section8.TrichotomyTwo

/-!
# TrichotomyTwo

Statement of `local:eq-trichotomy-e2` in `Yang-Mills_Global.tex` L10134-10137.
Approval in `formalization/RULINGS.md#A-020`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section78Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trichotomy_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ η₁ : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η₁ → η₁ ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
        ∃ C : ℝ,
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j l k : ℕ}
            {W g : ℝ → Torus2 → NoiseSpace 𝔤 V},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - thetaOf ϰ) →
            ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
              (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            ∀ i : Fin 2,
              (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η₁ / 2)) *
                    ‖dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
                      (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x‖ₑ) ≤
                  ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 : ℝ) / 2 - lambdaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                    modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                    solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η₁ ((2 : ℝ) ^ l) W) ∧
              (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η₁ / 2)) *
                    ‖dyadicDuhamel (yKernel p' p) χ ((2 : ℝ) ^ j)
                      (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x‖ₑ) ≤
                  ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 : ℝ) / 2 - lambdaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                    modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                    solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η₁ ((2 : ℝ) ^ l) W) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section8.trichotomy_two S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section78Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
