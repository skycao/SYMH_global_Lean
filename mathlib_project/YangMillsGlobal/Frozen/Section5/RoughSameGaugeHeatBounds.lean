/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RoughSameGaugeHeatBounds_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Gauge.IsRoughAdjointOneFormAction
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.RoughDeltaBounds
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # RoughSameGaugeHeatBounds -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- L6343–6365, including the Ad-valued curvature-free case for S6. -/
@[expose] def RoughSameGaugeHeatBounds (S : YMHSetting n 𝔤 V) (κ C₀ T K C : ℝ)
    (Bs B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
    (g₀ : Torus2 → S.G) : Prop :=
  ∀ t₀ ∈ Ioc 0 T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
    let act := oneFormAct S.bracket
    let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
    let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
    let pull := fun (u : ℝ → Torus2 → OneFormVal 𝔤) t x =>
      WithLp.toLp 2 (fun i => S.matrixAdjointOperator (g t x)⁻¹ (u t x i))
    (∀ (v₀ w₀ : TestDual V) (v w : ℝ → Torus2 → V),
      IsGaugeActionHiggs S κ g₀ v₀ w₀ →
      IsCovHeatPropagation (higgsAct S) κ t₀ Bs v₀ v →
      IsCovHeatPropagation (higgsAct S) κ t₀ B w₀ w →
      RoughDeltaBounds (higgsAct S) B t₀ α p (ENNReal.ofReal C) Q z
        (fun t x => S.ρ (g t x)⁻¹ (w t x)) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal 𝔤)) (v w : ℝ → Torus2 → OneFormVal 𝔤),
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagation act κ t₀ Bs v₀ v →
      IsCovHeatPropagation act κ t₀ B w₀ w →
      RoughDeltaBounds act B t₀ α p (ENNReal.ofReal C) Q z (pull w) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal 𝔤)) (v w : ℝ → Torus2 → OneFormVal 𝔤),
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm act B t₀ ⊤ p (fun s => s ^ (α / 2)) f 0
      N (pull w - v) ≤ ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 1 * z * N v)

end YangMillsGlobal

end
