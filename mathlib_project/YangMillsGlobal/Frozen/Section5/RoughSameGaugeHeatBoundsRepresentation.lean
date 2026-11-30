/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RoughSameGaugeHeatBoundsRepresentation_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.RoughDeltaBounds
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm
public import YangMillsGlobal.Frozen.Setting.ComponentSetting

/-! # RoughSameGaugeHeatBoundsRepresentation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

/-- The curvature-free bounds on `W` and the curved bound on `W`-valued one-forms
in the construction gauge on every positive prefix (TeX L6343–6365). -/
@[expose] def RoughSameGaugeHeatBoundsRepresentation (κ C₀ T K C : ℝ)
    (Bs B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
    (g₀ : Torus2 → S.G) : Prop :=
  let S' := S.withRepresentation ρW hρW dρW hExp
  let S₂ := componentSetting S'
  ∀ t₀ ∈ Ioc 0 T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
    let act := higgsAct S'
    let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
    let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
    (∀ (v₀ w₀ : TestDual W) (v w : ℝ → Torus2 → W),
      IsGaugeActionHiggs S' κ g₀ v₀ w₀ →
      IsCovHeatPropagation act κ t₀ Bs v₀ v →
      IsCovHeatPropagation act κ t₀ B w₀ w →
      RoughDeltaBounds act B t₀ α p (ENNReal.ofReal C) Q z
        (fun t x => S'.ρ (g t x)⁻¹ (w t x)) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal W)) (v w : ℝ → Torus2 → OneFormVal W),
      IsGaugeActionHiggs S₂ κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S' act κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S' act κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct act) B t₀ ⊤ p
        (fun s => s ^ (α / 2)) f 0
      let pull := fun t x => S₂.ρ (g t x)⁻¹ (w t x)
      N (pull - v) ≤ ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 1 * z * N v)

end YangMillsGlobal

end
