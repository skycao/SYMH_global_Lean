/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationUniformAt_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunCrossing
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTReal
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunEnergyENN
public import YangMillsGlobal.Frozen.Section11.ModifiedData
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.WithTop

/-! # modifiedIterationUniformAt -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The four conditional energy bounds on a modified run
(`prop:modified-iteration-uniform-bounds`, L14299–14310, L15305–15342).
The existence clause for each positive horizon expresses finiteness of the first crossing.
One full-measure event serves both suprema and both limits for the chosen versions.
There is no joint measurability assertion in the real horizon. -/
@[expose] def modifiedIterationUniformAt (D : ModifiedData S ϰ a ε δ γ₀)
    (k : Coefficients) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (L₀ : ℝ) (z : Split 𝔤 V) (C : ℝ → ℝ) : Prop :=
  (∀ᵐ x ∂P, Tendsto (fun m => R.t m x) atTop (𝓝 ⊤)) ∧
  (∀ t > (0 : ℝ), ∀ᵐ x ∂P, ∃ m : ℕ, 1 ≤ m ∧ t ≤ R.tReal m x) ∧
  ∀ p ≥ 1, 0 < C p ∧ ∃ (Zn : ℕ → Ω → ℝ≥0∞) (Zt : ℝ → Ω → ℝ≥0∞),
    (∀ m, AEMeasurable (R.XENN k m) P ∧ Measurable[𝓕 0] (Zn m) ∧
      Zn m =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k m x ^ p)) ∧
    (∀ t > 0, AEMeasurable (fun x => R.XENN k (R.crossing D W t x + 1) x) P ∧
      Measurable[𝓕 0] (Zt t) ∧
      Zt t =ᵐ[P] condLExp (𝓕 0) P (fun x => R.XENN k (R.crossing D W t x + 1) x ^ p)) ∧
    ∀ᵐ x ∂P,
      let B := ENNReal.ofReal (C p) *
        (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p))
      (⨆ m, Zn m x) ≤ B ∧ limsup (fun m => Zn m x) atTop ≤ ENNReal.ofReal (C p) ∧
      (⨆ t > 0, Zt t x) ≤ B ∧ limsup (fun t => Zt t x) atTop ≤ ENNReal.ofReal (C p)

end YangMillsGlobal

end
