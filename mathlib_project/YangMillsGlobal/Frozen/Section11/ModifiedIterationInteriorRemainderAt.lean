/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `modifiedIterationInteriorRemainderAt_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTauNN
public import YangMillsGlobal.Frozen.Section11.ModifiedData
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact

/-! # modifiedIterationInteriorRemainderAt -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

open Modified

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- Positive-slice remainder bounds on each actual slab (L9228–9232, used at
L15451–15454 and L15513–15516). For each step, one almost-sure event serves
all positive relative times through the actual lifetime. -/
@[expose] def modifiedIterationInteriorRemainderAt (D : ModifiedData S ϰ a ε δ γ₀)
    (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕) (P : Measure Ω)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (Crem : ℝ) : Prop :=
  0 < Crem ∧ ∀ m, ∀ᵐ x ∂P,
    let u := D.base.path (R.runInput W m x)
    let τ := R.tauNN D W (m + 1) x
    let bound := Crem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)
    ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
      ∃ (A : C(Torus2, OneFormVal 𝔤)) (H : C(Torus2, V)),
        IsRepresentedBy ((u.state t).Aminus - u.U t) A ∧
        IsRepresentedBy ((u.state t).Hminus - u.Z t) H ∧ ‖A‖ ≤ bound ∧ ‖H‖ ≤ bound

end YangMillsGlobal

end
