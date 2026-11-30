/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `globalCovHolderNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

/-!
# The global covariant Hölder norm ‖·‖_{𝒞^α_{A}} (frozen)

Source: `Yang-Mills_Global.tex` L13370–13372 (`defn:covariant_Holder_global`); R-022 (10),
R-023 (1), (2), R-030 (2), (6). Approval: `formalization/RULINGS.md#A-015`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The global covariant Hölder norm ‖v₀‖_{𝒞^α_{A}} of an E-valued distribution v₀
(`defn:covariant_Holder_global`, L13370–13372): as `globalCovHolderNormCurv`, with the frozen
`covHolderNorm` (propagation by e^{sΔ_A}). For Higgs fields the theorems take
act = `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar`. -/
noncomputable def globalCovHolderNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ α ε₀ δ r γ₀ : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (v₀ : TestDual E) : ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A B),
    covHolderNorm act κ α (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal B v₀

end YangMillsGlobal

end
