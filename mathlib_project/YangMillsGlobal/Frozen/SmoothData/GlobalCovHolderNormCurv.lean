/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `globalCovHolderNormCurv_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

/-!
# The global covariant Hölder norm ‖·‖_{𝒞^α_{A,F}} (frozen)

Source: `Yang-Mills_Global.tex` L13366–13368 (`defn:covariant_Holder_global`); R-022 (10),
R-023 (1), (2), R-030 (2), (6). Approval: `formalization/RULINGS.md#A-015`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The global covariant Hölder norm ‖u₀‖_{𝒞^α_{A,F}} of an E-valued distributional one-form u₀
(`defn:covariant_Holder_global`, L13366–13368): the frozen `covHolderNormCurv` relative to the
Yang–Mills flow B⁺ from A (Ψ_s(A) = B⁺(s), R-022 (10), R-023 (2)) on the horizon
(T^{(1)} ∧ T^{(2)})(A) = (T^{(1)} ∧ T^{(2)})(A, 0) (R-023 (1)). B⁺ enters as a witness (R-030 Q6),
so the norm is ⊤ when there is no smooth flow from A. The horizon is finite (T^{(1)} ≤ ε₀), so
`.toReal` loses nothing. `κ` is the class parameter of the propagation; the theorems take α = −κ. -/
noncomputable def globalCovHolderNormCurv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (κ α ε₀ δ r γ₀ : ℝ) (A : Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal E)) : ℝ≥0∞ :=
  ⨅ (B : ℝ → Torus2 → OneFormVal 𝔤) (_ : IsSmoothYMFlowFrom S A B),
    covHolderNormCurv S act κ α (min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A)).toReal B u₀

end YangMillsGlobal

end
