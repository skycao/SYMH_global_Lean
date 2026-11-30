/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covHolderNormCurv_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Initial.CovDOneForm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormOf

/-!
# The covariant Hölder norm ‖u₀‖_{𝒞^α_{A,F,T}} (frozen)

Source: `Yang-Mills_Global.tex` L6249–6252 (`defn:covariant_Holder`); R-021 (1), R-022 (2), (7).
Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant Hölder norm ‖u₀‖_{𝒞^α_{A,F,T}} of an E-valued distributional one-form u₀
(`defn:covariant_Holder`, L6249–6252), relative to the given Yang–Mills flow B (R-021 (1),
R-022 (7)): as `covHolderNorm`, with e^{sΔ^F_A} u₀ = u(s) (`IsCovHeatPropagationCurv`) and the
componentwise covariant derivative of one-forms (R-022 (2)); ⊤ when no propagation exists. -/
noncomputable def covHolderNormCurv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ α T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal E)) : ℝ≥0∞ :=
  ⨅ (u : ℝ → Torus2 → OneFormVal E) (_ : IsCovHeatPropagationCurv S act κ T B u₀ u),
    covHolderNormOf (fun s i => covDOneForm act (B s) i) α T u

end YangMillsGlobal

end
