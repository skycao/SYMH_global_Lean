/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covHolderNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNormOf

/-!
# The covariant Hölder norm ‖v₀‖_{𝒞^α_{A,T}} (frozen)

Source: `Yang-Mills_Global.tex` L6253–6255 (`defn:covariant_Holder`); R-021 (1), R-022 (7).
Approval: `formalization/RULINGS.md#A-009`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant Hölder norm ‖v₀‖_{𝒞^α_{A,T}} of an E-valued distribution v₀
(`defn:covariant_Holder`, L6253–6255), relative to the given Yang–Mills flow B (R-021 (1),
R-022 (7)): the weighted quantity of `covHolderNormOf` for e^{sΔ_A} v₀ = v(s), where `v` is a
propagation of v₀ in the class with parameter κ (`IsCovHeatPropagation`). It is ⊤ when no such
propagation exists, so a finite norm includes that e^{sΔ_A} v₀ is well defined for s ∈ (0, T]. -/
noncomputable def covHolderNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (κ α T : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤) (v₀ : TestDual E) :
    ℝ≥0∞ :=
  ⨅ (v : ℝ → Torus2 → E) (_ : IsCovHeatPropagation act κ T B v₀ v),
    covHolderNormOf (fun s i => covD act (B s) i) α T v

end YangMillsGlobal

end
