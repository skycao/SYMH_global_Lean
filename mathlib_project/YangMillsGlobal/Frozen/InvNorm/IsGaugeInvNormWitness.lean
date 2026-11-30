/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isGaugeInvNormWitness_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass

/-!
# Witnesses for the gauge-invariant norm (frozen)

Source: `Yang-Mills_Global.tex` L1928–1933 (`main:def-invnorm`), L1662–1676; R-024 (2).
Approval: `formalization/RULINGS.md#A-011`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- (g, A, Φ, B, Ψ) is a witness for the gauge-invariant norm of (A₀, Φ₀) (`main:def-invnorm`,
L1928–1933; R-024 (2)): A = g•A₀ and Φ = g•Φ₀ for g ∈ 𝒢_{1−κ} (`IsGaugeActionConn`,
`IsGaugeActionHiggs`, which include g ∈ 𝒢_{1−κ} and A₀, Φ₀ ∈ 𝒞^{−κ}_x), (A, Φ) ∈ ℐ_1, `B` is a
Yang–Mills flow for A as in ℐ_1 (`IsInitialClassFlow` with T = 1), and `Ψ` solves
(∂_s − Δ_{B(s)}) Ψ = 0 with Ψ(0) = Φ (`IsCovHeatPropagation` with ρ_*, T = 1). -/
def IsGaugeInvNormWitness (S : YMHSetting n 𝔤 V) (κ : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (Φ₀ : TestDual V) (g : Torus2 → S.G) (A : TestDual (OneFormVal 𝔤)) (Φ : TestDual V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (Ψ : ℝ → Torus2 → V) : Prop :=
  IsGaugeActionConn S κ g A₀ A ∧ IsGaugeActionHiggs S κ g Φ₀ Φ ∧ InitialClass S κ 1 A Φ ∧
    IsInitialClassFlow S κ 1 A B ∧
    IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ 1 B Φ Ψ

end YangMillsGlobal

end
