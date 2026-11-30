/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `global_soft_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
import YangMillsGlobal.Proofs.Main.GlobalSoft

/-!
# Soft global well-posedness and uniform-in-time estimates (frozen statement)

Source: `Yang-Mills_Global.tex` L1940–1954 (`thm:global_soft`); rulings R-008, R-009, R-011,
R-014, R-018, R-027 (9), R-028 (10), R-029. Items (i)–(ii) are the shared predicate
`IsGlobalSYMHSol` (anchor `isGlobalSYMHSol_v1`).
Approval: `formalization/RULINGS.md#A-014`.
-/

public section

open scoped Topology NNReal
open Filter MeasureTheory

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Soft global well-posedness and uniform-in-time estimates** (`thm:global_soft`,
L1940–1954). For every setting and every sufficiently small ϰ > 0, with κ = ϰ⁶⁴ (R-027 (9): the
prefix of `thm:global_hard` with its quantifiers over γ₀, γ₁, ε₀, δ dropped, as the statement does
not involve them), there is a function C(p) such that: on every probability space with a
right-continuous and complete filtration (every P-null set, i.e. every set of outer measure 0,
is 𝓕₀-measurable; R-029) and a 𝔤² ⊕ V-valued cylindrical Wiener process (R-009, R-018), for all
data A₀, Φ₀ ∈ 𝒞^{−κ} and every mollifier ρ ∈ 𝒫 (the process may depend on ρ; R-008), there are
(A, Φ) and stopping times (t_m) forming a global solution (`IsGlobalSYMHSol`: items (i)–(ii)) such
that, for every p ≥ 1 (item (iii); R-011), ‖(A(t), Φ(t))‖_{cov,−κ} is a.e.-measurable for each
t ≥ 0, sup_{t ≥ 0} E‖(A(t), Φ(t))‖^p_{cov,−κ} < ∞, and
limsup_{t → ∞} E‖(A(t), Φ(t))‖^p_{cov,−κ} ≤ C(p). -/
theorem global_soft (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ → ℝ,
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ t : ℝ, 0 ≤ t →
            AEMeasurable (fun ω => gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t)) P) ∧
          (⨆ t ∈ Set.Ici (0 : ℝ), ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) < ⊤ ∧
          limsup (fun t : ℝ => ∫⁻ ω, gaugeInvNorm S (kappaOf ϰ) (A ω t) (Φ ω t) ^ p ∂P) atTop ≤
            ENNReal.ofReal (C p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.global_soft S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
