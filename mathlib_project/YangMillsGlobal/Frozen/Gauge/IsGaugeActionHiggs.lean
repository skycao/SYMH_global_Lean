/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isGaugeActionHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge

/-!
# The action of 𝒢_{1−κ} on 𝒞^{−κ}_x Higgs fields (frozen)

Source: `Yang-Mills_Global.tex` L1071 (`intro:eq-gauge-transform`) and L15678–15682: the
continuous extension of Φ ↦ ρ(g)Φ, for 0 < κ < 1/2. Existence and uniqueness of the image
are the separate anchor `existsUnique_isGaugeActionHiggs_v1` (R-014).
Approval: `formalization/RULINGS.md#A-007`.
-/

@[expose] public section

open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action Ψ = g • Φ = ρ(g)Φ of g ∈ 𝒢_{1−κ} on Φ ∈ 𝒞^{−κ}_x(𝕋², V), 0 < κ < 1/2
(L1071, L15678–15682): g ∈ 𝒢_{1−κ}, Φ ∈ 𝒞^{−κ}_x, and Ψ is the 𝒞^{−κ}_x limit of the smooth
actions x ↦ ρ(g_k(x))Φ_k(x) along every sequence of smooth gauge maps g_k → g in 𝒞^{1−κ} and
smooth Φ_k → Φ in 𝒞^{−κ}_x. This is the value of the continuous extension of the smooth
action; such a Ψ is then a distribution in 𝒞^{−κ}_x, and it exists and is unique by
`existsUnique_isGaugeActionHiggs`. -/
def IsGaugeActionHiggs (S : YMHSetting n 𝔤 V) (κ : ℝ) (g : Torus2 → S.G)
    (Φ Ψ : TestDual V) : Prop :=
  IsHolderGauge S (1 - κ) g ∧ Φ ∈ negHolderSpace (-κ) ∧
    ∀ (gseq : ℕ → Torus2 → S.G) (Φseq : ℕ → Torus2 → V) (uΦ uΨ : ℕ → TestDual V),
      (∀ k, IsSmoothGauge S (gseq k) ∧ ContDiff ℝ (⊤ : ℕ∞) (Φseq k ∘ torusProj) ∧
        IsRepresentedBy (uΦ k) (Φseq k) ∧
        IsRepresentedBy (uΨ k) (fun x => S.ρ (gseq k x) (Φseq k x))) →
      Filter.Tendsto
        (fun k => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (gseq k)))
        Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => negHolderNorm (-κ) (Φ - uΦ k)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => negHolderNorm (-κ) (Ψ - uΨ k)) Filter.atTop (𝓝 0)

end YangMillsGlobal

end
