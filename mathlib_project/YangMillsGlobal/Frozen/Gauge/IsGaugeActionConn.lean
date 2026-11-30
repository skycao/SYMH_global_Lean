/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isGaugeActionConn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGaugeActionConn

/-!
# The action of 𝒢_{1−κ} on 𝒞^{−κ}_x connection one-forms (frozen)

Source: `Yang-Mills_Global.tex` L1068–1075 (`intro:eq-gauge-transform`): the continuous
extension of the smooth action, for 0 < κ < 1/2. Existence and uniqueness of the image are
the separate anchor `existsUnique_isGaugeActionConn_v1` (R-014).
Approval: `formalization/RULINGS.md#A-007`.
-/

@[expose] public section

open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action B = g • A of g ∈ 𝒢_{1−κ} on A ∈ 𝒞^{−κ}_x(𝕋², 𝔤²), 0 < κ < 1/2 (L1068–1075):
g ∈ 𝒢_{1−κ}, A ∈ 𝒞^{−κ}_x, and B is the 𝒞^{−κ}_x limit of the smooth actions g_k • A_k along
every sequence of smooth gauge maps g_k → g in 𝒞^{1−κ} and smooth A_k → A in 𝒞^{−κ}_x.
This is the value of the continuous extension of the smooth action; such a B is then a
distribution in 𝒞^{−κ}_x, and it exists and is unique by `existsUnique_isGaugeActionConn`. -/
def IsGaugeActionConn (S : YMHSetting n 𝔤 V) (κ : ℝ) (g : Torus2 → S.G)
    (A B : TestDual (OneFormVal 𝔤)) : Prop :=
  IsHolderGauge S (1 - κ) g ∧ A ∈ negHolderSpace (-κ) ∧
    ∀ (gseq : ℕ → Torus2 → S.G) (Aseq Bseq : ℕ → Torus2 → OneFormVal 𝔤)
      (uA uB : ℕ → TestDual (OneFormVal 𝔤)),
      (∀ k, IsSmoothGauge S (gseq k) ∧ ContDiff ℝ (⊤ : ℕ∞) (Aseq k ∘ torusProj) ∧
        IsSmoothGaugeActionConn S (gseq k) (Aseq k) (Bseq k) ∧
        IsRepresentedBy (uA k) (Aseq k) ∧ IsRepresentedBy (uB k) (Bseq k)) →
      Filter.Tendsto
        (fun k => holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S (gseq k)))
        Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => negHolderNorm (-κ) (A - uA k)) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun k => negHolderNorm (-κ) (B - uB k)) Filter.atTop (𝓝 0)

end YangMillsGlobal

end
