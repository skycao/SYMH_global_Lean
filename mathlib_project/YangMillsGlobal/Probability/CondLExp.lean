/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! # Tower and pull-out properties of `condLExp`

Two basic properties of the conditional Lebesgue expectation `condLExp m P X` of an
`ℝ≥0∞`-valued function, used as internal infrastructure (not source-facing):

* `YangMillsGlobal.condLExp_condLExp_of_le`: the tower property
  `P⁻[P⁻[X|m₂]|m₁] =ᵐ[P] P⁻[X|m₁]` for `m₁ ≤ m₂ ≤ m₀`;
* `YangMillsGlobal.condLExp_mul_of_measurable_left`: the pull-out property
  `P⁻[Y * X|m] =ᵐ[P] Y * P⁻[X|m]` for `m`-measurable `Y`.

Both are proved from the set-integral characterization `ae_eq_condLExp`; the pull-out property
uses induction over `m`-measurable `ℝ≥0∞`-valued functions (`Measurable.ennreal_induction`). -/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- Tower property for `condLExp`. -/
theorem condLExp_condLExp_of_le {m₁ m₂ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) [SigmaFinite (P.trim (h₁₂.trans h₂))]
    [SigmaFinite (P.trim h₂)] (X : Ω → ℝ≥0∞) :
    condLExp m₁ P (condLExp m₂ P X) =ᵐ[P] condLExp m₁ P X := by
  refine ae_eq_condLExp (h₁₂.trans h₂) P X (measurable_condLExp m₁ P _) fun s hs => ?_
  rw [setLIntegral_condLExp (h₁₂.trans h₂) P _ hs, setLIntegral_condLExp h₂ P X (h₁₂ s hs)]

/-- Set-integral identity behind the pull-out property: for `m`-measurable `Y` and every
`m`-measurable set `s`, `∫⁻ ω in s, Y ω * P⁻[X|m] ω ∂P = ∫⁻ ω in s, Y ω * X ω ∂P`. -/
theorem setLIntegral_mul_condLExp_of_measurable_left {m : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {Y X : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y) (hX : AEMeasurable X P) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, Y ω * condLExp m P X ω ∂P = ∫⁻ ω in s, Y ω * X ω ∂P := by
  revert s
  refine @Measurable.ennreal_induction Ω m
    (fun Y => ∀ s, MeasurableSet[m] s →
      ∫⁻ ω in s, Y ω * condLExp m P X ω ∂P = ∫⁻ ω in s, Y ω * X ω ∂P) ?_ ?_ ?_ Y hY
  · intro c t ht s hs
    simp_rw [← Set.indicator_mul_left]
    rw [lintegral_indicator (hm t ht), lintegral_indicator (hm t ht),
      Measure.restrict_restrict (hm t ht), lintegral_const_mul _ (measurable_condLExp' m P X),
      lintegral_const_mul'' _ hX.restrict, setLIntegral_condLExp hm P X (ht.inter hs)]
  · intro f g _ hf hg ihf ihg s hs
    have hfZ : Measurable[m₀] fun ω => f ω * condLExp m P X ω :=
      (hf.mono hm le_rfl).mul (measurable_condLExp' m P X)
    have hfX : AEMeasurable[m₀] (fun ω => f ω * X ω) (P.restrict s) :=
      ((hf.mono hm le_rfl).aemeasurable.mul hX).restrict
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left hfZ, lintegral_add_left' hfX, ihf s hs, ihg s hs]
  · intro f hf hmono ihf s hs
    have hfZ : ∀ n, AEMeasurable[m₀] (fun ω => f n ω * condLExp m P X ω) (P.restrict s) := fun n =>
      (((hf n).mono hm le_rfl).mul (measurable_condLExp' m P X)).aemeasurable
    have hfX : ∀ n, AEMeasurable[m₀] (fun ω => f n ω * X ω) (P.restrict s) := fun n =>
      (((hf n).mono hm le_rfl).aemeasurable.mul hX).restrict
    have hmonoZ : ∀ᵐ ω ∂(P.restrict s), Monotone fun n => f n ω * condLExp m P X ω :=
      ae_of_all _ fun ω i j hij => mul_le_mul_left (hmono hij ω) _
    have hmonoX : ∀ᵐ ω ∂(P.restrict s), Monotone fun n => f n ω * X ω :=
      ae_of_all _ fun ω i j hij => mul_le_mul_left (hmono hij ω) _
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup' hfZ hmonoZ, lintegral_iSup' hfX hmonoX]
    simp_rw [ihf _ s hs]

/-- Pull-out property for `condLExp`: an `m`-measurable factor comes out. -/
theorem condLExp_mul_of_measurable_left {m : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {Y X : Ω → ℝ≥0∞}
    (hY : Measurable[m] Y) (hX : AEMeasurable X P) :
    condLExp m P (fun ω => Y ω * X ω) =ᵐ[P] fun ω => Y ω * condLExp m P X ω := by
  refine (ae_eq_condLExp hm P _ (hY.mul (measurable_condLExp m P X)) fun s hs => ?_).symm
  exact setLIntegral_mul_condLExp_of_measurable_left hm hY hX hs

end YangMillsGlobal

end
