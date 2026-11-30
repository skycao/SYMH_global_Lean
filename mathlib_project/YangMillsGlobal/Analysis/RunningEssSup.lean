/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Running essential supremum on `[0, s]`

For `f : ℝ → ℝ`, the function `s ↦ eLpNorm f ∞ (volume.restrict (Icc 0 s))` is monotone, and
almost everywhere on `[0, T]` it dominates `‖f s‖ₑ`. -/

public section

namespace YangMillsGlobal

open MeasureTheory Set
open scoped ENNReal NNReal

theorem eLpNorm_top_restrict_Icc_mono (f : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) :
    eLpNorm f ∞ (volume.restrict (Icc 0 s)) ≤ eLpNorm f ∞ (volume.restrict (Icc 0 t)) :=
  eLpNorm_mono_measure f (Measure.restrict_mono (Icc_subset_Icc_right hst) le_rfl)

/-- Auxiliary: for a fixed threshold `c`, the set of `s ≥ 0` where the running essential supremum
is below `c` but `‖f s‖ₑ` is above `c` is null. -/
theorem volume_running_ess_sup_bad_null (f : ℝ → ℝ) (c : ℝ≥0∞) :
    volume {s : ℝ | 0 ≤ s ∧ eLpNorm f ∞ (volume.restrict (Icc 0 s)) < c ∧ c < ‖f s‖ₑ} = 0 := by
  set F : ℝ → ℝ≥0∞ := fun s => eLpNorm f ∞ (volume.restrict (Icc 0 s)) with hF
  have key : ∀ r, F r < c → volume (Icc 0 r ∩ {s | c < ‖f s‖ₑ}) = 0 := by
    intro r hr
    have h := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Icc 0 r))
    have h2 := (ae_restrict_iff' measurableSet_Icc).1 h
    rw [ae_iff] at h2
    refine measure_mono_null ?_ h2
    intro s hs
    simp only [mem_ofPred_eq, not_forall]
    refine ⟨hs.1, not_le.2 ?_⟩
    exact lt_of_le_of_lt eLpNormEssSup_le_eLpNorm_top (hr.trans hs.2)
  let M : Set ℝ := {s | F s < c ∧ ∀ r, s < r → ¬ F r < c}
  have hM : M.Subsingleton := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ha.2 b h hb.1
    · exact hb.2 a h ha.1
  have hcover : {s : ℝ | 0 ≤ s ∧ F s < c ∧ c < ‖f s‖ₑ} ⊆
      (⋃ r : {r : ℚ // F (r : ℝ) < c}, (Icc 0 ((r.1 : ℚ) : ℝ) ∩ {s | c < ‖f s‖ₑ})) ∪ M := by
    rintro s ⟨hs0, hsF, hsg⟩
    by_cases hmax : ∀ r, s < r → ¬ F r < c
    · exact Or.inr ⟨hsF, hmax⟩
    · left
      push Not at hmax
      obtain ⟨r, hsr, hrc⟩ := hmax
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hq : F (q : ℝ) < c :=
        lt_of_le_of_lt (eLpNorm_top_restrict_Icc_mono f hqr.le) hrc
      exact mem_iUnion.2 ⟨⟨q, hq⟩, ⟨hs0, hsq.le⟩, hsg⟩
  refine measure_mono_null hcover (measure_union_null ?_ (hM.measure_zero volume))
  exact measure_iUnion_null fun r => key _ r.2

theorem ae_enorm_le_eLpNorm_top_restrict_Icc (f : ℝ → ℝ) (T : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 T)), ‖f s‖ₑ ≤ eLpNorm f ∞ (volume.restrict (Icc 0 s)) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnull : volume {s : ℝ | ∃ q : ℚ, 0 ≤ s ∧
      eLpNorm f ∞ (volume.restrict (Icc 0 s)) < ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) ∧
        ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < ‖f s‖ₑ} = 0 := by
    have : {s : ℝ | ∃ q : ℚ, 0 ≤ s ∧
      eLpNorm f ∞ (volume.restrict (Icc 0 s)) < ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) ∧
        ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < ‖f s‖ₑ} =
        ⋃ q : ℚ, {s : ℝ | 0 ≤ s ∧
          eLpNorm f ∞ (volume.restrict (Icc 0 s)) < ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) ∧
          ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < ‖f s‖ₑ} := by
      ext s; simp
    rw [this]
    exact measure_iUnion_null fun q => volume_running_ess_sup_bad_null f _
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro s hs
  simp only [mem_ofPred_eq, not_imp, not_le] at hs
  obtain ⟨hsT, hlt⟩ := hs
  obtain ⟨q, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  exact ⟨q, hsT.1, h1, h2⟩

end YangMillsGlobal

end
