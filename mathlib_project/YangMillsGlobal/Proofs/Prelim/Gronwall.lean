/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

import YangMillsGlobal.Analysis.RunningEssSup
import YangMillsGlobal.Analysis.IntegralGronwall

/-!
# Provider for the frozen anchor `gronwall_v1`

This module proves `YangMillsGlobal.Proofs.gronwall`, the exact statement of
the frozen anchor `YangMillsGlobal.gronwall`
(`YangMillsGlobal/Frozen/Prelim/Gronwall.lean`, source `lemma:gronwall`), from
the running essential-supremum comparison (`YangMillsGlobal.Analysis.RunningEssSup`)
and the integral-form Gronwall inequality (`YangMillsGlobal.Analysis.IntegralGronwall`).
The source states the lemma without proof (graph node `lemma:gronwall#omitted-proof`,
SOURCE_GAP); this argument is supplied by the formalization.

Consumers should use the frozen export `YangMillsGlobal.gronwall`, not this module.
-/

public section

namespace YangMillsGlobal.Proofs

open MeasureTheory Set
open scoped ENNReal

theorem gronwall (T : ℝ) (f a b : ℝ → ℝ)
    (_hf_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (_ha_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ a s)
    (_hb_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ b s)
    (ha : MemLp a 1 (volume.restrict (Icc 0 T)))
    (hf : MemLp f ∞ (volume.restrict (Icc 0 T)))
    (_hb : MemLp b ∞ (volume.restrict (Icc 0 T)))
    (h : ∀ t ∈ Icc 0 T,
      eLpNorm f ∞ (volume.restrict (Icc 0 t)) ≤
        eLpNorm (a * f) 1 (volume.restrict (Icc 0 t)) + eLpNorm b ∞ (volume.restrict (Icc 0 t))) :
    ∀ t ∈ Icc 0 T,
      eLpNorm f ∞ (volume.restrict (Icc 0 t)) ≤
        eLpNorm b ∞ (volume.restrict (Icc 0 t)) *
          EReal.exp (eLpNorm a 1 (volume.restrict (Icc 0 t))) := by
  intro t ht
  have hsub : ∀ s, s ≤ T → volume.restrict (Icc (0:ℝ) s) ≤ volume.restrict (Icc (0:ℝ) T) :=
    fun s hs => Measure.restrict_mono (Icc_subset_Icc_right hs) le_rfl
  have hasm : ∀ s, s ≤ T → AEStronglyMeasurable a (volume.restrict (Icc (0:ℝ) s)) :=
    fun s hs => (aestronglyMeasurable_of_eLpNorm_ne_top ha.ne).mono_measure (hsub s hs)
  have hL : ∀ s, s ≤ T → eLpNorm a 1 (volume.restrict (Icc (0:ℝ) s))
      = ∫⁻ r in Icc (0:ℝ) s, ‖a r‖ₑ := fun s hs => by
    rw [eLpNorm_one_eq_lintegral_enorm (hasm s hs)]
  have hfin : ∫⁻ r in Icc (0:ℝ) t, ‖a r‖ₑ ≠ ∞ := by
    have h1 : ∫⁻ r in Icc (0:ℝ) t, ‖a r‖ₑ ≤ ∫⁻ r in Icc (0:ℝ) T, ‖a r‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc_right ht.2)
    refine ne_top_of_le_ne_top ?_ h1
    rw [← hL T le_rfl]
    exact ha.ne
  have key := YangMillsGlobal.le_mul_exp_lintegral_of_le_add_lintegral
    (a := fun r => ‖a r‖ₑ)
    (F := fun s => eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) s)))
    (β := eLpNorm b ∞ (volume.restrict (Icc (0:ℝ) t)))
    (M := eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) T))) (t₀ := t) ht.1
    ((hasm t ht.2).enorm) hfin hf.ne
    (fun s hs => YangMillsGlobal.eLpNorm_top_restrict_Icc_mono f (hs.2.trans ht.2))
    (by
      intro s hs
      have hsT : s ≤ T := hs.2.trans ht.2
      have h1 := h s ⟨hs.1, hsT⟩
      have hbm : eLpNorm b ∞ (volume.restrict (Icc (0:ℝ) s))
          ≤ eLpNorm b ∞ (volume.restrict (Icc (0:ℝ) t)) :=
        YangMillsGlobal.eLpNorm_top_restrict_Icc_mono b hs.2
      have h2 : eLpNorm (a * f) 1 (volume.restrict (Icc (0:ℝ) s))
          ≤ ∫⁻ r in Icc (0:ℝ) s, ‖a r‖ₑ * eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) r)) := by
        have hfsm : AEStronglyMeasurable f (volume.restrict (Icc (0:ℝ) s)) :=
          (aestronglyMeasurable_of_eLpNorm_ne_top hf.ne).mono_measure (hsub s hsT)
        rw [eLpNorm_one_eq_lintegral_enorm ((hasm s hsT).mul hfsm)]
        have hae : ∀ᵐ r ∂(volume.restrict (Icc (0:ℝ) s)),
            ‖f r‖ₑ ≤ eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) r)) :=
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hsT)
            (YangMillsGlobal.ae_enorm_le_eLpNorm_top_restrict_Icc f T)
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with r hr
        simp only [Pi.mul_apply, enorm_mul]
        exact mul_le_mul_right hr _
      calc eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) s))
          ≤ eLpNorm (a * f) 1 (volume.restrict (Icc (0:ℝ) s)) +
            eLpNorm b ∞ (volume.restrict (Icc (0:ℝ) s)) := h1
        _ ≤ (∫⁻ r in Icc (0:ℝ) s, ‖a r‖ₑ * eLpNorm f ∞ (volume.restrict (Icc (0:ℝ) r))) +
            eLpNorm b ∞ (volume.restrict (Icc (0:ℝ) t)) := add_le_add h2 hbm
        _ = _ := add_comm _ _)
  rw [hL t ht.2]
  exact key

end YangMillsGlobal.Proofs

end
