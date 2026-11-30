/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Time derivative of an `L²` pairing of compactly supported fields

Internal analytic step: if `u`, `v` are pointwise differentiable in time on `(a,b)` with
derivatives `u'`, `v'`, all four jointly continuous on `[a,b] × ℝ²`, and `u` vanishes outside
a fixed compact spatial set for interior times, then the pairing `∫ ⟪u s y, v s y⟫ dy` is
differentiable in `s ∈ (a,b)` with the Leibniz derivative. Integrability and domination come
from compactness; the support of `u'` is derived from that of `u`.
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set Metric
open scoped Topology

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma pairing_deriv_support {u u' : ℝ → (Fin 2 → ℝ) → F} {a b : ℝ}
    {K : Set (Fin 2 → ℝ)}
    (hu_supp : ∀ s ∈ Ioo a b, ∀ y ∉ K, u s y = 0)
    (hu_deriv : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun t => u t y) (u' s y) s)
    {s : ℝ} (hs : s ∈ Ioo a b) {y : Fin 2 → ℝ} (hy : y ∉ K) : u' s y = 0 := by
  have h0 : HasDerivAt (fun t => u t y) 0 s := by
    refine (hasDerivAt_const s (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hu_supp t ht y hy
  exact (hu_deriv s hs y).unique h0

private lemma pairing_slice_continuous {G : Type*} [NormedAddCommGroup G]
    {w : ℝ → (Fin 2 → ℝ) → G}
    {a b : ℝ} (hw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ)) {s : ℝ}
    (hs : s ∈ Icc a b) : Continuous (w s) := by
  have : Continuous fun y : Fin 2 → ℝ => (s, y) := by fun_prop
  exact hw.comp_continuous this (fun y => ⟨hs, mem_univ y⟩)

theorem pairing_hasDerivAt_of_compact_support
    {u v u' v' : ℝ → (Fin 2 → ℝ) → F} {a b : ℝ} {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hu_supp : ∀ s ∈ Ioo a b, ∀ y ∉ K, u s y = 0)
    (hu_deriv : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun t => u t y) (u' s y) s)
    (hv_deriv : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun t => v t y) (v' s y) s)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hu'_cont : ContinuousOn (Function.uncurry u') (Icc a b ×ˢ univ))
    (hv'_cont : ContinuousOn (Function.uncurry v') (Icc a b ×ˢ univ))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ y, inner ℝ (u s y) (v s y))
      (∫ y, (inner ℝ (u' s₀ y) (v s₀ y) + inner ℝ (u s₀ y) (v' s₀ y))) s₀ := by
  have hslab : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK
  have hsub : Icc a b ×ˢ K ⊆ Icc a b ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    prod_mono subset_rfl (subset_univ _)
  have hg : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      ‖Function.uncurry u' p‖ * ‖Function.uncurry v p‖
        + ‖Function.uncurry u p‖ * ‖Function.uncurry v' p‖) (Icc a b ×ˢ K) :=
    ((hu'_cont.mono hsub).norm.mul (hv_cont.mono hsub).norm).add
      ((hu_cont.mono hsub).norm.mul (hv'_cont.mono hsub).norm)
  obtain ⟨C, hC⟩ := hslab.exists_bound_of_continuousOn hg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo s₀ hs₀
  have hball' : ∀ s ∈ ball s₀ ε, s ∈ Ioo a b := fun s hs => hball hs
  have hcont_F : ∀ s ∈ Icc a b, Continuous fun y => inner ℝ (u s y) (v s y) :=
    fun s hs => (pairing_slice_continuous hu_cont hs).inner (pairing_slice_continuous hv_cont hs)
  have hcont_F' : ∀ s ∈ Icc a b,
      Continuous fun y => inner ℝ (u' s y) (v s y) + inner ℝ (u s y) (v' s y) :=
    fun s hs => ((pairing_slice_continuous hu'_cont hs).inner
        (pairing_slice_continuous hv_cont hs)).add
      ((pairing_slice_continuous hu_cont hs).inner (pairing_slice_continuous hv'_cont hs))
  have hIcc : ∀ s ∈ ball s₀ ε, s ∈ Icc a b := fun s hs => Ioo_subset_Icc_self (hball' s hs)
  have hs₀' : s₀ ∈ Icc a b := Ioo_subset_Icc_self hs₀
  have hcs : HasCompactSupport fun y => inner ℝ (u s₀ y) (v s₀ y) := by
    refine HasCompactSupport.intro hK fun y hy => ?_
    simp [hu_supp s₀ hs₀ y hy]
  have hF_int : Integrable (fun y => inner ℝ (u s₀ y) (v s₀ y)) :=
    (hcont_F s₀ hs₀').integrable_of_hasCompactSupport hcs
  have hbound_int : Integrable (K.indicator fun _ => C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hbound (y : Fin 2 → ℝ) (s : ℝ) (hs : s ∈ ball s₀ ε) :
      ‖inner ℝ (u' s y) (v s y) + inner ℝ (u s y) (v' s y)‖ ≤
        K.indicator (fun _ => C) y := by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      have := hC (s, y) ⟨hIcc s hs, hy⟩
      simp only [Real.norm_eq_abs] at this
      refine le_trans (norm_add_le _ _) ?_
      refine le_trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)) ?_
      exact (le_abs_self _).trans this
    · rw [indicator_of_notMem hy, pairing_deriv_support hu_supp hu_deriv (hball' s hs) hy,
        hu_supp s (hball' s hs) y hy]
      simp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => inner ℝ (u s y) (v s y))
    (F' := fun s y => inner ℝ (u' s y) (v s y) + inner ℝ (u s y) (v' s y))
    (ball_mem_nhds s₀ hε)
    (Filter.eventually_of_mem (ball_mem_nhds s₀ hε) fun s hs =>
      (hcont_F s (hIcc s hs)).aestronglyMeasurable)
    hF_int (hcont_F' s₀ hs₀').aestronglyMeasurable
    (Filter.Eventually.of_forall hbound) hbound_int
    (Filter.Eventually.of_forall fun y s hs => by
      simpa only [add_comm] using
        (hu_deriv s (hball' s hs) y).inner ℝ (hv_deriv s (hball' s hs) y))).2

end

end YangMillsGlobal
