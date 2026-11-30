/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith

/-!
# Rectangle directions for Hölder bounds

A generic metric-space statement: if a map on the rectangle
`[R, 2R] × [0, T]` is bounded by `A` and satisfies a square-root Hölder bound
along horizontal and anti-diagonal pairs, then it satisfies a full
square-root bound in the `ℓ¹` distance.
-/

public section

open Set

namespace YangMillsGlobal

/-- Fixed-`s` vertical increment bound from horizontal and anti-diagonal bounds. -/
private theorem rectangleDirections_vertical_oriented {E : Type*} [PseudoMetricSpace E]
    (f : ℝ × ℝ → E) {R T A : ℝ}
    (hH : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.2 = q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R))
    (hS : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.1 + p.2 = q.1 + q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R))
    {s t₁ t₂ : ℝ} (hs : s ∈ Icc R (2 * R)) (ht₁ : t₁ ∈ Icc (0 : ℝ) T)
    (ht₂ : t₂ ∈ Icc (0 : ℝ) T) (h12 : t₁ ≤ t₂) (hδ : t₂ - t₁ ≤ R / 2) :
    dist (f (s, t₁)) (f (s, t₂)) ≤ 2 * A * Real.sqrt ((t₂ - t₁) / R) := by
  have hδ0 : 0 ≤ t₂ - t₁ := sub_nonneg.2 h12
  by_cases hc : R ≤ s - (t₂ - t₁)
  · have m1 : (s - (t₂ - t₁), t₂) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T :=
      Set.mk_mem_prod ⟨hc, by linarith [hs.2]⟩ ht₂
    have m0 : (s, t₁) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T := Set.mk_mem_prod hs ht₁
    have m2 : (s, t₂) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T := Set.mk_mem_prod hs ht₂
    have d1 : dist (f (s, t₁)) (f (s - (t₂ - t₁), t₂))
        ≤ A * Real.sqrt (|s - (s - (t₂ - t₁))| / R) :=
      hS _ m0 _ m1 (by simp only; ring)
    have d2 : dist (f (s - (t₂ - t₁), t₂)) (f (s, t₂))
        ≤ A * Real.sqrt (|s - (t₂ - t₁) - s| / R) :=
      hH _ m1 _ m2 rfl
    have e1 : |s - (s - (t₂ - t₁))| = t₂ - t₁ := by
      rw [show s - (s - (t₂ - t₁)) = t₂ - t₁ by ring]; exact abs_of_nonneg hδ0
    have e2 : |s - (t₂ - t₁) - s| = t₂ - t₁ := by
      rw [show s - (t₂ - t₁) - s = -(t₂ - t₁) by ring, abs_neg]; exact abs_of_nonneg hδ0
    rw [e1] at d1
    rw [e2] at d2
    calc dist (f (s, t₁)) (f (s, t₂))
        ≤ dist (f (s, t₁)) (f (s - (t₂ - t₁), t₂)) + dist (f (s - (t₂ - t₁), t₂)) (f (s, t₂)) :=
          dist_triangle _ _ _
      _ ≤ 2 * A * Real.sqrt ((t₂ - t₁) / R) := by linarith
  · have hc' := lt_of_not_ge hc
    have m1 : (s + (t₂ - t₁), t₁) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T :=
      Set.mk_mem_prod ⟨by linarith [hs.1], by linarith⟩ ht₁
    have m0 : (s, t₁) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T := Set.mk_mem_prod hs ht₁
    have m2 : (s, t₂) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T := Set.mk_mem_prod hs ht₂
    have d1 : dist (f (s, t₁)) (f (s + (t₂ - t₁), t₁))
        ≤ A * Real.sqrt (|s - (s + (t₂ - t₁))| / R) :=
      hH _ m0 _ m1 rfl
    have d2 : dist (f (s + (t₂ - t₁), t₁)) (f (s, t₂))
        ≤ A * Real.sqrt (|s + (t₂ - t₁) - s| / R) :=
      hS _ m1 _ m2 (by simp only; ring)
    have e1 : |s - (s + (t₂ - t₁))| = t₂ - t₁ := by
      rw [show s - (s + (t₂ - t₁)) = -(t₂ - t₁) by ring, abs_neg]; exact abs_of_nonneg hδ0
    have e2 : |s + (t₂ - t₁) - s| = t₂ - t₁ := by
      rw [show s + (t₂ - t₁) - s = t₂ - t₁ by ring]; exact abs_of_nonneg hδ0
    rw [e1] at d1
    rw [e2] at d2
    calc dist (f (s, t₁)) (f (s, t₂))
        ≤ dist (f (s, t₁)) (f (s + (t₂ - t₁), t₁)) + dist (f (s + (t₂ - t₁), t₁)) (f (s, t₂)) :=
          dist_triangle _ _ _
      _ ≤ 2 * A * Real.sqrt ((t₂ - t₁) / R) := by linarith

/-- Unoriented version of the fixed-`s` vertical increment bound. -/
private theorem rectangleDirections_vertical {E : Type*} [PseudoMetricSpace E]
    (f : ℝ × ℝ → E) {R T A : ℝ}
    (hH : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.2 = q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R))
    (hS : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.1 + p.2 = q.1 + q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R))
    {s t₁ t₂ : ℝ} (hs : s ∈ Icc R (2 * R)) (ht₁ : t₁ ∈ Icc (0 : ℝ) T)
    (ht₂ : t₂ ∈ Icc (0 : ℝ) T) (hδ : |t₁ - t₂| ≤ R / 2) :
    dist (f (s, t₁)) (f (s, t₂)) ≤ 2 * A * Real.sqrt (|t₁ - t₂| / R) := by
  rcases le_total t₁ t₂ with h | h
  · have := rectangleDirections_vertical_oriented f hH hS hs ht₁ ht₂ h
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hδ; exact hδ)
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · have := rectangleDirections_vertical_oriented f hH hS hs ht₂ ht₁ h
      (by rw [abs_of_nonneg (sub_nonneg.2 h)] at hδ; exact hδ)
    rw [dist_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact this

/-- Square-root bound in the `ℓ¹` distance on the rectangle `[R, 2R] × [0, T]`, from a
uniform bound and square-root bounds along horizontal and anti-diagonal pairs. -/
theorem rectangle_directions_holder {E : Type*} [PseudoMetricSpace E]
    (f : ℝ × ℝ → E) (z : E) {R T A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hbound : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, dist (f p) z ≤ A)
    (hH : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.2 = q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R))
    (hS : ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      p.1 + p.2 = q.1 + q.2 → dist (f p) (f q) ≤ A * Real.sqrt (|p.1 - q.1| / R)) :
    ∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ q ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      dist (f p) (f q) ≤
        4 * A * Real.sqrt (min ((|p.1 - q.1| + |p.2 - q.2|) / R) 1) := by
  intro p hp q hq
  obtain ⟨s₁, t₁⟩ := p
  obtain ⟨s₂, t₂⟩ := q
  have hp1 : s₁ ∈ Icc R (2 * R) := hp.1
  have hp2 : t₁ ∈ Icc (0 : ℝ) T := hp.2
  have hq1 : s₂ ∈ Icc R (2 * R) := hq.1
  have hq2 : t₂ ∈ Icc (0 : ℝ) T := hq.2
  change dist (f (s₁, t₁)) (f (s₂, t₂)) ≤
    4 * A * Real.sqrt (min ((|s₁ - s₂| + |t₁ - t₂|) / R) 1)
  by_cases hl : R / 2 ≤ |s₁ - s₂| + |t₁ - t₂|
  · have h2 : dist (f (s₁, t₁)) (f (s₂, t₂)) ≤ 2 * A := by
      have a := hbound _ hp
      have b := hbound _ hq
      have c := dist_triangle_right (f (s₁, t₁)) (f (s₂, t₂)) z
      linarith
    have hq4 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hmin : (1 / 4 : ℝ) ≤ min ((|s₁ - s₂| + |t₁ - t₂|) / R) 1 :=
      le_min (by rw [le_div_iff₀ hR]; linarith) (by norm_num)
    have hS2 : (1 / 2 : ℝ) ≤ Real.sqrt (min ((|s₁ - s₂| + |t₁ - t₂|) / R) 1) := by
      rw [← hq4]
      exact Real.sqrt_le_sqrt hmin
    nlinarith [mul_nonneg hA (sub_nonneg.2 hS2)]
  · have hl' := lt_of_not_ge hl
    have hs1 : |s₁ - s₂| ≤ |s₁ - s₂| + |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
    have ht1 : |t₁ - t₂| ≤ |s₁ - s₂| + |t₁ - t₂| := by linarith [abs_nonneg (s₁ - s₂)]
    have hmin : min ((|s₁ - s₂| + |t₁ - t₂|) / R) 1 = (|s₁ - s₂| + |t₁ - t₂|) / R := by
      apply min_eq_left
      rw [div_le_one hR]
      linarith
    rw [hmin]
    have hm0 : (s₁, t₂) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T := Set.mk_mem_prod hp1 hq2
    have v : dist (f (s₁, t₁)) (f (s₁, t₂)) ≤ 2 * A * Real.sqrt (|t₁ - t₂| / R) :=
      rectangleDirections_vertical f hH hS hp1 hp2 hq2 (by linarith)
    have h : dist (f (s₁, t₂)) (f (s₂, t₂)) ≤ A * Real.sqrt (|s₁ - s₂| / R) :=
      hH _ hm0 _ hq rfl
    have w1 : Real.sqrt (|s₁ - s₂| / R) ≤ Real.sqrt ((|s₁ - s₂| + |t₁ - t₂|) / R) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs1 hR.le)
    have w2 : Real.sqrt (|t₁ - t₂| / R) ≤ Real.sqrt ((|s₁ - s₂| + |t₁ - t₂|) / R) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht1 hR.le)
    have w0 : 0 ≤ Real.sqrt ((|s₁ - s₂| + |t₁ - t₂|) / R) := Real.sqrt_nonneg _
    have x1 := mul_le_mul_of_nonneg_left w1 hA
    have x2 := mul_le_mul_of_nonneg_left w2 hA
    have x3 := mul_nonneg hA w0
    have tri := dist_triangle (f (s₁, t₁)) (f (s₁, t₂)) (f (s₂, t₂))
    nlinarith

end YangMillsGlobal

end
