/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import YangMillsGlobal.Probability.CondLExpJensen

/-! # Conditional power inequality for `condLExp`

For `0 < θ ≤ 1`, `x ↦ x ^ θ` on `ℝ≥0∞` is a countable infimum of affine maps (tangent lines
at positive rationals), so conditional Jensen gives `E[X ^ θ | m] ≤ E[X | m] ^ θ` a.e.
Internal infrastructure.
-/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

/-- Tangent line inequality for `x ↦ x ^ θ`. -/
theorem rpow_le_tangent_aux {θ : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) {t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) :
    r ^ θ ≤ (1 - θ) * t ^ θ + θ * t ^ (θ - 1) * r := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ)
    (p₁ := t ^ θ) (p₂ := t ^ (θ - 1) * r) (by linarith) hθ0.le
    (Real.rpow_nonneg ht.le _) (mul_nonneg (Real.rpow_nonneg ht.le _) hr) (by ring)
  have e : (t ^ θ) ^ (1 - θ) * (t ^ (θ - 1) * r) ^ θ = r ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hr, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← mul_assoc, ← Real.rpow_add ht]
    have : θ * (1 - θ) + (θ - 1) * θ = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  rw [e] at h
  linarith

/-- Approximation of `r ^ θ` by tangent lines at positive rationals. -/
theorem exists_rat_tangent_lt_aux {θ : ℝ} (hθ0 : 0 < θ) {r : ℝ}
    (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (1 - θ) * (q : ℝ) ^ θ + θ * (q : ℝ) ^ (θ - 1) * r < r ^ θ + ε := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have hc : ContinuousAt (fun t : ℝ => t ^ θ) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr hθ0.le)
    have hc0 : (0:ℝ) ^ θ = 0 := Real.zero_rpow hθ0.ne'
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (show (0:ℝ) < min δ 1 / 2 by positivity)
    have hqpos : (0:ℝ) < q := hq0
    have hlt : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]
      have := min_le_left δ 1
      linarith
    have := hd hlt
    rw [Real.dist_eq, hc0, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hqpos _)] at this
    refine ⟨q, hqpos, ?_⟩
    have h1 : (1 - θ) * (q : ℝ) ^ θ ≤ (q : ℝ) ^ θ :=
      mul_le_of_le_one_left (Real.rpow_nonneg hqpos.le _) (by linarith)
    rw [hc0]
    nlinarith
  · have hc : ContinuousAt (fun t : ℝ => (1 - θ) * t ^ θ + θ * t ^ (θ - 1) * r) r := by
      have a1 : ContinuousAt (fun t : ℝ => t ^ θ) r :=
        Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')
      have a2 : ContinuousAt (fun t : ℝ => t ^ (θ - 1)) r :=
        Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')
      exact (a1.const_mul _).add ((a2.const_mul _).mul_const _)
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + δ / 2 by linarith)
    have hqpos : (0:ℝ) < q := lt_trans hpos hq1
    have hlt : dist (q : ℝ) r < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have := hd hlt
    rw [Real.dist_eq] at this
    refine ⟨q, hqpos, ?_⟩
    have e : (1 - θ) * r ^ θ + θ * r ^ (θ - 1) * r = r ^ θ := by
      have : r ^ (θ - 1) * r = r ^ θ := by
        rw [← Real.rpow_add_one hpos.ne']; ring_nf
      calc _ = (1 - θ) * r ^ θ + θ * (r ^ (θ - 1) * r) := by ring
        _ = r ^ θ := by rw [this]; ring
    simp only [e] at this
    have := (abs_lt.mp this).2
    linarith

/-- `x ↦ x ^ θ` on `ℝ≥0∞`, `0 < θ ≤ 1`, is a countable infimum of affine maps. -/
theorem rpow_eq_iInf_affine {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ a b : ℕ → ℝ≥0∞, ∀ x : ℝ≥0∞, x ^ θ = ⨅ i, (a i + b i * x) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  classical
  refine ⟨fun i => if 0 < (f i : ℝ) then ENNReal.ofReal ((1 - θ) * (f i : ℝ) ^ θ) else ⊤,
    fun i => if 0 < (f i : ℝ) then ENNReal.ofReal (θ * (f i : ℝ) ^ (θ - 1)) else 0, ?_⟩
  intro x
  by_cases hx : x = ⊤
  · subst hx
    rw [ENNReal.top_rpow_of_pos hθ0]
    refine le_antisymm (le_iInf fun i => ?_) le_top
    dsimp only
    split_ifs with h
    · have : ENNReal.ofReal (θ * (f i : ℝ) ^ (θ - 1)) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact mul_pos hθ0 (Real.rpow_pos_of_pos h _)
      rw [ENNReal.mul_top this, add_top]
    · simp
  · have hxr : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    set r := x.toReal with hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    rw [hxr, ENNReal.ofReal_rpow_of_nonneg hr0 hθ0.le]
    have key : ∀ i, 0 < (f i : ℝ) →
        ENNReal.ofReal ((1 - θ) * (f i : ℝ) ^ θ) + ENNReal.ofReal (θ * (f i : ℝ) ^ (θ - 1))
          * ENNReal.ofReal r
        = ENNReal.ofReal ((1 - θ) * (f i : ℝ) ^ θ + θ * (f i : ℝ) ^ (θ - 1) * r) := by
      intro i h
      rw [← ENNReal.ofReal_mul (mul_nonneg hθ0.le (Real.rpow_nonneg h.le _)),
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) (Real.rpow_nonneg h.le _))
          (mul_nonneg (mul_nonneg hθ0.le (Real.rpow_nonneg h.le _)) hr0)]
    apply le_antisymm
    · refine le_iInf fun i => ?_
      dsimp only
      by_cases h : 0 < (f i : ℝ)
      · simp only [h, ↓reduceIte]
        rw [key i h]
        exact ENNReal.ofReal_le_ofReal (rpow_le_tangent_aux hθ0 hθ1 h hr0)
      · simp only [h, ↓reduceIte]; simp
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨q, hq, hlt⟩ := exists_rat_tangent_lt_aux hθ0 hr0 (ε := ε) (by exact_mod_cast hε)
      obtain ⟨i, rfl⟩ := hf q
      refine iInf_le_of_le i ?_
      dsimp only
      simp only [hq, ↓reduceIte]
      rw [key i hq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (Real.rpow_nonneg hr0 _)
        (by positivity)]
      exact ENNReal.ofReal_le_ofReal hlt.le

/-- Conditional power inequality: `E[X ^ θ | m] ≤ E[X | m] ^ θ` for `0 < θ ≤ 1`. -/
theorem condLExp_rpow_le {Ω : Type*} {m₀ m : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    (hm : m ≤ m₀) [SigmaFinite (P.trim hm)] {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) :
    condLExp m P (fun ω => X ω ^ θ) ≤ᵐ[P] fun ω => condLExp m P X ω ^ θ := by
  obtain ⟨a, b, hab⟩ := rpow_eq_iInf_affine hθ0 hθ1
  exact condLExp_comp_le_of_eq_iInf_affine hm a b (φ := fun x => x ^ θ) hab hX

end YangMillsGlobal

end
