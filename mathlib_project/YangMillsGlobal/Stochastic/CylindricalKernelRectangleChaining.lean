/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleDirections
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Unit boxes at the heat scale for the lollipop rectangle -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

private theorem exists_fin_le_and_le_add_one {N : ℕ} (hN : 0 < N) {u : ℝ}
    (hu₀ : 0 ≤ u) (huN : u ≤ N) :
    ∃ j : Fin N, (j.val : ℝ) ≤ u ∧ u ≤ (j.val : ℝ) + 1 := by
  by_cases hu : u < N
  · have hj : ⌊u⌋₊ < N := by exact_mod_cast (Nat.floor_le hu₀).trans_lt hu
    exact ⟨⟨⌊u⌋₊, hj⟩, Nat.floor_le hu₀, (Nat.lt_floor_add_one u).le⟩
  · have hu' : u = (N : ℝ) := le_antisymm huN (le_of_not_gt hu)
    refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_, ?_⟩
    · rw [hu']
      exact_mod_cast Nat.sub_le N 1
    · rw [hu']
      exact_mod_cast (Nat.sub_add_cancel hN).ge

/-- Cover `[R, 2R] × [0, T]` by at most `T / R + 1` unit-box charts. Each chart
has both widths at most `R`, so its normalized coordinate distance stays bounded
independently of the aspect ratio of the original rectangle. -/
theorem exists_unitBox_cover_heatRectangle {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ T / R + 1 ∧
      ∃ chart : Fin N → (Fin 2 → unitInterval) → ℝ × ℝ,
        (∀ j, Continuous (chart j)) ∧
        (∀ j x, chart j x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T) ∧
        (∀ p ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∃ j x, chart j x = p) ∧
        ∀ j x y, (|(chart j x).1 - (chart j y).1| + |(chart j x).2 - (chart j y).2|) / R ≤
          2 * dist x y := by
  let N := ⌈T / R⌉₊
  have hN : 0 < N := Nat.ceil_pos.2 (div_pos hT hR)
  have hNle : (N : ℝ) ≤ T / R + 1 := (Nat.ceil_lt_add_one (div_nonneg hT.le hR.le)).le
  have hNPos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let w := T / (N : ℝ)
  have hw : 0 < w := div_pos hT hNPos
  have hwN : w * (N : ℝ) = T := div_mul_cancel₀ _ hNPos.ne'
  have hwR : w ≤ R := by
    have hceil : T / R ≤ (N : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hR, mul_comm] at hceil
    exact (div_le_iff₀ hNPos).mpr hceil
  let chart (j : Fin N) (x : Fin 2 → unitInterval) : ℝ × ℝ :=
    (R + R * (x 0 : ℝ), w * ((j.val : ℝ) + (x 1 : ℝ)))
  refine ⟨N, hN, hNle, chart, ?_, ?_, ?_, ?_⟩
  · intro j
    have hCoord (k : Fin 2) : Continuous (fun x : Fin 2 → unitInterval => (x k : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply k)
    exact (continuous_const.add (continuous_const.mul (hCoord 0))).prodMk
      (continuous_const.mul (continuous_const.add (hCoord 1)))
  · intro j x
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_add_of_nonneg_right (mul_nonneg hR.le (x 0).2.1)
    · calc
        _ ≤ R + R * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (x 0).2.2 hR.le)
        _ = _ := by ring
    · exact mul_nonneg hw.le (add_nonneg (Nat.cast_nonneg _) (x 1).2.1)
    · exact (mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (x 1).2.2).trans hj) hw.le).trans_eq hwN
  · intro p hp
    let u := p.2 / w
    have hu₀ : 0 ≤ u := div_nonneg hp.2.1 hw.le
    have huN : u ≤ N := by
      apply (div_le_iff₀ hw).mpr
      simpa only [mul_comm (N : ℝ) w, hwN] using hp.2.2
    obtain ⟨j, hj₁, hj₂⟩ := exists_fin_le_and_le_add_one hN hu₀ huN
    let x : unitInterval := ⟨(p.1 - R) / R, div_nonneg (sub_nonneg.mpr hp.1.1) hR.le,
      (div_le_iff₀ hR).mpr (by linarith [hp.1.2])⟩
    let y : unitInterval := ⟨u - (j.val : ℝ), sub_nonneg.mpr hj₁, by linarith⟩
    refine ⟨j, ![x, y], Prod.ext ?_ ?_⟩
    · change R + R * ((p.1 - R) / R) = p.1
      field_simp [hR.ne']
      ring
    · change w * ((j.val : ℝ) + (p.2 / w - (j.val : ℝ))) = p.2
      rw [add_comm (j.val : ℝ), sub_add_cancel]
      field_simp [hw.ne']
  · intro j x y
    have hCoord (k : Fin 2) : |(x k : ℝ) - (y k : ℝ)| ≤ dist x y := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]
      exact (dist_pi_le_iff dist_nonneg).mp le_rfl k
    have hFirst : |(chart j x).1 - (chart j y).1| = R * |(x 0 : ℝ) - (y 0 : ℝ)| := by
      change |R + R * (x 0 : ℝ) - (R + R * (y 0 : ℝ))| = _
      rw [show R + R * (x 0 : ℝ) - (R + R * (y 0 : ℝ)) = R * ((x 0 : ℝ) - (y 0 : ℝ)) by ring,
        abs_mul, abs_of_nonneg hR.le]
    have hSecond : |(chart j x).2 - (chart j y).2| = w * |(x 1 : ℝ) - (y 1 : ℝ)| := by
      change |w * ((j.val : ℝ) + (x 1 : ℝ)) - w * ((j.val : ℝ) + (y 1 : ℝ))| = _
      rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hw.le]
    rw [hFirst, hSecond, div_le_iff₀ hR]
    have hW := mul_le_mul_of_nonneg_right hwR (dist_nonneg (x := x) (y := y))
    linarith only [mul_le_mul_of_nonneg_left (hCoord 0) hR.le,
      mul_le_mul_of_nonneg_left (hCoord 1) hw.le, hW]

/-- Horizontal and fixed-terminal-time moment bounds control arbitrary increments on the
heat rectangle. The geometric argument takes place in the space of `Lᵖ` classes. -/
theorem eLpNorm_sub_le_of_heatRectangle_directions {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (X : ℝ × ℝ → Ω → E) {p R T A : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hA : 0 ≤ A)
    (hpoint : ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      eLpNorm (X x) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A)
    (hdir : ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      ∀ y ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      (x.2 = y.2 ∨ x.1 + x.2 = y.1 + y.2) →
      eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * √(|x.1 - y.1| / R))) :
    ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, ∀ y ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (4 * A * √(min ((|x.1 - y.1| + |x.2 - y.2|) / R) 1)) := by
  classical
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  let q := ENNReal.ofReal p
  let : Fact (1 ≤ q) := ⟨by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hMem (x : ℝ × ℝ) (hx : x ∈ Q) : MemLp (X x) q P :=
    (hpoint x hx).trans_lt ENNReal.ofReal_lt_top
  let f (x : ℝ × ℝ) : Lp E q P := if hx : x ∈ Q then (hMem x hx).toLp (X x) else 0
  have hf (x : ℝ × ℝ) (hx : x ∈ Q) : f x = (hMem x hx).toLp (X x) := dite_eq_left hx
  have hdist (x : ℝ × ℝ) (hx : x ∈ Q) (y : ℝ × ℝ) (hy : y ∈ Q) :
      dist (f x) (f y) = (eLpNorm (X x - X y) q P).toReal := by
    rw [Lp.dist_def, hf x hx, hf y hy]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hMem x hx).coeFn_toLp, (hMem y hy).coeFn_toLp] with ω hxω hyω
    change (↑((hMem x hx).toLp (X x)) : Ω → E) ω -
      (↑((hMem y hy).toLp (X y)) : Ω → E) ω = X x ω - X y ω
    rw [hxω, hyω]
  have hbound (x : ℝ × ℝ) (hx : x ∈ Q) : dist (f x) 0 ≤ A := by
    rw [dist_zero_right, hf x hx, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hA (hpoint x hx)
  have hdir' (x : ℝ × ℝ) (hx : x ∈ Q) (y : ℝ × ℝ) (hy : y ∈ Q)
      (h : x.2 = y.2 ∨ x.1 + x.2 = y.1 + y.2) :
      dist (f x) (f y) ≤ A * √(|x.1 - y.1| / R) := by
    rw [hdist x hx y hy]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA (Real.sqrt_nonneg _)) (hdir x hx y hy h)
  intro x hx y hy
  have h := rectangle_directions_holder f 0 hR hA hbound
    (fun x hx y hy h => hdir' x hx y hy (.inl h))
    (fun x hx y hy h => hdir' x hx y hy (.inr h)) x hx y hy
  rw [hdist x hx y hy] at h
  have hfinite : eLpNorm (X x - X y) q P ≠ ∞ := ((hMem x hx).sub (hMem y hy)).eLpNorm_ne_top
  change eLpNorm (X x - X y) q P ≤ _
  exact (ENNReal.ofReal_toReal hfinite).symm.le.trans (ENNReal.ofReal_le_ofReal h)

/-- Supremum moment over the heat rectangle from pointwise and directional moments.
The aspect ratio enters through the `1/p` power of the number of unit-box charts. -/
theorem eLpNorm_iSup_heatRectangle_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (X V : ℝ × ℝ → Ω → E) {p R T A : ℝ} (hp : 1 ≤ p)
    (hR : 0 < R) (hT : 0 < T) (hA : 0 ≤ A)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun x => V x ω) (Icc R (2 * R) ×ˢ Icc (0 : ℝ) T))
    (he : ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T, V x =ᵐ[P] X x)
    (hpoint : ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      eLpNorm (X x) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A)
    (hdir : ∀ x ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      ∀ y ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T,
      (x.2 = y.2 ∨ x.1 + x.2 = y.1 + y.2) →
      eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * √(|x.1 - y.1| / R))) :
    let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
    AEStronglyMeasurable (fun ω => ⨆ x : Q, ‖V x ω‖ₑ) P ∧
      eLpNorm (fun ω => ⨆ x : Q, ‖V x ω‖ₑ) (ENNReal.ofReal p) P ≤
        (ENNReal.ofReal (T / R + 1)) ^ p⁻¹ *
          (ENNReal.ofReal (4 * A * √2) * (2 : ℝ≥0∞) ^ (2 / p) *
            (1 - (2 : ℝ≥0∞) ^ (2 / p - 1 / 2))⁻¹ + ENNReal.ofReal A) := by
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  let q := ENNReal.ofReal p
  let C := 4 * A * √2
  let B := ENNReal.ofReal C * (2 : ℝ≥0∞) ^ (2 / p) *
    (1 - (2 : ℝ≥0∞) ^ (2 / p - 1 / 2))⁻¹ + ENNReal.ofReal A
  change AEStronglyMeasurable (fun ω => ⨆ x : Q, ‖V x ω‖ₑ) P ∧
    eLpNorm (fun ω => ⨆ x : Q, ‖V x ω‖ₑ) q P ≤ (ENNReal.ofReal (T / R + 1)) ^ p⁻¹ * B
  obtain ⟨N, _, hN, chart, hcont, hmem, hcover, hdist⟩ := exists_unitBox_cover_heatRectangle hR hT
  have hX (j : Fin N) (x : Fin 2 → unitInterval) : AEStronglyMeasurable (X (chart j x)) P := by
    have h : MemLp (X (chart j x)) q P := (hpoint _ (hmem j x)).trans_lt ENNReal.ofReal_lt_top
    exact h.aestronglyMeasurable
  let Y (j : Fin N) (x : Fin 2 → unitInterval) := (hX j x).mk (X (chart j x))
  let U (j : Fin N) (ω : Ω) := ⨆ x, ‖V (chart j x) ω‖ₑ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbox (j : Fin N) : AEStronglyMeasurable (U j) P ∧ eLpNorm (U j) q P ≤ B := by
    let a : Fin 2 → unitInterval := fun _ => 0
    have hce : ∀ᵐ ω ∂P, Continuous (fun x => V (chart j x) ω) :=
      hc.mono fun _ hω => hω.comp_continuous (hcont j) (hmem j)
    have hae (x : Fin 2 → unitInterval) : V (chart j x) =ᵐ[P] Y j x :=
      (he _ (hmem j x)).trans (hX j x).ae_eq_mk
    have hrep (x : Fin 2 → unitInterval) : X (chart j x) =ᵐ[P] Y j x := (hX j x).ae_eq_mk
    have hmom (x y : Fin 2 → unitInterval) : eLpNorm (Y j x - Y j y) q P ≤
        ENNReal.ofReal (C * dist x y ^ (1 / 2 : ℝ)) := by
      rw [← eLpNorm_congr_ae ((hrep x).sub (hrep y))]
      refine (eLpNorm_sub_le_of_heatRectangle_directions X hp hR hA hpoint hdir
        _ (hmem j x) _ (hmem j y)).trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ 4 * A * √(2 * dist x y) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((min_le_left _ _).trans (hdist j x y))) (by positivity)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (dist x y)]
          simp only [C, mul_assoc]
    obtain ⟨hm, hb⟩ := eLpNorm_iSup_continuous_unitBox_le (Y j) (fun x => V (chart j x)) a
      (fun x => (hX j x).stronglyMeasurable_mk) hce hae hp (by norm_num) hC hmom
    refine ⟨hm, hb.trans (add_le_add le_rfl ?_)⟩
    exact (eLpNorm_congr_ae (hrep a)).ge.trans (hpoint _ (hmem j a))
  have hs (ω : Ω) : (⨆ x : Q, ‖V x ω‖ₑ) = ⨆ j, U j ω := by
    apply le_antisymm
    · apply iSup_le
      intro x
      obtain ⟨j, y, hy⟩ := hcover x x.property
      rw [← hy]
      exact le_iSup_of_le j (le_iSup (fun y => ‖V (chart j y) ω‖ₑ) y)
    · apply iSup_le
      intro j
      exact iSup_le fun y => le_iSup (fun x : Q => ‖V x ω‖ₑ) ⟨chart j y, hmem j y⟩
  simp_rw [hs]
  obtain ⟨hm, hb⟩ := eLpNorm_iSup_ennreal_le (fun j => (hbox j).1) (by linarith : 0 < p)
    (fun j => (hbox j).2)
  refine ⟨hm, hb.trans ?_⟩
  have hN' : (N : ℝ≥0∞) ≤ ENNReal.ofReal (T / R + 1) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN
  rw [Fintype.card_fin]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hN' (inv_nonneg.mpr (zero_le_one.trans hp))) le_rfl

end YangMillsGlobal

end
