/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UnitInterval
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Finite parabolic-scale covers for the spatial lollipop parameter -/

public section

open Set

namespace YangMillsGlobal

/-- Cover the period-`2π` torus by projected real coordinate boxes of side at most
`√R`. The real lifts give the displacements needed for spatial moment bounds
within each box, including charts meeting the period seam. -/
theorem exists_unitBox_cover_torus2 {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ^ 2 ≤ (2 * Real.pi + 1) ^ 2 / R ∧
      ∃ chart : (Fin 2 → Fin N) → (Fin 2 → unitInterval) → (Fin 2 → ℝ),
        (∀ j, Continuous (chart j)) ∧
        (∀ y : Torus2, ∃ j x, torusProj (chart j x) = y) ∧
        ∀ j x y i, |chart j x i - chart j y i| ≤ √R * dist x y := by
  let L := 2 * Real.pi
  have hL : 0 < L := mul_pos (by norm_num) Real.pi_pos
  have hS : 0 < √R := Real.sqrt_pos.2 hR
  let N := ⌈L / √R⌉₊
  have hN : 0 < N := Nat.ceil_pos.2 (div_pos hL hS)
  have hNPos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
  have hNle : (N : ℝ) ≤ L / √R + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hL.le hS.le)).le
  have hS₁ : √R ≤ 1 := Real.sqrt_le_one.mpr hR₁
  have hScale : (N : ℝ) * √R ≤ L + 1 := by
    calc
      _ ≤ (L / √R + 1) * √R := mul_le_mul_of_nonneg_right hNle hS.le
      _ = L + √R := by rw [add_mul, div_mul_cancel₀ _ hS.ne', one_mul]
      _ ≤ L + 1 := add_le_add_right hS₁ L
  have hCard : (N : ℝ) ^ 2 ≤ (L + 1) ^ 2 / R := by
    have h := pow_le_pow_left₀ (mul_nonneg hNPos.le hS.le) hScale 2
    rw [mul_pow, Real.sq_sqrt hR.le] at h
    exact (le_div_iff₀ hR).2 h
  let w := L / (N : ℝ)
  have hw : 0 < w := div_pos hL hNPos
  have hwN : w * (N : ℝ) = L := div_mul_cancel₀ _ hNPos.ne'
  have hwR : w ≤ √R := by
    have hceil : L / √R ≤ (N : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hS, mul_comm] at hceil
    exact (div_le_iff₀ hNPos).2 hceil
  let chart (j : Fin 2 → Fin N) (x : Fin 2 → unitInterval) (i : Fin 2) : ℝ :=
    w * ((j i).val + (x i : ℝ))
  refine ⟨N, hN, hCard, chart, ?_, ?_, ?_⟩
  · intro j
    exact continuous_pi fun i => continuous_const.mul
      (continuous_const.add (continuous_subtype_val.comp (continuous_apply i)))
  · intro y
    let z (i : Fin 2) := AddCircle.equivIco L 0 (y i)
    let u (i : Fin 2) := (z i : ℝ) / w
    have hu₀ (i : Fin 2) : 0 ≤ u i := div_nonneg (z i).property.1 hw.le
    have huN (i : Fin 2) : u i < (N : ℝ) := by
      apply (div_lt_iff₀ hw).2
      simpa only [mul_comm (N : ℝ) w, hwN, zero_add] using (z i).property.2
    let j (i : Fin 2) : Fin N := ⟨⌊u i⌋₊, by
      exact_mod_cast (Nat.floor_le (hu₀ i)).trans_lt (huN i)⟩
    let x (i : Fin 2) : unitInterval := ⟨u i - (j i).val, sub_nonneg.mpr (Nat.floor_le (hu₀ i)),
      by linarith [Nat.lt_floor_add_one (u i)]⟩
    refine ⟨j, x, ?_⟩
    funext i
    have hLift : chart j x i = (z i : ℝ) := by
      change w * ((j i).val + ((z i : ℝ) / w - (j i).val)) = (z i : ℝ)
      rw [add_comm ((j i).val : ℝ), sub_add_cancel]
      field_simp [hw.ne']
    change ((chart j x i : ℝ) : AddCircle L) = y i
    rw [hLift]
    exact AddCircle.coe_equivIco
  · intro j x y i
    have hCoord : |(x i : ℝ) - (y i : ℝ)| ≤ dist x y := by
      rw [← Real.dist_eq, ← Subtype.dist_eq]
      exact (dist_pi_le_iff dist_nonneg).mp le_rfl i
    change |w * ((j i).val + (x i : ℝ)) - w * ((j i).val + (y i : ℝ))| ≤ _
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hw.le]
    exact mul_le_mul hwR hCoord (abs_nonneg _) hS.le

end YangMillsGlobal

end
