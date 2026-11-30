/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLollipopTorusBoxes
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleChaining
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Data.Fin.Tuple.Basic

/-! # Chaining on a terminal slab and the torus at separate scales -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

private theorem exists_unitBox_cover_terminalSlab {R T a b : ℝ}
    (hR : 0 < R) (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ T / R + 1 ∧
      ∃ chart : Fin N → (Fin 2 → unitInterval) → Icc a b,
        (∀ j, Continuous (chart j)) ∧ (∀ t, ∃ j x, chart j x = t) ∧
        ∀ j x y, |(chart j x : ℝ) - (chart j y : ℝ)| / R ≤ 2 * dist x y := by
  obtain ⟨N, hN, hCard, c, hc, hcIn, hcCover, hcDist⟩ :=
    exists_unitBox_cover_heatRectangle hR hT
  let f (j : Fin N) (x : Fin 2 → unitInterval) := min b (a + (c j x).2)
  have hf (j : Fin N) (x : Fin 2 → unitInterval) : f j x ∈ Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (hcIn j x).2.1), min_le_left _ _⟩
  let chart (j : Fin N) (x : Fin 2 → unitInterval) : Icc a b := ⟨f j x, hf j x⟩
  refine ⟨N, hN, hCard, chart, ?_, ?_, ?_⟩
  · intro j
    exact (continuous_const.min (continuous_const.add (hc j).snd)).subtype_mk _
  · intro t
    have ht : ((R, (t : ℝ) - a) : ℝ × ℝ) ∈ Icc R (2 * R) ×ˢ Icc (0 : ℝ) T :=
      ⟨⟨le_rfl, by linarith only [hR]⟩,
        ⟨sub_nonneg.mpr t.2.1, (sub_le_self _ ha).trans (t.2.2.trans hb)⟩⟩
    obtain ⟨j, x, hj⟩ := hcCover _ ht
    refine ⟨j, x, Subtype.ext ?_⟩
    change min b (a + (c j x).2) = (t : ℝ)
    rw [congrArg Prod.snd hj, show a + ((t : ℝ) - a) = (t : ℝ) by ring,
      min_eq_right t.2.2]
  · intro j x y
    have hL : |f j x - f j y| ≤ |(c j x).2 - (c j y).2| := by
      have h := abs_min_sub_min_le_max b (a + (c j x).2) b (a + (c j y).2)
      rw [sub_self, abs_zero, add_sub_add_left_eq_sub, max_eq_right (abs_nonneg _)] at h
      exact h
    exact (div_le_div_of_nonneg_right
      (hL.trans (le_add_of_nonneg_left (abs_nonneg _))) hR.le).trans (hcDist j x y)

/-- The supremum of a continuous scalar field on a terminal slab and torus
is controlled by box chaining with independent widths in time and space.
The spatial box width is the square root of the smoothing time. -/
theorem eLpNorm_iSup_terminalSlab_torus_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R r T a b A B p : ℝ} (hR : 0 < R) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Z : (Icc a b × Torus2) × Ω → ℝ) (hZ : Measurable Z)
    (hCont : ∀ ω, Continuous fun z => Z (z, ω))
    (hPoint : ∀ t x, eLpNorm (fun ω => Z ((t, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A)
    (hInc : ∀ (s t : Icc a b) (x y : Fin 2 → ℝ),
      eLpNorm (fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * (|(s : ℝ) - t| / R) +
          B * ((|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r))) :
    let Y (ω : Ω) := ⨆ z : Icc a b × Torus2, ‖Z (z, ω)‖ₑ
    let K := 2 * (A + B)
    AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
      (ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / r))) ^ p⁻¹ *
        (ENNReal.ofReal K * (2 : ℝ≥0∞) ^ (4 / p) *
          (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A) := by
  intro Y K
  obtain ⟨N, _, hN, ct, hct, htCover, htDist⟩ :=
    exists_unitBox_cover_terminalSlab hR hT ha hab hb
  obtain ⟨M, _, hM, cs, hcs, hsCover, hsDist⟩ := exists_unitBox_cover_torus2 hr hr₁
  let ι := Fin N × (Fin 2 → Fin M)
  let lo (x : Fin 4 → unitInterval) (j : Fin 2) := x (Fin.castAdd 2 j)
  let hi (x : Fin 4 → unitInterval) (j : Fin 2) := x (Fin.natAdd 2 j)
  have hlo : Continuous lo := continuous_pi fun j => continuous_apply (Fin.castAdd 2 j)
  have hhi : Continuous hi := continuous_pi fun j => continuous_apply (Fin.natAdd 2 j)
  have hloD (x y : Fin 4 → unitInterval) : dist (lo x) (lo y) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Fin.castAdd 2 j)
  have hhiD (x y : Fin 4 → unitInterval) : dist (hi x) (hi y) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Fin.natAdd 2 j)
  let chart (i : ι) (x : Fin 4 → unitInterval) : Icc a b × Torus2 :=
    (ct i.1 (lo x), torusProj (cs i.2 (hi x)))
  have hChart (i : ι) : Continuous (chart i) :=
    ((hct i.1).comp hlo).prodMk
      (torusProj_isOpenQuotientMap.continuous.comp ((hcs i.2).comp hhi))
  have hCover (z : Icc a b × Torus2) : ∃ i x, chart i x = z := by
    obtain ⟨i, u, hu⟩ := htCover z.1
    obtain ⟨j, v, hv⟩ := hsCover z.2
    refine ⟨(i, j), Fin.append u v, Prod.ext ?_ ?_⟩
    · change ct i (lo (Fin.append u v)) = z.1
      rw [show lo (Fin.append u v) = u from funext fun k => Fin.append_left u v k]
      exact hu
    · change torusProj (cs j (hi (Fin.append u v))) = z.2
      rw [show hi (Fin.append u v) = v from funext fun k => Fin.append_right u v k]
      exact hv
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let U (i : ι) (ω : Ω) := ⨆ x : Fin 4 → unitInterval, ‖Z (chart i x, ω)‖ₑ
  let D := ENNReal.ofReal K * (2 : ℝ≥0∞) ^ (4 / p) *
    (1 - (2 : ℝ≥0∞) ^ (4 / p - 1))⁻¹ + ENNReal.ofReal A
  have hBox (i : ι) : AEStronglyMeasurable (U i) P ∧
      eLpNorm (U i) (ENNReal.ofReal p) P ≤ D := by
    let X (x : Fin 4 → unitInterval) (ω : Ω) := Z (chart i x, ω)
    have hX (x : Fin 4 → unitInterval) : StronglyMeasurable (X x) :=
      (hZ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    have hC (ω : Ω) : Continuous (fun x => X x ω) := (hCont ω).comp (hChart i)
    have hMom (x y : Fin 4 → unitInterval) :
        eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (K * dist x y ^ (1 : ℝ)) := by
      let s := (chart i x).1
      let t := (chart i y).1
      let v := cs i.2 (hi x)
      let w := cs i.2 (hi y)
      have hTime : |(s : ℝ) - t| / R ≤ 2 * dist x y :=
        (htDist i.1 (lo x) (lo y)).trans (mul_le_mul_of_nonneg_left (hloD x y) zero_le_two)
      have hCoord (j : Fin 2) : |v j - w j| ≤ Real.sqrt r * dist x y :=
        (hsDist i.2 (hi x) (hi y) j).trans
          (mul_le_mul_of_nonneg_left (hhiD x y) (Real.sqrt_nonneg _))
      have hSpace : (|v 0 - w 0| + |v 1 - w 1|) / Real.sqrt r ≤ 2 * dist x y := by
        apply (div_le_iff₀ (Real.sqrt_pos.2 hr)).2
        exact (add_le_add (hCoord 0) (hCoord 1)).trans_eq (by ring)
      change eLpNorm (fun ω => Z ((s, torusProj v), ω) - Z ((t, torusProj w), ω))
        (ENNReal.ofReal p) P ≤ _
      refine (hInc s t v w).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_one]
      calc
        _ ≤ A * (2 * dist x y) + B * (2 * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left hTime hA) (mul_le_mul_of_nonneg_left hSpace hB)
        _ = _ := by dsimp only [K]; ring
    have h := eLpNorm_iSup_continuous_unitBox_le X X (fun _ => (0 : unitInterval)) hX
      (Eventually.of_forall hC) (fun _ => EventuallyEq.rfl) hp zero_le_one hK hMom
    exact ⟨h.1, h.2.trans (add_le_add_right (hPoint (chart i (fun _ => 0)).1 _) _)⟩
  have hY : Y = fun ω => ⨆ i, U i ω := by
    funext ω
    apply le_antisymm
    · refine iSup_le fun z => ?_
      obtain ⟨i, x, rfl⟩ := hCover z
      exact le_iSup_of_le i (le_iSup (fun y => ‖Z (chart i y, ω)‖ₑ) x)
    · exact iSup_le fun i => iSup_le fun x => le_iSup (fun z => ‖Z (z, ω)‖ₑ) (chart i x)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hMeas, hBound⟩ := eLpNorm_iSup_ennreal_le (fun i => (hBox i).1) hp₀
    (fun i => (hBox i).2)
  have hCard : (Fintype.card ι : ℝ≥0∞) ≤
      ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / r)) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hId : Fintype.card ι = N * M ^ 2 := by simp [ι]
    rw [hId, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul hN hM (sq_nonneg _) (by positivity)
  rw [hY]
  exact ⟨hMeas, hBound.trans (mul_le_mul_left
    (ENNReal.rpow_le_rpow hCard (inv_nonneg.mpr hp₀.le)) _)⟩

end YangMillsGlobal

end
