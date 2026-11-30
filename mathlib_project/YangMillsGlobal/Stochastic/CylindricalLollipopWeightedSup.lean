/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLollipopScalarVersion

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import YangMillsGlobal.Stochastic.CylindricalKernelChaining

/-! # Short-lag weights for the scalar lollipop supremum -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

/-- On a short-lag rectangle, the weight is bounded by its upper endpoint.
The weighted supremum is measurable by evaluating the continuous field on
countably many chart points. -/
theorem measurable_weighted_lollipop_sup_and_eLpNorm_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    {R T κ : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hκ : 0 ≤ κ)
    {Q : Set (ℝ × ℝ)} (hQ : Q = Icc R (2 * R) ×ˢ Icc (0 : ℝ) T)
    (Z : (Q × Torus2) × Ω → ℝ) (hZ : Measurable Z) (hCont : ∀ ω, Continuous fun z => Z (z, ω))
    (hSup : AEStronglyMeasurable (fun ω => ⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ) P) :
    let Y (ω : Ω) := ⨆ z : Q × Torus2, ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z (z, ω)‖ₑ
    Measurable Y ∧ eLpNorm Y p P ≤ ENNReal.ofReal ((2 * R) ^ (κ / 2)) *
      eLpNorm (fun ω => ⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ) p P := by
  subst Q
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  intro Y
  let value (z : Q × Torus2) (ω : Ω) := ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z (z, ω)‖ₑ
  let chart := boxHeatRectanglePoint hR.le hT
  have hChart : Continuous chart := continuous_boxHeatRectanglePoint hR.le hT
  have hCover : Function.Surjective chart := surjective_boxHeatRectanglePoint hR hT
  have hLag : Continuous (fun z : Q × Torus2 => z.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hValue (ω : Ω) : Continuous (fun x => value (chart x) ω) := by
    have hEq : (fun x => value (chart x) ω) =
        fun x => ENNReal.ofReal ((chart x).1.1.1 ^ (κ / 2) * |Z (chart x, ω)|) := by
      funext x
      simp only [value, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hR.le.trans (chart x).1.2.1.1) (κ / 2))]
    rw [hEq]
    exact ENNReal.continuous_ofReal.comp (((hLag.comp hChart).rpow_const
      (fun x => Or.inl ((hR.trans_le (chart x).1.2.1.1).ne'))).mul
        (continuous_abs.comp ((hCont ω).comp hChart)))
  let grid (ω : Ω) := ⨆ (n : ℕ) (i : Fin 4 → Fin (2 ^ n + 1)), value (chart (dyadicBoxPoint n i)) ω
  have hGrid : Measurable grid := Measurable.iSup fun n => Measurable.iSup fun i =>
    measurable_const.mul (hZ.comp (measurable_const.prodMk measurable_id)).enorm
  have hY : Y = grid := by
    funext ω
    apply le_antisymm
    · refine iSup_le fun z => ?_
      obtain ⟨x, rfl⟩ := hCover z
      have closed : IsClosed {u | value (chart u) ω ≤ grid ω} :=
        isClosed_le (hValue ω) continuous_const
      apply closure_minimal _ closed (denseRange_dyadicBoxPoint 4 x)
      rintro _ ⟨⟨n, i⟩, rfl⟩
      exact le_iSup_of_le (f := fun m : ℕ => ⨆ j : Fin 4 → Fin (2 ^ m + 1),
        value (chart (dyadicBoxPoint m j)) ω) n
          (le_iSup (fun j => value (chart (dyadicBoxPoint n j)) ω) i)
    · exact iSup_le fun n => iSup_le fun i =>
        le_iSup (fun z => value z ω) (chart (dyadicBoxPoint n i))
  have hMeas : Measurable Y := hY ▸ hGrid
  refine ⟨hMeas, ?_⟩
  have hDom (ω : Ω) : Y ω ≤ ENNReal.ofReal ((2 * R) ^ (κ / 2)) *
      (⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ) := by
    refine iSup_le fun z => mul_le_mul' ?_ (le_iSup (fun v => ‖Z (v, ω)‖ₑ) z)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (hR.le.trans z.1.2.1.1) z.1.2.1.2 (by positivity))
  rw [← eLpNorm_const_mul_ennreal hSup]
  exact eLpNorm_mono_enorm hMeas.aestronglyMeasurable
    (fun ω => by simpa only [enorm_eq_self] using hDom ω)

/-- Absorb the covering cardinality, logarithmic point bound and curvature
loss into the short-lag powers in the uniform lollipop estimate (TeX
11593–11600). The threshold on `p` is uniform over the short-lag windows. -/
theorem lollipop_weighted_power_bound {κ δ : ℝ} (hκ : 0 < κ) (hδκ : δ ≤ κ / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R S T p : ℝ}, 0 < R → 2 * R ≤ S → S ≤ 1 → 0 ≤ T → T ≤ 1 →
      max 9 (24 / κ) ≤ p →
      (2 * R) ^ (κ / 2) * (((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R)) ^ p⁻¹) *
        S ^ (-δ) * (√(Real.log (2 / R)) + 1) ≤ C * R ^ (κ / 100) * S ^ (κ / 4) := by
  let c := 2 * (2 * Real.pi + 1) ^ 2
  let η := κ / 24
  let D := (2 : ℝ) ^ η / √(2 * η) + 1
  have hη : 0 < η := by dsimp [η]; positivity
  have hc : 1 ≤ c := by
    have hπ : 1 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
    dsimp [c]
    nlinarith only [sq_nonneg (2 * Real.pi), Real.pi_pos]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨(2 : ℝ) ^ (κ / 2) * c * D, by dsimp [D]; positivity, ?_⟩
  intro R S T p hR hRS hS hT hT₁ hp
  have hp₁ : 1 ≤ p := by
    exact (by norm_num : (1 : ℝ) ≤ 9).trans ((le_max_left _ _).trans hp)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  have hR₁ : R ≤ 1 := by linarith only [hR, hRS, hS]
  have hRleS : R ≤ S := by linarith only [hR, hRS]
  have hS₀ : 0 < S := hR.trans_le hRleS
  have hpκ : 2 / p ≤ κ / 12 := by
    have h := (div_le_iff₀ hκ).mp ((le_max_right (9 : ℝ) (24 / κ)).trans hp)
    apply (div_le_iff₀ hp₀).mpr
    linarith only [h]
  have hCount : (T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R) ≤ c * R ^ (-2 : ℝ) := by
    have ht : T / R + 1 ≤ 2 / R := by
      rw [show T / R + 1 = (T + R) / R by field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [hR₁, hT₁]) hR.le
    calc
      _ ≤ 2 / R * ((2 * Real.pi + 1) ^ 2 / R) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = c * R ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hR.le, show R ^ (2 : ℝ) = R ^ (2 : ℕ) by norm_cast]
        dsimp only [c]
        ring
  have hCard : (((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R)) ^ p⁻¹) ≤ c * R ^ (-κ / 12) := by
    calc
      _ ≤ (c * R ^ (-2 : ℝ)) ^ p⁻¹ :=
        Real.rpow_le_rpow (by positivity) hCount (inv_nonneg.mpr hp₀.le)
      _ = c ^ p⁻¹ * R ^ (-2 / p) := by
        rw [Real.mul_rpow (zero_le_one.trans hc) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
        rw [div_eq_mul_inv]
      _ ≤ c * R ^ (-κ / 12) := by
        apply mul_le_mul
        · simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hc ((inv_le_one₀ hp₀).2 hp₁)
        · exact Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by
            simp only [neg_div]
            exact neg_le_neg hpκ)
        · positivity
        · exact zero_le_one.trans hc
  have hLoss : S ^ (-δ) ≤ R ^ (-κ / 12) := by
    calc
      _ ≤ S ^ (-κ / 12) :=
        Real.rpow_le_rpow_of_exponent_ge hS₀ hS (by linarith only [hδκ])
      _ ≤ _ := by
        rw [show -κ / 12 = -(κ / 12) by ring, Real.rpow_neg hS₀.le, Real.rpow_neg hR.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow hR.le hRleS (by positivity))
  have hLog : √(Real.log (2 / R)) + 1 ≤ D * R ^ (-η) := by
    have hsqrt : √(Real.log (2 / R)) ≤ ((2 : ℝ) ^ η / √(2 * η)) * R ^ (-η) := by
      calc
        _ ≤ √((2 / R) ^ (2 * η) / (2 * η)) :=
          Real.sqrt_le_sqrt (Real.log_le_rpow_div (by positivity) (by positivity))
        _ = _ := by
          rw [Real.sqrt_div (Real.rpow_nonneg (by positivity) _),
            Real.sqrt_eq_rpow ((2 / R) ^ (2 * η)),
            ← Real.rpow_mul (show 0 ≤ 2 / R by positivity), show 2 * η * (1 / 2) = η by ring,
            Real.div_rpow (by positivity : (0 : ℝ) ≤ 2) hR.le, Real.rpow_neg hR.le]
          ring
    have hOne : 1 ≤ R ^ (-η) := by
      rw [← Real.rpow_zero R]
      exact Real.rpow_le_rpow_of_exponent_ge hR hR₁ (neg_nonpos.mpr hη.le)
    exact (add_le_add hsqrt hOne).trans_eq (by dsimp only [D]; ring)
  have hPow : R ^ (κ / 2) * R ^ (-κ / 12) * R ^ (-κ / 12) * R ^ (-η) ≤
      R ^ (κ / 100) * S ^ (κ / 4) := by
    simp only [← Real.rpow_add hR]
    calc
      _ ≤ R ^ (κ / 100 + κ / 4) :=
        Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by dsimp only [η]; linarith only [hκ])
      _ = R ^ (κ / 100) * R ^ (κ / 4) := Real.rpow_add hR _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le hRleS (by positivity)) (by positivity)
  calc
    _ ≤ (2 * R) ^ (κ / 2) * (c * R ^ (-κ / 12)) * R ^ (-κ / 12) * (D * R ^ (-η)) := by
      gcongr
    _ = ((2 : ℝ) ^ (κ / 2) * c * D) * (R ^ (κ / 2) * R ^ (-κ / 12) * R ^ (-κ / 12) * R ^ (-η)) := by
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hR.le]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by ring)

end YangMillsGlobal

end
