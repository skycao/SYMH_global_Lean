/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabSupremum
public import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Control the physical negative Hölder norm by scalar slab tests -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ}

private theorem inner_flatHeatEvolution_slab_eq_slabLagBandHeatTest
    (U : (Icc a b × Torus2) × Ω → E) {ω : Ω} (hU : Continuous fun p => U (p, ω))
    {r : ℝ} (hr : 0 < r) (v : E) (t : Icc a b) (x : Torus2) :
    let f : C(Torus2, E) :=
      ⟨fun y => U ((t, y), ω), hU.comp (continuous_const.prodMk continuous_id)⟩
    inner ℝ v (flatHeatEvolution r.toNNReal f x) =
      slabLagBandHeatTest U hr v ((t, x), ω) := by
  intro f
  have hr' : (0 : ℝ) < r.toNNReal := by rw [Real.coe_toNNReal _ hr.le]; exact hr
  rw [flatHeatEvolution_apply_pos_kernel_sub hr', Real.coe_toNNReal _ hr.le]
  have hInt : Integrable (fun y : Torus2 => torusHeatKernel r (x - y) • f y) volume :=
    ((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)
      |>.smul f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_inner hInt]
  unfold slabLagBandHeatTest
  apply integral_congr_ae
  filter_upwards [] with y
  rw [torusHeatSmoothingTest_apply, real_inner_smul_right, real_inner_smul_left]
  rfl

/-- The actual negative Hölder norm of a physical torus section is dominated
by the sum of its weighted scalar heat-test suprema over the dyadic radii
and the coordinates of an orthonormal basis. -/
theorem negHolderNorm_torusContinuousTestDual_le_slabLagBandHeatTests
    {κ : ℝ} (hκ : 0 < κ)
    (U : (Icc a b × Torus2) × Ω → E) {ω : Ω} (hU : Continuous fun p => U (p, ω))
    (t : Icc a b) :
    let e := stdOrthonormalBasis ℝ E
    let r := cylindricalDyadicRadius 1
    let hr (m : ℕ) := cylindricalDyadicRadius_pos one_pos m
    let f : C(Torus2, E) :=
      ⟨fun y => U ((t, y), ω), hU.comp (continuous_const.prodMk continuous_id)⟩
    negHolderNorm (-κ) (torusContinuousTestDual f) ≤ ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) *
      ∑ i, ∑' m : ℕ, ENNReal.ofReal (r m ^ (κ / 2)) *
        ⨆ z : Icc a b × Torus2, ‖slabLagBandHeatTest U (hr m) (e i) (z, ω)‖ₑ := by
  intro e r hr f
  refine (negHolderNorm_torusContinuousTestDual_le_dyadic_heatEvolution hκ f).trans
    (mul_le_mul_right (iSup_le fun m => ?_) _)
  let g := flatHeatEvolution (Real.toNNReal (r m)) f
  rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  have hNorm : ‖g x‖ₑ ≤ ∑ i, ‖inner ℝ (e i) (g x)‖ₑ := calc
    _ = ‖∑ i, inner ℝ (e i) (g x) • e i‖ₑ := congrArg enorm (e.sum_repr' (g x)).symm
    _ ≤ ∑ i, ‖inner ℝ (e i) (g x) • e i‖ₑ := enorm_sum_le _ _
    _ = _ := by simp only [← ofReal_norm, norm_smul, e.orthonormal.norm_eq_one, mul_one]
  calc
    _ ≤ ENNReal.ofReal (r m ^ (κ / 2)) * ∑ i, ‖inner ℝ (e i) (g x)‖ₑ :=
      mul_le_mul_right hNorm _
    _ = ∑ i, ENNReal.ofReal (r m ^ (κ / 2)) * ‖inner ℝ (e i) (g x)‖ₑ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hEq : inner ℝ (e i) (g x) = slabLagBandHeatTest U (hr m) (e i) ((t, x), ω) :=
        inner_flatHeatEvolution_slab_eq_slabLagBandHeatTest U hU (hr m) (e i) t x
      rw [hEq]
      exact (mul_le_mul_right (le_iSup (fun z => ‖slabLagBandHeatTest U (hr m) (e i) (z, ω)‖ₑ)
        (t, x)) _).trans (le_tsum (fun n : ℕ =>
          ENNReal.ofReal (r n ^ (κ / 2)) *
            ⨆ z : Icc a b × Torus2, ‖slabLagBandHeatTest U (hr n) (e i) (z, ω)‖ₑ) m)

/-- A first-moment majorant of the physical section norms from the weighted
scalar slab moments. The same majorant works at every terminal time. -/
theorem exists_negHolder_majorant_of_slabLagBandHeatTest_moments
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ p α : ℝ} (hκ : 0 < κ) (hp : 1 ≤ p) (hα : 0 < α) (B : ℝ≥0∞)
    (U : (Icc a b × Torus2) × Ω → E) (hU : ∀ ω, Continuous fun z => U (z, ω)) :
    let e := stdOrthonormalBasis ℝ E
    let r := cylindricalDyadicRadius 1
    let hr (m : ℕ) := cylindricalDyadicRadius_pos one_pos m
    let Y (i : Fin (Module.finrank ℝ E)) (m : ℕ) (ω : Ω) :=
      ENNReal.ofReal (r m ^ (κ / 2)) *
        ⨆ z : Icc a b × Torus2, ‖slabLagBandHeatTest U (hr m) (e i) (z, ω)‖ₑ
    (∀ i m, AEStronglyMeasurable (Y i m) P) →
    (∀ i m, eLpNorm (Y i m) (ENNReal.ofReal p) P ≤ B * ENNReal.ofReal (r m) ^ α) →
    ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
      (∀ ω (t : Icc a b),
        let f : C(Torus2, E) :=
          ⟨fun x => U ((t, x), ω), (hU ω).comp (continuous_const.prodMk continuous_id)⟩
        negHolderNorm (-κ) (torusContinuousTestDual f) ≤ D ω) ∧
      (∫⁻ ω, D ω ∂P) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) * (Module.finrank ℝ E : ℝ≥0∞) *
          (B * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹)) := by
  intro e r hr Y hY hB
  let C := ENNReal.ofReal ((2 : ℝ) ^ (κ / 2))
  let Z (i : Fin (Module.finrank ℝ E)) (ω : Ω) := ∑' m, Y i m ω
  let D (ω : Ω) := C * ∑ i, Z i ω
  have hSum (i : Fin (Module.finrank ℝ E)) :=
    lintegral_tsum_cylindricalDyadicRadius_le hp hα (fun m => (hY i m).aemeasurable) B (hB i)
  have hZ (i : Fin (Module.finrank ℝ E)) : AEMeasurable (Z i) P := (hSum i).1
  refine ⟨D, aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ => hZ i),
    fun ω t => negHolderNorm_torusContinuousTestDual_le_slabLagBandHeatTests hκ U (hU ω) t, ?_⟩
  dsimp only [D]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => hZ i]
  calc
    _ ≤ C * ∑ _i : Fin (Module.finrank ℝ E),
        B * ((2 : ℝ≥0∞) ^ (-α) * (1 - (2 : ℝ≥0∞) ^ (-α))⁻¹) :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ => (hSum i).2) _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]


/-- Scalar point and joint increment moments with the lag-band smoothing
gain give an integrable negative Hölder majorant on the actual slab. -/
theorem exists_negHolder_majorant_of_slabLagBandHeatTest_point_and_increment
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a b N A p : ℝ},
      0 < T → T ≤ 1 → 0 ≤ a → a ≤ b → b ≤ T → 1 ≤ N → 0 ≤ A → 8 / κ ≤ p →
      ∀ {U : (Icc a b × Torus2) × Ω → E}, Measurable U →
        ∀ (hCont : ∀ ω, Continuous fun z => U (z, ω)),
        (∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ v : E, ‖v‖ = 1 →
          let Z := slabLagBandHeatTest U hr v
          let L := A * min 1 (N * Real.sqrt r)⁻¹
          (∀ t x, eLpNorm (fun ω => Z ((t, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal L) ∧
            ∀ (s t : Icc a b) (x y : Fin 2 → ℝ),
              eLpNorm (fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω))
                (ENNReal.ofReal p) P ≤ ENNReal.ofReal
                  (L * (N ^ 2 * |(s : ℝ) - t| + (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r))) →
        ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
          (∀ ω (t : Icc a b),
            let f : C(Torus2, E) :=
              ⟨fun x => U ((t, x), ω), (hCont ω).comp (continuous_const.prodMk continuous_id)⟩
            negHolderNorm (-κ) (torusContinuousTestDual f) ≤ D ω) ∧
          (∫⁻ ω, D ω ∂P) ≤ ENNReal.ofReal (C * A * N ^ (-κ / 4)) := by
  obtain ⟨K, hK, hBox⟩ := exists_eLpNorm_iSup_terminalSlab_torus_le_dyadic_decay (P := P)
  let α := κ / 8
  have hα : 0 < α := by dsimp only [α]; positivity
  let d := Module.finrank ℝ E
  let bα : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α)
  let G := bα * (1 - bα)⁻¹
  have hbα : bα < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hG : G ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hbα.le)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hbα).ne')
  let F := ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) * (d : ℝ≥0∞) * G
  have hF : F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top d)) hG
  let C := (F.toReal + 1) * K
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro T a b N A p hT₀ hT ha hab hbT hN hA hp U hU hCont hMom
  have hp₁ : 1 ≤ p := le_trans (by norm_num : (1 : ℝ) ≤ 8)
    (((le_div_iff₀ hκ).2 (by linarith only [hκ₁])).trans hp)
  let R := cylindricalDyadicRadius 1
  let e := stdOrthonormalBasis ℝ E
  let B₀ := K * A * N ^ (-κ / 4)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hRadius (m : ℕ) : 0 < R m := cylindricalDyadicRadius_pos one_pos m
  have hBound (i : Fin d) (m : ℕ) :
      let Y (ω : Ω) := ENNReal.ofReal (R m ^ (κ / 2)) *
        ⨆ z : Icc a b × Torus2, ‖slabLagBandHeatTest U (hRadius m) (e i) (z, ω)‖ₑ
      AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
        ENNReal.ofReal B₀ * ENNReal.ofReal (R m) ^ α := by
    intro Y
    let r := R m
    have hr : 0 < r := hRadius m
    have hr₁ : r ≤ 1 := by
      have h := two_mul_cylindricalDyadicRadius_le one_pos m
      dsimp only [r, R] at hr ⊢
      linarith only [hr, h]
    obtain ⟨hPoint, hInc⟩ := hMom hr hr₁ (e i) (e.orthonormal.norm_eq_one i)
    obtain ⟨hY, hYb⟩ := hBox hκ hκ₁ hN hr hr₁ hT₀ hT ha hab hbT hA hp
      (slabLagBandHeatTest U hr (e i)) (measurable_slabLagBandHeatTest hU hr (e i))
      (fun ω => continuous_slabLagBandHeatTest (hCont ω) hr (e i)) hPoint hInc
    refine ⟨hY, hYb.trans_eq ?_⟩
    change ENNReal.ofReal (B₀ * r ^ α) = ENNReal.ofReal B₀ * ENNReal.ofReal r ^ α
    rw [ENNReal.ofReal_rpow_of_nonneg hr.le hα.le, ← ENNReal.ofReal_mul hB₀]
  obtain ⟨D, hD, hDom, hDint⟩ :=
    exists_negHolder_majorant_of_slabLagBandHeatTest_moments hκ hp₁ hα (ENNReal.ofReal B₀)
      U hCont (fun i m => (hBound i m).1) (fun i m => (hBound i m).2)
  refine ⟨D, hD, hDom, hDint.trans ?_⟩
  calc
    _ = F * ENNReal.ofReal B₀ := by dsimp only [F, G, bα, d]; ac_rfl
    _ = ENNReal.ofReal (F.toReal * B₀) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hF]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB₀).trans_eq ?_
      dsimp only [B₀, C]
      ring)

end YangMillsGlobal

end
