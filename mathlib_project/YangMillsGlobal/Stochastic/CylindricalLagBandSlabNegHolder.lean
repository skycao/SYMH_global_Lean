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

end YangMillsGlobal

end
