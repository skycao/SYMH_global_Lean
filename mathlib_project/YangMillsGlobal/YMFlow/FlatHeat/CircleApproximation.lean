module

public import YangMillsGlobal.YMFlow.FlatHeat.CircleKernel
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The circle heat kernel as a scaled Gaussian average -/

public section

open MeasureTheory Filter
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral has a fixed density, so elapsed time zero is an ordinary parameter value. -/
@[expose] noncomputable def circleGaussianAverage (f : C(AddCircle (2 * Real.pi), E)) (t : ℝ) : E :=
  (Real.sqrt Real.pi)⁻¹ • ∫ y : ℝ, Real.exp (-y^2) •
    f ((Real.sqrt (4*t) * y : ℝ) : AddCircle (2 * Real.pi))

theorem circleGaussianAverage_zero (f : C(AddCircle (2 * Real.pi), E)) :
    circleGaussianAverage f 0 = f 0 := by
  simp only [circleGaussianAverage, mul_zero, Real.sqrt_zero, zero_mul, AddCircle.coe_zero,
    integral_smul_const]
  have hg := integral_gaussian (1 : ℝ)
  simp only [neg_one_mul, div_one] at hg
  rw [hg, inv_smul_smul₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

omit [CompleteSpace E] in
theorem continuous_circleGaussianAverage (f : C(AddCircle (2 * Real.pi), E)) :
    Continuous (circleGaussianAverage f) := by
  let F (t y : ℝ) := Real.exp (-y^2) • f ((Real.sqrt (4*t) * y : ℝ) : AddCircle (2*Real.pi))
  have hg : Integrable (fun y : ℝ => Real.exp (-y^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
  have hF (t : ℝ) : Continuous (F t) := by
    dsimp [F]
    fun_prop
  have hparam (y : ℝ) : Continuous (fun t => F t y) := by
    dsimp [F]
    fun_prop
  apply Continuous.const_smul
  apply continuous_of_dominated (F := F) (bound := fun y => Real.exp (-y^2) * ‖f‖)
    (fun t => (hF t).aestronglyMeasurable) _ (hg.mul_const ‖f‖) (Eventually.of_forall hparam)
  intro t
  exact Eventually.of_forall fun y => (norm_smul_le _ _).trans (by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_nonneg _))

theorem circleGaussianAverage_eq (f : C(AddCircle (2 * Real.pi), E)) {t : ℝ} (ht : 0 < t) :
    circleGaussianAverage f t = ∫ z, circleHeatKernel t z • f z := by
  rw [integral_circleHeatKernel_smul t ht]
  let b := Real.sqrt (4*t)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hsq : b^2 = 4*t := Real.sq_sqrt (by positivity)
  let G (v : ℝ) := Real.exp (-v^2/(4*t)) • f (v : AddCircle (2*Real.pi))
  have hg (y : ℝ) : -(b*y)^2/(4*t) = -y^2 := by
    rw [mul_pow, hsq]
    field_simp
  change (Real.sqrt Real.pi)⁻¹ • (∫ y : ℝ, Real.exp (-y^2) • f ((b*y : ℝ) : AddCircle _)) =
    (Real.sqrt (4*Real.pi*t))⁻¹ • ∫ y, G y
  have hnorm : Real.sqrt (4*Real.pi*t) = Real.sqrt Real.pi * b := by
    rw [show 4*Real.pi*t = Real.pi*(4*t) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hchange := Measure.integral_comp_mul_left G b
  simp only [G, hg, abs_of_pos (inv_pos.mpr hb)] at hchange
  rw [hchange, smul_smul, hnorm, mul_inv]

theorem integral_circleHeatKernel_eq_gaussianReal {t : ℝ} (ht : 0 < t)
    (f : C(AddCircle (2 * Real.pi), E)) : (∫ z, circleHeatKernel t z • f z) =
      ∫ y : ℝ, f (y : AddCircle (2 * Real.pi)) ∂ProbabilityTheory.gaussianReal 0 (2*t.toNNReal) := by
  rw [integral_circleHeatKernel_smul t ht,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by positivity : 2*t.toNNReal ≠ 0)]
  simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ ht.le, sub_zero]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_smul]
  congr 2 <;> ring_nf

end YangMillsGlobal

end
