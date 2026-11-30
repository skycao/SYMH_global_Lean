/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalIntegration
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Scalar cylindrical increment moments

The increment of two deterministic cylindrical integrals is centered
Gaussian. Its natural moments scale with the time-space `L²` norm of
the difference of the deterministic inputs.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure P]

/-- The scalar cylindrical increment has centered Gaussian law with variance
the squared time-space norm of the difference of its deterministic inputs. -/
theorem IsCylindricalWiener.hasLaw_sub_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    HasLaw (fun ω => hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω)
      (gaussianReal 0 ((‖f - g‖ ^ 2).toNNReal)) P := by
  apply (hW.hasLaw_cylindricalIntegration (f - g)).congr
  rw [map_sub]
  exact (Lp.coeFn_sub _ _).symm

/-- The absolute powers of a scalar cylindrical increment are integrable. -/
theorem IsCylindricalWiener.integrable_norm_pow_sub_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (k : ℕ) :
    Integrable (fun ω => ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ k) P :=
  ((hW.hasLaw_sub_cylindricalIntegration f g).memLp
     (memLp_id_gaussianReal' (k : ℝ≥0∞) (by simp))).integrable_norm_pow'

/-- The absolute moment of a scalar cylindrical increment equals the
standard Gaussian absolute moment times the matching power of the input
difference norm. The scaling law includes variance zero. -/
theorem IsCylindricalWiener.integral_norm_pow_sub_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (k : ℕ) :
    (∫ ω, ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ k ∂P) =
      (∫ x : ℝ, ‖x‖ ^ k ∂gaussianReal 0 1) * ‖f - g‖ ^ k := by
  let c := ‖f - g‖
  let φ (x : ℝ) := ‖x‖ ^ k
  have hφ : Continuous φ := continuous_norm.pow k
  have hc : (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (c ^ 2).toNNReal :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg c)).symm
  have hscale : HasLaw (fun x : ℝ => c * x) (gaussianReal 0 ((‖f - g‖ ^ 2).toNNReal))
      (gaussianReal 0 1) := by
    refine ⟨(continuous_const.mul continuous_id).measurable.aemeasurable, ?_⟩
    change (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 (c ^ 2).toNNReal
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hc
  calc
    _ = ∫ x, φ x ∂gaussianReal 0 (c ^ 2).toNNReal :=
      (hW.hasLaw_sub_cylindricalIntegration f g).integral_comp hφ.aestronglyMeasurable
    _ = ∫ x, φ (c * x) ∂gaussianReal 0 1 :=
      (hscale.integral_comp hφ.aestronglyMeasurable).symm
    _ = _ := by
      simp only [φ, norm_mul, Real.norm_of_nonneg (norm_nonneg _), mul_pow, integral_const_mul, c]
      exact mul_comm _ _

/-- The same increment moment as a nonnegative integral, in the form used
by the Kolmogorov condition. -/
theorem IsCylindricalWiener.lintegral_edist_rpow_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) (k : ℕ) :
    (∫⁻ ω, edist (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω) ^ (k : ℝ) ∂P) =
      ENNReal.ofReal (∫ x : ℝ, ‖x‖ ^ k ∂gaussianReal 0 1) * edist f g ^ k := by
  have hfi := hW.integrable_norm_pow_sub_cylindricalIntegration f g k
  have hnn : ∀ᵐ ω ∂P, 0 ≤ ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ k :=
    ae_of_all _ (fun _ => pow_nonneg (norm_nonneg _) _)
  have hD : 0 ≤ ∫ x : ℝ, ‖x‖ ^ k ∂gaussianReal 0 1 :=
    integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
  calc
    _ = ENNReal.ofReal
        (∫ ω, ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration g ω‖ ^ k ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfi hnn]
      simp only [ENNReal.rpow_natCast, edist_dist, Real.dist_eq, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    _ = _ := by
      rw [hW.integral_norm_pow_sub_cylindricalIntegration, ENNReal.ofReal_mul hD,
        ENNReal.ofReal_pow (norm_nonneg _), edist_dist, dist_eq_norm]

/-- A positive deterministic Hölder exponent in time-space `L²` gives
the Kolmogorov increment inequality at every positive natural moment. -/
theorem IsCylindricalWiener.isKolmogorovProcess_cylindricalIntegration
    {T : Type*} [PseudoEMetricSpace T] (hW : IsCylindricalWiener 𝓕 P W)
    (F : T → cylindricalIntervalClosure Y) {C γ : ℝ≥0} (hγ : 0 < γ)
    (hF : HolderWith C γ F) {k : ℕ} (hk : 0 < k) :
    IsKolmogorovProcess (fun t ω => hW.cylindricalIntegration (F t) ω) P
      (k : ℝ) ((γ : ℝ) * (k : ℝ)) ((∫ x : ℝ, ‖x‖ ^ k ∂gaussianReal 0 1).toNNReal * C ^ k) := by
  have hγ' : 0 < (γ : ℝ) := by exact_mod_cast hγ
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t => (Lp.stronglyMeasurable (hW.cylindricalIntegration (F t))).measurable) ?_
    hk' (mul_pos hγ' hk')
  intro s t
  rw [hW.lintegral_edist_rpow_cylindricalIntegration]
  calc
    _ ≤ ENNReal.ofReal (∫ x : ℝ, ‖x‖ ^ k ∂gaussianReal 0 1) *
        ((C : ℝ≥0∞) * edist s t ^ (γ : ℝ)) ^ k :=
      mul_le_mul_right (pow_le_pow_left' (hF s t) k) _
    _ = _ := by
      rw [mul_pow, ← mul_assoc, ← ENNReal.rpow_mul_natCast, ENNReal.coe_mul, ENNReal.coe_pow]
      rfl

/-- An even moment can be chosen whose Kolmogorov exponent exceeds one,
as required for the continuous-modification criterion on a real interval. -/
theorem IsCylindricalWiener.exists_even_isKolmogorovProcess_cylindricalIntegration
    {T : Type*} [PseudoEMetricSpace T] (hW : IsCylindricalWiener 𝓕 P W)
    (F : T → cylindricalIntervalClosure Y) {C γ : ℝ≥0} (hγ : 0 < γ) (hF : HolderWith C γ F) :
    ∃ m : ℕ, 1 < (γ : ℝ) * ((2 * m : ℕ) : ℝ) ∧
      IsKolmogorovProcess (fun t ω => hW.cylindricalIntegration (F t) ω) P
        ((2 * m : ℕ) : ℝ) ((γ : ℝ) * ((2 * m : ℕ) : ℝ))
        ((∫ x : ℝ, ‖x‖ ^ (2 * m) ∂gaussianReal 0 1).toNNReal * C ^ (2 * m)) := by
  have hγ' : 0 < (γ : ℝ) := by exact_mod_cast hγ
  have h2γ : 0 < 2 * (γ : ℝ) := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (γ : ℝ)))
  have hm' : 0 < m := by
    exact_mod_cast ((by positivity : (0 : ℝ) < 1 / (2 * (γ : ℝ))).trans hm)
  refine ⟨m, ?_, hW.isKolmogorovProcess_cylindricalIntegration F hγ hF
    (Nat.mul_pos (by decide) hm')⟩
  have h := (div_lt_iff₀ h2γ).1 hm
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc] using h

end YangMillsGlobal
