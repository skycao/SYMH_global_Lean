/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.TorusConvolution
public import YangMillsGlobal.Frozen.Analysis.HeatFlow
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # Flat heat evolution on continuous functions on the two-torus -/

public section

open MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

/-- At positive time the product kernel is continuous on the quotient torus. -/
theorem continuous_torusHeatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernel t) := by
  apply continuous_of_continuous_comp_torusProj
  exact continuousOn_univ.mp
    (contDiffOn_torusHeatKernel_lift.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨ht, mem_univ _⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At positive time apply the mass-one product kernel. At time zero use the identity. -/
@[expose] noncomputable def flatHeatEvolution (t : ℝ≥0) : C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  if ht : (0 : ℝ) < t then
    torusConvolutionCLM ⟨torusHeatKernel t, continuous_torusHeatKernel ht⟩
  else ContinuousLinearMap.id ℝ _

@[simp] theorem flatHeatEvolution_zero :
    flatHeatEvolution (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  simp [flatHeatEvolution]

theorem flatHeatEvolution_apply_pos {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) (x : Torus2) :
    flatHeatEvolution t f x = ∫ y, torusHeatKernel t y • f (x - y) := by
  rw [flatHeatEvolution, dite_eq_left ht, torusConvolutionCLM_apply]
  rfl

/-- In the convolution formula, the output variable can be placed on the kernel. -/
theorem flatHeatEvolution_apply_pos_kernel_sub {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) (x : Torus2) :
    flatHeatEvolution t f x = ∫ y, torusHeatKernel t (x - y) • f y := by
  rw [flatHeatEvolution_apply_pos ht,
    ← integral_sub_left_eq_self (fun y : Torus2 => torusHeatKernel t y • f (x - y)) volume x]
  simp only [sub_sub_cancel]

omit [CompleteSpace E] in
/-- At positive time, kernel convolution on an integrable datum agrees with the
frozen Fourier heat flow of its represented distribution. -/
theorem torusHeatKernel_convolution_eq_heatFlow [CompleteSpace E] {t : ℝ} (ht : 0 < t)
    {f : Torus2 → E} (hf : Integrable f) {u : TestDual E} (hrep : IsRepresentedBy u f)
    (x : Torus2) :
    (∫ y, torusHeatKernel t (x - y) • f y) = heatFlow t u x := by
  let A (k : Fin 2 → ℤ) := Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2))
  let cosMode (k : Fin 2 → ℤ) (z : Torus2) := (freqAngle k z).cos
  let sinMode (k : Fin 2 → ℤ) (z : Torus2) := (freqAngle k z).sin
  let F (k : Fin 2 → ℤ) (y : Torus2) := A k • (cosMode k (x - y) • f y)
  have hA (k : Fin 2 → ℤ) : 0 ≤ A k := (Real.exp_pos _).le
  have hsum : Summable A := summable_torusHeatFourierWeight ht
  have htest (φ : testFunctions) : Continuous (φ : Torus2 → ℝ) := by
    have hφ : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
    exact continuous_of_continuous_comp_torusProj hφ.continuous
  have hcos (k : Fin 2 → ℤ) : Continuous (cosMode k) := htest (trigCos k)
  have hsin (k : Fin 2 → ℤ) : Continuous (sinMode k) := htest (trigSin k)
  have hcosBound (k : Fin 2 → ℤ) (y : Torus2) : ‖cosMode k y‖ ≤ 1 := by
    change ‖(freqAngle k y).cos‖ ≤ 1
    rw [Real.norm_eq_abs, ← Real.Angle.cos_toReal]
    exact Real.abs_cos_le_one _
  have hsinBound (k : Fin 2 → ℤ) (y : Torus2) : ‖sinMode k y‖ ≤ 1 := by
    change ‖(freqAngle k y).sin‖ ≤ 1
    rw [Real.norm_eq_abs, ← Real.Angle.sin_toReal]
    exact Real.abs_sin_le_one _
  have hMode (m : Torus2 → ℝ) (hm : Continuous m) (hm₁ : ∀ y, ‖m y‖ ≤ 1) :
      Integrable (fun y => m y • f y) := by
    apply hf.norm.mono' (hm.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    exact ae_of_all _ fun y => by
      change ‖m y • f y‖ ≤ ‖f y‖
      simpa only [norm_smul, one_mul] using
        mul_le_mul_of_nonneg_right (hm₁ y) (norm_nonneg (f y))
  have hFi (k : Fin 2 → ℤ) : Integrable (F k) := by
    have hshift : Continuous (fun y : Torus2 => x - y) :=
      continuous_const.sub continuous_id
    exact (hMode _ ((hcos k).comp hshift) (fun y => hcosBound k (x - y))).fun_smul (A k)
  have hFb (k : Fin 2 → ℤ) (y : Torus2) : ‖F k y‖ ≤ A k * ‖f y‖ := by
    simp only [F, norm_smul, Real.norm_of_nonneg (hA k)]
    apply mul_le_mul_of_nonneg_left _ (hA k)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcosBound k _) (norm_nonneg (f y))
  have hFs : Summable fun k => ∫ y, ‖F k y‖ := by
    refine .of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hsum.mul_right (∫ y, ‖f y‖))
    calc
      _ ≤ ∫ y, A k * ‖f y‖ := integral_mono (hFi k).norm (hf.norm.const_mul _) (hFb k)
      _ = _ := integral_const_mul _ _
  have hscalar (y : Torus2) : Summable fun k => A k * cosMode k (x - y) := by
    apply Summable.of_norm
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum
    rw [norm_mul, Real.norm_of_nonneg (hA k)]
    exact (mul_le_mul_of_nonneg_left (hcosBound k _) (hA k)).trans_eq (mul_one _)
  have hpoint (y : Torus2) :
      torusHeatKernel t (x - y) • f y = (2 * Real.pi)⁻¹ ^ 2 • ∑' k, F k y := by
    rw [torusHeatKernel_eq_tsum_cos ht, mul_smul]
    change (2 * Real.pi)⁻¹ ^ 2 • ((∑' k, A k * cosMode k (x - y)) • f y) = _
    rw [← (hscalar y).tsum_smul_const (f y)]
    congr 1
    apply tsum_congr
    intro k
    exact mul_smul (A k) (cosMode k (x - y)) (f y)
  have hangle (k : Fin 2 → ℤ) (y : Torus2) :
      freqAngle k (x - y) = freqAngle k x - freqAngle k y := by
    have hlift (z : Fin 2 → ℝ) : freqAngle k (torusProj z) =
        ((k 0 • z 0 + k 1 • z 1 : ℝ) : Real.Angle) := by
      simp only [freqAngle, torusProj, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
      rfl
    obtain ⟨x', hx⟩ := torusProj_surjective x
    obtain ⟨y', hy⟩ := torusProj_surjective y
    have hsub : torusProj (x' - y') = x - y := by
      rw [← hx, ← hy]
      ext i
      exact AddCircle.coe_sub (2 * Real.pi) (x' i) (y' i)
    rw [← hsub, ← hx, ← hy, hlift, hlift, hlift, ← Real.Angle.coe_sub]
    congr 1
    simp only [Pi.sub_apply, zsmul_sub]
    abel
  have hcosSub (k : Fin 2 → ℤ) (y : Torus2) :
      cosMode k (x - y) = cosMode k x * cosMode k y + sinMode k x * sinMode k y := by
    change (freqAngle k (x - y)).cos = _
    rw [hangle, sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
    simp only [cosMode, sinMode, mul_neg, sub_neg_eq_add]
  have hint (k : Fin 2 → ℤ) :
      (∫ y, F k y) = A k • (cosMode k x • u (trigCos k) + sinMode k x • u (trigSin k)) := by
    have hic := hMode (cosMode k) (hcos k) (hcosBound k)
    have his := hMode (sinMode k) (hsin k) (hsinBound k)
    change (∫ y : Torus2, A k • (cosMode k (x - y) • f y)) = _
    rw [integral_smul]
    congr 1
    simp_rw [hcosSub, add_smul, mul_smul]
    rw [integral_add (hic.fun_smul (cosMode k x)) (his.fun_smul (sinMode k x)),
      integral_smul, integral_smul,
      hrep (trigCos k), hrep (trigSin k)]
    rfl
  simp_rw [hpoint]
  rw [integral_smul, ← integral_tsum_of_summable_integral_norm hFi hFs]
  simp_rw [hint]
  rfl

/-- At positive time, the flat heat evolution on continuous data agrees with the
frozen Fourier heat flow of its represented distribution. -/
theorem flatHeatEvolution_eq_heatFlow {t : ℝ} (ht : 0 < t) (f : C(Torus2, E))
    {u : TestDual E} (hrep : IsRepresentedBy u f) (x : Torus2) :
    flatHeatEvolution (Real.toNNReal t) f x = heatFlow t u x := by
  have hco : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht.le
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [hco]), hco]
  exact torusHeatKernel_convolution_eq_heatFlow ht
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) hrep x

theorem norm_flatHeatEvolution_le_one (t : ℝ≥0) : ‖flatHeatEvolution (E := E) t‖ ≤ 1 := by
  by_cases ht : (0 : ℝ) < t
  · rw [flatHeatEvolution, dite_eq_left ht]
    exact norm_torusConvolutionCLM_le_one _ (fun y => (torusHeatKernel_pos ht y).le)
      (integral_torusHeatKernel ht)
  · rw [flatHeatEvolution, dite_eq_right ht]
    exact ContinuousLinearMap.norm_id_le

omit [CompleteSpace E] in
/-- Convolution with the heat kernel makes any integrable datum continuous at positive time. -/
theorem continuous_torusHeatKernel_convolution [CompleteSpace E] {t : ℝ} (ht : 0 < t)
    {f : Torus2 → E} (hf : Integrable f) :
    Continuous (fun x => ∫ y, torusHeatKernel t (x - y) • f y) := by
  let K : C(Torus2, ℝ) := ⟨torusHeatKernel t, continuous_torusHeatKernel ht⟩
  apply continuous_of_dominated (bound := fun y => ‖K‖ * ‖f y‖)
  · intro x
    exact (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y =>
      norm_smul (K (x - y)) (f y) ▸
        mul_le_mul_of_nonneg_right (K.norm_coe_le_norm (x - y)) (norm_nonneg (f y))
  · exact hf.norm.const_mul _
  · exact ae_of_all _ fun y => (K.continuous.comp (continuous_id.sub continuous_const)).smul
      continuous_const

/-- The heat kernels compose at positive times when applied to an integrable datum. -/
theorem torusHeatKernel_convolution_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : Torus2 → E} (hf : Integrable f) (x : Torus2) :
    (∫ z, torusHeatKernel (s + t) (x - z) • f z) =
      ∫ y, torusHeatKernel s (x - y) • ∫ z, torusHeatKernel t (y - z) • f z := by
  let K : C(Torus2, ℝ) := ⟨torusHeatKernel s, continuous_torusHeatKernel hs⟩
  let L : C(Torus2, ℝ) := ⟨torusHeatKernel t, continuous_torusHeatKernel ht⟩
  let F (y z : Torus2) : E := (K (x - y) * L (y - z)) • f z
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hf' := hf.comp_snd (volume : Measure Torus2)
    have hK : Continuous (fun q : Torus2 × Torus2 => K (x - q.1) * L (q.1 - q.2)) :=
      (K.continuous.comp (continuous_const.sub continuous_fst)).mul
        (L.continuous.comp (continuous_fst.sub continuous_snd))
    apply (hf'.norm.const_mul (‖K‖ * ‖L‖)).mono'
      (hK.aestronglyMeasurable.smul hf'.aestronglyMeasurable)
    exact ae_of_all _ fun q => by
      change ‖(K (x - q.1) * L (q.1 - q.2)) • f q.2‖ ≤ ‖K‖ * ‖L‖ * ‖f q.2‖
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (K.norm_coe_le_norm _) (L.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hkernel (z : Torus2) :
      (∫ y, K (x - y) * L (y - z)) = torusHeatKernel (s + t) (x - z) := by
    rw [← integral_sub_left_eq_self (fun y => K (x - y) * L (y - z)) volume x]
    simp only [sub_sub_cancel, show ∀ y : Torus2, x - y - z = x - z - y from fun y => by abel]
    exact integral_torusHeatKernel_mul_sub hs ht (x - z)
  calc
    (∫ z, torusHeatKernel (s + t) (x - z) • f z) = ∫ z, ∫ y, F y z := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp only [F, integral_smul_const, hkernel]
    _ = ∫ y, ∫ z, F y z := (integral_integral_swap hF).symm
    _ = _ := by simp_rw [F, mul_smul, integral_smul]; rfl

/-- The flat heat evolution is a semigroup of contractions. -/
theorem flatHeatEvolution_add (s t : ℝ≥0) (f : C(Torus2, E)) :
    flatHeatEvolution (s + t) f = flatHeatEvolution s (flatHeatEvolution t f) := by
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases ht0 : t = 0
  · simp [ht0]
  have hs : (0 : ℝ) < s := by
    exact_mod_cast (lt_of_le_of_ne (show 0 ≤ s from zero_le) (Ne.symm hs0))
  have ht : (0 : ℝ) < t := by
    exact_mod_cast (lt_of_le_of_ne (show 0 ≤ t from zero_le) (Ne.symm ht0))
  have hst : (0 : ℝ) < (s + t : ℝ≥0) := by
    rw [NNReal.coe_add]
    exact add_pos hs ht
  ext x
  simp only [flatHeatEvolution_apply_pos_kernel_sub hst, flatHeatEvolution_apply_pos_kernel_sub hs,
    flatHeatEvolution_apply_pos_kernel_sub ht, NNReal.coe_add]
  exact torusHeatKernel_convolution_add hs ht
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) x

@[simp] theorem flatHeatEvolution_const (t : ℝ≥0) (e : E) :
    flatHeatEvolution t (ContinuousMap.const Torus2 e) = ContinuousMap.const Torus2 e := by
  by_cases ht : (0 : ℝ) < t
  · rw [flatHeatEvolution, dite_eq_left ht, torusConvolutionCLM_const]
    change ContinuousMap.const Torus2 ((∫ y, torusHeatKernel t y) • e) = _
    rw [integral_torusHeatKernel ht, one_smul]
  · rw [flatHeatEvolution, dite_eq_right ht]
    rfl

private noncomputable def flatHeatFirstModeLoss (y : Torus2) : ℝ :=
  ∑ j : Fin 2, (1 - (fourier 1 (y j)).re)

private theorem continuous_flatHeatFirstModeLoss : Continuous flatHeatFirstModeLoss := by
  apply continuous_finsetSum
  intro j _
  exact continuous_const.sub
    (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j)))

private theorem flatHeatFirstModeLoss_nonneg (y : Torus2) : 0 ≤ flatHeatFirstModeLoss y := by
  apply Finset.sum_nonneg
  intro j _
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe]))

private theorem eq_zero_of_flatHeatFirstModeLoss_eq_zero {y : Torus2}
    (h : flatHeatFirstModeLoss y = 0) : y = 0 := by
  have hcoord (j : Fin 2) : 0 ≤ 1 - (fourier 1 (y j)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (by rw [fourier_apply, Circle.norm_coe]))
  ext j
  have hj' := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hcoord i)
    (Finset.mem_univ j)
  change 1 - (fourier 1 (y j)).re ≤ flatHeatFirstModeLoss y at hj'
  have hre : (fourier 1 (y j)).re = 1 := by linarith [hcoord j]
  have hn : ‖fourier 1 (y j)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hnorm := Complex.normSq_eq_norm_sq (fourier 1 (y j))
  rw [hn, Complex.normSq_apply, hre] at hnorm
  have him : (fourier 1 (y j)).im = 0 := by nlinarith
  apply AddCircle.injective_toCircle (show 2 * Real.pi ≠ 0 by positivity)
  apply Subtype.ext
  change (AddCircle.toCircle (y j) : ℂ) = (AddCircle.toCircle 0 : ℂ)
  rw [← fourier_one, ← fourier_one, fourier_eval_zero]
  exact Complex.ext (by simpa using hre) (by simpa using him)

private theorem integral_torusHeatKernel_mul_firstModeLoss {t : ℝ} (ht : 0 < t) :
    (∫ y : Torus2, torusHeatKernel t y * flatHeatFirstModeLoss y) =
      2 * (1 - Real.exp (-t)) := by
  let K := torusHeatKernel t
  have hK : Continuous K := continuous_torusHeatKernel ht
  have hmoment (j : Fin 2) : Continuous (fun y : Torus2 => K y * (fourier 1 (y j)).re) :=
    hK.mul (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j)))
  have hi {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm (j : Fin 2) :
      (∫ y : Torus2, K y - K y * (fourier 1 (y j)).re) = 1 - Real.exp (-t) := by
    rw [integral_sub (hi hK) (hi (hmoment j))]
    dsimp only [K]
    rw [integral_torusHeatKernel ht, integral_torusHeatKernel_mul_re_fourier_one ht]
  change (∫ y : Torus2, K y * ∑ j : Fin 2, (1 - (fourier 1 (y j)).re)) = _
  simp_rw [Finset.mul_sum, mul_sub, mul_one]
  rw [integral_finsetSum]
  · simp_rw [hterm]
    rw [Fin.sum_univ_two]
    ring
  · intro j _
    exact hi (hK.sub (hmoment j))

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem norm_shift_sub_le_firstModeLoss (f : C(Torus2, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Torus2, ‖f (x - y) - f x‖ ≤ ε + C * flatHeatFirstModeLoss y := by
  obtain ⟨δ, hδ, hclose⟩ := f.uniform_continuity ε hε
  let far := {y : Torus2 | δ ≤ dist y 0}
  have hsmall (x y : Torus2) (hy : y ∉ far) : ‖f (x - y) - f x‖ ≤ ε := by
    have hy' : dist y 0 < δ := lt_of_not_ge hy
    have hd : dist (x - y) x < δ := calc
      dist (x - y) x = dist (x - y) (x - 0) := by rw [sub_zero]
      _ = dist y 0 := dist_sub_left x y 0
      _ < δ := hy'
    exact le_of_lt (by simpa only [dist_eq_norm] using hclose hd)
  have hpositive : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ far, m ≤ flatHeatFirstModeLoss y := by
    by_cases hfar : far.Nonempty
    · have hc : IsCompact far := (isClosed_le continuous_const (continuous_id.dist
        continuous_const)).isCompact
      obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hfar continuous_flatHeatFirstModeLoss.continuousOn
      refine ⟨flatHeatFirstModeLoss z, lt_of_le_of_ne (flatHeatFirstModeLoss_nonneg z) ?_, hmin⟩
      intro hzero
      have heq := eq_zero_of_flatHeatFirstModeLoss_eq_zero hzero.symm
      have hz' : δ ≤ dist z 0 := hz
      rw [heq, dist_self] at hz'
      exact (not_le_of_gt hδ) hz'
    · exact ⟨1, zero_lt_one, fun y hy => (hfar ⟨y, hy⟩).elim⟩
  obtain ⟨m, hm, hmin⟩ := hpositive
  let C := 2 * ‖f‖ / m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x y => ?_⟩
  by_cases hy : y ∈ far
  · have hnorm := (norm_sub_le (f (x - y)) (f x)).trans
      (add_le_add (f.norm_coe_le_norm (x - y)) (f.norm_coe_le_norm x))
    calc
      _ ≤ ‖f‖ + ‖f‖ := hnorm
      _ = 2 * ‖f‖ := (two_mul ‖f‖).symm
      _ = C * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ C * flatHeatFirstModeLoss y := mul_le_mul_of_nonneg_left (hmin y hy) hC
      _ ≤ _ := le_add_of_nonneg_left hε.le
  · exact (hsmall x y hy).trans (le_add_of_nonneg_right
      (mul_nonneg hC (flatHeatFirstModeLoss_nonneg y)))

private theorem norm_flatHeatEvolution_sub_le (f : C(Torus2, E)) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hshift : ∀ x y : Torus2, ‖f (x - y) - f x‖ ≤ ε + C * flatHeatFirstModeLoss y)
    (t : ℝ≥0) :
    ‖flatHeatEvolution t f - f‖ ≤ ε + C * (2 * (1 - Real.exp (-(t : ℝ)))) := by
  by_cases ht : (0 : ℝ) < t
  · let K := torusHeatKernel (t : ℝ)
    let w := flatHeatFirstModeLoss
    have hK : Continuous K := continuous_torusHeatKernel ht
    have hKnonneg (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos ht y).le
    have hW : Continuous w := continuous_flatHeatFirstModeLoss
    have hiE {g : Torus2 → E} (hg : Continuous g) : Integrable g :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiR {g : Torus2 → ℝ} (hg : Continuous g) : Integrable g :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh : 0 ≤ ε + C * (2 * (1 - Real.exp (-(t : ℝ)))) := by
      have hExp : Real.exp (-(t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
      positivity
    apply (ContinuousMap.norm_le _ hh).2
    intro x
    have hfa : Continuous (fun y : Torus2 => f (x - y)) :=
      f.continuous.comp (continuous_const.sub continuous_id)
    have heq :
        (flatHeatEvolution t f - f) x = ∫ y : Torus2, K y • (f (x - y) - f x) := by
      have htranslate : Integrable (fun y : Torus2 => K y • f (x - y)) :=
        hiE (hK.smul hfa)
      have hconst : Integrable (fun y : Torus2 => K y • f x) :=
        hiE (hK.smul continuous_const)
      change flatHeatEvolution t f x - f x = _
      simp_rw [smul_sub]
      rw [integral_sub htranslate hconst,
        flatHeatEvolution_apply_pos ht, integral_smul_const]
      change _ - f x = _ - (∫ y : Torus2, torusHeatKernel (t : ℝ) y) • f x
      rw [integral_torusHeatKernel ht, one_smul]
    have henv : Continuous (fun y : Torus2 => ε * K y + C * (K y * w y)) :=
      (continuous_const.mul hK).add (continuous_const.mul (hK.mul hW))
    rw [heq]
    calc
      _ ≤ ∫ y : Torus2, ‖K y • (f (x - y) - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Torus2, (ε * K y + C * (K y * w y)) := by
        apply integral_mono (hiR (hK.smul (hfa.sub continuous_const)).norm) (hiR henv)
        intro y
        change ‖K y • (f (x - y) - f x)‖ ≤ ε * K y + C * (K y * w y)
        rw [norm_smul, Real.norm_of_nonneg (hKnonneg y)]
        calc
          _ ≤ K y * (ε + C * w y) := mul_le_mul_of_nonneg_left (hshift x y) (hKnonneg y)
          _ = _ := by ring
      _ = _ := by
        have hεK : Integrable (fun y : Torus2 => ε * K y) := hiR (continuous_const.mul hK)
        have hCK : Integrable (fun y : Torus2 => C * (K y * w y)) :=
          hiR (continuous_const.mul (hK.mul hW))
        rw [integral_add hεK hCK, integral_const_mul, integral_const_mul]
        dsimp only [K, w]
        rw [integral_torusHeatKernel ht, integral_torusHeatKernel_mul_firstModeLoss ht, mul_one]
  · have ht0 : t = 0 := by
      exact_mod_cast (le_antisymm (le_of_not_gt ht) t.coe_nonneg)
    simp [ht0, hε.le]

/-- Convolution by the flat heat kernel converges uniformly to the initial function
as time decreases to zero. -/
theorem continuousAt_flatHeatEvolution_zero (f : C(Torus2, E)) :
    ContinuousAt (fun t => flatHeatEvolution t f) 0 := by
  rw [ContinuousAt, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hshift⟩ := norm_shift_sub_le_firstModeLoss f (half_pos hε)
  let err (t : ℝ≥0) := ε / 2 + C * (2 * (1 - Real.exp (-(t : ℝ))))
  have herr : Continuous err := by
    dsimp only [err]
    fun_prop
  have herr₀ : err 0 = ε / 2 := by simp [err]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ≥0), err t < ε :=
    (herr.continuousAt : ContinuousAt err 0).eventually_lt continuousAt_const
      (by rw [herr₀]; exact half_lt_self hε)
  filter_upwards [hsmall] with t ht
  rw [dist_eq_norm]
  exact (norm_flatHeatEvolution_sub_le f (half_pos hε) hC hshift t).trans_lt ht

private theorem norm_flatHeatEvolution_time_sub_le (f : C(Torus2, E)) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ‖flatHeatEvolution t f - flatHeatEvolution s f‖ ≤ ‖flatHeatEvolution (t - s) f - f‖ := by
  have heq := flatHeatEvolution_add s (t - s) f
  rw [add_comm s, tsub_add_cancel_of_le hst] at heq
  rw [heq, ← map_sub]
  let g := flatHeatEvolution (t - s) f - f
  calc
    _ ≤ ‖flatHeatEvolution (E := E) s‖ * ‖g‖ :=
      (flatHeatEvolution (E := E) s).le_opNorm g
    _ ≤ 1 * ‖g‖ :=
      mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one (E := E) s) (norm_nonneg g)
    _ = _ := one_mul _

/-- The flat heat evolution is strongly continuous for all nonnegative times. -/
theorem continuous_flatHeatEvolution (f : C(Torus2, E)) :
    Continuous (fun t => flatHeatEvolution t f) := by
  apply continuous_iff_continuousAt.2
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    (Metric.continuousAt_iff.mp (continuousAt_flatHeatEvolution_zero f)) ε hε
  refine ⟨δ, hδ, ?_⟩
  have hnear (a b : ℝ≥0) (hab : a ≤ b) (hba : dist b a < δ) :
      dist (flatHeatEvolution b f) (flatHeatEvolution a f) < ε := by
    have hdist : dist (b - a) 0 = dist b a := by
      rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_sub hab, NNReal.coe_zero, sub_zero]
    have hbound := hsmall (show dist (b - a) 0 < δ by simpa only [hdist] using hba)
    rw [dist_eq_norm, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at hbound
    rw [dist_eq_norm]
    exact (norm_flatHeatEvolution_time_sub_le f hab).trans_lt hbound
  intro s hs
  rcases le_total t s with hts | hst
  · exact hnear t s hts hs
  · rw [dist_comm]
    exact hnear s t hst (by rwa [dist_comm])

/-- The flat heat evolution depends continuously on both time and the initial function. -/
theorem continuous_flatHeatEvolution_apply :
    Continuous (fun q : ℝ≥0 × C(Torus2, E) => flatHeatEvolution q.1 q.2) := by
  apply continuous_iff_continuousAt.2
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdata : ∀ᶠ q in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    (Metric.tendsto_nhds.mp continuous_snd.continuousAt) (ε / 2) (half_pos hε)
  have ht : Continuous (fun q : ℝ≥0 × C(Torus2, E) => flatHeatEvolution q.1 p.2) :=
    (continuous_flatHeatEvolution p.2).comp continuous_fst
  have htime : ∀ᶠ q in 𝓝 p,
      dist (flatHeatEvolution q.1 p.2) (flatHeatEvolution p.1 p.2) < ε / 2 :=
    (Metric.tendsto_nhds.mp ht.continuousAt) (ε / 2) (half_pos hε)
  filter_upwards [hdata, htime] with q hq htq
  have hcontract : dist (flatHeatEvolution q.1 q.2) (flatHeatEvolution q.1 p.2) ≤
      dist q.2 p.2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖flatHeatEvolution (E := E) q.1‖ * ‖q.2 - p.2‖ :=
        (flatHeatEvolution (E := E) q.1).le_opNorm _
      _ ≤ 1 * ‖q.2 - p.2‖ := mul_le_mul_of_nonneg_right
        (norm_flatHeatEvolution_le_one (E := E) q.1) (norm_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ dist (flatHeatEvolution q.1 q.2) (flatHeatEvolution q.1 p.2) +
        dist (flatHeatEvolution q.1 p.2) (flatHeatEvolution p.1 p.2) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hcontract.trans_lt hq) htq
    _ = ε := add_halves ε

end YangMillsGlobal
