/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.TorusCalculus
public import YangMillsGlobal.Frozen.Section9.CircleHeatKernel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! # The periodized Gaussian on the circle -/

public section

open MeasureTheory Set Filter

namespace YangMillsGlobal

private theorem circlePeriod_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

local instance : Fact (0 < 2 * Real.pi) := ⟨circlePeriod_pos⟩

private theorem summable_exp_neg_abs_int : Summable fun n : ℤ => Real.exp (-|(n : ℝ)|) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using Real.summable_exp_neg_nat

private theorem gaussian_translate_bound {a R x : ℝ} (ha : 0 < a) (hx : |x| ≤ R)
    (n : ℤ) :
    Real.exp (-a * (x + (n : ℝ) * (2 * Real.pi)) ^ 2) ≤
      Real.exp (a * R ^ 2 + (2 * a * (2 * Real.pi) ^ 2)⁻¹) * Real.exp (-|(n : ℝ)|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hc : 0 < a * (2 * Real.pi) ^ 2 := mul_pos ha (sq_pos_of_pos circlePeriod_pos)
  have hsq : (|(n : ℝ)|) ^ 2 = (n : ℝ) ^ 2 := sq_abs _
  have h₁ : |(n : ℝ)| ≤ (a * (2 * Real.pi) ^ 2 / 2) * (n : ℝ) ^ 2 +
      (2 * a * (2 * Real.pi) ^ 2)⁻¹ := by
    rw [← hsq, show 2 * a * (2 * Real.pi) ^ 2 = 2 * (a * (2 * Real.pi) ^ 2) by ring]
    have : |(n : ℝ)| - (a * (2 * Real.pi) ^ 2 / 2) * |(n : ℝ)| ^ 2 ≤
        (2 * (a * (2 * Real.pi) ^ 2))⁻¹ := by
      rw [inv_eq_one_div,
        le_div_iff₀ (by positivity : 0 < 2 * (a * (2 * Real.pi) ^ 2))]
      nlinarith only [sq_nonneg (a * (2 * Real.pi) ^ 2 * |(n : ℝ)| - 1)]
    linarith
  have h₂ : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have h₃ : ((n : ℝ) * (2 * Real.pi)) ^ 2 / 2 - x ^ 2 ≤
      (x + (n : ℝ) * (2 * Real.pi)) ^ 2 := by
    nlinarith only [sq_nonneg (2 * x + (n : ℝ) * (2 * Real.pi))]
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left h₃ ha.le]

private theorem summable_gaussian_translates {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-a * (x + (n : ℝ) * (2 * Real.pi)) ^ 2) :=
  (summable_exp_neg_abs_int.mul_left _).of_nonneg_of_le
    (fun _ => Real.exp_nonneg _) (gaussian_translate_bound ha (le_refl |x|))

/-- The periodization series of the circle heat kernel converges at positive time. -/
theorem summable_periodizedGaussian (t x : ℝ) (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)) := by
  have h := summable_gaussian_translates (a := (4 * t)⁻¹) (by positivity) x
  simpa only [neg_mul, ← div_eq_inv_mul, ← neg_div] using h

theorem circleHeatKernel_coe :
    ∀ (t x : ℝ), 0 < t →
      circleHeatKernel t (x : AddCircle (2 * Real.pi)) =
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
          ∑' n : ℤ, Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)) := by
  intro t x _
  let f : ℝ → ℝ := fun y =>
    (Real.sqrt (4 * Real.pi * t))⁻¹ *
      ∑' n : ℤ, Real.exp (-((y + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t))
  have hperiodic : Function.Periodic f (2 * Real.pi) := by
    intro y
    dsimp only [f]
    apply congrArg ((Real.sqrt (4 * Real.pi * t))⁻¹ * ·)
    calc
      _ = ∑' n : ℤ, Real.exp (-((y + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) /
          (4 * t)) := by
        congr 1
        ext n
        push_cast
        ring_nf
      _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun n : ℤ => Real.exp (-((y + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t)))
  let y : ℝ := AddCircle.equivIoc (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi))
  have hxy : (y : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hxy)
  have hy : y = x + (n : ℝ) * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hn
    linarith
  change f y = f x
  rw [hy]
  exact (hperiodic.int_mul n) x

theorem circleHeatKernel_pos :
    ∀ (t : ℝ), 0 < t → ∀ x : AddCircle (2 * Real.pi), 0 < circleHeatKernel t x := by
  intro t ht x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [circleHeatKernel_coe t y ht]
    apply mul_pos (by positivity)
    exact (summable_periodizedGaussian t y ht).tsum_pos
      (fun _ => Real.exp_nonneg _) 0 (Real.exp_pos _)

private theorem integral_periodized {g : ℝ → ℝ} (hg : Integrable g)
    (hc : Continuous g) {u : ℤ → ℝ} (hu : Summable u) (hu₀ : ∀ n, 0 ≤ u n)
    (hbound : ∀ (n : ℤ) x, x ∈ Icc 0 (2 * Real.pi) →
      ‖g (x + (n : ℝ) * (2 * Real.pi))‖ ≤ u n) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ∑' n : ℤ, g (x + (n : ℝ) * (2 * Real.pi))) = ∫ x, g x := by
  let f (n : ℤ) : C(ℝ, ℝ) := ⟨fun x => g (x + (n : ℝ) * (2 * Real.pi)), by fun_prop⟩
  have hs : Summable fun n : ℤ =>
      ‖(f n).restrict (⟨uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
      (ContinuousMap.norm_le _ (hu₀ n)).2 fun x =>
        hbound n x (by simpa [uIcc_of_le circlePeriod_pos.le] using x.property)
  change (∫ x in (0 : ℝ)..(2 * Real.pi), ∑' n : ℤ, f n x) = _
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs]
  rw [(isAddFundamentalDomain_Ioc circlePeriod_pos 0 volume).integral_eq_tsum'' g hg]
  let e := (AddSubgroup.zmultiplesEquivInt circlePeriod_pos.ne').symm
  rw [← e.toEquiv.tsum_eq]
  simp only [f, e, intervalIntegral.integral_of_le circlePeriod_pos.le, zero_add]
  congr 1
  ext n
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  change g (x + (n : ℝ) * (2 * Real.pi)) = g (((e n : _) : ℝ) + x)
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_eq_mul, add_comm x]

theorem integral_circleHeatKernel :
    ∀ (t : ℝ), 0 < t → (∫ x, circleHeatKernel t x) = 1 := by
  intro t ht
  let a : ℝ := (4 * t)⁻¹
  have ha : 0 < a := by positivity
  unfold circleHeatKernel
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral]
  change (∫ x in (0 : ℝ)..(0 + 2 * Real.pi), (Real.sqrt (4 * Real.pi * t))⁻¹ *
    ∑' n : ℤ, Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * t))) = 1
  simp only [zero_add, intervalIntegral.integral_const_mul]
  simp only [show ∀ z : ℝ, -z ^ 2 / (4 * t) = -a * z ^ 2 by intro z; dsimp [a]; ring]
  rw [integral_periodized (integrable_exp_neg_mul_sq ha) (by fun_prop)
    (summable_exp_neg_abs_int.mul_left
      (Real.exp (a * (2 * Real.pi) ^ 2 + (2 * a * (2 * Real.pi) ^ 2)⁻¹)))
    (fun _ => by positivity) (fun n x hx => ?_),
    integral_gaussian]
  · rw [show Real.pi / a = 4 * Real.pi * t by dsimp [a]; rw [div_inv_eq_mul]; ring]
    exact inv_mul_cancel₀ (by positivity)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact gaussian_translate_bound ha (by simpa [abs_of_nonneg hx.1] using hx.2) n

private abbrev positiveTime : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ

private theorem isOpen_positiveTime : IsOpen positiveTime := isOpen_Ioi.prod isOpen_univ

private noncomputable abbrev shift (n : ℤ) : ℝ := (n : ℝ) * (2 * Real.pi)

-- In inverse-time variables the translated part of the exponent is linear.
private noncomputable def momentTerm (m : ℕ) (n : ℤ) (p : ℝ × ℝ) : ℝ :=
  shift n ^ m * Real.exp (-p.1 * shift n ^ 2 - 2 * p.2 * shift n)

private noncomputable def moment (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' n, momentTerm m n p

private theorem quadratic_bound {a : ℝ} (ha : 0 < a) (b z : ℝ) :
    -a * z ^ 2 + b * z ≤ b ^ 2 / (4 * a) := by
  rw [le_div_iff₀ (by positivity : 0 < 4 * a)]
  nlinarith only [sq_nonneg (2 * a * z - b)]

private theorem momentTerm_bound (m : ℕ) {a R : ℝ} (ha : 0 < a) (n : ℤ)
    (p : ℝ × ℝ) (hp : a ≤ p.1) (hR : |p.2| ≤ R) :
    ‖momentTerm m n p‖ ≤
      (m.factorial : ℝ) * Real.exp ((1 + 2 * R + (2 * Real.pi)⁻¹)^2 / (4 * a)) *
        Real.exp (-|(n : ℝ)|) := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp |shift n| (abs_nonneg _) m)
  have habs : |(n : ℝ)| = (2 * Real.pi)⁻¹ * |shift n| := by
    rw [show |shift n| = |(n : ℝ)| * (2 * Real.pi) by
      simp only [shift, abs_mul, abs_of_pos circlePeriod_pos]]
    field_simp [circlePeriod_pos.ne']
  rw [momentTerm, norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (Real.exp |shift n| * (m.factorial : ℝ)) *
        Real.exp (-p.1 * shift n ^ 2 - 2 * p.2 * shift n) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (m.factorial : ℝ) * Real.exp (|shift n| - p.1 * shift n ^ 2 - 2 * p.2 * shift n) := by
      rw [← mul_assoc, mul_comm (Real.exp |shift n|), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      rw [mul_assoc (m.factorial : ℝ), ← Real.exp_add]
      gcongr
      have hmul : -p.2 * shift n ≤ R * |shift n| := by
        calc
          _ ≤ |-p.2 * shift n| := le_abs_self _
          _ = |p.2| * |shift n| := by rw [abs_mul, abs_neg]
          _ ≤ _ := mul_le_mul_of_nonneg_right hR (abs_nonneg _)
      have ht := mul_le_mul_of_nonneg_right hp (sq_nonneg (shift n))
      have hb := quadratic_bound ha (1 + 2 * R + (2 * Real.pi)⁻¹) |shift n|
      rw [sq_abs] at hb
      linarith only [hb, ht, hmul, habs]

private theorem locallySummable_momentTerm (m : ℕ) :
    SummableLocallyUniformlyOn (momentTerm m) positiveTime := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_positiveTime
  intro K hK hcompact
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, summable_zero, by simp⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨R, hmax⟩ := (hcompact.image (continuous_abs.comp continuous_snd)).bddAbove
  have ha : 0 < p.1 := (hK hp).1
  refine ⟨_, summable_exp_neg_abs_int.mul_left
    ((m.factorial : ℝ) * Real.exp ((1 + 2 * R + (2 * Real.pi)⁻¹)^2 / (4 * p.1))),
    fun n q hq => momentTerm_bound m ha n q (hmin hq) (hmax ⟨q, hq, rfl⟩)⟩

private noncomputable def momentGradient :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private noncomputable def momentDerivative (m : ℕ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  momentGradient (moment (m + 2) p, moment (m + 1) p)

private noncomputable def momentTermDerivative (m : ℕ) (n : ℤ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  momentGradient (momentTerm (m + 2) n p, momentTerm (m + 1) n p)

private theorem hasFDerivAt_momentTerm (m : ℕ) (n : ℤ) (p : ℝ × ℝ) :
    HasFDerivAt (momentTerm m n) (momentTermDerivative m n p) p := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-(shift n ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (2 * shift n) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (q : ℝ × ℝ) : L q = -q.1 * shift n ^ 2 - 2 * q.2 * shift n := by
    simp [L]
    ring
  convert (L.hasFDerivAt.exp.const_smul (shift n ^ m)) using 1
  · ext q
    simp [momentTerm, hL, smul_eq_mul]
  · apply ContinuousLinearMap.ext
    intro q
    simp [momentTermDerivative, momentGradient, momentTerm, hL, pow_succ, smul_eq_mul]
    ring

private theorem hasFDerivAt_moment (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ positiveTime) :
    HasFDerivAt (moment m) (momentDerivative m p) p := by
  have h₂ := (locallySummable_momentTerm (m + 2)).hasSumLocallyUniformlyOn
  have h₁ := (locallySummable_momentTerm (m + 1)).hasSumLocallyUniformlyOn
  apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_positiveTime (l := atTop)
    (f := fun s : Finset ℤ => fun q => ∑ n ∈ s, momentTerm m n q)
    (f' := fun s : Finset ℤ => fun q => ∑ n ∈ s, momentTermDerivative m n q)
    (g' := momentDerivative m) _ _ _ hp
  · rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h₂ h₁
    apply (momentGradient.uniformContinuous.comp_tendstoLocallyUniformlyOn
      (h₂.prodMk h₁)).congr
    intro s q _
    simp only [momentTermDerivative, Function.comp_def, ← map_sum]
    congr 1
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · intro s q _
    exact HasFDerivAt.fun_sum (fun n _ => hasFDerivAt_momentTerm m n q)
  · intro q hq
    exact ((locallySummable_momentTerm m).summable hq).hasSum

private theorem contDiffOn_moment (m : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (moment m) positiveTime := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing m with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp => (hasFDerivAt_moment m hp).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin isOpen_positiveTime.uniqueDiffOn]
    refine ⟨fun p hp => (hasFDerivAt_moment m hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply ContDiffOn.congr (f := momentDerivative m)
    · unfold momentDerivative
      exact momentGradient.contDiff.comp_contDiffOn ((ih (m + 2)).prodMk (ih (m + 1)))
    · intro p hp
      exact (hasFDerivAt_moment m hp).hasFDerivWithinAt.fderivWithin
        (isOpen_positiveTime.uniqueDiffWithinAt hp)

private noncomputable def kernelCoords (p : ℝ × ℝ) : ℝ × ℝ :=
  ((4 * p.1)⁻¹, (4 * p.1)⁻¹ * p.2)

private theorem circleHeatKernel_eq_moment {p : ℝ × ℝ} (hp : 0 < p.1) :
    circleHeatKernel p.1 (p.2 : AddCircle (2 * Real.pi)) =
      (Real.sqrt (4 * Real.pi * p.1))⁻¹ * Real.exp (-(4 * p.1)⁻¹ * p.2 ^ 2) *
        moment 0 (kernelCoords p) := by
  rw [circleHeatKernel_coe _ _ hp, mul_assoc _ (Real.exp _) (moment _ _)]
  apply congrArg ((Real.sqrt (4 * Real.pi * p.1))⁻¹ * ·)
  rw [moment, ← tsum_mul_left]
  congr 1
  ext n
  simp only [momentTerm, pow_zero, one_mul, ← Real.exp_add, kernelCoords]
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem contDiffOn_circleHeatKernel_lift :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => circleHeatKernel q.1 (q.2 : AddCircle (2 * Real.pi)))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have htime : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (4 * p.1)⁻¹) positiveTime :=
    (contDiffOn_const.mul contDiffOn_fst).inv fun p hp =>
      (mul_pos (by norm_num) (show 0 < p.1 from hp.1)).ne'
  have hcoords : ContDiffOn ℝ (⊤ : ℕ∞) kernelCoords positiveTime :=
    htime.prodMk (htime.mul contDiffOn_snd)
  have hraw : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => 4 * Real.pi * p.1) positiveTime :=
    contDiffOn_const.mul contDiffOn_fst
  have hpos (p : ℝ × ℝ) (hp : p ∈ positiveTime) : 0 < 4 * Real.pi * p.1 :=
    mul_pos (by positivity) hp.1
  have hnorm := (hraw.sqrt fun p hp => (hpos p hp).ne').inv
    fun p hp => (Real.sqrt_pos.2 (hpos p hp)).ne'
  apply ContDiffOn.congr
    ((hnorm.mul (htime.neg.mul (contDiffOn_snd.pow 2)).exp).mul
      ((contDiffOn_moment 0).comp hcoords fun p hp =>
        ⟨inv_pos.2 (mul_pos (by norm_num) (show 0 < p.1 from hp.1)), mem_univ _⟩))
  intro p hp
  exact circleHeatKernel_eq_moment hp.1

private noncomputable def weightedGaussian (a : ℝ) (P : Polynomial ℝ) (y : ℝ) : ℝ :=
  P.eval y * Real.exp (-a * y ^ 2)

private noncomputable def gaussianDerivative (a : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  P.derivative - Polynomial.C (2 * a) * Polynomial.X * P

private theorem hasDerivAt_weightedGaussian (a : ℝ) (P : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (weightedGaussian a P) (weightedGaussian a (gaussianDerivative a P) y) y := by
  have h := (P.hasDerivAt y).mul (((hasDerivAt_id y).pow 2).const_mul (-a)).exp
  convert h using 1
  · rfl
  · simp [weightedGaussian, gaussianDerivative]
    ring

private theorem weightedGaussian_bound {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖weightedGaussian a P y‖ ≤ C * Real.exp (-(a / 2) * y ^ 2) := by
  let C : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (i.factorial : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C * Real.exp (1 / (2 * a)), by positivity, fun y => ?_⟩
  have hp : ‖P.eval y‖ ≤ C * Real.exp |y| := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow, mul_assoc, mul_comm (i.factorial : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos i : 0 < (i.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp |y| (abs_nonneg _) i)) (norm_nonneg _)
  rw [weightedGaussian, norm_mul, Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _), mul_assoc]
  calc
    _ ≤ (C * Real.exp |y|) * Real.exp (-a * y ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.exp_le_exp.mpr
      have h := quadratic_bound (show 0 < a / 2 by positivity) 1 |y|
      rw [sq_abs] at h
      linear_combination h

private theorem integrable_weightedGaussian {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) :
    Integrable (weightedGaussian a P) := by
  obtain ⟨C, _, hC⟩ := weightedGaussian_bound ha P
  have hg := (integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)).const_mul C
  refine hg.mono' ?_ (ae_of_all _ hC)
  exact (continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_weightedGaussian a P y).continuousAt).aestronglyMeasurable

private theorem weightedGaussian_translate_bound {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ)
    (R : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧ ∀ n x, |x| ≤ R →
      ‖weightedGaussian a P (x + shift n)‖ ≤ u n := by
  obtain ⟨C, hC, h⟩ := weightedGaussian_bound ha P
  let D := Real.exp (a / 2 * R ^ 2 + (2 * (a / 2) * (2 * Real.pi) ^ 2)⁻¹)
  refine ⟨fun n => (C * D) * Real.exp (-|(n : ℝ)|), summable_exp_neg_abs_int.mul_left _,
    fun _ => by positivity, fun n x hx => ?_⟩
  dsimp only
  rw [mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left
    (gaussian_translate_bound (show 0 < a / 2 by positivity) hx n) hC)

private noncomputable def weightedPeriodization (a : ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, weightedGaussian a P (x + shift n)

private theorem locallySummable_weightedGaussian {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) :
    SummableLocallyUniformlyOn
      (fun (n : ℤ) (x : ℝ) => weightedGaussian a P (x + shift n)) univ := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := (hK.image continuous_abs).bddAbove
  obtain ⟨u, hu, _, h⟩ := weightedGaussian_translate_bound ha P R
  exact ⟨u, hu, fun n x hx => h n x (hR ⟨x, hx, rfl⟩)⟩

private theorem hasDerivAt_weightedPeriodization {a : ℝ} (ha : 0 < a) (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (weightedPeriodization a P)
      (weightedPeriodization a (gaussianDerivative a P) x) x := by
  have h := (locallySummable_weightedGaussian ha (gaussianDerivative a P)).hasSumLocallyUniformlyOn
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  refine hasDerivAt_of_tendstoLocallyUniformlyOn (l := atTop)
    (f := fun s y => ∑ n ∈ s, weightedGaussian a P (y + shift n))
    isOpen_univ h ?_ ?_ (mem_univ x)
  · refine Eventually.of_forall fun s y _ => HasDerivAt.fun_sum fun n _ => ?_
    have htrans : HasDerivAt (fun z => z + shift n) 1 y := (hasDerivAt_id y).add_const _
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_weightedGaussian a P (y + shift n)).scomp y htrans
  · exact fun y hy => ((locallySummable_weightedGaussian ha P).summable hy).hasSum

private theorem iteratedDeriv_weightedGaussian (a : ℝ) (P : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (weightedGaussian a P) = weightedGaussian a ((gaussianDerivative a)^[m] P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun y => (hasDerivAt_weightedGaussian _ _ y).deriv

private theorem iteratedDeriv_weightedPeriodization {a : ℝ} (ha : 0 < a)
    (P : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (weightedPeriodization a P) =
      weightedPeriodization a ((gaussianDerivative a)^[m] P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun y => (hasDerivAt_weightedPeriodization ha _ y).deriv

private noncomputable def realHeatKernel (t y : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(4 * t)⁻¹ * y ^ 2)

private theorem circleHeatKernel_eq_weightedPeriodization {t : ℝ} (ht : 0 < t) (x : ℝ) :
    circleHeatKernel t (x : AddCircle (2 * Real.pi)) =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * weightedPeriodization ((4 * t)⁻¹) 1 x := by
  simp only [circleHeatKernel_coe _ _ ht, weightedPeriodization, weightedGaussian,
    Polynomial.eval_one, one_mul]
  apply congrArg ((Real.sqrt (4 * Real.pi * t))⁻¹ * ·)
  congr 1
  ext n
  congr 1
  rw [div_eq_mul_inv]
  ring

private theorem iteratedDeriv_realHeatKernel_eq (m : ℕ) (t : ℝ) (x : ℝ) :
    iteratedDeriv m (realHeatKernel t) x = (Real.sqrt (4 * Real.pi * t))⁻¹ *
      weightedGaussian ((4 * t)⁻¹) ((gaussianDerivative ((4 * t)⁻¹))^[m] 1) x := by
  have hg : realHeatKernel t = fun y => (Real.sqrt (4 * Real.pi * t))⁻¹ *
      weightedGaussian ((4 * t)⁻¹) 1 y := by
    ext y
    simp [realHeatKernel, weightedGaussian]
  simp only [hg, iteratedDeriv_const_mul_field, iteratedDeriv_weightedGaussian]

private theorem iteratedDeriv_circleHeatKernel_eq (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    iteratedDeriv m (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x =
      ∑' n : ℤ, iteratedDeriv m (realHeatKernel t) (x + shift n) := by
  have ha : 0 < (4 * t)⁻¹ := by positivity
  simp only [circleHeatKernel_eq_weightedPeriodization ht, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_weightedPeriodization ha]
  simp only [iteratedDeriv_realHeatKernel_eq, weightedPeriodization, tsum_mul_left]

private theorem contDiff_realHeatKernel (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (realHeatKernel t) := by
  unfold realHeatKernel
  fun_prop

private noncomputable def gaussianNormalization (t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹

private theorem hasDerivAt_gaussianNormalization {t : ℝ} (ht : 0 < t) :
    HasDerivAt gaussianNormalization (-(2 * (4 * t)⁻¹) * gaussianNormalization t) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h := (Real.hasDerivAt_sqrt ht.ne').inv hs.ne'
  rw [Real.sq_sqrt ht.le] at h
  have hd : -(1 / (2 * Real.sqrt t)) / t = -(2 * (4 * t)⁻¹) * (Real.sqrt t)⁻¹ := by
    field_simp
    ring
  rw [hd] at h
  have H := h.const_mul (Real.sqrt (4 * Real.pi))⁻¹
  have he (r : ℝ) :
      gaussianNormalization r = (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ := by
    rw [gaussianNormalization, Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      mul_inv_rev, mul_comm]
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall he)
  rw [he]
  ring

private theorem hasDerivAt_circleHeatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let a : ℝ := (4 * t)⁻¹
    let p := kernelCoords (t, x)
    HasDerivAt (fun r => circleHeatKernel r (x : AddCircle (2 * Real.pi)))
      (gaussianNormalization t * Real.exp (-a * x ^ 2) *
        ((4 * a ^ 2 * x ^ 2 - 2 * a) * moment 0 p +
          (8 * a ^ 2 * x) * moment 1 p + (4 * a ^ 2) * moment 2 p)) t := by
  dsimp only
  let a (r : ℝ) := (4 * r)⁻¹
  have ha : HasDerivAt a (-4 * a t ^ 2) t := by
    have h := ((hasDerivAt_id t).const_mul (4 : ℝ)).inv (by simp [ht.ne'])
    refine h.congr_deriv ?_
    simp only [id_eq, mul_one, a, inv_pow, div_eq_mul_inv]
  have hp : kernelCoords (t, x) ∈ positiveTime := ⟨by
    change 0 < (4 * t)⁻¹
    positivity, mem_univ _⟩
  have hcoords : HasDerivAt (fun r => kernelCoords (r, x))
      (-4 * a t ^ 2, (-4 * a t ^ 2) * x) t := HasDerivAt.prodMk ha (ha.mul_const x)
  have hm := HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_moment 0 hp) hcoords
  have he := (ha.neg.mul_const (x ^ 2)).exp
  have hd := ((hasDerivAt_gaussianNormalization ht).mul he).mul hm
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [momentDerivative, momentGradient, kernelCoords, a]
    ring
  · filter_upwards [Ioi_mem_nhds ht] with r hr
    exact circleHeatKernel_eq_moment (p := (r, x)) hr

private theorem iteratedDeriv_realHeatKernel_two (t y : ℝ) :
    let a : ℝ := (4 * t)⁻¹
    iteratedDeriv 2 (realHeatKernel t) y =
      gaussianNormalization t * ((4 * a ^ 2 * y ^ 2 - 2 * a) * Real.exp (-a * y ^ 2)) := by
  rw [iteratedDeriv_realHeatKernel_eq]
  dsimp only [gaussianNormalization, weightedGaussian]
  congr 1
  simp [gaussianDerivative, Function.iterate_succ_apply', pow_two, mul_assoc]
  ring

theorem deriv_circleHeatKernel :
    ∀ (t x : ℝ), 0 < t →
      deriv (fun r => circleHeatKernel r (x : AddCircle (2 * Real.pi))) t =
        iteratedDeriv 2 (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x := by
  intro t x ht
  rw [(hasDerivAt_circleHeatKernel_time ht x).deriv, iteratedDeriv_circleHeatKernel_eq 2 ht]
  let a : ℝ := (4 * t)⁻¹
  let p := kernelCoords (t, x)
  have hp : p ∈ positiveTime :=
    ⟨inv_pos.2 (mul_pos (by norm_num) ht), mem_univ _⟩
  have h (m : ℕ) : Summable (fun n => momentTerm m n p) :=
    (locallySummable_momentTerm m).summable hp
  change gaussianNormalization t * Real.exp (-a * x ^ 2) *
    ((4 * a ^ 2 * x ^ 2 - 2 * a) * moment 0 p +
      (8 * a ^ 2 * x) * moment 1 p + (4 * a ^ 2) * moment 2 p) = _
  rw [moment, moment, moment, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((h 0).mul_left _).tsum_add ((h 1).mul_left _),
    ← (((h 0).mul_left _).add ((h 1).mul_left _)).tsum_add ((h 2).mul_left _),
    ← tsum_mul_left]
  congr 1
  ext n
  rw [iteratedDeriv_realHeatKernel_two]
  have he : Real.exp (-a * (x + shift n) ^ 2) =
      Real.exp (-a * x ^ 2) * Real.exp (-a * shift n ^ 2 - 2 * (a * x) * shift n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change _ = gaussianNormalization t * ((4 * a ^ 2 * (x + shift n) ^ 2 - 2 * a) *
    Real.exp (-a * (x + shift n) ^ 2))
  rw [he]
  simp only [momentTerm, p, kernelCoords, pow_zero, pow_one, one_mul]
  ring

private theorem integral_norm_circleHeatKernel_deriv_le_real (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ‖iteratedDeriv m (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x‖) ≤
      ∫ x, ‖iteratedDeriv m (realHeatKernel t) x‖ := by
  let a : ℝ := (4 * t)⁻¹
  let P : Polynomial ℝ := (gaussianDerivative a)^[m] 1
  let N : ℝ := (Real.sqrt (4 * Real.pi * t))⁻¹
  let g : ℝ → ℝ := fun x => iteratedDeriv m (realHeatKernel t) x
  have ha : 0 < a := by positivity
  have hg x : g x = N * weightedGaussian a P x := iteratedDeriv_realHeatKernel_eq m t x
  have hgcont : Continuous g :=
    ContDiff.continuous_iteratedDeriv m (contDiff_realHeatKernel t) (by simp)
  have hgi : Integrable g := by
    simp_rw [show g = fun x => N * weightedGaussian a P x from funext hg]
    exact (integrable_weightedGaussian ha P).const_mul N
  obtain ⟨u, hu, hu₀, hbound⟩ := weightedGaussian_translate_bound ha P (2 * Real.pi)
  have hgu n x (hx : x ∈ Icc 0 (2 * Real.pi)) : ‖g (x + shift n)‖ ≤ ‖N‖ * u n := by
    rw [hg, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound n x (by simpa [abs_of_nonneg hx.1] using hx.2))
      (norm_nonneg _)
  have hus := hu.mul_left ‖N‖
  have hcont : ContinuousOn (fun x => ∑' n : ℤ, ‖g (x + shift n)‖) (Icc 0 (2 * Real.pi)) :=
    continuousOn_tsum
      (fun n => (hgcont.comp (continuous_id.add continuous_const)).norm.continuousOn)
      hus (fun n x hx => by simpa only [norm_norm] using hgu n x hx)
  have hleft : Continuous (fun x =>
      ‖iteratedDeriv m (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x‖) := by
    simp only [circleHeatKernel_eq_weightedPeriodization ht, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_weightedPeriodization ha]
    exact (continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_weightedPeriodization ha P x).continuousAt)).norm
  -- Integrate the sum of the absolute values over the period cells.
  calc
    _ ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ∑' n : ℤ, ‖g (x + shift n)‖ := by
      refine intervalIntegral.integral_mono_on circlePeriod_pos.le
        (hleft.intervalIntegrable _ _) (hcont.intervalIntegrable_of_Icc circlePeriod_pos.le) ?_
      intro x hx
      rw [iteratedDeriv_circleHeatKernel_eq m ht]
      exact norm_tsum_le_tsum_norm
        (hus.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hgu n x hx))
    _ = _ := integral_periodized hgi.norm hgcont.norm hus
      (fun n => mul_nonneg (norm_nonneg _) (hu₀ n))
      (fun n x hx => by simpa only [norm_norm] using hgu n x hx)

private theorem realHeatKernel_scale {t : ℝ} (ht : 0 < t) :
    realHeatKernel t = fun x => (Real.sqrt t)⁻¹ * realHeatKernel 1 ((Real.sqrt t)⁻¹ * x) := by
  have hsq := Real.sq_sqrt ht.le
  funext x
  unfold realHeatKernel
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi), mul_one, mul_inv_rev]
  have he : -(4 * t)⁻¹ * x ^ 2 = -(4 * (1 : ℝ))⁻¹ * ((Real.sqrt t)⁻¹ * x) ^ 2 := by
    rw [mul_pow, inv_pow, hsq]
    ring
  rw [he]
  ring

private theorem integral_norm_realHeatKernel_deriv_scale (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖iteratedDeriv m (realHeatKernel t) x‖) =
      (∫ x, ‖iteratedDeriv m (realHeatKernel 1) x‖) * t ^ (-(m : ℝ) / 2) := by
  let c := (Real.sqrt t)⁻¹
  have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 ht)
  have hpow : c ^ m = t ^ (-(m : ℝ) / 2) := by
    dsimp [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hdiff : ContDiff ℝ m (realHeatKernel 1) := (contDiff_realHeatKernel 1).of_le (by simp)
  -- The change of variables cancels the normalization factor.
  rw [realHeatKernel_scale ht]
  simp only [iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_comp_const_mul hdiff c]
  simp only [norm_mul, ← mul_assoc]
  change (∫ x, ‖c‖ * ‖c ^ m‖ * ‖iteratedDeriv m (realHeatKernel 1) (c * x)‖) = _
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun y => ‖iteratedDeriv m (realHeatKernel 1) y‖) c, smul_eq_mul,
    Real.norm_eq_abs c, abs_of_pos hc, Real.norm_eq_abs (c ^ m), abs_of_nonneg (by positivity),
    abs_of_pos (inv_pos.2 hc), ← hpow]
  rw [← mul_assoc, mul_right_comm c, mul_inv_cancel₀ hc.ne', one_mul, mul_comm]

theorem exists_integral_norm_iteratedDeriv_circleHeatKernel_le :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t →
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ‖iteratedDeriv m (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x‖) ≤
          C * t ^ (-(m : ℝ) / 2) := by
  intro m
  refine ⟨∫ x, ‖iteratedDeriv m (realHeatKernel 1) x‖,
    integral_nonneg (fun _ => norm_nonneg _), fun t ht => ?_⟩
  rw [← integral_norm_realHeatKernel_deriv_scale m ht]
  exact integral_norm_circleHeatKernel_deriv_le_real m ht

/-! ## Local drift of the periodized Gaussian -/

private theorem hasDerivAt_circleHeatKernel_space {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi)))
      (gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * x ^ 2) *
        (-(2 * (4 * t)⁻¹ * x) * moment 0 (kernelCoords (t, x)) -
          2 * (4 * t)⁻¹ * moment 1 (kernelCoords (t, x)))) x := by
  have hq : kernelCoords (t, x) ∈ positiveTime :=
    ⟨inv_pos.2 (mul_pos (by norm_num) ht), mem_univ _⟩
  have hcoords : HasDerivAt (fun y : ℝ => kernelCoords (t, y)) (0, (4 * t)⁻¹ * 1) x :=
    (hasDerivAt_const x ((4 * t)⁻¹)).prodMk ((hasDerivAt_id x).const_mul ((4 * t)⁻¹))
  have hm := HasFDerivAt.comp_hasDerivAt x (hasFDerivAt_moment 0 hq) hcoords
  have he := (((hasDerivAt_id x).pow 2).const_mul (-(4 * t)⁻¹)).exp
  have hd := (he.const_mul (gaussianNormalization t)).mul hm
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [momentDerivative, momentGradient, kernelCoords]
    ring
  · exact Eventually.of_forall fun y => circleHeatKernel_eq_moment (p := (t, y)) ht

private theorem shift_exponent_le {t x s n : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| ≤ 1 / 10) (hn : 1 ≤ n) (hs : 6 * n ≤ |s|) :
    -(4 * t)⁻¹ * s ^ 2 - 2 * ((4 * t)⁻¹ * x) * s ≤ -t⁻¹ - 2 * n := by
  have hu : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hu0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have h6 : 6 ≤ |s| := by linarith
  have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
  have hss : |s| * 6 ≤ |s| * |s| := mul_le_mul_of_nonneg_left h6 (abs_nonneg s)
  have hnn : 6 * n * (6 * n) ≤ |s| * |s| := mul_le_mul hs hs (by linarith) (abs_nonneg s)
  have hn2 : n * 1 ≤ n * n := mul_le_mul_of_nonneg_left hn (by linarith)
  have hxs : -(x * s) ≤ s ^ 2 / 60 := by
    have h1 : -(x * s) ≤ |x| * |s| := by rw [← abs_mul]; exact neg_le_abs _
    have h2 : |x| * |s| ≤ 1 / 10 * |s| := mul_le_mul_of_nonneg_right hx (abs_nonneg s)
    nlinarith [hss, hsq]
  have hn36 : 36 * n ≤ s ^ 2 := by nlinarith [hnn, hn2, hsq]
  have h36 : 36 ≤ s ^ 2 := by linarith
  have hA : t⁻¹ * (-(x * s)) ≤ t⁻¹ * (s ^ 2 / 60) := mul_le_mul_of_nonneg_left hxs hu0
  have hB : t⁻¹ * 36 ≤ t⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_left h36 hu0
  have hC : 1 * s ^ 2 ≤ t⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg s)
  have hE : -(4 * t)⁻¹ * s ^ 2 - 2 * ((4 * t)⁻¹ * x) * s =
      -(t⁻¹ * s ^ 2) / 4 + t⁻¹ * (-(x * s)) / 2 := by
    field_simp [ht.ne']; ring
  rw [hE]
  linarith

private theorem norm_momentTerm_le {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| ≤ 1 / 10) {m : ℕ} (hm : m ≠ 0) (n : ℤ) :
    ‖momentTerm m n (kernelCoords (t, x))‖ ≤
      8 ^ m * (m.factorial : ℝ) * Real.exp (-t⁻¹) * Real.exp (-|(n : ℝ)|) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : momentTerm m 0 (kernelCoords (t, x)) = 0 := by
      simp [momentTerm, shift, zero_pow hm]
    rw [h0, norm_zero]
    positivity
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have habs : |shift n| = |(n : ℝ)| * (2 * Real.pi) := by
    simp only [shift, abs_mul, abs_of_pos circlePeriod_pos]
  have hs6 : 6 * |(n : ℝ)| ≤ |shift n| := by
    rw [habs]
    linarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (abs_nonneg (n : ℝ))]
  have hs8 : |shift n| ≤ 8 * |(n : ℝ)| := by
    rw [habs]
    linarith [mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg (n : ℝ))]
  have hexp := shift_exponent_le ht ht1 hx hn1 hs6
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow : |(n : ℝ)| ^ m ≤ (m.factorial : ℝ) * Real.exp |(n : ℝ)| := by
    have h := Real.pow_div_factorial_le_exp |(n : ℝ)| (abs_nonneg _) m
    rw [div_le_iff₀ hf] at h
    linarith
  change ‖shift n ^ m * Real.exp (-(4 * t)⁻¹ * shift n ^ 2 -
      2 * ((4 * t)⁻¹ * x) * shift n)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (8 * |(n : ℝ)|) ^ m * Real.exp (-t⁻¹ - 2 * |(n : ℝ)|) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs8 m) (Real.exp_le_exp.2 hexp)
          (Real.exp_nonneg _) (by positivity)
    _ = 8 ^ m * |(n : ℝ)| ^ m * Real.exp (-t⁻¹ - 2 * |(n : ℝ)|) := by rw [mul_pow]
    _ ≤ 8 ^ m * ((m.factorial : ℝ) * Real.exp |(n : ℝ)|) *
          Real.exp (-t⁻¹ - 2 * |(n : ℝ)|) := by gcongr
    _ = 8 ^ m * (m.factorial : ℝ) *
          (Real.exp |(n : ℝ)| * Real.exp (-t⁻¹ - 2 * |(n : ℝ)|)) := by ring
    _ = 8 ^ m * (m.factorial : ℝ) * Real.exp (-t⁻¹) * Real.exp (-|(n : ℝ)|) := by
        rw [← Real.exp_add, show |(n : ℝ)| + (-t⁻¹ - 2 * |(n : ℝ)|) = -t⁻¹ + -|(n : ℝ)| by ring,
          Real.exp_add]
        ring

private theorem abs_moment_kernelCoords_le {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hx : |x| ≤ 1 / 10) {m : ℕ} (hm : m ≠ 0) :
    |moment m (kernelCoords (t, x))| ≤
      8 ^ m * (m.factorial : ℝ) * Real.exp (-t⁻¹) * ∑' n : ℤ, Real.exp (-|(n : ℝ)|) := by
  rw [← Real.norm_eq_abs, moment]
  exact tsum_of_norm_bounded (summable_exp_neg_abs_int.hasSum.mul_left _)
    (norm_momentTerm_le ht ht1 hx hm)

private theorem one_le_moment_zero {q : ℝ × ℝ} (hq : q ∈ positiveTime) :
    1 ≤ moment 0 q := by
  have hsum := (locallySummable_momentTerm 0).summable hq
  calc (1 : ℝ) = momentTerm 0 0 q := by simp [momentTerm, shift]
    _ ≤ ∑' n, momentTerm 0 n q := hsum.le_tsum 0 fun n _ => by
        rw [momentTerm, pow_zero, one_mul]; exact (Real.exp_pos _).le

/-- On a short lift, the Gaussian derivative identity fails only by a periodic-image term. -/
theorem exists_abs_two_mul_deriv_circleHeatKernel_add_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ, 0 < t → t ≤ 1 → |x| ≤ 1 / 10 →
      |2 * deriv (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) x +
          circleHeatKernel t (x : AddCircle (2 * Real.pi)) * (x / t)| ≤
        C * t ^ 10 * circleHeatKernel t (x : AddCircle (2 * Real.pi)) := by
  have hS : 0 ≤ ∑' n : ℤ, Real.exp (-|(n : ℝ)|) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨8 * (Nat.factorial 11 : ℝ) * ∑' n : ℤ, Real.exp (-|(n : ℝ)|),
    mul_nonneg (by positivity) hS, fun t x ht ht1 hx => ?_⟩
  have hq : kernelCoords (t, x) ∈ positiveTime :=
    ⟨inv_pos.2 (mul_pos (by norm_num) ht), mem_univ _⟩
  have hc : circleHeatKernel t (x : AddCircle (2 * Real.pi)) =
      gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * x ^ 2) *
        moment 0 (kernelCoords (t, x)) :=
    circleHeatKernel_eq_moment (p := (t, x)) ht
  have h0 := one_le_moment_zero hq
  have h1 : |moment 1 (kernelCoords (t, x))| ≤
      8 * Real.exp (-t⁻¹) * ∑' n : ℤ, Real.exp (-|(n : ℝ)|) := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] using
      abs_moment_kernelCoords_le ht ht1 hx (m := 1) one_ne_zero
  have hexp : Real.exp (-t⁻¹) ≤ (Nat.factorial 11 : ℝ) * t ^ 11 := by
    have h := Real.pow_div_factorial_le_exp t⁻¹ (inv_nonneg.2 ht.le) 11
    calc Real.exp (-t⁻¹) = (Real.exp t⁻¹)⁻¹ := Real.exp_neg _
      _ ≤ (t⁻¹ ^ 11 / (Nat.factorial 11 : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = (Nat.factorial 11 : ℝ) * t ^ 11 := by rw [inv_div, inv_pow, div_inv_eq_mul]
  have hNE : 0 < gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * x ^ 2) := by
    unfold gaussianNormalization
    positivity
  rw [(hasDerivAt_circleHeatKernel_space ht x).deriv, hc]
  generalize moment 0 (kernelCoords (t, x)) = M0 at h0 ⊢
  generalize moment 1 (kernelCoords (t, x)) = M1 at h1 ⊢
  generalize gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * x ^ 2) = P at hNE ⊢
  have hid : 2 * (P * (-(2 * (4 * t)⁻¹ * x) * M0 - 2 * (4 * t)⁻¹ * M1)) +
      P * M0 * (x / t) = -(P * t⁻¹ * M1) := by
    field_simp [ht.ne']; ring
  rw [hid, abs_neg, abs_mul, abs_mul, abs_of_pos hNE, abs_of_pos (inv_pos.2 ht)]
  set K := (Nat.factorial 11 : ℝ)
  set S := ∑' n : ℤ, Real.exp (-|(n : ℝ)|)
  have hM1 : t⁻¹ * |M1| ≤ 8 * K * S * t ^ 10 :=
    calc t⁻¹ * |M1| ≤ t⁻¹ * (8 * (K * t ^ 11) * S) :=
          (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (by norm_num)) hS) (inv_nonneg.2 ht.le))
      _ = 8 * K * S * t ^ 10 := by field_simp [ht.ne']
  calc P * t⁻¹ * |M1| = P * (t⁻¹ * |M1|) := by ring
    _ ≤ P * (8 * K * S * t ^ 10) := mul_le_mul_of_nonneg_left hM1 hNE.le
    _ = 8 * K * S * t ^ 10 * P * 1 := by ring
    _ ≤ 8 * K * S * t ^ 10 * P * M0 :=
        mul_le_mul_of_nonneg_left h0 (mul_nonneg (by positivity) hNE.le)
    _ = 8 * K * S * t ^ 10 * (P * M0) := by ring

/-- At the origin, the periodic second derivative equals the Gaussian value `-g/(2t)` up to a
periodic-image remainder of arbitrary polynomial order. -/
theorem exists_abs_iteratedDeriv_two_circleHeatKernel_zero_add_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      |iteratedDeriv 2 (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) 0 +
          circleHeatKernel t 0 / (2 * t)| ≤
        C * t ^ k * circleHeatKernel t 0 := by
  have hS : 0 ≤ ∑' n : ℤ, Real.exp (-|(n : ℝ)|) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨32 * (Nat.factorial (k + 2) : ℝ) * ∑' n : ℤ, Real.exp (-|(n : ℝ)|),
    mul_nonneg (by positivity) hS, fun t ht ht1 => ?_⟩
  have hq : kernelCoords (t, 0) ∈ positiveTime :=
    ⟨inv_pos.2 (mul_pos (by norm_num) ht), mem_univ _⟩
  have hc : circleHeatKernel t 0 =
      gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * (0 : ℝ) ^ 2) *
        moment 0 (kernelCoords (t, 0)) :=
    circleHeatKernel_eq_moment (p := (t, 0)) ht
  have hd : iteratedDeriv 2 (fun y : ℝ => circleHeatKernel t (y : AddCircle (2 * Real.pi))) 0 =
      gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * (0 : ℝ) ^ 2) *
        ((4 * (4 * t)⁻¹ ^ 2 * (0 : ℝ) ^ 2 - 2 * (4 * t)⁻¹) * moment 0 (kernelCoords (t, 0)) +
          (8 * (4 * t)⁻¹ ^ 2 * 0) * moment 1 (kernelCoords (t, 0)) +
          (4 * (4 * t)⁻¹ ^ 2) * moment 2 (kernelCoords (t, 0))) := by
    rw [← deriv_circleHeatKernel t 0 ht]
    exact (hasDerivAt_circleHeatKernel_time ht 0).deriv
  have h0 := one_le_moment_zero hq
  have h2 := abs_moment_kernelCoords_le ht ht1 (by norm_num : |(0 : ℝ)| ≤ 1 / 10)
    (m := 2) two_ne_zero
  have hexp : Real.exp (-t⁻¹) ≤ (Nat.factorial (k + 2) : ℝ) * t ^ (k + 2) := by
    have h := Real.pow_div_factorial_le_exp t⁻¹ (inv_nonneg.2 ht.le) (k + 2)
    calc Real.exp (-t⁻¹) = (Real.exp t⁻¹)⁻¹ := Real.exp_neg _
      _ ≤ (t⁻¹ ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = (Nat.factorial (k + 2) : ℝ) * t ^ (k + 2) := by
        rw [inv_div, inv_pow, div_inv_eq_mul]
  have hNE : 0 < gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * (0 : ℝ) ^ 2) := by
    unfold gaussianNormalization
    positivity
  rw [hd, hc]
  generalize moment 0 (kernelCoords (t, 0)) = M0 at h0 ⊢
  generalize moment 1 (kernelCoords (t, 0)) = M1
  generalize moment 2 (kernelCoords (t, 0)) = M2 at h2 ⊢
  generalize gaussianNormalization t * Real.exp (-(4 * t)⁻¹ * (0 : ℝ) ^ 2) = P at hNE ⊢
  set K := (Nat.factorial (k + 2) : ℝ)
  set S := ∑' n : ℤ, Real.exp (-|(n : ℝ)|)
  have hM2 : t⁻¹ ^ 2 * |M2| ≤ 128 * K * S * t ^ k :=
    calc t⁻¹ ^ 2 * |M2|
        ≤ t⁻¹ ^ 2 * (8 ^ 2 * ((2 : ℕ).factorial : ℝ) * Real.exp (-t⁻¹) * S) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ t⁻¹ ^ 2 * (8 ^ 2 * ((2 : ℕ).factorial : ℝ) * (K * t ^ (k + 2)) * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (by positivity)) hS) (by positivity)
      _ = 128 * K * S * t ^ k := by
          rw [Nat.factorial_two, Nat.cast_two]
          field_simp
          ring
  calc _ = |P * (t⁻¹ ^ 2 * M2) / 4| := by congr 1; ring
    _ = P * (t⁻¹ ^ 2 * |M2|) / 4 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hNE,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹ ^ 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ P * (128 * K * S * t ^ k) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hNE.le) (by norm_num)
    _ = 32 * K * S * t ^ k * P * 1 := by ring
    _ ≤ 32 * K * S * t ^ k * P * M0 :=
        mul_le_mul_of_nonneg_left h0 (mul_nonneg (by positivity) hNE.le)
    _ = 32 * K * S * t ^ k * (P * M0) := by ring

end YangMillsGlobal

end
