/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Stochastic.CylindricalKernelChaining
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Terminal variation of a covariant lollipop kernel

The terminal time letter gives a derivative bound at a fixed positive
source time. On comparable positive lags its Gaussian remains integrable
after taking a difference between terminal slices. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem norm_sq_cylindricalWindow_le_of_slice_integrals {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t : ℝ}
    {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc (0 : ℝ) t))
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, Integrable fun y => ‖K s y‖ ^ 2)
    (hBound : ∀ s ∈ Ioc (0 : ℝ) t, (∫ y, ‖K s y‖ ^ 2) ≤ g s) :
    ‖F‖ ^ 2 ≤ ∫ s in Ioc (0 : ℝ) t, g s := by
  let f : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F
  let R (z : ℝ × Torus2) := ‖cylindricalKernelRowOn K j 0 t z‖ ^ 2
  have hEq : (fun z => ‖f z‖ ^ 2) =ᵐ[volume] R :=
    hF.mono fun z hz => congrArg (fun y : Y => ‖y‖ ^ 2) hz
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hI : Integrable R ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← Measure.volume_eq_prod]
    exact hf.congr hEq
  have hNorm : ‖F‖ ^ 2 = ∫ z, R z := by
    change ‖f‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa only [real_inner_self_eq_norm_sq] using integral_congr_ae hEq
  rw [hNorm, Measure.volume_eq_prod, integral_prod _ hI, ← integral_indicator measurableSet_Ioc]
  apply integral_mono_ae hI.integral_prod_left (hg.integrable_indicator measurableSet_Ioc)
  filter_upwards [hI.prod_right_ae] with s hsI
  by_cases hs : s ∈ Ioc (0 : ℝ) t
  · rw [indicator_of_mem hs]
    refine (integral_mono hsI (hK s hs) fun y => ?_).trans (hBound s hs)
    have hrow : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
      rw [cylindricalKernelRow_eq_adjoint]
      refine ((K s y).adjoint.le_opNorm _).trans_eq ?_
      rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
    change R (s, y) ≤ _
    dsimp only [R, cylindricalKernelRowOn]
    rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs)]
    exact pow_le_pow_left₀ (norm_nonneg _) hrow 2
  · have hz (y : Torus2) : R (s, y) = 0 := by
      dsimp only [R, cylindricalKernelRowOn]
      rw [indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs), norm_zero]
      norm_num
    rw [indicator_of_notMem hs]
    simp only [hz, integral_zero, le_rfl]

private theorem integral_inv_cube_terminalLag_Ioc_le {a t : ℝ} (ht : 0 ≤ t) (hta : t < a) :
    (∫ u in Ioc (0 : ℝ) t, (a - u)⁻¹ ^ 3) ≤ (a - t)⁻¹ ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun d : ℝ => d⁻¹ ^ 3), sub_zero]
  have hZero : (0 : ℝ) ∉ uIcc (a - t) a := by
    rw [uIcc_of_le (sub_le_self a ht)]
    exact fun h => (not_le_of_gt (sub_pos.mpr hta)) h.1
  have hPow (d : ℝ) : d⁻¹ ^ 3 = d ^ (-3 : ℤ) := by
    rw [zpow_neg, inv_pow]
    rfl
  simp_rw [hPow]
  rw [integral_zpow (Or.inr ⟨by decide, hZero⟩)]
  norm_num [zpow_neg, zpow_natCast, inv_pow]
  linarith only [inv_nonneg.mpr (sq_nonneg a)]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time derivative of the actual curvature heat kernel on an interior
terminal slice, with the order-two Gaussian loss used in TeX L11614–11635. -/
theorem eventually_exists_norm_deriv_terminal_isCovHeatKernelCurv_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u t : ℝ}, 0 < u → u < t → t < U → t - u ≤ 2 → ∀ y x : Torus2,
        ‖deriv (fun r => q u y r x) t‖ ≤
          (C * M.toReal) * ((t - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (t - u)))) := by
  filter_upwards [Proofs.exists_isCovHeatKernelCurv_terminalSpaceTimeWord_gaussian S] with C₀ h
  obtain ⟨hC₀, c, hc, hWord⟩ := h
  obtain ⟨C₁, hC₁, hZero⟩ := hWord 0
  obtain ⟨C₂, hC₂, hTime⟩ := hWord 2
  obtain ⟨C₃, hC₃, hConv⟩ := Proofs.integral_gaussian_mul_gaussian_half_le (half_pos hc)
  let D := 4 * C₁ * C₂ * C₃
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨hC₀, c / 2, D, half_pos hc, hD, ?_⟩
  intro U B hB q hq M hM u t hu hut htU hlag y x
  have hGen : deriv (fun r => q u y r x) t =
      Proofs.mixedKernelRow (oneFormAct S.bracket) B q U [none] [] 0 u y t x := by
    change deriv (fun r => q u y r x) t = derivWithin (fun r => q u y r x) (Ioc 0 U) t
    rw [derivWithin_of_mem_nhds (Ioc_mem_nhds (hu.trans hut) htU)]
  let d := t - u
  have hd : 0 < d := sub_pos.mpr hut
  let m := (u + t) / 2
  let b := d / 2
  have hb : 0 < b := half_pos hd
  have hb₁ : b ≤ 1 := by dsimp only [b, d]; linarith
  have hum : u < m := by dsimp only [m]; linarith
  have hmt : m < t := by dsimp only [m]; linarith
  have hmu : m - u = b := by dsimp only [m, b, d]; ring
  have htm : t - m = b := by dsimp only [m, b, d]; ring
  let F := fun r => curvature S (B r)
  let G a e := gronwallFactor C₀ F a e
  let P := (1 + curvNorm S B F 0 U 2) ^ 2
  let e (v w : Torus2) := Real.exp (-(c * dist v w ^ 2 / b))
  let E := Real.exp (-(c / 2 * dist x y ^ 2 / d))
  let L (z : Torus2) :=
    Proofs.mixedKernelRow (oneFormAct S.bracket) B q U [none] [] 0 m z t x
  let R (z : Torus2) := q u y m z
  let A₁ := ENNReal.ofReal (C₁ * b⁻¹) * G u m
  let A₂ := ENNReal.ofReal (C₂ * b⁻¹ ^ 2) * G m t * P
  have hL (z : Torus2) : ‖L z‖ₑ ≤ A₂ * ENNReal.ofReal (e x z) := by
    have h := hTime hB hq (hu.trans hum) hmt htU.le (htm ▸ hb₁) [none] rfl z x
    simp only [Proofs.mixedLagGaussianBound, max_zero, Nat.add_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul, htm] at h
    have hPow : b ^ (-(((2 : ℕ) : ℝ) + 2) / 2) = b⁻¹ ^ 2 := by
      rw [show (-(((2 : ℕ) : ℝ) + 2) / 2) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hb.le, Real.rpow_two, inv_pow]
    rw [hPow, ENNReal.ofReal_mul (sq_nonneg b⁻¹)] at h
    dsimp only [A₂, P, G, e]
    rw [ENNReal.ofReal_mul hC₂.le]
    exact h.trans_eq (by ac_rfl)
  have hR (z : Torus2) : ‖R z‖ₑ ≤ A₁ * ENNReal.ofReal (e z y) := by
    have h := hZero hB hq hu hum (hmt.le.trans htU.le) (hmu ▸ hb₁) [] rfl y z
    simp only [Proofs.mixedLagGaussianBound, max_zero, Nat.cast_zero, neg_zero,
      zero_div, Real.rpow_zero, one_mul, pow_zero, zero_add, hmu,
      show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] at h
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)] at h
    dsimp only [A₁, G, e]
    rw [ENNReal.ofReal_mul hC₁.le]
    exact h.trans_eq (by ac_rfl)
  have hCompose : deriv (fun r => q u y r x) t = ∫ z : Torus2, (L z).comp (R z) := by
    rw [hGen]
    exact (Proofs.mixedKernelRow_eq_integral_midpoint (oneFormAct S.bracket) hB.1 hq.1
      (fun hs hsr hrt ht x y => Proofs.isCovHeatKernelCurv_bracket_comp S hB hq hs hsr hrt ht y x)
      hu hum hmt htU.le [none] [] (d := 0) (by decide) y x).2
  let f (z : Torus2) := e x z * e z y
  have hf : Continuous f := by dsimp only [f, e]; fun_prop
  have hf₀ (z : Torus2) : 0 ≤ f z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hConvBd : (∫ z, f z) ≤ C₃ * b * E := by
    have h := hConv hb hb₁ x y
    have hProfile (v : ℝ) : (c / 2) * v ^ 2 / (b / 2) = c * v ^ 2 / b := by
      field_simp [hb.ne']
    have hRate : (c / 2 / 2) * dist x y ^ 2 / b = c / 2 * dist x y ^ 2 / d := by
      dsimp only [b]
      field_simp [hd.ne']
    simpa only [f, e, E, hProfile, hRate] using h
  have hProduct (z : Torus2) : ‖(L z).comp (R z)‖ₑ ≤
      (A₂ * A₁) * ENNReal.ofReal (f z) := by
    calc
      _ ≤ ‖L z‖ₑ * ‖R z‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((L z).opNorm_comp_le (R z))
      _ ≤ (A₂ * ENNReal.ofReal (e x z)) * (A₁ * ENNReal.ofReal (e z y)) :=
        mul_le_mul' (hL z) (hR z)
      _ = _ := by dsimp only [f]; rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]; ac_rfl
  have hLoss : G m t * P * G u m ≤ M := by
    rw [show G m t * P * G u m = (G u m * G m t) * P by ac_rfl,
      gronwallFactor_mul_split C₀ F hum.le hmt.le]
    exact mul_le_mul' (gronwallFactor_mono_interval hC₀ F hu.le htU.le) le_rfl
  have hScale : (C₂ * b⁻¹ ^ 2) * (C₁ * b⁻¹) * (C₃ * b * E) = D * (d⁻¹ ^ 2 * E) := by
    dsimp only [b, D]
    field_simp [hd.ne']
    ring
  have hA₁ : 0 ≤ C₁ * b⁻¹ := mul_nonneg hC₁.le (inv_nonneg.mpr hb.le)
  have hA₂ : 0 ≤ C₂ * b⁻¹ ^ 2 := mul_nonneg hC₂.le (sq_nonneg _)
  have hE : 0 ≤ C₃ * b * E := mul_nonneg (mul_nonneg hC₃.le hb.le) (Real.exp_nonneg _)
  have hFinal : 0 ≤ D * M.toReal * (d⁻¹ ^ 2 * E) :=
    mul_nonneg (mul_nonneg hD.le ENNReal.toReal_nonneg)
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  change ‖deriv (fun r => q u y r x) t‖ ≤ D * M.toReal * (d⁻¹ ^ 2 * E)
  apply (ENNReal.ofReal_le_ofReal_iff hFinal).1
  rw [ofReal_norm, hCompose]
  calc
    _ ≤ ∫⁻ z, ‖(L z).comp (R z)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, (A₂ * A₁) * ENNReal.ofReal (f z) := lintegral_mono hProduct
    _ = (A₂ * A₁) * ENNReal.ofReal (∫ z, f z) := by
      rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal
          (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ hf₀)]
    _ ≤ (A₂ * A₁) * ENNReal.ofReal (C₃ * b * E) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hConvBd)
    _ = (G m t * P * G u m) * ENNReal.ofReal (D * (d⁻¹ ^ 2 * E)) := by
      rw [← hScale, ENNReal.ofReal_mul (mul_nonneg hA₂ hA₁), ENNReal.ofReal_mul hA₂]
      dsimp only [A₁, A₂]
      ac_rfl
    _ ≤ M * ENNReal.ofReal (D * (d⁻¹ ^ 2 * E)) := mul_le_mul' hLoss le_rfl
    _ = _ := by
      have hReal : ENNReal.ofReal (D * M.toReal * (d⁻¹ ^ 2 * E)) =
          ENNReal.ofReal D * M * ENNReal.ofReal (d⁻¹ ^ 2 * E) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hD.le,
          ENNReal.ofReal_toReal hM]
      rw [hReal, ENNReal.ofReal_mul hD.le]
      ac_rfl

/-- A terminal derivative Gaussian controls differences up to the
closed right endpoint of a comparable-lag segment. -/
theorem norm_sub_terminalKernel_le_gaussian_of_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {U c L : ℝ}
    (hq : Proofs.IsPositiveGapSmooth q U) (hc : 0 < c) (hL : 0 ≤ L)
    (hDeriv : ∀ {u t : ℝ}, 0 < u → u < t → t < U → t - u ≤ 2 → ∀ y x : Torus2,
      ‖deriv (fun r => q u y r x) t‖ ≤
        L * ((t - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (t - u)))))
    {u a b : ℝ} (hu : 0 < u) (hua : u < a) (hab : a ≤ b) (hbU : b ≤ U)
    (hLag : b - u ≤ 2) (hLagComp : b - u ≤ 2 * (a - u)) (y x : Torus2) :
    ‖q u y b x - q u y a x‖ ≤
      L * ((a - u)⁻¹ ^ 2 * Real.exp (-((c / 2) * dist x y ^ 2 / (a - u)))) * (b - a) := by
  let f (r : ℝ) := q u y r x
  let D := L * ((a - u)⁻¹ ^ 2 * Real.exp (-((c / 2) * dist x y ^ 2 / (a - u))))
  obtain ⟨η, hη⟩ := torusProj_surjective y
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioc u U) := by
    simp only [f, ← hη, ← hξ]
    exact hq.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_id.prodMk contDiff_const))).contDiffOn (fun r hr => ⟨hu, hr.1, hr.2⟩)
  have hCont : ContinuousOn f (Icc a b) :=
    hSmooth.continuousOn.mono fun r hr => ⟨hua.trans_le hr.1, hr.2.trans hbU⟩
  have hRight (r : ℝ) (hr : r ∈ Ico a b) : HasDerivWithinAt f (deriv f r) (Ici r) r := by
    have hNear : Ioc u U ∈ 𝓝 r := mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨hua.trans_le hr.1, hr.2.trans_le hbU⟩) Ioo_subset_Ioc_self
    have hd := (hSmooth.differentiableOn (by simp)) r ⟨hua.trans_le hr.1, hr.2.le.trans hbU⟩
    exact (hd.differentiableAt hNear).hasDerivAt.hasDerivWithinAt
  have hBound (r : ℝ) (hr : r ∈ Ico a b) : ‖deriv f r‖ ≤ D := by
    have ha₀ : 0 < a - u := sub_pos.mpr hua
    have hLag₀ : a - u ≤ r - u := sub_le_sub_right hr.1 u
    have hr₀ : 0 < r - u := ha₀.trans_le hLag₀
    have hInv : (r - u)⁻¹ ^ 2 ≤ (a - u)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) (inv_anti₀ ha₀ hLag₀) 2
    have hExp : Real.exp (-(c * dist x y ^ 2 / (r - u))) ≤
        Real.exp (-((c / 2) * dist x y ^ 2 / (a - u))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [show (c / 2) * dist x y ^ 2 / (a - u) = c * dist x y ^ 2 / (2 * (a - u)) by
        field_simp [ha₀.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _)) hr₀
        ((sub_le_sub_right hr.2.le u).trans hLagComp)
    refine (hDeriv hu (hua.trans_le hr.1) (hr.2.trans_le hbU)
      ((sub_le_sub_right hr.2.le u).trans hLag) y x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hInv hExp (Real.exp_nonneg _) (sq_nonneg _))
      hL
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hCont hRight hBound b ⟨hab, le_rfl⟩

/-- The horizontal kernel difference on comparable positive lags. The
estimate includes a terminal slice at the closed upper time of the slab
and supports the fixed-base-time increment in TeX L11614–11635. -/
theorem eventually_exists_norm_sub_terminal_isCovHeatKernelCurv_le_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u a b : ℝ}, 0 < u → u < a → a ≤ b → b ≤ U → b - u ≤ 2 →
        b - u ≤ 2 * (a - u) → ∀ y x : Torus2,
        ‖q u y b x - q u y a x‖ ≤ (C * M.toReal) *
          ((a - u)⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / (a - u)))) * (b - a) := by
  filter_upwards [eventually_exists_norm_deriv_terminal_isCovHeatKernelCurv_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hDeriv⟩ := h
  refine ⟨hC₀, c / 2, C, half_pos hc, hC, ?_⟩
  intro U B hB q hq M hM
  exact norm_sub_terminalKernel_le_gaussian_of_deriv hq.1 hc
    (mul_nonneg hC.le ENNReal.toReal_nonneg) (hDeriv hB hq hM)

/-- A smooth positive-gap kernel is continuous in its source position. -/
theorem continuous_terminalKernel_sourceSlice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U u r : ℝ} {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hq : Proofs.IsPositiveGapSmooth q U) (hu : 0 < u) (hur : u < r) (hr : r ≤ U)
    (x : Torus2) : Continuous (fun y => q u y r x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  apply continuous_of_continuous_comp_torusProj
  have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => (u, y, r, ξ)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  exact (hq.comp_contDiff hMap (fun _ => ⟨hu, hur, hr⟩)).continuous

/-- Integrating the square of a Gaussian profile in the source position
removes one inverse power of the lag. -/
theorem exists_integral_norm_sq_le_of_terminalLag_gaussian {E : Type*}
    [NormedAddCommGroup E] {c : ℝ} (hc : 0 < c) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {k : Torus2 → E}, Continuous k →
      ∀ {d D δ : ℝ}, 0 < d → ∀ x : Torus2,
        (∀ y, ‖k y‖ ≤ D * (d⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / d))) * δ) →
        (∫ y, ‖k y‖ ^ 2) ≤ Q * D ^ 2 * δ ^ 2 * d⁻¹ ^ 3 := by
  let A := (4 * c)⁻¹
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨4 * Real.pi * A, by positivity, ?_⟩
  intro k hk d D δ hd x hSub
  have hAd : 0 < A * d := mul_pos hA hd
  let L := D ^ 2 * δ ^ 2 * d⁻¹ ^ 4
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hconst : 0 < 4 * Real.pi * (A * d) := by positivity
  have hPoint (y : Torus2) : ‖k y‖ ^ 2 ≤
      (L * (4 * Real.pi * (A * d))) * torusHeatKernel (A * d) (y - x) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hSub y) 2
    have hExp : Real.exp (-(c * dist x y ^ 2 / d)) ^ 2 =
        Real.exp (-(‖y - x‖ ^ 2) / (2 * (A * d))) := by
      rw [pow_two, ← Real.exp_add, dist_comm x y, dist_eq_norm]
      congr 1
      dsimp only [A]
      field_simp [hc.ne', hd.ne']
      ring
    have hHeat : Real.exp (-(‖y - x‖ ^ 2) / (2 * (A * d))) ≤
        (4 * Real.pi * (A * d)) * torusHeatKernel (A * d) (y - x) := by
      rw [← inv_mul_le_iff₀ hconst]
      exact gaussian_le_torusHeatKernel hAd (y - x)
    calc
      _ ≤ (D * (d⁻¹ ^ 2 * Real.exp (-(c * dist x y ^ 2 / d))) * δ) ^ 2 := h
      _ = L * Real.exp (-(‖y - x‖ ^ 2) / (2 * (A * d))) := by
        dsimp only [L]
        rw [← hExp]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hHeat hL).trans_eq (mul_assoc _ _ _).symm
  have hI : Integrable (fun y => ‖k y‖ ^ 2) :=
    (hk.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hK : Integrable (fun y => torusHeatKernel (A * d) (y - x)) := by
    have h := (continuous_torusHeatKernel hAd).comp
      (continuous_id.sub continuous_const : Continuous (fun y => y - x))
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPow : d⁻¹ ^ 4 * d = d⁻¹ ^ 3 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  calc
    _ ≤ ∫ y, (L * (4 * Real.pi * (A * d))) * torusHeatKernel (A * d) (y - x) :=
      integral_mono hI (hK.const_mul _) hPoint
    _ = L * (4 * Real.pi * (A * d)) := by
      rw [integral_const_mul, integral_sub_right_eq_self, integral_torusHeatKernel hAd, mul_one]
    _ = _ := by
      rw [← hPow]
      dsimp only [L]
      ring

/-- Square integration in the source position removes one inverse power of
the lag from the horizontal Gaussian difference used for TeX L11614–11635. -/
theorem eventually_exists_integral_norm_sq_sub_terminal_isCovHeatKernelCurv_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {u a b : ℝ}, 0 < u → u < a → a ≤ b → b ≤ U → b - u ≤ 2 →
        b - u ≤ 2 * (a - u) → ∀ x : Torus2,
        (∫ y, ‖q u y b x - q u y a x‖ ^ 2) ≤ C * M.toReal ^ 2 * (b - a) ^ 2 * (a - u)⁻¹ ^ 3 := by
  filter_upwards [eventually_exists_norm_sub_terminal_isCovHeatKernelCurv_le_gaussian S]
    with C₀ h
  obtain ⟨hC₀, c, C, hc, hC, hSub⟩ := h
  obtain ⟨Q, hQ, hMass⟩ := exists_integral_norm_sq_le_of_terminalLag_gaussian
    (E := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) hc
  refine ⟨hC₀, Q * C ^ 2, by positivity, ?_⟩
  intro U B hB q hq M hM u a b hu hua hab hbU hLag hComp x
  have hCont {r : ℝ} (hur : u < r) (hr : r ≤ U) : Continuous (fun y => q u y r x) :=
    continuous_terminalKernel_sourceSlice hq.1 hu hur hr x
  calc
    _ ≤ Q * (C * M.toReal) ^ 2 * (b - a) ^ 2 * (a - u)⁻¹ ^ 3 :=
      hMass ((hCont (hua.trans_le hab) hbU).sub (hCont hua (hab.trans hbU)))
        (sub_pos.mpr hua) x (fun y => hSub hB hq hM hu hua hab hbU hLag hComp y x)
    _ = _ := by ring

/-- The squared increment of the two terminal rows, integrated over their
common noise window, is bounded by the inverse-cube slice integral. -/
theorem norm_sq_sub_cylindricalWindow_le_of_terminalSlices {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} {U t a b D : ℝ}
    (hq : Proofs.IsPositiveGapSmooth q U) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (hta : t < a) (hab : a ≤ b) (hbU : b ≤ U)
    (x : Torus2) (j : Fin (Module.finrank ℝ E)) (F G : cylindricalIntervalClosure E)
    (hF : (F : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun u y => q u y b x) j 0 t)
    (hG : (G : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun u y => q u y a x) j 0 t)
    (hSlice : ∀ u ∈ Ioc (0 : ℝ) t,
      (∫ y, ‖q u y b x - q u y a x‖ ^ 2) ≤ D * (a - u)⁻¹ ^ 3) :
    ‖F - G‖ ^ 2 ≤ D * ((a - t)⁻¹ ^ 2 / 2) := by
  let K (u : ℝ) (y : Torus2) := q u y b x - q u y a x
  have hRow : (↑(F - G) : Lp E 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t := by
    rw [Submodule.coe_sub]
    let f : Lp E 2 (volume : Measure (ℝ × Torus2)) := F
    let g : Lp E 2 (volume : Measure (ℝ × Torus2)) := G
    change ((f - g : Lp _ 2 _) : (ℝ × Torus2) → E) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub f g, hF, hG] with z hz hFz hGz
    change (f - g : Lp _ 2 _) z = f z - g z at hz
    rw [hz, show f z = _ from hFz, show g z = _ from hGz]
    by_cases hz₀ : z.1 ∈ Ioc (0 : ℝ) t
    · simp only [cylindricalKernelRowOn,
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hz₀),
        cylindricalKernelRow_eq_adjoint, K, map_sub, sub_apply]
    · simp only [cylindricalKernelRowOn,
        indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hz₀), sub_zero]
  have hSliceI (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) : Integrable (fun y => ‖K u y‖ ^ 2) := by
    have hua := hu.2.trans_lt hta
    have hc₁ := continuous_terminalKernel_sourceSlice hq hu.1 (hua.trans_le hab) hbU x
    have hc₂ := continuous_terminalKernel_sourceSlice hq hu.1 hua (hab.trans hbU) x
    exact ((hc₁.sub hc₂).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hTimeI : IntegrableOn (fun u => D * (a - u)⁻¹ ^ 3) (Ioc (0 : ℝ) t) := by
    have hc : ContinuousOn (fun u => (a - u)⁻¹) (Icc (0 : ℝ) t) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀
        (fun u hu => (sub_pos.mpr (hu.2.trans_lt hta)).ne')
    exact (((hc.pow 3).const_mul D).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  calc
    ‖F - G‖ ^ 2 ≤ ∫ u in Ioc (0 : ℝ) t, D * (a - u)⁻¹ ^ 3 :=
      norm_sq_cylindricalWindow_le_of_slice_integrals hRow hTimeI hSliceI hSlice
    _ ≤ D * ((a - t)⁻¹ ^ 2 / 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_inv_cube_terminalLag_Ioc_le ht hta) hD

/-- The actual row increment between terminal slices retains the relative
lag difference after integrating over the common source-time window
for the fixed-base-time estimate in TeX L11614–11635. -/
theorem eventually_exists_norm_sq_cylindricalLollipop_horizontal_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a b : ℝ}, 0 ≤ t → t < a → a ≤ b → b ≤ U → b ≤ 2 →
        b - t ≤ 2 * (a - t) → ∀ (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))),
        ∀ (F G : cylindricalIntervalClosure (OneFormVal 𝔤)),
        (F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y b x) j 0 t →
        (G : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a x) j 0 t →
        ‖F - G‖ ^ 2 ≤ C * M.toReal ^ 2 * ((b - a) / (a - t)) ^ 2 := by
  filter_upwards [eventually_exists_integral_norm_sq_sub_terminal_isCovHeatKernelCurv_le S]
    with C₀ h
  obtain ⟨hC₀, C, hC, hSlice⟩ := h
  refine ⟨hC₀, C / 2, half_pos hC, ?_⟩
  intro U B hB q hq M hM t a b ht hta hab hbU hb₂ hComp x j F G hF hG
  let D := C * M.toReal ^ 2 * (b - a) ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hTime (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) :
      (∫ y, ‖q u y b x - q u y a x‖ ^ 2) ≤ D * (a - u)⁻¹ ^ 3 := by
    have hLag : b - u ≤ 2 := (sub_le_self b hu.1.le).trans hb₂
    have hSimilar : b - u ≤ 2 * (a - u) := by linarith [hu.2]
    exact hSlice hB hq hM hu.1 (hu.2.trans_lt hta) hab hbU hLag hSimilar x
  calc
    _ ≤ D * ((a - t)⁻¹ ^ 2 / 2) :=
      norm_sq_sub_cylindricalWindow_le_of_terminalSlices hq.1 hD ht hta hab hbU
        x j F G hF hG hTime
    _ = _ := by rw [div_eq_mul_inv (b - a), mul_pow]; dsimp only [D]; ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- On the common source window, the actual horizontal increment has
Gaussian moments linear in the relative change of the terminal lag
as in the estimate in TeX L11614–11635. -/
theorem eventually_exists_eLpNorm_sub_cylindricalLollipop_horizontal_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {U : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      M ≠ ⊤ → ∀ {t a b : ℝ}, 0 ≤ t → t < a → a ≤ b → b ≤ U → b ≤ 2 →
        b - t ≤ 2 * (a - t) → ∀ (x : Torus2) (hW : IsCylindricalWiener 𝓕 P W),
        ∀ (F G : Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤)),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y b x) j 0 t) →
        (∀ j, (G j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y a x) j 0 t) →
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (fun z => hW.cylindricalVectorIntegral F z - hW.cylindricalVectorIntegral G z)
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) *
              (Real.sqrt ((Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * C) *
                (M.toReal * ((b - a) / (a - t))))) := by
  filter_upwards [eventually_exists_norm_sq_cylindricalLollipop_horizontal_le S] with C₀ h
  obtain ⟨hC₀, C, hC, hRows⟩ := h
  refine ⟨hC₀, C, hC, ?_⟩
  intro U B hB q hq M hM t a b ht hta hab hbU hb₂ hComp x hW F G hF hG p hp
  let δ := (b - a) / (a - t)
  let d := Module.finrank ℝ (OneFormVal 𝔤)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hta).le
  have hSq : (∑ j, ‖F j - G j‖ ^ 2) ≤ (d : ℝ) * C * (M.toReal * δ) ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin d, C * M.toReal ^ 2 * δ ^ 2 := Finset.sum_le_sum fun j _ =>
        hRows hB hq hM ht hta hab hbU hb₂ hComp x j (F j) (G j) (hF j) (hG j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  apply hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp
  refine (Real.sqrt_le_sqrt hSq).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) hC.le),
    Real.sqrt_sq (mul_nonneg ENNReal.toReal_nonneg hδ)]

end YangMillsGlobal

end
