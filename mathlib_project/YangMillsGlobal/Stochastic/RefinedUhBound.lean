/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.YMFlow.RoughComparison

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.JumpKernel
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedFluctuations
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.CovariantCurlEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Duhamel smoothing for the refined stochastic estimates

Internal helpers for #107, covering `Yang-Mills_Global.tex` L12543–12546.
The shifted-slab results identify the classical Duhamel solution and give its smoothing estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## `le:uh_bound#smoothing` (L12543–12546), smooth `h`
→ Stochastic/RefinedUhBound.lean (new file, requested; imports Stochastic.RefinedExpectations)

Stated for the explicit Duhamel integral `∫_0^{s∧σ} ∫ 𝔮_B(s', y; s, x) h(s', y) dy ds'`
(the solution `u_h` of `e:uh_equ` once the curl equation / Duhamel identification (#97) is
available). The constant depends on `p` (Q6). -/

private theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf₀ hg₀
      (by simpa using (memLp_two_iff_integrable_sq hf).2 hf₂)
      (by simpa using (memLp_two_iff_integrable_sq hg).2 hg₂)

private theorem norm_sq_integral_le_of_weight {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {P w : α → ℝ} {f : α → E}
    (hP₀ : ∀ z, 0 ≤ P z) (hw₀ : ∀ z, 0 ≤ w z) (hP : Integrable P μ)
    (hw : AEStronglyMeasurable w μ) (hmass : (∫ z, P z ∂μ) = 1)
    (hd : ∀ z, ‖f z‖ ≤ P z * w z) (hint : Integrable (fun z => P z * w z ^ 2) μ) :
    ‖∫ z, f z ∂μ‖ ^ 2 ≤ ∫ z, P z * w z ^ 2 ∂μ := by
  let u (z : α) := Real.sqrt (P z)
  let v (z : α) := u z * w z
  have hu : AEStronglyMeasurable u μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hP.aestronglyMeasurable
  have hv := hu.mul hw
  have hu₂ (z : α) : u z ^ 2 = P z := Real.sq_sqrt (hP₀ z)
  have hv₂ (z : α) : v z ^ 2 = P z * w z ^ 2 := by
    rw [show v z = u z * w z from rfl, mul_pow, hu₂]
  have huv (z : α) : u z * v z = P z * w z := by
    rw [show v z = u z * w z from rfl, ← mul_assoc, ← pow_two, hu₂]
  have huInt : Integrable (fun z => u z ^ 2) μ := by simpa only [hu₂] using hP
  have hvInt : Integrable (fun z => v z ^ 2) μ := by simpa only [hv₂] using hint
  have hprod : Integrable (fun z => u z * v z) μ := memLp_one_iff_integrable.1
    (((memLp_two_iff_integrable_sq hu).2 huInt).mul ((memLp_two_iff_integrable_sq hv).2 hvInt))
  have hcs := integral_mul_le_sqrt_mul_sqrt (f := u) (g := v)
    (ae_of_all μ fun z => Real.sqrt_nonneg (P z))
    (ae_of_all μ fun z => mul_nonneg (Real.sqrt_nonneg (P z)) (hw₀ z))
    hu hv huInt hvInt
  simp only [hu₂, hv₂, hmass, Real.sqrt_one, one_mul] at hcs
  have hbound := (norm_integral_le_of_norm_le hprod (ae_of_all μ fun z => by
    rw [huv]
    exact hd z)).trans hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq
    (Real.sq_sqrt (integral_nonneg fun z => mul_nonneg (hP₀ z) (sq_nonneg _)))

private theorem integral_norm_sq_kernel_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) {k : Torus2 → Torus2 → E →L[ℝ] E}
    (hkle : ∀ x z, ‖k x z‖ ≤ torusHeatKernel r (x - z))
    {w : Torus2 → E} (hw : MemLp w 2) :
    (∫ x, ‖∫ z, k x z (w z)‖ ^ 2) ≤ ∫ z, ‖w z‖ ^ 2 := by
  let P (x z : Torus2) := torusHeatKernel r (x - z)
  let A (x z : Torus2) := P x z * ‖w z‖ ^ 2
  have hP : Continuous (Function.uncurry P) :=
    (continuous_torusHeatKernel hr).comp (continuous_fst.sub continuous_snd)
  have hP₀ (x z : Torus2) : 0 ≤ P x z := (torusHeatKernel_pos hr _).le
  have hcol (z : Torus2) : (∫ x, P x z) = 1 :=
    (integral_sub_right_eq_self (μ := volume) (torusHeatKernel r) z).trans
      (integral_torusHeatKernel hr)
  have hrow (x : Torus2) : (∫ z, P x z) = 1 := calc
    _ = ∫ z, P z x := integral_congr_ae (ae_of_all _ fun z => by
      simpa only [P, neg_sub] using torusHeatKernel_neg hr (z - x))
    _ = _ := hcol x
  have hw₂ := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hmA : AEStronglyMeasurable (Function.uncurry A)
      ((volume : Measure Torus2).prod volume) :=
    hP.aestronglyMeasurable.mul hw₂.aestronglyMeasurable.comp_snd
  have hA : Integrable (Function.uncurry A) ((volume : Measure Torus2).prod volume) := by
    refine (integrable_prod_iff' hmA).2 ⟨ae_of_all _ fun z => ?_, ?_⟩
    · have h := (hP.comp (continuous_id.prodMk (continuous_const (y := z))))
      exact (h.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const (‖w z‖ ^ 2)
    · have h (z x : Torus2) : ‖A x z‖ = A x z :=
        Real.norm_of_nonneg (mul_nonneg (hP₀ x z) (sq_nonneg _))
      simpa only [Function.uncurry_apply_pair, h, A, integral_mul_const, hcol, one_mul] using hw₂
  have hpoint (x : Torus2) (hx : Integrable (A x)) :
      ‖∫ z, k x z (w z)‖ ^ 2 ≤ ∫ z, A x z := by
    have hxP : Continuous (P x) :=
      (continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)
    exact norm_sq_integral_le_of_weight (hP₀ x) (fun z => norm_nonneg (w z))
      (hxP.integrable_of_hasCompactSupport (.of_compactSpace _))
      hw.aestronglyMeasurable.norm (hrow x)
      (fun z => ((k x z).le_opNorm (w z)).trans
        (mul_le_mul_of_nonneg_right (hkle x z) (norm_nonneg _))) hx
  calc
    _ ≤ ∫ x, ∫ z, A x z :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (hA.integral_norm_prod_left.congr (ae_of_all _ fun x => by
          apply integral_congr_ae
          exact ae_of_all _ fun z => abs_of_nonneg (mul_nonneg (hP₀ x z) (sq_nonneg _))))
        (hA.prod_right_ae.mono hpoint)
    _ = ∫ z, ∫ x, A x z := integral_integral_swap hA
    _ = _ := by simp only [A, integral_mul_const, hcol, one_mul]

/-- Internal (L12543–12544, the spatial `L²→Lᵖ` step for one time slice). There is a
universal `C` such that for every `p ≥ 2`, `0 < r ≤ 2`, `a ≥ 0`, continuous operator kernel `k`
dominated by a multiple of the flat kernel, `‖k(x, z)‖ ≤ a p(r, x − z)`, and `w ∈ L²(𝕋²)`,
`∫ ‖∫ k(x, z) w(z) dz‖ᵖ dx ≤ (C a r^{1/p − 1/2})ᵖ ‖w‖ᵖ_{L²}`. Route without Young (for `a > 0`
apply the `a = 1` case to `a⁻¹ k`; `a = 0` forces `k = 0`): the `L^∞` bound
`|∫ k w|² ≤ p(2r, 0) ‖w‖² ≤ (C₀/r) ‖w‖²` (`norm_sq_integral_le_of_norm_le_torusHeatKernel`,
`exists_torusHeatKernel_two_mul_zero_le_div_of_le_two`), the `L²` contraction
`∫ |∫ k w|² ≤ ∫ |w|²` (Cauchy–Schwarz against `p(r, x − ·)`, Tonelli, `integral_torusHeatKernel`
and translation invariance), and `∫ |f|ᵖ ≤ ‖f‖_∞^{p−2} ∫ |f|²`; take `C = max 1 C₀ ^ (1/2)`. -/
theorem exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (p : ℝ), 2 ≤ p → ∀ {r a : ℝ}, 0 < r → r ≤ 2 → 0 ≤ a →
      ∀ {k : Torus2 → Torus2 → E →L[ℝ] E},
      Continuous (fun q : Torus2 × Torus2 => k q.1 q.2) →
      (∀ x z, ‖k x z‖ ≤ a * torusHeatKernel r (x - z)) →
      ∀ {w : Torus2 → E}, MemLp w 2 →
        (∫ x, ‖∫ z, k x z (w z)‖ ^ p) ≤
          (C * a * r ^ (1 / p - 1 / 2)) ^ p * (∫ z, ‖w z‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C₀, hC₀, hdiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  let C := max 1 (Real.sqrt C₀)
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ p hp r a hr hr₂ ha k hk hkle w hw
  have hp₀ : 0 < p := by linarith
  rcases ha.eq_or_lt with rfl | ha
  · have hk₀ (x z : Torus2) : k x z = 0 := norm_le_zero_iff.mp (by simpa using hkle x z)
    simp [hk₀, Real.zero_rpow hp₀.ne']
  let K (x z : Torus2) := a⁻¹ • k x z
  have hK : Continuous (fun q : Torus2 × Torus2 => K q.1 q.2) := by
    dsimp [K]
    exact (continuous_const (y := a⁻¹)).smul hk
  have hKle (x z : Torus2) : ‖K x z‖ ≤ torusHeatKernel r (x - z) := by
    rw [show K x z = a⁻¹ • k x z from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using
      mul_le_mul_of_nonneg_left (hkle x z) (inv_nonneg.mpr ha.le)
  let f (x : Torus2) := ∫ z, K x z (w z)
  let I : ℝ := ∫ z, ‖w z‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  let R := r ^ (-(1 / 2) : ℝ)
  let M := C * R * Real.sqrt I
  have hR : 0 < R := Real.rpow_pos_of_pos hr _
  have hM : 0 ≤ M := by positivity
  have hsup (x : Torus2) : ‖f x‖ ≤ M := by
    have hsq := norm_sq_integral_le_of_norm_le_torusHeatKernel hr x
      (hK.comp (continuous_const.prodMk continuous_id)) (hKle x) hw
    apply (sq_le_sq₀ (norm_nonneg _) hM).1
    refine hsq.trans ((mul_le_mul_of_nonneg_right (hdiag r hr hr₂) hI).trans ?_)
    have hC₂ : C₀ ≤ C ^ 2 :=
      (Real.sq_sqrt hC₀.le).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    have hR₂ : R ^ 2 = r⁻¹ := by
      dsimp [R]
      rw [← Real.rpow_mul_natCast hr.le]
      norm_num [Real.rpow_neg_one]
    rw [show M = C * R * Real.sqrt I from rfl, mul_pow, mul_pow, hR₂, Real.sq_sqrt hI,
      div_eq_mul_inv]
    gcongr
  have hf₂ : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    have hf : AEStronglyMeasurable f volume :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hK.aestronglyMeasurable.prodMk hw.aestronglyMeasurable.comp_snd)).integral_prod_right'
    exact (integrable_const (M ^ 2)).mono' (hf.norm.pow 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsup x) 2)
  have hL₂ : (∫ x, ‖f x‖ ^ 2) ≤ I := integral_norm_sq_kernel_le hr hKle hw
  have hinterp : (∫ x, ‖f x‖ ^ p) ≤ M ^ (p - 2) * I := by
    calc
      _ ≤ ∫ x, M ^ (p - 2) * ‖f x‖ ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          (hf₂.const_mul _) (ae_of_all _ fun x => ?_)
        change ‖f x‖ ^ p ≤ M ^ (p - 2) * ‖f x‖ ^ 2
        conv_lhs => rw [show p = (p - 2) + 2 by ring]
        rw [Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hp) (by norm_num),
          Real.rpow_two]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hsup x) (sub_nonneg.mpr hp)) (sq_nonneg _)
      _ = M ^ (p - 2) * ∫ x, ‖f x‖ ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hL₂ (Real.rpow_nonneg hM _)
  have hscale (x : Torus2) : (∫ z, k x z (w z)) = a • f x := by
    rw [← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp [K, smul_smul, ha.ne']
  simp only [hscale, norm_smul, Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le (norm_nonneg _), integral_const_mul]
  calc
    _ ≤ a ^ p * (M ^ (p - 2) * I) :=
      mul_le_mul_of_nonneg_left hinterp (Real.rpow_nonneg ha.le _)
    _ ≤ a ^ p * ((C ^ p * R ^ (p - 2)) * I ^ (p / 2)) := by
      have hIpow : (Real.sqrt I) ^ (p - 2) * I = I ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hI,
          show p / 2 = 1 / 2 * (p - 2) + 1 by ring,
          Real.rpow_add_of_nonneg hI (by positivity) zero_le_one, Real.rpow_one]
      rw [show M = C * R * Real.sqrt I from rfl,
        Real.mul_rpow (mul_nonneg hC.le hR.le) (Real.sqrt_nonneg _),
        Real.mul_rpow hC.le hR.le, mul_assoc (C ^ (p - 2) * R ^ (p - 2)), hIpow]
      have hCp : C ^ (p - 2) ≤ C ^ p :=
        Real.rpow_le_rpow_of_exponent_le hC₁ (by linarith)
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hC.le ha.le) (Real.rpow_nonneg hr.le _),
        Real.mul_rpow hC.le ha.le, show R = r ^ (-(1 / 2) : ℝ) from rfl,
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
        show -(1 / 2 : ℝ) * (p - 2) = (1 / p - 1 / 2) * p by field_simp; ring]
      ring

private theorem integrableOn_sq_timeWeight {p s m : ℝ} (hp : 0 < p) (hms : m ≤ s) :
    IntegrableOn (fun t => ((s - t) ^ (1 / p - 1 / 2)) ^ (2 : ℕ)) (Ioc 0 m) := by
  have he : -1 < 2 / p - 1 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hp]
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := s - 0) (b := s - m) he)
    |>.comp_sub_left s
  have hi' : IntegrableOn (fun t => (s - t) ^ (2 / p - 1)) (Ioc 0 m) := by
    simpa only [sub_sub_cancel] using hi.1
  refine hi'.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
  change (s - t) ^ (2 / p - 1) = ((s - t) ^ (1 / p - 1 / 2)) ^ (2 : ℕ)
  rw [← Real.rpow_mul_natCast (sub_nonneg.mpr (ht.2.trans hms))]
  congr 1
  push_cast
  ring

/-- Internal (L12544–12546, the time step). For `p ≥ 2`, `0 ≤ m ≤ s` and `g ≥ 0` a.e. on
`(0, m]` with `g² ∈ L¹(0, m)` (then `g = √(g²)` a.e. is a.e.-measurable),
`∫_0^m (s − s')^{1/p − 1/2} g(s') ds' ≤ √(p/2) m^{1/p} (∫_0^m g²)^{1/2}`: Cauchy–Schwarz and
`∫_0^m (s − s')^{2/p − 1} ds' = (p/2)(s^{2/p} − (s − m)^{2/p}) ≤ (p/2) m^{2/p}` (subadditivity of
`x ↦ x^{2/p}`, `2/p ∈ (0, 1]`). The exponent `2/p − 1 > −1`, so the singularity at `s' = s`
(when `m = s`) is integrable. -/
theorem intervalIntegral_rpow_sub_mul_le_sqrt {p s m : ℝ} (hp : 2 ≤ p) (hm : 0 ≤ m)
    (hms : m ≤ s) {g : ℝ → ℝ} (hg₀ : ∀ᵐ s' ∂volume.restrict (Ioc 0 m), 0 ≤ g s')
    (hg : IntegrableOn (fun s' => g s' ^ 2) (Ioc 0 m)) :
    (∫ s' in (0 : ℝ)..m, (s - s') ^ (1 / p - 1 / 2) * g s') ≤
      Real.sqrt (p / 2) * m ^ (1 / p) * Real.sqrt (∫ s' in (0 : ℝ)..m, g s' ^ 2) := by
  let μ := volume.restrict (Ioc (0 : ℝ) m)
  let w (t : ℝ) := (s - t) ^ (1 / p - 1 / 2)
  have hp₀ : 0 < p := by linarith
  have hw₂ := integrableOn_sq_timeWeight hp₀ hms
  have hw₀ : ∀ᵐ t ∂μ, 0 ≤ w t := ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
    Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hms)) _
  have hw : AEStronglyMeasurable w μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw₂.aestronglyMeasurable).congr
      (hw₀.mono fun _ ht => Real.sqrt_sq ht)
  have hgMeas : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable).congr
      (hg₀.mono fun _ ht => Real.sqrt_sq ht)
  have hcs := integral_mul_le_sqrt_mul_sqrt hw₀ hg₀ hw hgMeas hw₂ hg
  have hd₀ : 0 < 2 / p := div_pos (by norm_num) hp₀
  have hd₁ : 2 / p ≤ 1 := (div_le_iff₀ hp₀).2 (by simpa)
  have hwInt : (∫ t, w t ^ 2 ∂μ) ≤ p / 2 * m ^ (2 / p) := by
    calc
      _ = ∫ t in (0 : ℝ)..m, (s - t) ^ (2 / p - 1) := by
        rw [intervalIntegral.integral_of_le hm]
        refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
        change ((s - t) ^ (1 / p - 1 / 2)) ^ (2 : ℕ) = (s - t) ^ (2 / p - 1)
        rw [← Real.rpow_mul_natCast (sub_nonneg.mpr (ht.2.trans hms))]
        congr 1
        push_cast
        ring
      _ = (s ^ (2 / p) - (s - m) ^ (2 / p)) / (2 / p) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (2 / p - 1)) s,
          integral_rpow (Or.inl (by linarith)), sub_zero, sub_add_cancel]
      _ ≤ _ := by
        have hsub := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hms) hm hd₀.le hd₁
        rw [sub_add_cancel] at hsub
        rw [div_eq_mul_inv, mul_comm, inv_div]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [intervalIntegral.integral_of_le hm, intervalIntegral.integral_of_le hm]
  refine hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hwInt) (Real.sqrt_nonneg _)
    |>.trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ p / 2), Real.sqrt_eq_rpow (m ^ (2 / p)),
    ← Real.rpow_mul hm, show 2 / p * (1 / 2) = 1 / p by ring]

private theorem memLp_of_integrable_nonneg_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf₀ : ∀ x, 0 ≤ f x)
    (hf : AEStronglyMeasurable f μ) (hfp : Integrable (fun x => f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hf (by simp [hp]) (by simp)).1
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (hf₀ _)] using hfp

private theorem integral_norm_rpow_integral_le_of_one_lt {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν]
    {p : ℝ} (hp : 1 < p) {F : α → β → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hslice : ∀ᵐ t ∂μ, Integrable (fun x => ‖F t x‖ ^ p) ν)
    (hnorm : Integrable (fun t => (∫ x, ‖F t x‖ ^ p ∂ν) ^ (1 / p)) μ) :
    (∫ x, ‖∫ t, F t x ∂μ‖ ^ p ∂ν) ^ (1 / p) ≤
      ∫ t, (∫ x, ‖F t x‖ ^ p ∂ν) ^ (1 / p) ∂μ := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let a (t : α) := (∫ x, ‖F t x‖ ^ p ∂ν) ^ (1 / p)
  let A := ∫ t, a t ∂μ
  have ha (t : α) : 0 ≤ a t :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hA : 0 ≤ A := integral_nonneg ha
  have hap (t : α) : a t ^ p = ∫ x, ‖F t x‖ ^ p ∂ν := by
    dsimp [a]
    rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  let L := (∫ x, ‖∫ t, F t x ∂μ‖ ^ p ∂ν) ^ (1 / p)
  -- The positive term in the slice weight allows division even on zero slices.
  have hε (ε : ℝ) (hε₀ : 0 < ε) :
      L ≤ (A + ε * μ.real univ) ^ (1 / q) * A ^ (1 / p) := by
    let b (t : α) := a t + ε
    let v (t : α) := b t ^ (1 / q)
    let u (t : α) (x : β) := ‖F t x‖ / v t
    have hb (t : α) : 0 < b t := add_pos_of_nonneg_of_pos (ha t) hε₀
    have hv (t : α) : 0 < v t := Real.rpow_pos_of_pos (hb t) _
    have hu (t : α) (x : β) : 0 ≤ u t x := div_nonneg (norm_nonneg _) (hv t).le
    have hvq (t : α) : v t ^ q = b t := by
      dsimp [v]
      rw [← Real.rpow_mul (hb t).le, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
    have hvp (t : α) : v t ^ p = b t ^ (p - 1) := by
      dsimp [v]
      rw [← Real.rpow_mul (hb t).le, one_div_mul_eq_div, hpq.div_conj_eq_sub_one]
    have hvMeas : AEStronglyMeasurable v μ :=
      (Real.continuous_rpow_const hpq.symm.one_div_nonneg).comp_aestronglyMeasurable
        (hnorm.aestronglyMeasurable.add aestronglyMeasurable_const)
    have hbInt : Integrable b μ := hnorm.add (integrable_const ε)
    have hvLp : MemLp v (ENNReal.ofReal q) μ :=
      memLp_of_integrable_nonneg_rpow hpq.symm.pos (fun t => (hv t).le) hvMeas
        (by simpa only [hvq] using hbInt)
    have huMeas : AEStronglyMeasurable (Function.uncurry u) (μ.prod ν) :=
      (hF.norm.aemeasurable.div (hvMeas.comp_fst (ν := ν)).aemeasurable).aestronglyMeasurable
    have huPowMeas : AEStronglyMeasurable
        (Function.uncurry fun t x => u t x ^ p) (μ.prod ν) :=
      (Real.continuous_rpow_const hpq.nonneg).comp_aestronglyMeasurable huMeas
    have hpow (t : α) (x : β) : u t x ^ p = ‖F t x‖ ^ p / v t ^ p :=
      Real.div_rpow (norm_nonneg _) (hv t).le p
    have hrow (t : α) : (∫ x, u t x ^ p ∂ν) ≤ a t := by
      rw [show (∫ x, u t x ^ p ∂ν) = (∫ x, ‖F t x‖ ^ p ∂ν) / v t ^ p by
        simp only [hpow, integral_div], ← hap, hvp]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (hb t) _)).2
      rw [show p = 1 + (p - 1) by ring,
        Real.rpow_add_of_nonneg (ha t) zero_le_one (sub_nonneg.mpr hp.le), Real.rpow_one,
        show 1 + (p - 1) - 1 = p - 1 by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ha t) (le_add_of_nonneg_right hε₀.le) (sub_nonneg.mpr hp.le)) (ha t)
    have huRowInt : Integrable (fun t => ∫ x, u t x ^ p ∂ν) μ :=
      hnorm.mono' huPowMeas.integral_prod_right' (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hu t x) _)]
        exact hrow t)
    have huAbs (t : α) (x : β) : ‖u t x ^ p‖ = u t x ^ p :=
      Real.norm_of_nonneg (Real.rpow_nonneg (hu t x) _)
    have huPowInt : Integrable (Function.uncurry fun t x => u t x ^ p) (μ.prod ν) := by
      refine (integrable_prod_iff huPowMeas).2 ⟨hslice.mono fun t ht => ?_, ?_⟩
      · simpa only [Function.uncurry_apply_pair, hpow] using ht.div_const (v t ^ p)
      · simpa only [Function.uncurry_apply_pair, huAbs] using huRowInt
    let J (x : β) := ∫ t, u t x ^ p ∂μ
    have hJ (x : β) : 0 ≤ J x := integral_nonneg fun t => Real.rpow_nonneg (hu t x) _
    have hJint : Integrable J ν := by
      simpa only [J, Function.uncurry_apply_pair, huAbs] using huPowInt.integral_norm_prod_right
    have hJbound : (∫ x, J x ∂ν) ≤ A := by
      change (∫ x, ∫ t, u t x ^ p ∂μ ∂ν) ≤ A
      rw [← integral_integral_swap huPowInt]
      exact integral_mono huRowInt hnorm hrow
    let D := ∫ t, b t ∂μ
    have hD : 0 ≤ D := integral_nonneg fun t => (hb t).le
    have hpoint : ∀ᵐ x ∂ν, ‖∫ t, F t x ∂μ‖ ^ p ≤ J x * D ^ (p / q) := by
      filter_upwards [huPowInt.prod_left_ae, huMeas.prodMk_right] with x hx hxMeas
      have huLp : MemLp (fun t => u t x) (ENNReal.ofReal p) μ :=
        memLp_of_integrable_nonneg_rpow hpq.pos (fun t => hu t x) hxMeas hx
      have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (ae_of_all _ fun t => hu t x) (ae_of_all _ fun t => (hv t).le) huLp hvLp
      have huv (t : α) : u t x * v t = ‖F t x‖ := div_mul_cancel₀ _ (hv t).ne'
      simp only [huv, hvq] at hH
      have hbound : ‖∫ t, F t x ∂μ‖ ≤ J x ^ (1 / p) * D ^ (1 / q) :=
        (norm_integral_le_integral_norm _).trans hH
      calc
        _ ≤ (J x ^ (1 / p) * D ^ (1 / q)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hbound hpq.nonneg
        _ = _ := by
          rw [Real.mul_rpow (Real.rpow_nonneg (hJ x) _) (Real.rpow_nonneg hD _),
            ← Real.rpow_mul (hJ x), one_div_mul_cancel hpq.ne_zero, Real.rpow_one,
            ← Real.rpow_mul hD, one_div_mul_eq_div]
    have htotal : (∫ x, ‖∫ t, F t x ∂μ‖ ^ p ∂ν) ≤ A * D ^ (p / q) := by
      have hmajor : Integrable (fun x => J x * D ^ (p / q)) ν := hJint.mul_const _
      have hmeas : AEStronglyMeasurable (fun x => ‖∫ t, F t x ∂μ‖ ^ p) ν :=
        (Real.continuous_rpow_const hpq.nonneg).comp_aestronglyMeasurable
          hF.prod_swap.integral_prod_right'.norm
      have hint := hmajor.mono' hmeas (hpoint.mono fun x hx => by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hx)
      calc
        _ ≤ ∫ x, J x * D ^ (p / q) ∂ν :=
          integral_mono_ae hint hmajor hpoint
        _ = (∫ x, J x ∂ν) * D ^ (p / q) := integral_mul_const _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hJbound (Real.rpow_nonneg hD _)
    have hD_eq : D = A + ε * μ.real univ := by
      change (∫ t, a t + ε ∂μ) = A + ε * μ.real univ
      have hai : Integrable a μ := hnorm
      rw [integral_add hai (integrable_const ε), integral_const, smul_eq_mul, mul_comm _ ε]
    calc
      L ≤ (A * D ^ (p / q)) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          htotal hpq.one_div_nonneg
      _ = _ := by
        rw [Real.mul_rpow hA (Real.rpow_nonneg hD _), ← Real.rpow_mul hD,
          show p / q * (1 / p) = 1 / q by field_simp [hpq.ne_zero],
          hD_eq, mul_comm]
  have hlim : Tendsto (fun ε : ℝ => (A + ε * μ.real univ) ^ (1 / q) * A ^ (1 / p))
      (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun ε : ℝ => (A + ε * μ.real univ) ^ (1 / q) * A ^ (1 / p)) :=
      ((Real.continuous_rpow_const hpq.symm.one_div_nonneg).comp
        (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
    have hzero : (A + 0 * μ.real univ) ^ (1 / q) * A ^ (1 / p) = A := by
      rw [zero_mul, add_zero,
        ← Real.rpow_add_of_nonneg hA hpq.symm.one_div_nonneg hpq.one_div_nonneg,
        hpq.symm.one_div_add_one_div, div_one, Real.rpow_one]
    have hc₀ := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
    change Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 ((A + 0 * μ.real univ) ^ (1 / q) * A ^ (1 / p))) at hc₀
    rwa [hzero] at hc₀
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with ε hε'
  exact hε ε hε'

/-- Internal (L12543, Minkowski's integral inequality in time, used to pass the spatial
`Lᵖ` norm inside the Duhamel time integral; not in Mathlib). For `1 ≤ p`, `0 ≤ m`, `F`
jointly a.e.-measurable on `(0, m] × 𝕋²`, a.e. slice in `Lᵖ` and slice norms integrable in
time: `(∫ ‖∫_0^m F(s', x) ds'‖ᵖ dx)^{1/p} ≤ ∫_0^m (∫ ‖F(s', x)‖ᵖ dx)^{1/p} ds'`. Route: Hölder
in `s'` with weight `a(s') = ‖F(s')‖_{Lᵖ}` and Tonelli (or duality). The integrability
hypotheses exclude the junk value `0` on the right. -/
theorem integral_norm_rpow_intervalIntegral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p m : ℝ} (hp : 1 ≤ p) (hm : 0 ≤ m) {F : ℝ → Torus2 → E}
    (hF : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioc 0 m)).prod volume))
    (hslice : ∀ᵐ s' ∂volume.restrict (Ioc 0 m), Integrable (fun x => ‖F s' x‖ ^ p))
    (hnorm : IntegrableOn (fun s' => (∫ x, ‖F s' x‖ ^ p) ^ (1 / p)) (Ioc 0 m)) :
    (∫ x, ‖∫ s' in (0 : ℝ)..m, F s' x‖ ^ p) ^ (1 / p) ≤
      ∫ s' in (0 : ℝ)..m, (∫ x, ‖F s' x‖ ^ p) ^ (1 / p) := by
  simp only [intervalIntegral.integral_of_le hm]
  rcases hp.eq_or_lt with rfl | hp
  · simp only [Real.rpow_one, div_one] at hslice hnorm ⊢
    have hn (t : ℝ) (x : Torus2) : ‖‖F t x‖‖ = ‖F t x‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    have hFi := (integrable_prod_iff hF.norm).2
      ⟨hslice, by simpa only [IntegrableOn, Function.uncurry_apply_pair, hn] using hnorm⟩
    have hmajor : Integrable (fun x => ∫ t in Ioc (0 : ℝ) m, ‖F t x‖) volume := by
      simpa only [Function.uncurry_apply_pair, hn] using hFi.integral_norm_prod_right
    have hle (x : Torus2) : ‖∫ t in Ioc (0 : ℝ) m, F t x‖ ≤
        ∫ t in Ioc (0 : ℝ) m, ‖F t x‖ := norm_integral_le_integral_norm _
    have hmeas : AEStronglyMeasurable (fun x => ‖∫ t in Ioc (0 : ℝ) m, F t x‖) volume :=
      hF.prod_swap.integral_prod_right'.norm
    have hint := hmajor.mono' hmeas (ae_of_all _ fun x => by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hle x)
    calc
      _ ≤ ∫ x, ∫ t in Ioc (0 : ℝ) m, ‖F t x‖ :=
        integral_mono_ae hint hmajor (ae_of_all _ hle)
      _ = _ := (integral_integral_swap hFi).symm
  · exact integral_norm_rpow_integral_le_of_one_lt hp hF hslice hnorm

private theorem continuousOn_fundamentalSol_terminal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hq : IsFundamentalSolOn L T q)
    (hs : s ≤ T) :
    ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => q z.1.1 z.2 s z.1.2)
      ((Ioo 0 s ×ˢ univ) ×ˢ univ) := by
  let P : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → (ℝ × Torus2) × Torus2 :=
    Prod.map (Prod.map id torusProj) torusProj
  have hP : IsOpenQuotientMap P :=
    (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).prodMap
      torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hP.restrictPreimage ((Ioo 0 s ×ˢ univ) ×ˢ univ)).continuous_comp_iff.mp
  let R (z : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) :
      ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1.1, z.2, s, z.1.2)
  have hR : Continuous R := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_fst)))
  exact hq.1.continuousOn.comp_continuous (hR.comp continuous_subtype_val)
    (fun z => ⟨z.property.1.1.1, z.property.1.1.2, hs⟩)

/-- Internal (L12543–12546, `le:uh_bound#smoothing`, no jump; Q6). For each `p ≥ 2` there is
`C(p)` such that for a Yang–Mills flow `B` on `(0, T]`, `T ≤ 2`, with integrable spatial
curvature supremum, its covariant kernel `𝔮_B`, `0 < s ≤ T`, `σ > 0` and `h` continuous on
`[0, σ] × 𝕋²`, the Duhamel integral `u(s, x) = ∫_0^{s∧σ} ∫ 𝔮_B(s', y; s, x) h(s', y) dy ds'`
satisfies `‖u(s)‖_{Lᵖ} ≤ C(p) G (s ∧ σ)^{1/p} ‖h‖_{L²([0,σ]×𝕋²)}` with the Gronwall factor
`G = exp(2‖ad‖ ∫_0^s sup_z |F_B^{12}|)`, an explicit stand-in for `Gr_s(C₀F_B)`, to be replaced
by the shared `Gr` (Q3) via a comparison lemma (no `𝓕` term is needed for `k = 0`). Route:
`norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` (`‖𝔮_B‖ ≤ G p(s − s', x − y)`, monotone
in the lower limit by integrability),
`exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel` per slice with `a = G`,
`integral_norm_rpow_intervalIntegral_le`, `intervalIntegral_rpow_sub_mul_le_sqrt`. -/
theorem exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T σ s : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q → T ≤ 2 →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) volume 0 T →
      0 < σ → 0 < s → s ≤ T →
      ContinuousOn (fun q : ℝ × Torus2 => h q.1 q.2) (Icc 0 σ ×ˢ univ) →
        (∫ x, ‖∫ s' in (0 : ℝ)..min s σ, ∫ y, q s' y s x (h s' y)‖ ^ p) ≤
          (C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in (0 : ℝ)..s, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (min s σ) ^ (1 / p)) ^ p *
          (∫ s' in (0 : ℝ)..σ, ∫ y, ‖h s' y‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hSpatial⟩ := exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel
  have hp₀ : 0 < p := by linarith
  refine ⟨C * Real.sqrt (p / 2), mul_pos hC (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro S T σ s B q h hB hq hT hCurv hσ hs hsT hh
  let m := min s σ
  let μ := volume.restrict (Ioc (0 : ℝ) m)
  let mCurv (t : ℝ) := ⨆ z : Torus2, ‖curvature S (B t) z 0 1‖
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let G := Real.exp (L * ∫ t in (0 : ℝ)..s, mCurv t)
  let F (t : ℝ) (x : Torus2) := ∫ y, q t y s x (h t y)
  let E₂ (t : ℝ) := ∫ y, ‖h t y‖ ^ 2
  let g (t : ℝ) := Real.sqrt (E₂ t)
  let w (t : ℝ) := (s - t) ^ (1 / p - 1 / 2)
  let a (t : ℝ) := (∫ x, ‖F t x‖ ^ p) ^ (1 / p)
  have hgSq (t : ℝ) : g t ^ 2 = E₂ t := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hm : 0 ≤ m := le_min hs.le hσ.le
  have hms : m ≤ s := min_le_left _ _
  have hmσ : m ≤ σ := min_le_right _ _
  have hG : 0 < G := Real.exp_pos _
  have hsub (t : ℝ) (ht : t ∈ Ioo 0 m) : t ∈ Icc 0 σ :=
    ⟨ht.1.le, ht.2.le.trans hmσ⟩
  have hqTerm := continuousOn_fundamentalSol_terminal
    (show IsFundamentalSolOn _ _ q from hq) hsT
  have hFprod : ContinuousOn
      (fun z : (ℝ × Torus2) × Torus2 => q z.1.1 z.2 s z.1.2 (h z.1.1 z.2))
      ((Ioo 0 m ×ˢ univ) ×ˢ univ) := by
    apply ContinuousOn.clm_apply
    · exact hqTerm.mono (fun z hz => ⟨⟨⟨hz.1.1.1, hz.1.1.2.trans_le hms⟩, trivial⟩, trivial⟩)
    · exact hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun z hz => ⟨hsub z.1.1 hz.1.1, mem_univ _⟩)
  have hFc : ContinuousOn (Function.uncurry F) (Ioo 0 m ×ˢ univ) :=
    continuousOn_integral_of_compact_support isCompact_univ hFprod
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    rw [show μ = volume.restrict (Ioc (0 : ℝ) m) from rfl,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_prod_eq_prod_univ]
    exact hFc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hGood : ∀ᵐ t ∂μ, t ∈ Ioo 0 m := by
    rw [show μ = volume.restrict (Ioc (0 : ℝ) m) from rfl,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact self_mem_ae_restrict measurableSet_Ioo
  have hslice : ∀ᵐ t ∂μ, Integrable (fun x => ‖F t x‖ ^ p) := hGood.mono fun t ht => by
    have hc : Continuous (fun x : Torus2 => F t x) :=
      hFc.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
        (fun x => ⟨ht, mem_univ x⟩)
    exact ((Real.continuous_rpow_const hp₀.le).comp hc.norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hE : ContinuousOn E₂ (Icc 0 σ) :=
    continuousOn_integral_of_compact_support isCompact_univ (hh.norm.pow 2)
      (fun _ y _ hy => (hy (mem_univ y)).elim)
  have hEσ : IntervalIntegrable E₂ volume 0 σ := hE.intervalIntegrable_of_Icc hσ.le
  have hg₂ : IntegrableOn (fun t => g t ^ 2) (Ioc 0 m) := by
    simpa only [hgSq] using hEσ.1.mono_set (Ioc_subset_Ioc le_rfl hmσ)
  have hw₂ := integrableOn_sq_timeWeight hp₀ hms
  have hw₀ : ∀ᵐ t ∂μ, 0 ≤ w t := hGood.mono fun _ ht =>
    Real.rpow_nonneg (sub_nonneg.mpr (ht.2.le.trans hms)) _
  have hwMeas : AEStronglyMeasurable w μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw₂.aestronglyMeasurable).congr
      (hw₀.mono fun _ ht => Real.sqrt_sq ht)
  have hgMeas : AEStronglyMeasurable g μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg₂.aestronglyMeasurable).congr
      (ae_of_all _ fun _ => Real.sqrt_sq (Real.sqrt_nonneg _))
  have hwg : Integrable (fun t => w t * g t) μ :=
    memLp_one_iff_integrable.1
      (((memLp_two_iff_integrable_sq hwMeas).2 hw₂).mul
        ((memLp_two_iff_integrable_sq hgMeas).2 hg₂))
  have haMeas : AEStronglyMeasurable a μ :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).comp_aestronglyMeasurable
      ((Real.continuous_rpow_const hp₀.le).comp_aestronglyMeasurable hF.norm).integral_prod_right'
  have hE₀ (t : ℝ) : 0 ≤ E₂ t := integral_nonneg fun _ => sq_nonneg _
  have hCurvS : IntervalIntegrable mCurv volume 0 s :=
    hCurv.mono_set (by simpa only [uIcc_of_le hs.le, uIcc_of_le (hs.le.trans hsT)]
      using Icc_subset_Icc (show (0 : ℝ) ≤ 0 from le_rfl) hsT)
  have hL : 0 ≤ L :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg S.bracket.toContinuousBilinearMap)
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 m) : a t ≤ C * G * (w t * g t) := by
    have hts : t < s := ht.2.trans_le hms
    have hlag := sub_pos.mpr hts
    have hGrow : (∫ r in t..s, mCurv r) ≤ ∫ r in (0 : ℝ)..s, mCurv r :=
      intervalIntegral.integral_mono_interval ht.1.le hts.le le_rfl
        (ae_of_all _ fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hCurvS
    have hdom (x y : Torus2) : ‖q t y s x‖ ≤ G * torusHeatKernel (s - t) (x - y) :=
      (Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hB hq ht.1 hts hsT y x).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hGrow hL))
          (torusHeatKernel_pos hlag _).le)
    have hk : Continuous (fun z : Torus2 × Torus2 => q t z.2 s z.1) :=
      hqTerm.comp_continuous
        (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd)
        (fun _ => ⟨⟨⟨ht.1, hts⟩, trivial⟩, trivial⟩)
    have hht : Continuous (h t) :=
      hh.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
        (fun y => ⟨hsub t ht, mem_univ y⟩)
    have hLp : MemLp (h t) 2 :=
      (memLp_two_iff_integrable_sq_norm hht.aestronglyMeasurable).2
        ((hht.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    have hsp : (∫ x, ‖F t x‖ ^ p) ≤ (C * G * w t) ^ p * E₂ t ^ (p / 2) :=
      hSpatial p hp hlag ((sub_le_self _ ht.1.le).trans (hsT.trans hT)) hG.le hk hdom hLp
    have hw₀t : 0 ≤ w t := Real.rpow_nonneg hlag.le _
    have hb := Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsp (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hE₀ t) _),
      ← Real.rpow_mul (show 0 ≤ C * G * w t by positivity), mul_one_div_cancel hp₀.ne',
      Real.rpow_one, ← Real.rpow_mul (hE₀ t),
      show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at hb
    exact (show a t ≤ C * G * w t * g t from hb).trans_eq (mul_assoc _ _ _)
  have ha₀ (t : ℝ) : 0 ≤ a t :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have haInt : IntegrableOn a (Ioc 0 m) := (hwg.const_mul (C * G)).mono' haMeas
    (hGood.mono fun t ht => by simpa only [Real.norm_of_nonneg (ha₀ t)] using hbound t ht)
  have hMink := integral_norm_rpow_intervalIntegral_le (by linarith : 1 ≤ p)
    hm hF hslice haInt
  have hTime := intervalIntegral_rpow_sub_mul_le_sqrt hp hm hms
    (ae_of_all μ fun _ => Real.sqrt_nonneg _) hg₂
  have hEnergy : (∫ t in (0 : ℝ)..m, g t ^ 2) ≤ ∫ t in (0 : ℝ)..σ, E₂ t := by
    simp only [hgSq]
    exact intervalIntegral.integral_mono_interval le_rfl hm hmσ (ae_of_all _ hE₀) hEσ
  let U := ∫ x, ‖∫ t in (0 : ℝ)..m, F t x‖ ^ p
  let W := ∫ t in (0 : ℝ)..σ, E₂ t
  let D := C * Real.sqrt (p / 2) * G * m ^ (1 / p)
  have hFinal : U ^ (1 / p) ≤ D * Real.sqrt W := calc
    _ ≤ ∫ t in (0 : ℝ)..m, a t := hMink
    _ ≤ C * G * ∫ t in (0 : ℝ)..m, w t * g t := by
      simp only [intervalIntegral.integral_of_le hm, ← integral_const_mul]
      exact integral_mono_ae haInt (hwg.const_mul _) (hGood.mono hbound)
    _ ≤ C * G * (Real.sqrt (p / 2) * m ^ (1 / p) * Real.sqrt W) :=
      mul_le_mul_of_nonneg_left (hTime.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hEnergy) (by positivity))) (by positivity)
    _ = _ := by dsimp [D]; ring
  have hU : 0 ≤ U := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hσ.le (fun t _ => hE₀ t)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpFinal := Real.rpow_le_rpow (Real.rpow_nonneg hU _) hFinal hp₀.le
  rw [← Real.rpow_mul hU, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    Real.mul_rpow hD (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hW,
    show 1 / 2 * p = p / 2 by ring] at hpFinal
  exact hpFinal

/-! ## Duhamel solution and smoothing on a shifted slab -/

section ShiftedDuhamel

open scoped ContDiff

private theorem intervalIntegral_comp_add_left_from_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b : ℝ) :
    (∫ r in (0 : ℝ)..b - a, f (a + r)) = ∫ r in a..b, f r := by
  simpa only [add_zero, add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := b - a) f a)

/-- Internal (H1; L12487–12491, `e:uh_equ` on a general horizon). The statement of
`isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift` with the flow on `[a, b]` and the kernel
horizon `b − a` in place of `[a, a + 2]` and `2`. Route: its proof with `a + 2` replaced by `b`
(`exists_smooth_forcedCovLapCurvSlab_zero {a b}` and
`covariantCurvature_eq_duhamel_of_zero_initial_limit {b T}` are horizon-general; no lag-`≤ 2`
bound is used); the case `b ≤ a` is trivial. `isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift`
keeps its name and statement and is re-proved as the `b = a + 2` corollary
(`add_sub_cancel_left`). Also the input of plan row A1 (classical solution from a singular start,
closed-slab Duhamel from an interior time). -/
theorem isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon (S : YMHSetting n 𝔤 V) {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (b - a) (fun τ => B (a + τ)) q)
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    IsClassicalSolOn (fun r f y => covLapCurv S S.bracket (B r) f y + h r y) (Icc a b)
      (fun t x => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x (h s y)) := by
  by_cases hab : a < b
  · obtain ⟨w, P, hw, hw₀, _, hP⟩ :=
      exists_smooth_forcedCovLapCurvSlab_zero S S.bracket hab hB.1 hh
    have hShift : MapsTo (fun r : ℝ => a + r) (Icc 0 (b - a)) (Icc a b) := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hB' : IsYMFlowOn S (Icc 0 (b - a)) (fun r => B (a + r)) :=
      (hB.comp_const_add a).mono hShift
    have hw' : ContinuousOn (fun r => w (a + r)) (Icc 0 (b - a)) :=
      (show ContinuousOn w (Icc a b) from
        fun t ht => (hP t ht).1.continuousWithinAt).comp
          (continuous_const.add continuous_id).continuousOn hShift
    have hZero : Tendsto (fun r => w (a + r)) (𝓝[>] 0) (𝓝 0) := by
      have hc := hw'.continuousWithinAt (left_mem_Icc.mpr (sub_nonneg.mpr hab.le))
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE (sub_pos.mpr hab),
        add_zero, hw₀] at hc
      exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    let H : C(Icc a b × Torus2, OneFormVal 𝔤) :=
      ⟨_, continuous_torusLift_slab (f := h) hh.continuousOn⟩
    let G : ℝ → C(Torus2, OneFormVal 𝔤) := IccExtend hab.le H.curry
    have hGc : Continuous (fun r => G (a + r)) :=
      (continuous_IccExtend_iff.mpr H.curry.continuous).comp (continuous_const.add continuous_id)
    have hG (r : ℝ) (hr : r ∈ Icc a b) (x : Torus2) : G r x = h r x := by
      change IccExtend hab.le H.curry r x = _
      rw [IccExtend_of_mem hab.le H.curry hr]
      rfl
    let u (t : ℝ) (x : Torus2) := ∫ s in a..t, ∫ y, q (s - a) y (t - a) x (h s y)
    have hu (t : ℝ) (ht : t ∈ Icc a b) : u t = w t := by
      rcases ht.1.eq_or_lt with heq | hlt
      · subst t
        funext x
        simp [u, hw₀]
      have hb : 0 < t - a := sub_pos.mpr hlt
      have hbT : t - a ≤ b - a := sub_le_sub_right ht.2 a
      have hSub : Ioc (0 : ℝ) (t - a) ⊆ Icc 0 (b - a) :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hbT)
      funext x
      have heq := covariantCurvature_eq_duhamel_of_zero_initial_limit S S.bracket
        S.inner_bracket_left hb hbT hB' hq (fun r => w (a + r)) (fun r => G (a + r))
        (hw'.mono hSub) hZero hGc.continuousOn
        (hGc.norm.continuousOn.intervalIntegrable_of_Icc hb.le)
        (fun r hr => contDiff_torusLift_slice (f := fun s y => w s y) (hw.of_le (by simp))
          (hShift (hSub (Ioo_subset_Ioc_self hr)))) (fun r hr => ?_) x
      · calc
          u t x = ∫ r in (0 : ℝ)..t - a, ∫ y, q r y (t - a) x (h (a + r) y) := by
            symm
            simpa only [add_sub_cancel_left] using intervalIntegral_comp_add_left_from_zero
              (fun s => ∫ y, q (s - a) y (t - a) x (h s y)) a t
          _ = ∫ r in (0 : ℝ)..t - a, ∫ y, q r y (t - a) x (G (a + r) y) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hb.le
            intro r hr
            simp only [hG _ (hShift (hSub (Ioo_subset_Ioc_self hr)))]
          _ = w t x := by simpa only [add_sub_cancel] using heq.symm
      · have hr' : a + r ∈ Ioo a b :=
          ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hD := (hP (a + r) (Ioo_subset_Icc_self hr')).1.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
        refine ⟨P (a + r) - G (a + r), ?_, fun y => ?_⟩
        · simpa only [sub_add_cancel, Function.comp_def, one_smul] using
            hD.scomp r ((hasDerivAt_id r).const_add a)
        · rw [ContinuousMap.sub_apply, (hP _ (Ioo_subset_Icc_self hr')).2,
            hG _ (Ioo_subset_Icc_self hr'), add_sub_cancel_right]
    change IsClassicalSolOn _ _ u
    refine ⟨hw.congr (fun p hp => congrFun (hu p.1 hp.1) (torusProj p.2)), ?_⟩
    intro t ht x
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    have ht'' : t ∈ Icc a b := Ioo_subset_Icc_self ht'
    have hD := (hP t ht'').1.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    have hEval := (ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal 𝔤) x).hasFDerivAt (x := w t)
    rw [hu t ht'']
    refine ((hEval.comp_hasDerivAt t hD).congr_deriv ((hP t ht'').2 x)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with r hr
    exact congrFun (hu r hr) x
  · refine ⟨(contDiffOn_const (c := (0 : OneFormVal 𝔤))).congr (fun z hz => ?_), fun r hr => ?_⟩
    · have hz' : z.1 = a := le_antisymm (hz.1.2.trans (le_of_not_gt hab)) hz.1.1
      simp [hz']
    · rw [interior_Icc] at hr
      exact (hab (hr.1.trans hr.2)).elim

/-- Internal (L12487–12491, `e:uh_equ`, the solution `u_h` as a Duhamel integral; Q4). For a
Yang–Mills flow `B` on `[a, a + 2]`, the kernel `q` of `B(a + ·)` and a forcing `h` smooth on the
closed slab, `u(t, x) = ∫_a^t ∫ 𝔮_B(s, y; t, x) h(s, y) dy ds` is a classical solution of
`∂_t u = Δ_B u + 2 ad(F_B) u + h` (`covLapCurv`) on `[a, a + 2]` (and `u(a) = 0` trivially).
Route: `exists_smooth_forcedCovLapCurvSlab_zero` gives a smooth zero-datum solution `w` on the
closed slab; `covariantCurvature_eq_duhamel_of_zero_initial_limit` for the translated flow
(`exists_isCovHeatKernelCurv_comp_const_add`, `b = t − a`, `w(a + ·) → 0` by continuity) gives
`w(t) = ∫_0^{t−a} ∫ q(r, y; t − a, x) h(a + r, y)`, then `r = s − a`; so `u = w` on the slab. -/
theorem isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q)
    {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h p.1 (torusProj p.2))
      (Icc a (a + 2) ×ˢ univ)) :
    IsClassicalSolOn (fun r f y => covLapCurv S S.bracket (B r) f y + h r y) (Icc a (a + 2))
      (fun t x => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x (h s y)) := by
  exact isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon S hB (by rwa [add_sub_cancel_left]) hh

/-- Internal (L12524–12527, L12543–12546, `e:uh_estimate_lem` in the Q4 slab, no jump; Q6). For
each `p ≥ 2` there is `C(p)` such that for a Yang–Mills flow on `[a, a + 2]`, the kernel `q` of
`B(a + ·)`, `a < σ`, `a < s ≤ a + 2` and `h` continuous on `[a, σ] × 𝕋²`,
`‖∫_a^{s∧σ} ∫ 𝔮_B(r, y; s, ·) h(r, y)‖ᵖ_{Lᵖ} ≤ (C G_s (s∧σ − a)^{1/p})ᵖ ‖h‖ᵖ_{L²((a,σ)×𝕋²)}`,
`G_s = exp(2‖ad‖ ∫_a^s sup|F_B|)`. Translation of
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le` (`T = 2`, flow `B(a + ·)`, which is
YM on `Ioc 0 2`; `r ↦ r − a` in all time integrals, `min s σ − a = min (s − a) (σ − a)`).
The interval integrability of `r ↦ sup_z |F_{B(a+r)}(z)|` needs measurability as well as the
bound on the closed slab: take continuity of the sup on the slab (the slab-continuity lemmas
`continuous_curvature_slab`, `continuousOn_iSup_norm_of_slab` are private on main; reprove or
copy, as `ShiftedLinearField` already does for the bound). -/
theorem exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ s : ℝ}
      {B : ℝ → Torus2 → OneFormVal 𝔤}
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc a (a + 2)) B →
      IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q →
      a < σ → a < s → s ≤ a + 2 →
      ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) →
        (∫ x, ‖∫ r in a..min s σ, ∫ y, q (r - a) y (s - a) x (h r y)‖ ^ p) ≤
          (C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ∫ r in a..s, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) *
            (min s σ - a) ^ (1 / p)) ^ p *
          (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hEstimate⟩ :=
    exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_le (n := n) (𝔤 := 𝔤) (V := V) p hp
  refine ⟨C, hC, fun S a σ s B q h hB hq hσ hs hs₂ hh => ?_⟩
  have hB' : IsYMFlowOn S (Icc 0 2) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr =>
      show a + r ∈ Icc a (a + 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hCurv := continuous_curvature_on_torus_slab S (B := fun r => B (a + r))
    (by norm_num : (0 : ℝ) < 2)
    (hB'.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
  have hSup := (continuousOn_iSup_norm_torus_slab
    (F := fun r z => curvature S (B (a + r)) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hCurv))).1
  have hh' : ContinuousOn (fun z : ℝ × Torus2 => h (a + z.1) z.2)
      (Icc 0 (σ - a) ×ˢ univ) := by
    apply hh.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    intro z hz
    have hz' : a + z.1 ∈ Icc a σ := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    exact ⟨hz', hz.2⟩
  have H := hEstimate S (h := fun r y => h (a + r) y) (hB'.mono Ioc_subset_Icc_self) hq le_rfl
    (hSup.intervalIntegrable_of_Icc (by norm_num))
    (sub_pos.mpr hσ) (sub_pos.mpr hs) (by linarith) hh'
  have hDuhamel (x : Torus2) :
      (∫ r in (0 : ℝ)..min s σ - a, ∫ y, q r y (s - a) x (h (a + r) y)) =
        ∫ r in a..min s σ, ∫ y, q (r - a) y (s - a) x (h r y) := by
    simpa only [add_sub_cancel_left] using intervalIntegral_comp_add_left_from_zero
      (fun r => ∫ y, q (r - a) y (s - a) x (h r y)) a (min s σ)
  simpa only [min_sub_sub_right, hDuhamel,
    intervalIntegral_comp_add_left_from_zero (fun r => ⨆ z, ‖curvature S (B r) z 0 1‖) a s,
    intervalIntegral_comp_add_left_from_zero (fun r => ∫ y, ‖h r y‖ ^ 2) a σ] using H

end ShiftedDuhamel

/-! ## The curl of the Duhamel response for smooth forcing (L12492–12507, no jump) -/

section SmoothForcingCurl

open scoped ContDiff

private theorem continuousOn_torus_of_lift_slab {E : Type*} [TopologicalSpace E]
    {a b : ℝ} {F : ℝ → Torus2 → E}
    (hF : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Torus2 => F z.1 z.2) (Icc a b ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_torusLift_slab hF).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val))

/-- Internal (B9 = H2; L12492–12499 at the terminal time of a flow on `[a, σ]`, needed because
`B⁻` lives only on `[a, σ]`; `e:vh_duhamel` for the pre-jump part `v_h(σ−)`). Statement unchanged
from revision 2, already under a new name: that of
`covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq` with the horizon `2` replaced by `σ − a`:
for a flow on `[a, σ]`, its kernels `𝔮⁻`, `𝔭⁻` of `Bm(a + ·)`, `h` smooth and `t ∈ (a, σ]`,
`curl_{B(t)} u_h(t)(x) = ∫_a^t ∫ 𝔭⁻(curl h) − ∫_a^t ∫ 𝔭⁻(2 ad(∇²F¹²) u²)
− ∫_a^t ∫ 𝔭⁻(2 ad(∇¹F¹²) u¹)`. Route: the proof of
`covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq` with H1, `IsYMFlowOn.isClassicalSolOn_
covariantCurl_forced`, S2 and H4 in place of the horizon-2 wrappers. Rev3 naming: the general
lemmas are H1–H4 and S2 (distinct names), and the horizon-2 exports
`covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq`,
`isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift`,
`isClassicalSolOn_duhamel_isCovHeatKernel_bracket_shift`,
`integrable_intervalIntegrable_isCovHeatKernel_bracket_shift` and D5 keep their exact statements,
re-proved as `b = a + 2` corollaries. With a singular `B⁻` use B10. -/
theorem covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a σ) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => B (a + τ)) q)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket (σ - a) (fun τ => B (a + τ)) p)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)))
    {t : ℝ} (ht : t ∈ Ioc a σ) (x : Torus2) :
    covariantCurl S (B t)
        (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x =
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x
          (covariantCurl S (B s) (fun y' => h (s, y')) y)) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 1 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 1))) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 0 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 0))) := by
  have ha : a < σ := ht.1.trans_le ht.2
  let Ψ : ℝ → Torus2 → OneFormVal 𝔤 :=
    fun s y => ∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))
  let dF (j : Fin 2) (s : ℝ) (y : Torus2) : 𝔤 :=
    covD S.bracket (B s) j (fun y' => curvature S (B s) y' 0 1) y
  let f₀ (s : ℝ) (y : Torus2) : 𝔤 := covariantCurl S (B s) (fun y' => h (s, y')) y
  let f₁ (s : ℝ) (y : Torus2) : 𝔤 := (2 : ℝ) • S.bracket (dF 1 s y) (Ψ s y 1)
  let f₂ (s : ℝ) (y : Torus2) : 𝔤 := (2 : ℝ) • S.bracket (dF 0 s y) (Ψ s y 0)
  -- Step 1: `u_h` is the one-form Duhamel response.
  have hΨ := isClassicalSolOn_duhamel_isCovHeatKernelCurv_horizon S hB hq
    (h := fun s y => h (s, y)) hh.contDiffOn
  -- Step 2: the forced curl equation (`YMFlow/CovariantCurlEvolution`).
  have hgSlice : ∀ s ∈ Icc a σ, ContDiff ℝ 1 ((fun y => h (s, y)) ∘ torusProj) :=
    fun s _ => (hh.comp (contDiff_const.prodMk contDiff_id)).of_le
      (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hv := IsYMFlowOn.isClassicalSolOn_covariantCurl_forced ha hB hΨ hgSlice
  have hv' : IsClassicalSolOn
      (fun r φ y => covLap S.bracket (B r) φ y + (f₀ r y - f₁ r y - f₂ r y))
      (Icc a σ) (fun s => covariantCurl S (B s) (Ψ s)) :=
    ⟨hv.1, fun r hr y => (hv.2 r hr y).congr_deriv (by simp only [f₀, f₁, f₂, dF, Ψ]; abel)⟩
  have hv₀ : ∀ y, covariantCurl S (B a) (Ψ a) y = 0 := fun y => by
    simp [Ψ, covariantCurl, covD, torusPartial]
  -- Step 3: each forcing piece is smooth on the closed slab.
  have hhj (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2) j) (Icc a σ ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hh.contDiffOn
  have hf₀ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f₀ z.1 (torusProj z.2))
      (Icc a σ ×ˢ univ) :=
    (Proofs.contDiffOn_covD_torusLift S.bracket ha (m := (⊤ : ℕ∞)) hB.1
        (u := fun s y => h (s, y) 1) (by simpa using hhj 1) 0).sub
      (Proofs.contDiffOn_covD_torusLift S.bracket ha (m := (⊤ : ℕ∞)) hB.1
        (u := fun s y => h (s, y) 0) (by simpa using hhj 0) 1)
  have hcurv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => curvature S (B z.1) (torusProj z.2) 0 1)
      (Icc a σ ×ˢ univ) :=
    Proofs.contDiffOn_curvature_torusLift S ha (m := (⊤ : ℕ∞)) (by simpa using hB.1) 0 1
  have hdF (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => dF j z.1 (torusProj z.2)) (Icc a σ ×ˢ univ) :=
    Proofs.contDiffOn_covD_torusLift S.bracket ha (m := (⊤ : ℕ∞)) hB.1
      (u := fun s y => curvature S (B s) y 0 1) (by simpa using hcurv) j
  have hΨj (k : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => Ψ z.1 (torusProj z.2) k) (Icc a σ ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp_contDiffOn hΨ.1
  have hbr (j k : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      (2 : ℝ) • S.bracket (dF j z.1 (torusProj z.2)) (Ψ z.1 (torusProj z.2) k))
      (Icc a σ ×ˢ univ) :=
    ((((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hdF j)).clm_apply
      (hΨj k)).const_smul (2 : ℝ))).congr fun z _ => by
        simp only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply]
  have hc₀ := continuousOn_torus_of_lift_slab (F := f₀) hf₀.continuousOn
  have hc₁ := continuousOn_torus_of_lift_slab (F := f₁) (hbr 1 1).continuousOn
  have hc₂ := continuousOn_torus_of_lift_slab (F := f₂) (hbr 0 0).continuousOn
  -- Step 4: the scalar Duhamel representation on the total forcing.
  have hrep := eq_duhamel_isCovHeatKernel_bracket_horizon_of_isClassicalSolOn S hB hp
    (f := fun s y => f₀ s y - f₁ s y - f₂ s y) ((hc₀.sub hc₁).sub hc₂) hv' hv₀ t ht x
  -- Step 5: split the three pieces.
  have hB' := hB.mono Ioc_subset_Icc_self
  obtain ⟨hy₀, hI₀⟩ :=
    integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon S hB' hp hc₀ ht x
  obtain ⟨hy₁, hI₁⟩ :=
    integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon S hB' hp hc₁ ht x
  obtain ⟨hy₂, hI₂⟩ :=
    integrable_intervalIntegrable_isCovHeatKernel_bracket_horizon S hB' hp hc₂ ht x
  have hI₀₁ : IntervalIntegrable (fun s => (∫ y, p (s - a) y (t - a) x (f₀ s y)) -
      ∫ y, p (s - a) y (t - a) x (f₁ s y)) volume a t := hI₀.sub hI₁
  change covariantCurl S (B t) (Ψ t) x = _
  rw [hrep]
  calc
    _ = ∫ s in a..t, ((∫ y, p (s - a) y (t - a) x (f₀ s y)) -
          (∫ y, p (s - a) y (t - a) x (f₁ s y))) -
          ∫ y, p (s - a) y (t - a) x (f₂ s y) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => ?_
      have h₀₁ : Integrable (fun y => p (s - a) y (t - a) x (f₀ s y) -
          p (s - a) y (t - a) x (f₁ s y)) := (hy₀ s hs).sub (hy₁ s hs)
      simp only [map_sub]
      rw [integral_sub h₀₁ (hy₂ s hs), integral_sub (hy₀ s hs) (hy₁ s hs)]
    _ = _ := by
      rw [intervalIntegral.integral_sub hI₀₁ hI₂, intervalIntegral.integral_sub hI₀ hI₁]

/-- Internal (L12492–12499, `e:vh_duhamel`, smooth `h`, no jump; Q4). For a Yang–Mills flow on
`[a, a + 2]`, the kernels `𝔮_B`, `𝔭_B` of `B(a + ·)`, `h` smooth on `ℝ × 𝕋²` and
`u_h(t, ·) = ∫_a^t ∫ 𝔮_B(s, y; t, ·) h(s, y)`, for `t ∈ (a, a + 2]`:
`curl_B u_h(t, x) = ∫_a^t ∫ 𝔭_B(curl_B h) − ∫_a^t ∫ 𝔭_B(2 ad(∇²F¹²) u²)
− ∫_a^t ∫ 𝔭_B(2 ad(∇¹F¹²) u¹)` (Lean indices 1 ↔ source 2, 0 ↔ source 1). Route:
`isClassicalSolOn_duhamel_isCovHeatKernelCurv_shift` →
`IsYMFlowOn.isClassicalSolOn_covariantCurl_forced` → scalar D5, split by
`integrable_intervalIntegrable_isCovHeatKernel_bracket_shift`. -/
theorem covariantCurl_duhamel_isCovHeatKernelCurv_shift_eq (S : YMHSetting n 𝔤 V) {a : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a (a + 2)) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket 2 (fun τ => B (a + τ)) q)
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket 2 (fun τ => B (a + τ)) p)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h (z.1, torusProj z.2)))
    {t : ℝ} (ht : t ∈ Ioc a (a + 2)) (x : Torus2) :
    covariantCurl S (B t)
        (fun x' => ∫ s in a..t, ∫ y, q (s - a) y (t - a) x' (h (s, y))) x =
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x
          (covariantCurl S (B s) (fun y' => h (s, y')) y)) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 1 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 1))) -
      (∫ s in a..t, ∫ y, p (s - a) y (t - a) x ((2 : ℝ) • S.bracket
          (covD S.bracket (B s) 0 (fun y' => curvature S (B s) y' 0 1) y)
          ((∫ r in a..s, ∫ z, q (r - a) z (s - a) y (h (r, z))) 0))) := by
  exact covariantCurl_duhamel_isCovHeatKernelCurv_horizon_eq S hB
    (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left]) hh ht x

end SmoothForcingCurl

section JumpUhBound

open scoped ContDiff

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12521–12547, `e:uh_estimate_lem` for `s > σ`, jump case; Q4, Q6). For each
`p ≥ 2` there is `C(p)` such that, in the jump encoding, for `a < σ < s ≤ a + 2` and `h`
continuous on `[a, σ] × 𝕋²`,
`‖∫_a^σ ∫ Q(r, y; s, ·) h(r, y)‖ᵖ_{Lᵖ} ≤ (C Gr (σ − a)^{1/p})ᵖ ‖h‖ᵖ_{L²((a,σ)×𝕋²)}` with
`Gr = exp(2‖[·,·]‖ (∫_a^σ sup|F_{B⁻}| + ∫_σ^s sup|F_{B⁺}|))` (`s ∧ σ = σ`; no `𝓕` term for
`k = 0`). Route: `norm_jumpKernel_le` (exponent monotone in `r`), per slice
`exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel` (lag `s − r ∈ (s − σ, 2]`,
joint continuity `continuous_jumpKernel_field`), `integral_norm_rpow_intervalIntegral_le`, then
`(s − r)^{1/p − 1/2} ≤ (σ − r)^{1/p − 1/2}` and `intervalIntegral_rpow_sub_mul_le_sqrt` (as
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le`). -/
theorem exists_integral_norm_rpow_duhamel_jumpKernel_le (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ s : ℝ}
      {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc a σ) Bm → IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ r ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q r y t x = ∫ z, (Kp t x z).comp (qm (r - a) y (σ - a) z)) →
      a < σ → σ < s → s ≤ a + 2 →
      ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ) →
        (∫ x, ‖∫ r in a..σ, ∫ y, Q r y s x (h r y)‖ ^ p) ≤
          (C * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..s, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (σ - a) ^ (1 / p)) ^ p *
          (∫ r in a..σ, ∫ y, ‖h r y‖ ^ 2) ^ (p / 2) := by
  obtain ⟨C, hC, hSpatial⟩ := exists_integral_norm_rpow_integral_le_of_norm_le_mul_torusHeatKernel
  have hp₀ : 0 < p := by linarith
  refine ⟨C * Real.sqrt (p / 2), mul_pos hC (Real.sqrt_pos.2 (by positivity)), ?_⟩
  intro S a σ s Bm Bp qm qp Kp Q h hBm hBp hqm hqp hKp hQ haσ hσs hs₂ hh
  let m := σ - a
  let μ := volume.restrict (Ioc (0 : ℝ) m)
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let M (r : ℝ) := ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖
  let G := Real.exp (L * ((∫ r in a..σ, M r) + ∫ r in σ..s, P r))
  let F (t : ℝ) (x : Torus2) := ∫ y, Q (a + t) y s x (h (a + t) y)
  let E₂ (t : ℝ) := ∫ y, ‖h (a + t) y‖ ^ 2
  let g (t : ℝ) := Real.sqrt (E₂ t)
  let w (t : ℝ) := (m - t) ^ (1 / p - 1 / 2)
  let N (t : ℝ) := (∫ x, ‖F t x‖ ^ p) ^ (1 / p)
  have hm : 0 ≤ m := sub_nonneg.mpr haσ.le
  have hs : s ∈ Ioc σ (a + 2) := ⟨hσs, hs₂⟩
  have hG : 0 < G := Real.exp_pos _
  have hShift (t : ℝ) (ht : t ∈ Ioo 0 m) : a + t ∈ Ioo a σ :=
    ⟨by linarith [ht.1], by dsimp [m] at ht; linarith [ht.2]⟩
  have hh' : ContinuousOn (fun z : ℝ × Torus2 => h (a + z.1) z.2) (Icc 0 m ×ˢ univ) := by
    apply hh.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    intro z hz
    change (a + z.1, z.2) ∈ Icc a σ ×ˢ univ
    exact ⟨⟨by linarith [hz.1.1], by dsimp [m] at hz; linarith [hz.1.2]⟩, hz.2⟩
  have hBp' : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun t => Bp (σ + t)) :=
    (hBp.comp_const_add σ).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKc : Continuous (fun z : Torus2 × Torus2 => Kp s z.1 z.2) := by
    have hK' (b : ℝ) (hb : b ∈ Ioc 0 (a + 2 - σ)) (x z : Torus2) :
        Tendsto (fun r => qp r z b x) (𝓝[>] 0) (𝓝 (Kp (σ + b) x z)) := by
      simpa only [add_sub_cancel_left] using
        hKp (σ + b) ⟨by linarith [hb.1], by linarith [hb.2]⟩ x z
    simpa only [add_sub_cancel] using continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice
      S hBp' hqp hK' (sub_pos.mpr hσs) (sub_le_sub_right hs₂ σ)
  have hPre := continuousOn_fundamentalSol_terminal
    (show IsFundamentalSolOn _ _ qm from hqm) (le_refl m)
  have hQc : ContinuousOn (fun z : (ℝ × Torus2) × Torus2 => Q (a + z.1.1) z.2 s z.1.2)
      ((Ioo 0 m ×ˢ univ) ×ˢ univ) := by
    refine (continuousOn_integral_of_compact_support (μ := (volume : Measure Torus2)) (k := univ)
      (f := fun (z : (ℝ × Torus2) × Torus2) v => (Kp s z.1.2 v).comp (qm z.1.1 z.2 m v))
      isCompact_univ ?_ (by simp)).congr ?_
    · exact (hKc.comp (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd)).continuousOn.clm_comp
        (hPre.comp ((((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
          continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn
          (fun z hz => ⟨⟨hz.1.1.1, trivial⟩, trivial⟩))
    · intro z hz
      simpa only [add_sub_cancel_left] using hQ _ (hShift _ hz.1.1) z.2 s hs z.1.2
  have hFc : ContinuousOn (Function.uncurry F) (Ioo 0 m ×ˢ univ) := by
    apply continuousOn_integral_of_compact_support isCompact_univ _ (by simp)
    exact hQc.clm_apply (hh'.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨Ioo_subset_Icc_self hz.1.1, trivial⟩))
  have hμ : μ = volume.restrict (Ioo 0 m) := (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hF : AEStronglyMeasurable (Function.uncurry F) (μ.prod volume) := by
    rw [hμ, Measure.restrict_prod_eq_prod_univ]
    exact hFc.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have hGood : ∀ᵐ t ∂μ, t ∈ Ioo 0 m := hμ ▸ ae_restrict_mem measurableSet_Ioo
  have hslice : ∀ᵐ t ∂μ, Integrable (fun x => ‖F t x‖ ^ p) := hGood.mono fun t ht => by
    have hc := hFc.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
    exact ((Real.continuous_rpow_const hp₀.le).comp hc.norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hE : ContinuousOn E₂ (Icc 0 m) :=
    continuousOn_integral_of_compact_support isCompact_univ (hh'.norm.pow 2) (by simp)
  have hE₀ (t : ℝ) : 0 ≤ E₂ t := integral_nonneg fun _ => sq_nonneg _
  have hgSq (t : ℝ) : g t ^ 2 = E₂ t := Real.sq_sqrt (hE₀ t)
  have hEInt : Integrable E₂ μ := (hE.intervalIntegrable_of_Icc hm).1
  have hg₂ : Integrable (fun t => g t ^ 2) μ := by
    rwa [show (fun t => g t ^ 2) = E₂ from funext hgSq]
  have hw₂ : Integrable (fun t => w t ^ 2) μ := integrableOn_sq_timeWeight hp₀ (le_refl m)
  have hw₀ : ∀ᵐ t ∂μ, 0 ≤ w t := hGood.mono fun _ ht =>
    Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
  have hwMeas : AEStronglyMeasurable w μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw₂.aestronglyMeasurable).congr
      (hw₀.mono fun _ ht => Real.sqrt_sq ht)
  have hgMeas : AEStronglyMeasurable g μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hEInt.aestronglyMeasurable
  have hwg : Integrable (fun t => w t * g t) μ :=
    memLp_one_iff_integrable.1
      (((memLp_two_iff_integrable_sq hwMeas).2 hw₂).mul
        ((memLp_two_iff_integrable_sq hgMeas).2 hg₂))
  have hN₀ (t : ℝ) : 0 ≤ N t :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hNMeas : AEStronglyMeasurable N μ :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).comp_aestronglyMeasurable
      ((Real.continuous_rpow_const hp₀.le).comp_aestronglyMeasurable hF.norm).integral_prod_right'
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCG : 0 ≤ C * G := mul_nonneg hC.le hG.le
  have hbound (t : ℝ) (ht : t ∈ Ioo 0 m) : N t ≤ C * G * (w t * g t) := by
    have hr := hShift t ht
    have hlag := sub_pos.mpr (hr.2.trans hσs)
    have hGrow : (∫ r in a + t..σ, M r) ≤ ∫ r in a..σ, M r :=
      intervalIntegral_iSup_curvature_norm_mono_left S hr.1.le hr.2
        (hBm.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
    have hdom (x y : Torus2) : ‖Q (a + t) y s x‖ ≤ G * torusHeatKernel (s - (a + t)) (x - y) :=
      (norm_jumpKernel_le S hBm hBp hqm hqp hKp hQ hr hs y x).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hGrow le_rfl) hL))
          (torusHeatKernel_pos hlag _).le)
    have hk := (continuous_jumpKernel_field S hBp hqm hqp hKp hQ hr hs).1.comp continuous_swap
    have hht : Continuous (h (a + t)) :=
      hh'.comp_continuous ((continuous_const (y := t)).prodMk continuous_id)
        (fun y => ⟨Ioo_subset_Icc_self ht, mem_univ y⟩)
    have hLp : MemLp (h (a + t)) 2 :=
      (memLp_two_iff_integrable_sq_norm hht.aestronglyMeasurable).2
        ((hht.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    have hsp := hSpatial p hp hlag (by linarith [hr.1] : s - (a + t) ≤ 2) hG.le hk hdom hLp
    have hExp : 1 / p - 1 / 2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hp₀).2 (by linarith))
    have hwle : (s - (a + t)) ^ (1 / p - 1 / 2) ≤ w t :=
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by dsimp [m]; linarith) hExp
    have hCGw : 0 ≤ C * G * w t := mul_nonneg hCG (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    have hsp' : (∫ x, ‖F t x‖ ^ p) ≤ (C * G * w t) ^ p * E₂ t ^ (p / 2) :=
      hsp.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg hCG (Real.rpow_nonneg hlag.le _))
          (mul_le_mul_of_nonneg_left hwle hCG) hp₀.le)
        (Real.rpow_nonneg (hE₀ t) _))
    have hb := Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hsp' (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg hCGw _) (Real.rpow_nonneg (hE₀ t) _),
      ← Real.rpow_mul hCGw, mul_one_div_cancel hp₀.ne',
      Real.rpow_one, ← Real.rpow_mul (hE₀ t),
      show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at hb
    exact (show N t ≤ C * G * w t * g t from hb).trans_eq (mul_assoc _ _ _)
  have hmajor := hwg.const_mul (C * G)
  have hNInt : Integrable N μ := hmajor.mono' hNMeas
    (hGood.mono fun t ht => by simpa only [Real.norm_of_nonneg (hN₀ t)] using hbound t ht)
  have hMink := integral_norm_rpow_intervalIntegral_le (by linarith : 1 ≤ p) hm hF hslice hNInt
  have hTime := intervalIntegral_rpow_sub_mul_le_sqrt hp hm (le_refl m) (g := g)
    (ae_of_all μ fun t => Real.sqrt_nonneg (E₂ t)) hg₂
  let U := ∫ x, ‖∫ t in (0 : ℝ)..m, F t x‖ ^ p
  let W := ∫ t in (0 : ℝ)..m, E₂ t
  let D := (C * Real.sqrt (p / 2)) * G * m ^ (1 / p)
  have hFinal : U ^ (1 / p) ≤ D * Real.sqrt W := calc
    _ ≤ ∫ t in (0 : ℝ)..m, N t := hMink
    _ ≤ C * G * ∫ t in (0 : ℝ)..m, w t * g t := by
      simp only [intervalIntegral.integral_of_le hm, ← integral_const_mul]
      exact integral_mono_ae hNInt hmajor (hGood.mono hbound)
    _ ≤ C * G * (Real.sqrt (p / 2) * m ^ (1 / p) * Real.sqrt W) := by
      simp only [hgSq] at hTime
      exact mul_le_mul_of_nonneg_left hTime (by positivity)
    _ = _ := by dsimp only [D]; ring
  have hU : 0 ≤ U := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hm (fun t _ => hE₀ t)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpFinal := Real.rpow_le_rpow (Real.rpow_nonneg hU _) hFinal hp₀.le
  rw [← Real.rpow_mul hU, one_div_mul_cancel hp₀.ne', Real.rpow_one,
    Real.mul_rpow hD (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hW,
    show 1 / 2 * p = p / 2 by ring] at hpFinal
  have hDuhamel (x : Torus2) :
      (∫ t in (0 : ℝ)..m, F t x) = ∫ r in a..σ, ∫ y, Q r y s x (h r y) :=
    intervalIntegral_comp_add_left_from_zero (fun r => ∫ y, Q r y s x (h r y)) a σ
  simpa only [U, hDuhamel, W, E₂, D, G, L, M, P, m,
    intervalIntegral_comp_add_left_from_zero (fun r => ∫ y, ‖h r y‖ ^ 2) a σ] using hpFinal

/-- Internal (L12487–12491 `e:uh_equ` with the jump, L12543–12547: `u_h(s) = e^{(s−σ)Δ_{B⁺}} u_h(σ)`
for `s > σ`, Q2). If `u₀` is represented by `u_h(σ, ·) = ∫_a^σ ∫ 𝔮⁻(r, y; σ, ·) h(r, y)` and `v` is
the frozen propagation of `u₀` along `B⁺(σ + ·)`, then
`v(s − σ, x) = ∫_a^σ ∫ Q(r, y; s, x) h(r, y)` for `s ∈ (σ, a + 2]`. Route:
`IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice` with `f = u_h(σ)` (continuous:
Gaussian domination of `qm` by `Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` and
dominated convergence), then Fubini over `(z, r, y)` (integrable: `Kp` bounded by
`norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice` at lag `s − σ > 0`,
`∫_z ‖qm‖ ≤ Gr`) and `hQ`. -/
theorem IsCovHeatPropagationCurv.apply_eq_duhamel_jumpKernel (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Icc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ r ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q r y t x = ∫ z, (Kp t x z).comp (qm (r - a) y (σ - a) z))
    (haσ : a < σ) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {h : ℝ → Torus2 → OneFormVal 𝔤}
    (hh : ContinuousOn (fun z : ℝ × Torus2 => h z.1 z.2) (Icc a σ ×ˢ univ))
    {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : IsRepresentedBy u₀ (fun z => ∫ r in a..σ, ∫ y, qm (r - a) y (σ - a) z (h r y)))
    {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => Bp (σ + τ)) u₀ v)
    {s : ℝ} (hs : s ∈ Ioc σ (a + 2)) (x : Torus2) :
    v (s - σ) x = ∫ r in a..σ, ∫ y, Q r y s x (h r y) := by
  have hBm' : IsYMFlowOn S (Icc 0 (σ - a)) (fun t => Bm (a + t)) :=
    (hBm.comp_const_add a).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBp' : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun t => Bp (σ + t)) :=
    (hBp.comp_const_add σ).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let q (r : ℝ) (y z : Torus2) := qm (r - a) y (σ - a) z
  let F (r : ℝ) (z : Torus2) := ∫ y, q r y z (h r y)
  let μ := volume.restrict (Ioo a σ)
  have hμ : ∀ᵐ r ∂μ, r ∈ Ioo a σ := ae_restrict_mem measurableSet_Ioo
  have hInterval (f : ℝ → OneFormVal 𝔤) : (∫ r in a..σ, f r) = ∫ r, f r ∂μ := by
    rw [intervalIntegral.integral_of_le haσ.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hqc : ContinuousOn (fun p : (ℝ × Torus2) × Torus2 => q p.1.1 p.2 p.1.2)
      ((Ioo a σ ×ˢ univ) ×ˢ univ) := by
    refine (continuousOn_fundamentalSol_terminal
      (show IsFundamentalSolOn _ _ qm from hqm) le_rfl).comp
      ((((continuous_fst.comp continuous_fst).sub continuous_const).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd).continuousOn ?_
    intro p hp
    exact ⟨⟨⟨sub_pos.mpr hp.1.1.1, sub_lt_sub_right hp.1.1.2 a⟩, trivial⟩, trivial⟩
  have hFc : ContinuousOn (Function.uncurry F) (Ioo a σ ×ˢ univ) := by
    apply continuousOn_integral_of_compact_support isCompact_univ _ (by simp)
    exact hqc.clm_apply (hh.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨Ioo_subset_Icc_self hp.1.1, trivial⟩))
  obtain ⟨H, hH⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_Icc.prod isCompact_univ) hh
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let M (t : ℝ) := ⨆ y : Torus2, ‖curvature S (Bm (a + t)) y 0 1‖
  let G := Real.exp (L * ∫ t in (0 : ℝ)..σ - a, M t)
  have hqbound (r : ℝ) (hr : r ∈ Ioo a σ) (y z : Torus2) :
      ‖q r y z‖ ≤ G * torusHeatKernel (σ - r) (z - y) := by
    have hr₀ := sub_pos.mpr hr.1
    have hrσ := sub_lt_sub_right hr.2 a
    have hGrow := intervalIntegral_iSup_curvature_norm_mono_left S hr₀.le hrσ
      (B := fun t => Bm (a + t))
      (hBm'.1.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
    have hGaussian := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
      (isYMFlowOn_Ioc_of_Icc S hBm') hqm hr₀ hrσ le_rfl y z
    rw [sub_sub_sub_cancel_right] at hGaussian
    refine hGaussian.trans (mul_le_mul_of_nonneg_right ?_ (torusHeatKernel_pos
      (sub_pos.mpr hr.2) _).le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hGrow (by positivity))
  have hFbound (r : ℝ) (hr : r ∈ Ioo a σ) (z : Torus2) : ‖F r z‖ ≤ G * H := by
    have hlag := sub_pos.mpr hr.2
    have hFlatc := (continuous_torusHeatKernel hlag).comp
      ((continuous_const (y := z)).sub continuous_id)
    have hFlat : Integrable (fun y => (G * H) * torusHeatKernel (σ - r) (z - y)) :=
      (hFlatc.const_mul (G * H)).integrable_of_hasCompactSupport (.of_compactSpace _)
    calc
      _ ≤ ∫ y, (G * H) * torusHeatKernel (σ - r) (z - y) := by
        apply norm_integral_le_of_norm_le hFlat
        refine ae_of_all _ fun y => ((q r y z).le_opNorm _).trans ?_
        rw [mul_right_comm G H]
        exact mul_le_mul (hqbound r hr y z) (hH (r, y) ⟨Ioo_subset_Icc_self hr, trivial⟩)
          (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (torusHeatKernel_pos hlag _).le)
      _ = _ := by
        have hSym (y : Torus2) :
            torusHeatKernel (σ - r) (z - y) = torusHeatKernel (σ - r) (y - z) := by
          rw [← neg_sub y z, torusHeatKernel_neg hlag]
        simp_rw [hSym]
        rw [integral_const_mul, integral_sub_right_eq_self _ z, integral_torusHeatKernel hlag,
          mul_one]
  have hFi (z : Torus2) : Integrable (fun r => F r z) μ := by
    refine (integrable_const (G * H)).mono' ?_ (hμ.mono fun r hr => hFbound r hr z)
    exact (hFc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, trivial⟩)).aestronglyMeasurable measurableSet_Ioo
  have hU : Continuous (fun z => ∫ r in a..σ, F r z) := by
    simp only [hInterval]
    apply continuous_of_dominated (bound := fun _ => G * H)
      (fun z => (hFi z).aestronglyMeasurable) (fun z => hμ.mono fun r hr => hFbound r hr z)
      (integrable_const _)
    exact hμ.mono fun r hr => hFc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr, trivial⟩)
  have hs₀ : 0 < s - σ := sub_pos.mpr hs.1
  have hsT : s - σ ≤ a + 2 - σ := sub_le_sub_right hs.2 σ
  rw [IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice hBp' hqp hκ hκ₂
    hu₀ hU hv hs₀ hsT (hKp s hs x)]
  obtain ⟨K, hKc, hKlim⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S hBp' hqp hs₀ hsT x
  have hK : Continuous (Kp s x) :=
    (continuous_of_continuous_comp_torusProj hKc.continuous).congr fun z =>
      tendsto_nhds_unique (hKlim z) (hKp s hs x z)
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_torusHeatKernel hs₀).continuousOn
  let P := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ∫ t in (0 : ℝ)..s - σ, ⨆ z : Torus2, ‖curvature S (Bp (σ + t)) z 0 1‖) * D
  have hP (z : Torus2) : ‖Kp s x z‖ ≤ P :=
    (norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice S hBp' hqp hs₀ hsT (hKp s hs x z)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD (x - z) (mem_univ _)))
        (Real.exp_pos _).le)
  have hFK : Integrable (fun p : ℝ × Torus2 => Kp s x p.2 (F p.1 p.2)) (μ.prod volume) := by
    refine (integrable_const (P * (G * H))).mono' ?_ ?_
    · rw [show μ = volume.restrict (Ioo a σ) from rfl, Measure.restrict_prod_eq_prod_univ]
      exact ((hK.comp continuous_snd).continuousOn.clm_apply hFc).aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
      exact ((Kp s x p.2).le_opNorm _).trans (mul_le_mul (hP p.2) (hFbound p.1 hp p.2)
        (norm_nonneg _) ((norm_nonneg (Kp s x p.2)).trans (hP p.2)))
  calc
    _ = ∫ z, ∫ r, Kp s x z (F r z) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => (congrArg (Kp s x z) (hInterval (fun r => F r z))).trans
        ((Kp s x z).integral_comp_comm (hFi z)).symm
    _ = ∫ r, (∫ z, Kp s x z (F r z)) ∂μ := (integral_integral_swap hFK).symm
    _ = _ := by
      rw [hInterval]
      apply integral_congr_ae
      filter_upwards [hμ] with r hr
      have hqrc : Continuous (fun p : Torus2 × Torus2 => q r p.2 p.1) :=
        hqc.comp_continuous ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
          (fun _ => ⟨⟨hr, trivial⟩, trivial⟩)
      have hhr : Continuous (h r) :=
        hh.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨Ioo_subset_Icc_self hr, trivial⟩)
      have hqhr := hqrc.clm_apply (hhr.comp continuous_snd)
      calc
        _ = ∫ z, ∫ y, Kp s x z (q r y z (h r y)) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          exact ((Kp s x z).integral_comp_comm
            ((hqhr.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (.of_compactSpace _))).symm
        _ = ∫ y, ∫ z, Kp s x z (q r y z (h r y)) :=
          integral_integral_swap
            (((hK.comp continuous_fst).clm_apply hqhr).integrable_of_hasCompactSupport
              (.of_compactSpace _))
        _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          change (∫ z, Kp s x z (q r y z (h r y))) = Q r y s x (h r y)
          let _ : NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
            ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
          have hComp : Continuous (fun z => (Kp s x z).comp (q r y z)) :=
            hK.clm_comp (hqrc.comp (continuous_id.prodMk continuous_const))
          have hCompInt : Integrable (fun z => (Kp s x z).comp (q r y z)) volume :=
            hComp.integrable_of_hasCompactSupport (.of_compactSpace _)
          rw [hQ r hr y s hs x]
          exact (ContinuousLinearMap.integral_apply hCompInt (h r y)).symm

end JumpUhBound

end YangMillsGlobal

end
