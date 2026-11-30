/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantHessianEnergy
public import YangMillsGlobal.YMFlow.FlatHeat.KernelFisher

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.YMFlow.Curvature2d

/-! # Late forced covariant heat energy against a regularized flat heat row -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

private theorem continuousOn_lateSpatialIntegral {a b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun s => ∫ y, f s y) (Icc a b) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun s : Icc a b => ∫ y, f s y)
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2)) hf isCompact_univ

private theorem continuous_lateSlab_restrict {W : Type*} [TopologicalSpace W]
    {a b u : ℝ} (hub : u ≤ b) {f : ℝ → Torus2 → W}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    Continuous (fun p : Icc a u × Torus2 => f p.1 p.2) :=
  hf.comp ((continuous_inclusion (Icc_subset_Icc_right hub)).prodMap continuous_id)

private theorem hasDerivAt_latePrimitive {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ v in a..t, f v) (f r) r := by
  let F : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let g := IccExtend hab F
  have hgc : Continuous g := F.continuous.Icc_extend'
  have hg (v : ℝ) (hv : v ∈ Icc a b) : g v = f v := by
    change IccExtend hab F v = f v
    rw [IccExtend_of_mem _ _ hv]
    rfl
  have hpre := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable a r)
    hgc.aestronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
  rw [hg r (Ioo_subset_Icc_self hr)] at hpre
  refine hpre.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1.le] at hv
  exact (hg v ⟨hv.1, hv.2.trans ht.2.le⟩).symm

private theorem continuousOn_latePrimitive {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ v in a..t, f v) (Icc a b) := by
  have hI : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf.intervalIntegrable_of_Icc hab)
  simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hI

private theorem lateEnergy_absorption {a b : ℝ} (hab : a ≤ b) {e d L H : ℝ → ℝ}
    (he : ContinuousOn e (Icc a b))
    (hL : IntervalIntegrable L volume a b) (hH : IntervalIntegrable H volume a b)
    (he₀ : ∀ s ∈ Icc a b, 0 ≤ e s) (hd₀ : ∀ s ∈ Icc a b, 0 ≤ d s)
    (hL₀ : ∀ s ∈ Icc a b, 0 ≤ L s) (hH₀ : ∀ s ∈ Icc a b, 0 ≤ H s)
    (hE : ∀ t ∈ Icc a b,
      e t + (∫ s in a..t, d s) ≤
        (∫ s in a..t, H s) + 2 * ∫ s in a..t, Real.sqrt (e s) * L s) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc a b, e t ≤ M) ∧
      M + (∫ s in a..b, d s) ≤ 4 * (∫ s in a..b, H s) + 8 * (∫ s in a..b, L s) ^ 2 := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) he
  let M := e t₀
  have hM : 0 ≤ M := he₀ t₀ ht₀
  have hEmax (t : ℝ) (ht : t ∈ Icc a b) : e t ≤ M := hmax ht
  have hMono (t : ℝ) (ht : t ∈ Icc a b) :
      e t + (∫ s in a..t, d s) ≤
        (∫ s in a..b, H s) + 2 * (Real.sqrt M * ∫ s in a..b, L s) := by
    have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hLS : IntervalIntegrable L volume a t :=
      hL.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact hSub)
    have hQ := hLS.mul_continuousOn
      (by
        rw [uIcc_of_le ht.1]
        exact (Real.continuous_sqrt.comp_continuousOn he).mono hSub)
    have hHH := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hH₀ s (Ioc_subset_Icc_self hs)) hH
    have hLL := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hL₀ s (Ioc_subset_Icc_self hs)) hL
    have hP : (∫ s in a..t, Real.sqrt (e s) * L s) ≤ Real.sqrt M * ∫ s in a..t, L s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
        (by simpa only [Function.comp_apply, mul_comm] using hQ) (hLS.const_mul _)
      intro s hs
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hEmax s (hSub (Ioo_subset_Icc_self hs))))
        (hL₀ s (hSub (Ioo_subset_Icc_self hs)))
    exact (hE t ht).trans (add_le_add hHH (mul_le_mul_of_nonneg_left
      (hP.trans (mul_le_mul_of_nonneg_left hLL (Real.sqrt_nonneg _))) (by norm_num)))
  have hD₀ : 0 ≤ ∫ s in a..t₀, d s :=
    intervalIntegral.integral_nonneg ht₀.1 fun s hs => hd₀ s (Icc_subset_Icc_right ht₀.2 hs)
  have hYoung : 2 * (Real.sqrt M * ∫ s in a..b, L s) ≤
      M / 2 + 2 * (∫ s in a..b, L s) ^ 2 := by
    nlinarith only [sq_nonneg (Real.sqrt M - 2 * (∫ s in a..b, L s)), Real.sq_sqrt hM]
  have hTop := hMono t₀ ht₀
  change M + (∫ s in a..t₀, d s) ≤ _ at hTop
  have hBottom := hMono b ⟨hab, le_rfl⟩
  exact ⟨M, hM, hEmax, by linarith only [hTop, hBottom, hD₀, he₀ b ⟨hab, le_rfl⟩, hYoung]⟩

private theorem lateHeatRow_contDiffOn {a b τ : ℝ} (hb : b < τ) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      torusHeatKernel (τ - p.1) (x - torusProj p.2)) (Icc a b ×ˢ univ) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hProj (z : Fin 2 → ℝ) : torusProj ξ - torusProj z = torusProj (ξ - z) := by
    ext j
    simp [torusProj]
  have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (τ - p.1, ξ - p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have h := contDiffOn_torusHeatKernel_lift.comp hMap.contDiffOn
    (fun p (hp : p ∈ Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))) =>
      ⟨sub_pos.mpr (hp.1.2.trans_lt hb), mem_univ _⟩)
  refine h.congr ?_
  intro p _
  exact congrArg (torusHeatKernel (τ - p.1)) (hProj p.2).symm

private theorem torusPartial_heatRow_sub {f : Torus2 → ℝ} (x y : Torus2) (j : Fin 2) :
    torusPartial j (fun z => f (x - z)) y = -torusPartial j f (x - y) := by
  let g (s : ℝ) := f (x - y + Pi.single j (s : AddCircle (2 * Real.pi)))
  have h : (fun s : ℝ => f (x - (y + Pi.single j (s : AddCircle (2 * Real.pi))))) =
      (fun s : ℝ => g (-s)) := by
    funext s
    dsimp only [g]
    rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - y), AddCircle.coe_neg, Pi.single_neg]
  unfold torusPartial
  rw [h, deriv_comp_neg, neg_zero]

private theorem torusPartial_neg_real (f : Torus2 → ℝ) (j : Fin 2) (y : Torus2) :
    torusPartial j (fun z => -f z) y = -torusPartial j f y := by
  simp only [torusPartial, deriv.fun_neg]

private theorem hasDerivAt_lateHeatRow {τ s : ℝ} (hs : s < τ) (x y : Torus2) :
    HasDerivAt (fun r => torusHeatKernel (τ - r) (x - y))
      (-flatLap (fun z => torusHeatKernel (τ - s) (x - z)) y) s := by
  have htime : DifferentiableAt ℝ (fun r : ℝ => torusHeatKernel r (x - y)) (τ - s) := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective (x - y)
    rw [← hξ]
    have h := contDiffOn_torusHeatKernel_lift.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r (hr : r ∈ Ioi (0 : ℝ)) => ⟨hr, mem_univ ξ⟩)
    exact (h.differentiableOn (by simp) (τ - s) (sub_pos.mpr hs)).differentiableAt
      (Ioi_mem_nhds (sub_pos.mpr hs))
  have h := htime.hasDerivAt.comp s ((hasDerivAt_id s).const_sub τ)
  apply h.congr_deriv
  rw [deriv_torusHeatKernel_eq_sum_torusPartial (sub_pos.mpr hs)]
  simp only [flatLap, mul_neg, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show torusPartial j (fun z => torusHeatKernel (τ - s) (x - z)) =
      (fun z => -torusPartial j (torusHeatKernel (τ - s)) (x - z)) from
    funext fun z => torusPartial_heatRow_sub x z j,
    torusPartial_neg_real, torusPartial_heatRow_sub, neg_neg]

/-- The positive-lag flat heat row is a smooth nonnegative backward heat
weight on the closed slab. -/
theorem lateHeatRow_backwardWeight {a b τ : ℝ} (hb : b < τ) (x : Torus2) :
    ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) =>
        torusHeatKernel (τ - q.1) (x - torusProj q.2)) (Icc a b ×ˢ univ) ∧
      (∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun p => torusHeatKernel (τ - p) (x - y))
        (-flatLap (fun z => torusHeatKernel (τ - r) (x - z)) y) r) ∧
      (∀ r ∈ Icc a b, ∀ y, 0 ≤ torusHeatKernel (τ - r) (x - y)) :=
  ⟨(lateHeatRow_contDiffOn hb x).of_le (by simp),
    fun r hr y => hasDerivAt_lateHeatRow (hr.2.trans hb) x y,
    fun r hr y => (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_lt hb)) _).le⟩

section SpatialPairing

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuous_torus_integrable {W : Type*} [NormedAddCommGroup W]
    {f : Torus2 → W} (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem continuous_covD_slice (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) :
    Continuous (covD act A j u) :=
  continuous_of_continuous_comp_torusProj
    (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by norm_num))
      (by simpa only [zero_add] using hu) j).continuous

private theorem flatRow_slice_contDiff {r : ℝ} (hr : 0 < r) (x : Torus2) :
    ContDiff ℝ 2 ((fun y => torusHeatKernel r (x - y)) ∘ torusProj) := by
  have h := lateHeatRow_contDiffOn (a := 0) (b := 0) (τ := r) hr x
  simpa only [sub_zero] using
    contDiff_torusLift_slice (f := fun s y => torusHeatKernel (r - s) (x - y))
      (h.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))) (by simp : (0 : ℝ) ∈ Icc 0 0)

private theorem flatRow_mass_one {r : ℝ} (hr : 0 < r) (x : Torus2) :
    (∫ y : Torus2, torusHeatKernel r (x - y)) = 1 := by
  rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel hr]

/-- The derivative-of-weight term in the spatial forcing pairing has
one inverse square root of the actual positive lag. -/
theorem abs_integral_flatHeatRow_inner_covD_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {r : ℝ} (hr : 0 < r) (x : Torus2)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E} (H : C(Torus2, E))
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hH : ContDiff ℝ 1 (H ∘ torusProj)) (j : Fin 2) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    |∫ y, K y * inner ℝ (u y) (covD act A j H y)| ≤
      Real.sqrt (∫ y, K y * ‖covD act A j u y‖ ^ 2) * ‖H‖ +
      Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) * (‖H‖ / Real.sqrt (2 * r)) := by
  let K (y : Torus2) := torusHeatKernel r (x - y)
  have hK := flatRow_slice_contDiff hr x
  have hK₀ (y : Torus2) : 0 < K y := torusHeatKernel_pos hr _
  have hKc := continuous_of_continuous_comp_torusProj hK.continuous
  have hM : (∫ y, K y) = 1 := flatRow_mass_one hr x
  let F (y : Torus2) := (torusPartial j K y) ^ 2 / K y
  have hF : Continuous F :=
    ((continuous_torusPartial (hK.of_le (by norm_num)) j).pow 2).div hKc fun y => (hK₀ y).ne'
  have hF₀ (y : Torus2) : 0 ≤ F y := div_nonneg (sq_nonneg _) (hK₀ y).le
  have hBound {f : Torus2 → ℝ} (hf : Continuous f) (hf₀ : ∀ y, 0 ≤ f y) :
      (∫ y, f y * ‖H y‖ ^ 2) ≤ (∫ y, f y) * ‖H‖ ^ 2 := by
    rw [← integral_mul_const]
    exact integral_mono (continuous_torus_integrable (hf.mul (H.continuous.norm.pow 2)))
      (continuous_torus_integrable (hf.mul continuous_const)) fun y =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (H.norm_coe_le_norm y) 2) (hf₀ y)
  have h1 := hBound hKc (fun y => (hK₀ y).le)
  rw [hM, one_mul] at h1
  have h2 := (hBound hF hF₀).trans (mul_le_mul_of_nonneg_right
    (integral_sq_torusPartial_torusHeatKernel_row_div_le hr x j) (sq_nonneg _))
  have h1' := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (norm_nonneg _)] at h1'
  have hEq : Real.sqrt (1 / (2 * r) * ‖H‖ ^ 2) = ‖H‖ / Real.sqrt (2 * r) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * r)), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    ring
  have h2' := (Real.sqrt_le_sqrt h2).trans_eq hEq
  exact (abs_integral_weighted_inner_covD_le act hSkew hA hu hH
    (hK.of_le (by norm_num)) hK₀ j).trans
      (add_le_add (mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left h2' (Real.sqrt_nonneg _)))

omit [FiniteDimensional ℝ E] in
private theorem integral_flatHeatRow_inner_le {r : ℝ} (hr : 0 < r) (x : Torus2)
    {u : Torus2 → E} (hu : Continuous u) (G : C(Torus2, E)) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    (∫ y, K y * inner ℝ (u y) (G y)) ≤
      Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) * ‖G‖ := by
  let K (y : Torus2) := torusHeatKernel r (x - y)
  let U (y : Torus2) := Real.sqrt (K y) * ‖u y‖
  let V (y : Torus2) := Real.sqrt (K y)
  have hK₀ (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos hr _).le
  have hKc : Continuous K :=
    continuous_of_continuous_comp_torusProj (flatRow_slice_contDiff hr x).continuous
  have hVc : Continuous V := Real.continuous_sqrt.comp hKc
  have hUc : Continuous U := hVc.mul hu.norm
  have hLp {f : Torus2 → ℝ} (hf : Continuous f) : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      (continuous_torus_integrable (hf.pow 2))
  have hCS : (∫ y, K y * ‖u y‖) ≤ Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall (fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (u y))))
      (Eventually.of_forall (fun y => Real.sqrt_nonneg (K y))) (hLp hUc) (hLp hVc)
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two, mul_pow, Real.sq_sqrt (hK₀ _)] at h
    rw [flatRow_mass_one hr x, Real.sqrt_one, mul_one] at h
    refine (le_of_eq ?_).trans h
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change K y * ‖u y‖ = Real.sqrt (K y) * ‖u y‖ * Real.sqrt (K y)
      calc
        _ = Real.sqrt (K y) ^ 2 * ‖u y‖ := by rw [Real.sq_sqrt (hK₀ y)]
        _ = _ := by ring
  calc
    _ ≤ ∫ y, (K y * ‖u y‖) * ‖G‖ := by
      apply integral_mono (continuous_torus_integrable (hKc.mul (hu.inner G.continuous)))
        (continuous_torus_integrable ((hKc.mul hu.norm).mul continuous_const))
      intro y
      calc
        _ ≤ K y * (‖u y‖ * ‖G y‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hK₀ y)
        _ ≤ K y * (‖u y‖ * ‖G‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (G.norm_coe_le_norm y) (norm_nonneg _)) (hK₀ y)
        _ = _ := by simp only [Pi.mul_apply]; ring
    _ = (∫ y, K y * ‖u y‖) * ‖G‖ := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hCS (norm_nonneg _)

private theorem lateRow_forcePairing_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {r : ℝ} (hr : 0 < r) (x : Torus2) {A : Torus2 → OneFormVal 𝔤}
    {u R : Torus2 → E} (G : C(Torus2, E)) (H : Fin 2 → C(Torus2, E))
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hRc : Continuous R) (hH : ∀ j, ContDiff ℝ 1 (H j ∘ torusProj))
    {c : ℝ} (hR : ∀ y, inner ℝ (u y) (R y) ≤ c * ‖u y‖ ^ 2) :
    let K (y : Torus2) := torusHeatKernel r (x - y)
    let En := ∫ y, K y * ‖u y‖ ^ 2
    let Dis := ∫ y, K y * ∑ j : Fin 2, ‖covD act A j u y‖ ^ 2
    let N := ∑ j : Fin 2, ‖H j‖
    (∫ y, K y * inner ℝ (u y) (R y + G y + ∑ j : Fin 2, covD act A j (H j) y)) ≤
      c * En + Real.sqrt En * (‖G‖ + N / Real.sqrt (2 * r)) + Real.sqrt Dis * N := by
  let K (y : Torus2) := torusHeatKernel r (x - y)
  let En := ∫ y, K y * ‖u y‖ ^ 2
  let Dis := ∫ y, K y * ∑ j : Fin 2, ‖covD act A j u y‖ ^ 2
  let N := ∑ j : Fin 2, ‖H j‖
  have hK₀ (y : Torus2) : 0 ≤ K y := (torusHeatKernel_pos hr _).le
  have hKc : Continuous K :=
    continuous_of_continuous_comp_torusProj (flatRow_slice_contDiff hr x).continuous
  have hc := continuous_of_continuous_comp_torusProj hu.continuous
  have hDc (j : Fin 2) := continuous_covD_slice act hA hu j
  have hDr (j : Fin 2) :
      (∫ y, K y * ‖covD act A j u y‖ ^ 2) ≤ Dis := by
    exact integral_mono (continuous_torus_integrable (hKc.mul ((hDc j).norm.pow 2)))
      (continuous_torus_integrable (hKc.mul (continuous_finsetSum _ fun k _ => (hDc k).norm.pow 2)))
      (fun y => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun k : Fin 2 => ‖covD act A k u y‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)) (hK₀ y))
  let P (y : Torus2) := K y * inner ℝ (u y) (R y)
  let F (y : Torus2) := K y * inner ℝ (u y) (G y)
  let T (j : Fin 2) (y : Torus2) := K y * inner ℝ (u y) (covD act A j (H j) y)
  have hPi : Integrable P volume := continuous_torus_integrable (hKc.mul (hc.inner hRc))
  have hFi : Integrable F volume := continuous_torus_integrable (hKc.mul (hc.inner G.continuous))
  have hTi (j : Fin 2) : Integrable (T j) volume := continuous_torus_integrable
    (hKc.mul (hc.inner (continuous_covD_slice act hA (hH j) j)))
  have hP : (∫ y, P y) ≤ c * En := by
    dsimp only [En]
    rw [← integral_const_mul]
    exact integral_mono hPi
      (continuous_torus_integrable ((hKc.mul (hc.norm.pow 2)).const_mul c)) fun y => by
        exact (mul_le_mul_of_nonneg_left (hR y) (hK₀ y)).trans_eq (by ring)
  have hT (j : Fin 2) : (∫ y, T j y) ≤
      Real.sqrt Dis * ‖H j‖ + Real.sqrt En * (‖H j‖ / Real.sqrt (2 * r)) := by
    refine (le_abs_self (∫ y, T j y)).trans ((abs_integral_flatHeatRow_inner_covD_le act hSkew hr x
      (H j) hA hu (hH j) j).trans ?_)
    exact add_le_add
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hDr j)) (norm_nonneg (H j))) le_rfl
  have hSplit (y : Torus2) :
      K y * inner ℝ (u y) (R y + G y + ∑ j : Fin 2, covD act A j (H j) y) =
        P y + F y + ∑ j : Fin 2, T j y := by
    simp only [P, F, T, inner_add_right, inner_sum, mul_add, Finset.mul_sum]
  have hPF : Integrable (fun y => P y + F y) volume := hPi.add hFi
  have hTs : Integrable (fun y => ∑ j : Fin 2, T j y) volume :=
    integrable_finsetSum Finset.univ fun j _ => hTi j
  change (∫ y, K y * inner ℝ (u y) (R y + G y + ∑ j : Fin 2, covD act A j (H j) y)) ≤
    c * En + Real.sqrt En * (‖G‖ + N / Real.sqrt (2 * r)) + Real.sqrt Dis * N
  simp only [hSplit]
  rw [integral_add hPF hTs, integral_add hPi hFi, integral_finsetSum _ fun j _ => hTi j]
  calc
    _ ≤ c * En + Real.sqrt En * ‖G‖ +
        ∑ j : Fin 2, (Real.sqrt Dis * ‖H j‖ + Real.sqrt En * (‖H j‖ / Real.sqrt (2 * r))) :=
      add_le_add (add_le_add hP (integral_flatHeatRow_inner_le hr x hc G))
        (Finset.sum_le_sum fun j _ => hT j)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
      ring

end SpatialPairing

section ForcedEnergy

open Proofs

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem absorb_latePairing {w e d c Q N L : ℝ}
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hQ : Q ≤ c * e + Real.sqrt e * L + Real.sqrt d * N) :
    w * (-(2 * c)) * e + 2 * (w * Q) ≤
      w * d + N ^ 2 + 2 * (Real.sqrt (w * e) * L) := by
  have hW : w ≤ Real.sqrt w := by
    have h := Real.sqrt_le_sqrt (show w ^ 2 ≤ w by
      rw [pow_two]
      exact mul_le_of_le_one_right hw hw₁)
    rwa [Real.sqrt_sq hw] at h
  have hE : w * Real.sqrt e ≤ Real.sqrt (w * e) := by
    rw [Real.sqrt_mul hw]
    exact mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)
  have hD : 2 * (Real.sqrt d * N) ≤ d + N ^ 2 := by
    nlinarith only [sq_nonneg (Real.sqrt d - N), Real.sq_sqrt hd]
  calc
    _ ≤ w * (-(2 * c)) * e + 2 * (w * (c * e + Real.sqrt e * L + Real.sqrt d * N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hw) (by norm_num))
    _ = 2 * (w * Real.sqrt e * L) + w * (2 * (Real.sqrt d * N)) := by ring
    _ ≤ 2 * (Real.sqrt (w * e) * L) + w * (d + N ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE hL) (by norm_num))
        (mul_le_mul_of_nonneg_left hD hw)
    _ ≤ _ := by
      rw [mul_add, add_comm (w * d), ← add_assoc]
      have h := mul_le_of_le_one_left (sq_nonneg N) hw₁
      linarith only [h]

/-- Integrated forced energy on a late slab with zero midpoint data.
The curvature reaction uses its actual time-integrated one-sided
coefficient. The divergence force is controlled by the square-integral
and inverse-root lag integral of its spatial supremum. -/
theorem lateCovariantHeat_integrated_energy_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b τ : ℝ} (hab : a < b) (hb : b < τ) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u R : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0)
    (hRc : Continuous (fun p : Icc a b × Torus2 => R p.1 p.2))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) (hc₀ : ∀ s ∈ Icc a b, 0 ≤ c s)
    (hR : ∀ s ∈ Ioo a b, ∀ y, inner ℝ (u s y) (R s y) ≤ c s * ‖u s y‖ ^ 2)
    (G : ℝ → C(Torus2, E)) (hg : ContinuousOn G (Icc a b))
    (H : Fin 2 → ℝ → C(Torus2, E))
    (hh : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => H j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLap act (B s) (u s) y +
        (R s y + G s y + ∑ j : Fin 2, covD act (B s) j (H j s) y)) s) :
    let K (s : ℝ) (y : Torus2) := torusHeatKernel (τ - s) (x - y)
    let N (s : ℝ) := ∑ j : Fin 2, ‖H j s‖
    let L (s : ℝ) := ‖G s‖ + N s / Real.sqrt (2 * (τ - s))
    ∀ t ∈ Icc a b,
      (∫ y, K t y * ‖u t y‖ ^ 2) +
          (∫ s in a..b, ∫ y, K s y * ∑ j : Fin 2, ‖covD act (B s) j (u s) y‖ ^ 2) ≤
        Real.exp (2 * ∫ s in a..b, c s) *
          (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2) := by
  let I := Icc a b
  let K (s : ℝ) (y : Torus2) := torusHeatKernel (τ - s) (x - y)
  let Kt (s : ℝ) (y : Torus2) := -flatLap (K s) y
  let N (s : ℝ) := ∑ j : Fin 2, ‖H j s‖
  let L (s : ℝ) := ‖G s‖ + N s / Real.sqrt (2 * (τ - s))
  let F (s : ℝ) (y : Torus2) := R s y + G s y + ∑ j : Fin 2, covD act (B s) j (H j s) y
  let U' (s : ℝ) (y : Torus2) := covLap act (B s) (u s) y + F s y
  let E₀ (s : ℝ) := ∫ y, K s y * ‖u s y‖ ^ 2
  let D₀ (s : ℝ) := ∫ y, K s y * ∑ j : Fin 2, ‖covD act (B s) j (u s) y‖ ^ 2
  let Q (s : ℝ) := ∫ y, K s y * inner ℝ (u s y) (F s y)
  have hLag (s : ℝ) (hs : s ∈ I) : 0 < τ - s := sub_pos.mpr (hs.2.trans_lt hb)
  have hK₀ (s : ℝ) (hs : s ∈ I) (y : Torus2) : 0 ≤ K s y :=
    (torusHeatKernel_pos (hLag s hs) _).le
  have hKs := lateHeatRow_contDiffOn (a := a) (b := b) hb x
  have hKc : Continuous (fun p : I × Torus2 => K p.1 p.2) :=
    continuous_torusLift_slab (f := K) hKs.continuousOn
  have hKtc : Continuous (fun p : I × Torus2 => Kt p.1 p.2) := by
    apply (continuous_finsetSum _ fun j _ => ?_).neg
    apply continuous_torusLift_slab (f := fun s => torusPartial j (torusPartial j (K s)))
    have hp := contDiffOn_torusPartial_lift hab (f := K) (m := 1) (hKs.of_le (by simp)) j
    exact (contDiffOn_torusPartial_lift hab (f := fun s => torusPartial j (K s)) (m := 0)
      (by simpa only [zero_add] using hp) j).continuousOn
  have huc : Continuous (fun p : I × Torus2 => u p.1 p.2) :=
    continuous_torusLift_slab (f := u) hu.continuousOn
  let D (j : Fin 2) (s : ℝ) := covD act (B s) j (u s)
  have hD₁ (j : Fin 2) : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) =>
      D j p.1 (torusProj p.2)) (I ×ˢ univ) :=
    contDiffOn_covD_torusLift act hab (m := 1) (u := u) hB
      (by simpa only [one_add_one_eq_two] using hu) j
  have hDc (j : Fin 2) : Continuous (fun p : I × Torus2 => D j p.1 p.2) :=
    continuous_torusLift_slab (f := D j) (hD₁ j).continuousOn
  have hLc : Continuous (fun p : I × Torus2 => covLap act (B p.1) (u p.1) p.2) := by
    apply continuous_finsetSum _
    intro j _
    apply continuous_torusLift_slab (f := fun s => covD act (B s) j (D j s))
    exact (contDiffOn_covD_torusLift act hab (m := 0) (u := D j) (hB.of_le (by simp))
      (by simpa only [zero_add] using hD₁ j) j).continuousOn
  have hHg (j : Fin 2) : Continuous (fun p : I × Torus2 => H j p.1 p.2) :=
    continuous_torusLift_slab (f := fun s => H j s) (hh j).continuousOn
  have hHD (j : Fin 2) : Continuous (fun p : I × Torus2 => covD act (B p.1) j (H j p.1) p.2) :=
    continuous_torusLift_slab (f := fun s => covD act (B s) j (H j s))
      (contDiffOn_covD_torusLift act hab (m := 0) (u := fun s => H j s) (hB.of_le (by simp))
        (by simpa only [zero_add] using hh j) j).continuousOn
  have hGc : Continuous (fun p : I × Torus2 => G p.1 p.2) :=
    continuous_eval.comp ((hg.domRestrict.comp continuous_fst).prodMk continuous_snd)
  have hFc : Continuous (fun p : I × Torus2 => F p.1 p.2) :=
    (hRc.add hGc).add (continuous_finsetSum _ fun j _ => hHD j)
  have hUt : Continuous (fun p : I × Torus2 => U' p.1 p.2) := hLc.add hFc
  have hEc : ContinuousOn E₀ I := continuousOn_lateSpatialIntegral (hKc.mul (huc.norm.pow 2))
  have hDDc : ContinuousOn D₀ I := continuousOn_lateSpatialIntegral
    (hKc.mul (continuous_finsetSum _ fun j _ => (hDc j).norm.pow 2))
  have hQc : ContinuousOn Q I := continuousOn_lateSpatialIntegral (hKc.mul (huc.inner hFc))
  have hE₀ (s : ℝ) (hs : s ∈ I) : 0 ≤ E₀ s :=
    integral_nonneg fun y => mul_nonneg (hK₀ s hs y) (sq_nonneg _)
  have hD₀ (s : ℝ) (hs : s ∈ I) : 0 ≤ D₀ s :=
    integral_nonneg fun y => mul_nonneg (hK₀ s hs y) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hHc (j : Fin 2) : ContinuousOn (fun s => ‖H j s‖) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ContinuousMap.continuous_of_continuous_uncurry (fun s : I => H j s) (hHg j)).norm
  have hNc : ContinuousOn N I := continuousOn_finsetSum _ fun j _ => hHc j
  have hN₀ (s : ℝ) : 0 ≤ N s := Finset.sum_nonneg fun j _ => norm_nonneg (H j s)
  have hLs : ContinuousOn L I := hg.norm.add
    (hNc.div (Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).const_mul 2)) fun s hs =>
        (Real.sqrt_pos_of_pos (mul_pos (by norm_num) (hLag s hs))).ne')
  have hL₀ (s : ℝ) (hs : s ∈ I) : 0 ≤ L s := add_nonneg (norm_nonneg _)
    (div_nonneg (hN₀ s) (Real.sqrt_nonneg _))
  have hPoint (s : ℝ) (hs : s ∈ Ioo a b) :
      Q s ≤ c s * E₀ s + Real.sqrt (E₀ s) * L s + Real.sqrt (D₀ s) * N s := by
    have hs' : s ∈ I := Ioo_subset_Icc_self hs
    let s₀ : I := ⟨s, hs'⟩
    have hMap : Continuous (fun y : Torus2 => (s₀, y)) := continuous_const.prodMk continuous_id
    have hRs : Continuous (R s) := hRc.comp hMap
    exact lateRow_forcePairing_le act hSkew (hLag s hs') x (G s) (fun j => H j s)
      (contDiff_torusLift_slice hB hs')
      ((contDiff_torusLift_slice hu hs').of_le (by norm_num))
      hRs
      (fun j => contDiff_torusLift_slice (f := fun r => H j r) (hh j) hs') (hR s hs)
  let W (s : ℝ) := Real.exp (-(2 * ∫ v in a..s, c v))
  let W' (s : ℝ) := W s * (-(2 * c s))
  let E (s : ℝ) := W s * E₀ s
  let Dis (s : ℝ) := W s * D₀ s
  have hW (s : ℝ) : 0 ≤ W s := Real.exp_nonneg _
  have hWc : ContinuousOn W I :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_latePrimitive hab.le hc).const_mul 2).neg
  have hW₁ (s : ℝ) (hs : s ∈ I) : W s ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h : 0 ≤ ∫ v in a..s, c v := intervalIntegral.integral_nonneg hs.1 fun v hv =>
      hc₀ v (Icc_subset_Icc_right hs.2 hv)
    linarith only [h]
  have hWdc : ContinuousOn W' I := hWc.mul ((hc.const_mul 2).neg)
  have hWd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt W (W' s) s :=
    (((hasDerivAt_latePrimitive hab.le hc hs).const_mul 2).neg).exp
  have hEI : E₀ a = 0 := by simp [E₀, hu₀]
  have hi {f : ℝ → ℝ} (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) :
      IntervalIntegrable f volume a s :=
    (hf.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hI (s : ℝ) (hs : s ∈ I) :
      E s + (∫ r in a..s, Dis r) ≤
        (∫ r in a..s, N r ^ 2) + 2 * ∫ r in a..s, Real.sqrt (E r) * L r := by
    have hSub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs.2
    have hD := integral_timeWeighted_norm_sq_covHeat_identity act hSkew hs.1
      (B := B) (u := u) (ut := U') (G := F) (K := K) (Kt := Kt)
      (continuous_lateSlab_restrict hs.2 hKc) (continuous_lateSlab_restrict hs.2 hKtc)
      (continuous_lateSlab_restrict hs.2 huc) (continuous_lateSlab_restrict hs.2 hUt)
      (continuous_lateSlab_restrict hs.2 hFc)
      (fun j => continuous_lateSlab_restrict hs.2 (hDc j))
      (fun v hv y => hasDerivAt_lateHeatRow ((hSub hv).2.trans hb) x y)
      (fun v hv => hEq v (hSub hv))
      (fun v hv => contDiff_torusLift_slice hB (Ioo_subset_Icc_self (hSub hv)))
      (fun v hv => contDiff_torusLift_slice hu (Ioo_subset_Icc_self (hSub hv)))
      (fun v hv => flatRow_slice_contDiff (sub_pos.mpr ((hSub hv).2.trans hb)) x)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (hWc.mono (Icc_subset_Icc_right hs.2)) (fun v hv => hWd v (hSub hv))
      (hi (hWdc.mul hEc) hs)
    change E s + 2 * (∫ r in a..s, Dis r) =
      W a * E₀ a + (∫ r in a..s, W' r * E₀ r) + 2 * ∫ r in a..s, W r * Q r at hD
    have hWE : IntervalIntegrable (fun r => W' r * E₀ r) volume a s := hi (hWdc.mul hEc) hs
    have hWQ : IntervalIntegrable (fun r => 2 * (W r * Q r)) volume a s :=
      hi ((hWc.mul hQc).const_mul 2) hs
    have hD' : E s + 2 * (∫ r in a..s, Dis r) =
        ∫ r in a..s, (W' r * E₀ r + 2 * (W r * Q r)) := calc
      _ = (∫ r in a..s, W' r * E₀ r) + 2 * ∫ r in a..s, W r * Q r := by
        simpa only [hEI, mul_zero, zero_add] using hD
      _ = (∫ r in a..s, W' r * E₀ r) + ∫ r in a..s, 2 * (W r * Q r) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := (intervalIntegral.integral_add hWE hWQ).symm
    have hDis := hWc.mul hDDc
    have hN₂ := hNc.pow 2
    have hRoot := (Real.continuous_sqrt.comp_continuousOn (hWc.mul hEc)).mul hLs
    have hI' : (∫ r in a..s, (W' r * E₀ r + 2 * (W r * Q r))) ≤
        ∫ r in a..s, (Dis r + N r ^ 2 + 2 * (Real.sqrt (E r) * L r)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hs.1
        (hi ((hWdc.mul hEc).add ((hWc.mul hQc).const_mul 2)) hs)
        (hi ((hDis.add hN₂).add (hRoot.const_mul 2)) hs) fun r hr => by
          have hr' := Ioo_subset_Icc_self (hSub hr)
          exact absorb_latePairing (hW r) (hW₁ r hr') (hD₀ r hr')
            (hL₀ r hr') (hPoint r (hSub hr))
    have hDN : IntervalIntegrable (fun r => Dis r + N r ^ 2) volume a s := hi (hDis.add hN₂) hs
    have hRootI : IntervalIntegrable (fun r => 2 * (Real.sqrt (E r) * L r)) volume a s :=
      hi (hRoot.const_mul 2) hs
    have hDi : IntervalIntegrable Dis volume a s := hi hDis hs
    have hNi : IntervalIntegrable (fun r => N r ^ 2) volume a s := hi hN₂ hs
    rw [intervalIntegral.integral_add hDN hRootI, intervalIntegral.integral_add hDi hNi,
      intervalIntegral.integral_const_mul] at hI'
    linarith only [hD', hI']
  obtain ⟨M, _, hM, hBound⟩ := lateEnergy_absorption hab.le (hWc.mul hEc)
    (hi hLs ⟨hab.le, le_rfl⟩)
    (hi (hNc.pow 2) ⟨hab.le, le_rfl⟩)
    (fun s hs => mul_nonneg (hW s) (hE₀ s hs))
    (fun s hs => mul_nonneg (hW s) (hD₀ s hs)) hL₀
    (fun _ _ => sq_nonneg _) hI
  let A := Real.exp (2 * ∫ s in a..b, c s)
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hwA (s : ℝ) (hs : s ∈ I) : 1 ≤ A * W s := by
    dsimp only [A, W]
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h : (∫ v in a..s, c v) ≤ ∫ v in a..b, c v :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hc₀ s (Ioc_subset_Icc_self hs))
      (hc.intervalIntegrable_of_Icc hab.le)
    linarith only [h]
  have hDscale : (∫ s in a..b, D₀ s) ≤ A * ∫ s in a..b, Dis s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (hi hDDc ⟨hab.le, le_rfl⟩) (hi ((hWc.mul hDDc).const_mul A) ⟨hab.le, le_rfl⟩)
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    exact (le_mul_of_one_le_left (hD₀ s hs') (hwA s hs')).trans_eq (mul_assoc _ _ _)
  intro _ _ _ t ht
  have hEsc : E₀ t ≤ A * M :=
    (le_mul_of_one_le_left (hE₀ t ht) (hwA t ht)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (hM t ht) hA))
  change E₀ t + (∫ s in a..b, D₀ s) ≤ _
  calc
    _ ≤ A * M + A * (∫ s in a..b, Dis s) := add_le_add hEsc hDscale
    _ = A * (M + ∫ s in a..b, Dis s) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound hA

end ForcedEnergy

/-- At the terminal time, the positive-lag heat row applied to a
continuous density converges to the density evaluated at its center. -/
theorem tendsto_integral_flatHeatRow_right (f : C(Torus2, ℝ)) (x : Torus2) :
    Tendsto (fun r : ℝ => ∫ y, torusHeatKernel r (x - y) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := (continuousOn_flatHeatOperator_apply f).continuousWithinAt
    (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  rw [ContinuousWithinAt, flatHeatOperator_zero, ContinuousLinearMap.id_apply] at h
  have hpos := h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hx := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hpos
  apply hx.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change flatHeatOperator r f x = _
  have hpos := flatHeatOperator_apply_pos (show 0 < r from hr) f x
  simp only [smul_eq_mul] at hpos
  refine hpos.trans ?_
  have h := integral_sub_left_eq_self (fun y => torusHeatKernel r y * f (x - y)) volume x
  simpa only [show ∀ y : Torus2, x - (x - y) = y from fun y => by abel] using h.symm

section TerminalEnergy

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem intervalIntegrable_late_lag_sqrt_inv {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun s => (Real.sqrt (2 * (b - s)))⁻¹) volume a b := by
  have hb : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume (b - a) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hb' := (hb.comp_sub_left b).const_mul (Real.sqrt 2)⁻¹
  rw [sub_sub_cancel, sub_zero] at hb'
  refine hb'.congr_uIoo ?_
  rw [uIoo_of_le hab.le]
  intro s hs
  have hs' : 0 ≤ b - s := sub_nonneg.mpr hs.2.le
  change (Real.sqrt 2)⁻¹ * (b - s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * (b - s)))⁻¹
  rw [Real.rpow_neg hs', ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_inv_rev, mul_comm]

/-- Removing the regularization of the backward row gives a pointwise
terminal bound for the genuine forced covariant heat equation. -/
theorem lateCovariantHeat_terminal_norm_sq_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b : ℝ} (hab : a < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u R : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0)
    (hRc : Continuous (fun p : Icc a b × Torus2 => R p.1 p.2))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) (hc₀ : ∀ s ∈ Icc a b, 0 ≤ c s)
    (hR : ∀ s ∈ Ioo a b, ∀ y, inner ℝ (u s y) (R s y) ≤ c s * ‖u s y‖ ^ 2)
    (G : ℝ → C(Torus2, E)) (hg : ContinuousOn G (Icc a b))
    (H : Fin 2 → ℝ → C(Torus2, E))
    (hh : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => H j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLap act (B s) (u s) y +
        (R s y + G s y + ∑ j : Fin 2, covD act (B s) j (H j s) y)) s) :
    let N (s : ℝ) := ∑ j : Fin 2, ‖H j s‖
    let L (s : ℝ) := ‖G s‖ + N s / Real.sqrt (2 * (b - s))
    ‖u b x‖ ^ 2 ≤ Real.exp (2 * ∫ s in a..b, c s) *
      (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2) := by
  let N (s : ℝ) := ∑ j : Fin 2, ‖H j s‖
  let L (t s : ℝ) := ‖G s‖ + N s / Real.sqrt (2 * (t - s))
  have hN₀ (s : ℝ) : 0 ≤ N s := Finset.sum_nonneg fun j _ => norm_nonneg (H j s)
  have hNc : ContinuousOn N (Icc a b) := by
    apply continuousOn_finsetSum
    intro j _
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ContinuousMap.continuous_of_continuous_uncurry (fun s : Icc a b => H j s)
      (continuous_torusLift_slab (f := fun s => H j s) (hh j).continuousOn)).norm
  have hLI : IntervalIntegrable (L b) volume a b := by
    have h : IntervalIntegrable (fun s => (Real.sqrt (2 * (b - s)))⁻¹ * N s) volume a b :=
      (intervalIntegrable_late_lag_sqrt_inv hab).mul_continuousOn
        (by rwa [uIcc_of_le hab.le])
    apply (hg.norm.intervalIntegrable_of_Icc hab.le).add
    simpa only [div_eq_mul_inv, mul_comm, L] using h
  have hI (ε : ℝ) (hε : 0 < ε) :
      (∫ s in a..b, L (b + ε) s) ≤ ∫ s in a..b, L b s := by
    have hCont : ContinuousOn (L (b + ε)) (Icc a b) :=
      hg.norm.add (hNc.div (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).const_mul 2)) fun s hs =>
          (Real.sqrt_pos_of_pos (by linarith only [hs.2, hε])).ne')
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (hCont.intervalIntegrable_of_Icc hab.le) hLI
    intro s hs
    change ‖G s‖ + N s / Real.sqrt (2 * (b + ε - s)) ≤ ‖G s‖ + N s / Real.sqrt (2 * (b - s))
    refine add_le_add le_rfl ?_
    exact div_le_div_of_nonneg_left (hN₀ s)
      (Real.sqrt_pos_of_pos (by linarith only [hs.2]))
      (Real.sqrt_le_sqrt (by linarith only [hε]))
  let f : C(Torus2, ℝ) := ⟨fun y => ‖u b y‖ ^ 2,
    (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu ⟨hab.le, le_rfl⟩).continuous).norm.pow 2⟩
  have hf := tendsto_integral_flatHeatRow_right f x
  let A := Real.exp (2 * ∫ s in a..b, c s)
  change f x ≤ A * (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L b s) ^ 2)
  apply le_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  have hτ : b < b + ε := by linarith only [hε₀]
  have h := lateCovariantHeat_integrated_energy_le act hSkew hab hτ x hB hu hu₀ hRc
    hc hc₀ hR G hg H hh hEq b ⟨hab.le, le_rfl⟩
  have hD : 0 ≤ ∫ s in a..b, ∫ y, torusHeatKernel (b + ε - s) (x - y) *
      ∑ j : Fin 2, ‖covD act (B s) j (u s) y‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun s hs => integral_nonneg fun y =>
      mul_nonneg (torusHeatKernel_pos (sub_pos.mpr (hs.2.trans_lt hτ)) _).le
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hJ : 0 ≤ ∫ s in a..b, L (b + ε) s :=
    intervalIntegral.integral_nonneg hab.le fun s _ => add_nonneg (norm_nonneg _)
      (div_nonneg (hN₀ s) (Real.sqrt_nonneg _))
  have hPow := pow_le_pow_left₀ hJ (hI ε hε₀) 2
  have h₁ : (∫ y, torusHeatKernel ε (x - y) * f y) ≤
      A * (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L (b + ε) s) ^ 2) := by
    have hE : (b + ε - b) = ε := by ring
    exact (le_add_of_nonneg_right hD).trans (by simpa only [hE, f, ContinuousMap.coe_mk] using h)
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow (by norm_num))) (Real.exp_nonneg _))

end TerminalEnergy

section CurvatureReaction

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_contraction_le_four (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (F : Fin 2 → 𝔤) (v : Fin 2 → E) {f w : ℝ}
    (hF : ∀ i, ‖F i‖ ≤ f) (hv : ∀ i, ‖v i‖ ≤ w) :
    ‖curvatureContraction act F v‖ ≤ 4 * ‖act.toContinuousBilinearMap‖ * f * w := by
  have hf : 0 ≤ f := (norm_nonneg (F 0)).trans (hF 0)
  have h (j : Fin 2) : ‖act (F j) (v j)‖ ≤ ‖act.toContinuousBilinearMap‖ * f * w :=
    (act.toContinuousBilinearMap.le_opNorm₂ (F j) (v j)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hF j) (norm_nonneg _)) (hv j)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) hf))
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ 2 * (‖act (F 0) (v 0)‖ + ‖act (F 1) (v 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (‖act.toContinuousBilinearMap‖ * f * w + ‖act.toContinuousBilinearMap‖ * f * w) :=
      mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
    _ = _ := by ring

private theorem norm_late_curvature_component_le (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · simp [curvature_self]
  · rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · simp [curvature_self]

/-- The three curvature actions in the twice differentiated equation
are bounded by the actual independent curvature component. -/
theorem sum_inner_covariantHessianReaction_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (W : OneFormVal (OneFormVal (OneFormVal E))) :
    let F := curvature S A x
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, inner ℝ (W i j k)
        (curvatureContraction act (F k) (fun l => W i j l) +
          curvatureContraction act (F j) (fun l => W i l k) +
          curvatureContraction act (F i) (fun l => W l j k))) ≤
      96 * ‖act.toContinuousBilinearMap‖ * ‖F 0 1‖ * ‖W‖ ^ 2 := by
  let F := curvature S A x
  let C := 4 * ‖act.toContinuousBilinearMap‖ * ‖F 0 1‖ * ‖W‖
  have hW (i j k : Fin 2) : ‖W i j k‖ ≤ ‖W‖ :=
    (PiLp.norm_apply_le (W i j) k).trans
      ((PiLp.norm_apply_le (W i) j).trans (PiLp.norm_apply_le W i))
  have h₀ (i j k : Fin 2) :
      ‖curvatureContraction act (F k) (fun l => W i j l)‖ ≤ C :=
    norm_contraction_le_four act _ _ (norm_late_curvature_component_le S A x k) (hW i j)
  have h₁ (i j k : Fin 2) :
      ‖curvatureContraction act (F j) (fun l => W i l k)‖ ≤ C :=
    norm_contraction_le_four act _ _ (norm_late_curvature_component_le S A x j)
      (fun l => hW i l k)
  have h₂ (i j k : Fin 2) :
      ‖curvatureContraction act (F i) (fun l => W l j k)‖ ≤ C :=
    norm_contraction_le_four act _ _ (norm_late_curvature_component_le S A x i)
      (fun l => hW l j k)
  have hPoint (i j k : Fin 2) : inner ℝ (W i j k)
      (curvatureContraction act (F k) (fun l => W i j l) +
        curvatureContraction act (F j) (fun l => W i l k) +
        curvatureContraction act (F i) (fun l => W l j k)) ≤ ‖W‖ * (C + C + C) := by
    have hNorm := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (h₀ i j k) (h₁ i j k))) (h₂ i j k))
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul (hW i j k) hNorm (norm_nonneg _) (norm_nonneg _))
  change (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, _) ≤
    96 * ‖act.toContinuousBilinearMap‖ * ‖F 0 1‖ * ‖W‖ ^ 2
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖W‖ * (C + C + C) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        hPoint i j k
    _ = _ := by simp only [Fin.sum_univ_two, C]; ring

end CurvatureReaction

end YangMillsGlobal

end
