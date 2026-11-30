/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickMoments
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.Stochastic.DerivativeDuhamelClosedRows

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Sharp curvature losses for the derivative band rows -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology NNReal

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuousOn_iSup_norm_and_le {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : Continuous (fun z : I × Torus2 => f z.1 z.2)) :
    (ContinuousOn (fun r => ⨆ y : Torus2, ‖f r y‖) I) ∧
      (∀ r ∈ I, ∀ y, ‖f r y‖ ≤ ⨆ z : Torus2, ‖f r z‖) := by
  let F : C(I × Torus2, E) := ⟨_, hf⟩
  have hF (r : I) : ‖F.curry r‖ = ⨆ y : Torus2, ‖f r y‖ :=
    ContinuousMap.norm_eq_iSup_norm (F.curry r)
  refine ⟨?_, fun r hr y => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : I => ⨆ y : Torus2, ‖f r y‖)
    rw [show (fun r : I => ⨆ y : Torus2, ‖f r y‖) =
      (fun r : I => ‖F.curry r‖) from funext (fun r => (hF r).symm)]
    exact F.curry.continuous.norm
  · rw [← hF ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (F.curry ⟨r, hr⟩) y

private theorem norm_curvatureHeatPotential_bracket_le_curvature01
    (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖curvatureHeatPotential S S.bracket A x‖ ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let F := curvature S A x 0 1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h₀ : curvAct S S.bracket A x v 0 = S.bracket F (v 1) := by
    change (∑ j, S.bracket (curvature S A x 0 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have h₁ : curvAct S S.bracket A x v 1 = -S.bracket F (v 0) := by
    change (∑ j, S.bracket (curvature S A x 1 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
      map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, add_zero]
  have hsq : ‖curvAct S S.bracket A x v‖ ^ 2 ≤ (C * ‖F‖ * ‖v‖) ^ 2 := calc
    _ = ‖S.bracket F (v 1)‖ ^ 2 + ‖S.bracket F (v 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h₀, h₁, norm_neg]
    _ ≤ (C * ‖F‖ * ‖v 1‖) ^ 2 + (C * ‖F‖ * ‖v 0‖) ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 1)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 0)) 2)
    _ = _ := by
      rw [mul_pow _ ‖v‖, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [curvatureHeatPotential_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    2 * ‖curvAct S S.bracket A x v‖ ≤ 2 * (C * ‖F‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by ring

private theorem continuousOn_positive_of_slabs {T : ℝ} {f : ℝ → ℝ}
    (h : ∀ {a}, 0 < a → a < T → ContinuousOn f (Icc a T)) :
    ContinuousOn f (Ioc 0 T) := by
  intro r hr
  let a := r / 2
  have har : a < r := half_lt_self hr.1
  refine (h (half_pos hr.1) (har.trans_le hr.2) r ⟨har.le, hr.2⟩).mono_of_mem_nhdsWithin ?_
  have h₁ : Ioi a ∈ 𝓝[Ioc (0 : ℝ) T] r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds har)
  have h₂ : Ioc (0 : ℝ) T ∈ 𝓝[Ioc (0 : ℝ) T] r := self_mem_nhdsWithin
  filter_upwards [h₁, h₂] with s hs hst
  exact ⟨hs.le, hst.2⟩

private theorem intervalIntegrable_of_power_majorant {f : ℝ → ℝ} {T α : ℝ}
    (hT : 0 ≤ T) (hα : α < 1) (C : ℝ)
    (hf : ContinuousOn f (Ioc 0 T)) (hC : ∀ r ∈ Ioc 0 T, ‖f r‖ ≤ C * r ^ (-α)) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hPow : IntervalIntegrable (fun r => C * r ^ (-α)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith only [hα] : -1 < -α)).const_mul C
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hPow).mono'
    (hf.aemeasurable measurableSet_Ioc).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc hC)

private theorem continuousOn_curvatureLoss_curvature_slab
    (S : YMHSetting n 𝔤 V) {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) (hab : a < b) :
    let m (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    let k (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
    ContinuousOn m (Icc a b) ∧ ContinuousOn k (Icc a b) ∧
      ∀ r ∈ Icc a b, ∀ z, ‖curvature S (B r) z 0 1‖ ≤ m r := by
  intro m k
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := hB.1.of_le (by simp)
  have hBi (i : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2) i) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB₁
  have hFc (i j : Fin 2) :
      Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) := by
    apply continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
    have hp (i j : Fin 2) :=
      contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab (m := 0)
        (by simpa only [zero_add] using hBi j) i
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hBi i).continuousOn).clm_apply (hBi j).continuousOn)
  have hKc : Continuous (fun p : Icc a b × Torus2 =>
      curvatureHeatPotential S S.bracket (B p.1) p.2) :=
    ((curvatureHeatAction S.bracket).continuous.comp
      (continuous_pi fun i => continuous_pi (hFc i))).const_smul (2 : ℝ)
  obtain ⟨hm, hM⟩ := continuousOn_iSup_norm_and_le (f := fun r z => curvature S (B r) z 0 1)
    (hFc 0 1)
  have hk : ContinuousOn k (Icc a b) :=
    (continuousOn_iSup_norm_and_le
      (f := fun r z => curvatureHeatPotential S S.bracket (B r) z) hKc).1
  exact ⟨hm, hk, hM⟩

private theorem continuousOn_covDivSup_slab
    (S : YMHSetting n 𝔤 V) {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc a b) B) (hab : a < b) :
    let g (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
    ContinuousOn g (Icc a b) ∧
      ∀ r ∈ Icc a b, ∀ z, ‖covDivCurvature S (B r) z‖ ≤ g r := by
  intro g
  have hd := (IsYMFlowOn.continuous_energy_densities S hab hB).2.sqrt
  have hn : Continuous (fun p : Icc a b × Torus2 => ‖covDivCurvature S (B p.1) p.2‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hd
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (continuousOn_iSup_norm_and_le (f := fun r z => ‖covDivCurvature S (B r) z‖) hn)

/-- The three first-derivative heat losses on positive subwindows are
controlled by integrals of the actual curvature and its first derivative
on the whole initial interval. -/
theorem IsInitialClassFlow.curvatureLoss_le_fullInterval
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1) :
    let m (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    let g (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let J := ∫ r in 0..T, m r
    let U := ∫ r in 0..T, Real.sqrt r * g r
    IntervalIntegrable m volume 0 T ∧
      IntervalIntegrable (fun r => r * (m r) ^ 2) volume 0 T ∧
      IntervalIntegrable (fun r => Real.sqrt r * g r) volume 0 T ∧
      0 ≤ J ∧ 0 ≤ U ∧ 0 ≤ weightedCurvature01L2Sq S B 0 T ∧
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
        (∫ r in s..t, m r) ≤ J ∧
        weightedCurvature01L2Sq S B s t ≤ weightedCurvature01L2Sq S B 0 T ∧
        (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤ L * J ∧
        0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t ∧
        weightedCurvatureGradient01L1 S S.bracket B s t ≤ L * U := by
  intro m g L J U
  have hT : 0 ≤ T := hI.1.1.le
  have hB : IsYMFlowOn S (Ioc 0 T) B := hI.1.2.1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let k (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  have hBslab {a b : ℝ} (ha : 0 < a) (hb : b ≤ T) : IsYMFlowOn S (Icc a b) B := by
    have hsub : Icc a b ⊆ Ioc 0 T := fun _ hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩
    exact ⟨hB.1.mono (prod_mono hsub Subset.rfl), fun r hr => hB.2 r (interior_mono hsub hr)⟩
  have hm : ContinuousOn m (Ioc 0 T) :=
    continuousOn_positive_of_slabs
      (fun ha hab => (continuousOn_curvatureLoss_curvature_slab S (hBslab ha le_rfl) hab).1)
  have hg : ContinuousOn g (Ioc 0 T) :=
    continuousOn_positive_of_slabs
      (fun ha hab => (continuousOn_covDivSup_slab S (hBslab ha le_rfl) hab).1)
  have hPoint {r : ℝ} (hr : r ∈ Ioc 0 T) :
      (∀ z, ‖curvature S (B r) z 0 1‖ ≤ m r) ∧
        (∀ z, ‖covDivCurvature S (B r) z‖ ≤ g r) := by
    have hhalf := half_lt_self hr.1
    have hFlow := hBslab (half_pos hr.1) le_rfl
    have hrt := hhalf.trans_le hr.2
    exact ⟨(continuousOn_curvatureLoss_curvature_slab S hFlow hrt).2.2 r ⟨hhalf.le, hr.2⟩,
      (continuousOn_covDivSup_slab S hFlow hrt).2 r ⟨hhalf.le, hr.2⟩⟩
  have hm₀ {r : ℝ} (hr : r ∈ Ioc 0 T) : 0 ≤ m r :=
    (norm_nonneg _).trans ((hPoint hr).1 0)
  have hg₀ {r : ℝ} (hr : r ∈ Ioc 0 T) : 0 ≤ g r :=
    (norm_nonneg _).trans ((hPoint hr).2 0)
  obtain ⟨_, hmInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  obtain ⟨c, hc⟩ := hI.2.1
  obtain ⟨d, hd⟩ := hI.2.2
  let C : ℝ := (c.toNNReal : ℝ)
  let D : ℝ := (d.toNNReal : ℝ)
  let α := (1 + κ) / 2
  let β := (2 + κ) / 2
  have hα : α < 1 := by dsimp only [α]; linarith only [hκ]
  have hmW : IntervalIntegrable (fun r => r * (m r) ^ 2) volume 0 T := by
    apply intervalIntegrable_of_power_majorant hT hκ (C ^ 2)
      (continuous_id.continuousOn.mul (hm.pow 2))
    intro r hr
    have hMr : m r ≤ C * r ^ (-α) := by
      apply ciSup_le
      intro z
      rw [Real.rpow_neg hr.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _),
        mul_comm]
      exact ((by simpa only [twoFormNorm_curvature_eq_norm] using hc r hr z) :
        r ^ α * ‖curvature S (B r) z 0 1‖ ≤ c).trans (Real.le_coe_toNNReal _)
    have hPow : r * (r ^ (-α)) ^ (2 : ℕ) = r ^ (-κ) := by
      rw [← Real.rpow_mul_natCast hr.1.le, mul_comm r, ← Real.rpow_add_one hr.1.ne' _]
      congr 1
      norm_num [α]
    change ‖r * (m r) ^ 2‖ ≤ C ^ 2 * r ^ (-κ)
    rw [Real.norm_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
    calc
      r * (m r) ^ 2 ≤ r * (C * r ^ (-α)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hm₀ hr) hMr 2) hr.1.le
      _ = C ^ 2 * r ^ (-κ) := by rw [mul_pow, ← mul_left_comm, hPow]
  have hgW : IntervalIntegrable (fun r => Real.sqrt r * g r) volume 0 T := by
    apply intervalIntegrable_of_power_majorant hT hα D (Real.continuous_sqrt.continuousOn.mul hg)
    intro r hr
    have hGr : g r ≤ D * r ^ (-β) := by
      apply ciSup_le
      intro z
      rw [Real.rpow_neg hr.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr.1 _),
        mul_comm]
      exact (hd r hr z).trans (Real.le_coe_toNNReal _)
    have hPow : Real.sqrt r * r ^ (-β) = r ^ (-α) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr.1]
      congr 1
      dsimp only [α, β]
      ring
    change ‖Real.sqrt r * g r‖ ≤ D * r ^ (-α)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hg₀ hr))]
    calc
      Real.sqrt r * g r ≤ Real.sqrt r * (D * r ^ (-β)) :=
        mul_le_mul_of_nonneg_left hGr (Real.sqrt_nonneg _)
      _ = D * r ^ (-α) := by rw [← mul_left_comm, hPow]
  have hmAE : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] m :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hr => hm₀ hr)
  have hWAe : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] (fun r => r * (m r) ^ 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hr => mul_nonneg hr.1.le (sq_nonneg _))
  have hUAe : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] (fun r => Real.sqrt r * g r) :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun _ hr => mul_nonneg (Real.sqrt_nonneg _) (hg₀ hr))
  have hNonneg {f : ℝ → ℝ} (hf : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) T)] f) :
      0 ≤ ∫ r in 0..T, f r := by
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonneg_of_ae hf
  have hWholeW : weightedCurvature01L2Sq S B 0 T = ∫ r in 0..T, r * (m r)^2 := by
    simp only [weightedCurvature01L2Sq, sub_zero, m]
  refine ⟨hmInt, hmW, hgW, hNonneg hmAE, hNonneg hUAe, hWholeW.symm ▸ hNonneg hWAe, ?_⟩
  intro s t hs hst ht
  have hSub : Icc s t ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  obtain ⟨hms, hks, _⟩ := continuousOn_curvatureLoss_curvature_slab S (hBslab hs ht) hst
  have hgs := (continuousOn_covDivSup_slab S (hBslab hs ht) hst).1
  have hJ : (∫ r in s..t, m r) ≤ J :=
    intervalIntegral.integral_mono_interval hs.le hst.le ht hmAE hmInt
  have hW : weightedCurvature01L2Sq S B s t ≤ weightedCurvature01L2Sq S B 0 T := by
    calc
      weightedCurvature01L2Sq S B s t ≤ ∫ r in s..t, r * (m r) ^ 2 := by
        apply intervalIntegral.integral_mono_on hst.le
          (((continuous_id.sub continuous_const).continuousOn.mul
            (hms.pow 2)).intervalIntegrable_of_Icc hst.le)
          ((continuous_id.continuousOn.mul (hms.pow 2)).intervalIntegrable_of_Icc hst.le)
        intro r _
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hs.le) (sq_nonneg _)
      _ ≤ weightedCurvature01L2Sq S B 0 T := by
        rw [hWholeW]
        exact intervalIntegral.integral_mono_interval hs.le hst.le ht hWAe hmW
  have hK : (∫ r in s..t, k r) ≤ L * J := calc
    _ ≤ ∫ r in s..t, L * m r := by
      apply intervalIntegral.integral_mono_on hst.le (hks.intervalIntegrable_of_Icc hst.le)
        ((hms.const_mul L).intervalIntegrable_of_Icc hst.le)
      intro r hr
      apply ciSup_le
      intro z
      exact (norm_curvatureHeatPotential_bracket_le_curvature01 S (B r) z).trans
        (mul_le_mul_of_nonneg_left ((hPoint (hSub hr)).1 z) hL)
    _ = L * ∫ r in s..t, m r := intervalIntegral.integral_const_mul L m
    _ ≤ L * J := mul_le_mul_of_nonneg_left hJ hL
  have hGrad : weightedCurvatureGradient01L1 S S.bracket B s t =
      L * ∫ r in s..t, Real.sqrt (r - s) * g r := by
    rw [weightedCurvatureGradient01L1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [L, g]
    simp_rw [norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
    ring
  have hGrad₀ : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t := by
    rw [hGrad]
    refine mul_nonneg hL (intervalIntegral.integral_nonneg hst.le fun r hr => ?_)
    exact mul_nonneg (Real.sqrt_nonneg _) (hg₀ (hSub hr))
  refine ⟨hJ, hW, hK, hGrad₀, ?_⟩
  rw [hGrad]
  apply mul_le_mul_of_nonneg_left _ hL
  calc
    (∫ r in s..t, Real.sqrt (r - s) * g r) ≤ ∫ r in s..t, Real.sqrt r * g r := by
      apply intervalIntegral.integral_mono_on hst.le
        (((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
          hgs).intervalIntegrable_of_Icc hst.le)
        ((Real.continuous_sqrt.continuousOn.mul hgs).intervalIntegrable_of_Icc hst.le)
      intro r hr
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ hs.le)) (hg₀ (hSub hr))
    _ ≤ U := intervalIntegral.integral_mono_interval hs.le hst.le ht hUAe hgW

private theorem norm_lagLocalizedCovariantHeatKernel_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  have hmul : rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) ≤ 1 := calc
    _ ≤ 1 * χ (N ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hr.2 hc.1
    _ ≤ 1 := by simpa only [one_mul] using hc.2
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

private theorem lintegral_sq_lagLocalized_le_of_heat_majorant
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {A : ℝ} (hA : 0 ≤ A) (ε : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) (x : Torus2)
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, s < t → ∀ y : Torus2,
      ‖K s y t x‖ ^ 2 ≤ A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) :
    (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ₑ ^ 2) ≤
      ENNReal.ofReal (4096 * A * N ^ 2) := by
  let J := lagLocalizedCovariantHeatKernel K ρ χ ε N t x
  let V := Icc (t - 16 * (N ^ 2)⁻¹) t
  let M := A * (16 * N ^ 2) ^ 2
  have hN₂ : 0 < N ^ 2 := pow_pos hN _
  have hM : 0 ≤ M := mul_nonneg hA (sq_nonneg _)
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ V.indicator (fun _ => ENNReal.ofReal M) s := by
    by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · have hlag : 0 < t - s := by
        by_contra! h
        exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
          (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos hN₂.le h))
      have hlagU : t - s ≤ 16 * (N ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hband.2)
      have hsV : s ∈ V := ⟨by linarith, hs.2⟩
      have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
        (div_le_iff₀ hlag).2 (by nlinarith only [hband.1])
      let k (y : Torus2) := torusHeatKernel (t - s) (x - y)
      have hk (y : Torus2) : 0 ≤ k y := (torusHeatKernel_pos hlag _).le
      have hkC : Continuous k :=
        (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
      have hkInt : Integrable k volume :=
        hkC.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [indicator_of_mem hsV]
      calc
        _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (M * k y) := by
          apply lintegral_mono
          intro y
          change ‖J s y‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (M * k y)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          calc
            ‖J s y‖ ^ 2 ≤ ‖K s y t x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
              (norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y) 2
            _ ≤ A * k y / (t - s) ^ 2 := hK s hs (sub_pos.1 hlag) y
            _ = (A * (1 / (t - s)) ^ 2) * k y := by
              rw [div_pow, one_pow]
              ring
            _ ≤ M * k y := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hInv 2) hA) (hk y)
        _ = ENNReal.ofReal M := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hkInt.const_mul M)
              (ae_of_all _ fun y => mul_nonneg hM (hk y)),
            integral_const_mul]
          have hMass : (∫ y : Torus2, k y) = 1 := by
            let τ := (t - s).toNNReal
            have hτ : (τ : ℝ) = t - s := Real.coe_toNNReal _ hlag.le
            have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
              (show (0 : ℝ) < τ by rw [hτ]; exact hlag) (ContinuousMap.const Torus2 (1 : ℝ)) x
            rw [flatHeatEvolution_const] at h
            simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ, k] using h.symm
          rw [hMass, mul_one]
    · have hz : ∀ y, J s y = 0 := fun y =>
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband
      have hzero : ‖(0 : Y →L[ℝ] Y)‖ₑ ^ (2 : ℕ) = 0 := by
        rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow (by decide)]
      simp only [hz, hzero, lintegral_zero, zero_le]
  change (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal M) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact hInner s hs
    _ ≤ ∫⁻ s, V.indicator (fun _ => ENNReal.ofReal M) s :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (4096 * A * N ^ 2) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * (N ^ 2)⁻¹) := by
        change volume (Icc (t - 16 * (N ^ 2)⁻¹) t) = _
        rw [Real.volume_Icc, _root_.sub_sub_cancel]
      rw [hv, ← ENNReal.ofReal_mul hM]
      congr 1
      dsimp only [M]
      field_simp [hN.ne']
      ring

/-- The actual localized terminal curvature gradient squared mass is controlled
by the full-interval curvature and first-derivative integrals. -/
theorem exists_lintegral_sq_lagLocalizedCurvatureGradient_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let U := ∫ r in 0..T, Real.sqrt r * (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ (j : Fin 2) (x : Torus2),
        (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
          ‖lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
            ρ χ ε N t x s y‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * Real.exp (4 * L * J) * (1 + (L * U) ^ 2) * N ^ 2) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨4096 * C, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT q hq L J U ρ χ hρ hχ hSupp ε N hN t ht j x
  obtain ⟨_, _, _, _, _, _, hLoss⟩ := hI.curvatureLoss_le_fullInterval hκ
  let A := Real.exp (4 * L * J) * C * (1 + (L * U) ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (hst : s < t) (y : Torus2) :
      ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
        A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2 := by
    have hLag : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    obtain ⟨_, _, hJ, hM0, hM⟩ := hLoss hs.1 hst ht.2
    have hExp :
        Real.exp (4 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
          Real.exp (4 * (L * J)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hJ (by norm_num))
    have hM₂ : (weightedCurvatureGradient01L1 S S.bracket B s t) ^ 2 ≤ (L * U) ^ 2 :=
      pow_le_pow_left₀ hM0 hM 2
    have hHeat := (torusHeatKernel_pos (sub_pos.2 hst) (x - y)).le
    have hFactor : C * (1 + (weightedCurvatureGradient01L1 S S.bracket B s t) ^ 2) ≤
        C * (1 + (L * U) ^ 2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hM₂) hC.le
    have hCoeff := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor hHeat)
      (sq_nonneg (t - s))
    calc
      _ ≤ _ := hGrad S hI.1.2.1 hq hs.1 hst ht.2 hLag j y x
      _ ≤ Real.exp (4 * (L * J)) *
          (C * (1 + (L * U) ^ 2) * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) := by
        exact mul_le_mul hExp hCoeff (by positivity) (Real.exp_nonneg _)
      _ = _ := by
        rw [show (4 : ℝ) * (L * J) = 4 * L * J by ring]
        dsimp only [A]
        ring
  refine (lintegral_sq_lagLocalized_le_of_heat_majorant _ hρ hχ hSupp hA ε hN t x hK).trans_eq ?_
  congr 1
  dsimp only [A]
  ring

section ClosedTestNorm

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem lintegral_enorm_sq_indicator_adjoint_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y) :
    let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
    (∫⁻ z : ℝ × Torus2, ‖R z‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (‖u‖ ^ 2) * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ) := by
  intro R
  let D := Ioc (0 : ℝ) t
  let c := ENNReal.ofReal (‖u‖ ^ 2)
  let F (s : ℝ) := ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Measure.volume_eq_prod]
  refine (lintegral_prod_le (fun z : ℝ × Torus2 => ‖R z‖ₑ ^ (2 : ℕ))).trans ?_
  calc
    _ ≤ ∫⁻ s, D.indicator (fun s => c * F s) s := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ D
      · rw [indicator_of_mem hs, ← lintegral_const_mul' c _ hc]
        apply lintegral_mono
        intro y
        change ‖R (s, y)‖ₑ ^ (2 : ℕ) ≤ c * ‖K s y‖ₑ ^ (2 : ℕ)
        have ha : R (s, y) = (K s y).adjoint u :=
          indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' D from hs) _
        rw [ha, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm ‖u‖]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [ContinuousLinearMap.adjoint.norm_map] using (K s y).adjoint.le_opNorm u
      · rw [indicator_of_notMem hs]
        have hz (y : Torus2) : R (s, y) = 0 :=
          indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' D from hs) _
        simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
    _ = _ := by rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' c _ hc]

private theorem norm_sq_closed_test_le
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ) (u : Y)
    (a : cylindricalIntervalClosure Y)
    (ha : (a : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u))
    {C : ℝ} (hC : 0 ≤ C)
    (hK : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal C) :
    ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * C := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := a
  let R := (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u)
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr ha
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae ha,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hC)).1
  change ENNReal.ofReal (‖f‖ ^ 2) ≤ _
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hF₂, ENNReal.ofReal_mul (sq_nonneg _)]
  exact (lintegral_enorm_sq_indicator_adjoint_le K t u).trans (by gcongr)

end ClosedTestNorm

/-- Each tested row in the cylindrical integration domain retains the
same full-interval curvature losses and the exact factor from its test. -/
theorem exists_norm_sq_closed_lagLocalizedCurvatureGradient_test_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let U := ∫ r in 0..T, Real.sqrt r * (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ t ∈ Icc (0 : ℝ) T,
        ∀ (j : Fin 2) (x : Torus2) (v : OneFormVal 𝔤),
        let K := lagLocalizedCovariantHeatKernel
          (curvatureTerminalGradientKernel S B q j) ρ χ ε N t x
        ∃ a : cylindricalIntervalClosure (OneFormVal 𝔤),
          (a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint v) ∧
          ‖a‖ ^ 2 ≤ ‖v‖ ^ 2 * (C * Real.exp (4 * L * J) * (1 + (L * U) ^ 2) * N ^ 2) := by
  obtain ⟨C, hC, hMass⟩ := exists_lintegral_sq_lagLocalizedCurvatureGradient_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT q hq L J U ρ χ hρ hSmooth hχ hSupp ε N hN t ht j x v K
  obtain ⟨F, hF⟩ := hI.exists_closed_lagLocalizedCurvatureGradient_inputs_at hκ hT
    hq j hρ hSmooth hχ hSupp ε hN ht x
  let a := cylindricalVectorTest F (innerSL ℝ v)
  have ha := ae_cylindricalVectorTest_eq_adjoint K 0 t F v hF
  refine ⟨a, ha, ?_⟩
  exact norm_sq_closed_test_le K t v a ha (by positivity)
    (hMass S hI hκ hT hq hρ hχ hSupp ε hN t ht j x)

private theorem bounds_of_mem_dyadicLag {N d : ℝ} (hN : 0 < N)
    (h : N ^ 2 * d ∈ Icc (1 / 16 : ℝ) 16) :
    (N ^ 2)⁻¹ / 16 ≤ d ∧ d ≤ 16 * (N ^ 2)⁻¹ := by
  have hN₂ : 0 < N ^ 2 := pow_pos hN 2
  constructor
  · rw [show (N ^ 2)⁻¹ / 16 = (1 / 16) / N ^ 2 by ring, div_le_iff₀ hN₂, mul_comm]
    exact h.1
  · rw [← div_eq_mul_inv, le_div_iff₀ hN₂, mul_comm]
    exact h.2

private noncomputable def circleGaussianTerm (d x : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-((x + (j : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d))

private theorem summable_circleGaussianTerm {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Summable (circleGaussianTerm d x) := by
  by_contra h
  have hpos := circleHeatKernel_pos d hd (x : AddCircle (2 * Real.pi))
  rw [circleHeatKernel_coe d x hd] at hpos
  change 0 < (Real.sqrt (4 * Real.pi * d))⁻¹ * ∑' j, circleGaussianTerm d x j at hpos
  rw [tsum_eq_zero_of_not_summable h, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem circleGaussianTerm_nonneg (d x : ℝ) (j : ℤ) :
    0 ≤ circleGaussianTerm d x j := Real.exp_nonneg _

private theorem circleHeatKernel_le_sqrt_ratio_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel a z ≤ (Real.sqrt b / Real.sqrt a) * circleHeatKernel b z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    have hb : 0 < b := ha.trans_le hab
    have hterm (j : ℤ) : circleGaussianTerm a x j ≤ circleGaussianTerm b x j := by
      unfold circleGaussianTerm
      apply Real.exp_le_exp.mpr
      simp only [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hab])
    have hsum :=
      (summable_circleGaussianTerm ha x).tsum_le_tsum hterm (summable_circleGaussianTerm hb x)
    rw [circleHeatKernel_coe a x ha, circleHeatKernel_coe b x hb]
    change (Real.sqrt (4 * Real.pi * a))⁻¹ * (∑' j, circleGaussianTerm a x j) ≤
      (Real.sqrt b / Real.sqrt a) *
        ((Real.sqrt (4 * Real.pi * b))⁻¹ * ∑' j, circleGaussianTerm b x j)
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * a))⁻¹ * (∑' j, circleGaussianTerm b x j) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
          Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
        field_simp [ne_of_gt (Real.sqrt_pos.2 ha), ne_of_gt (Real.sqrt_pos.2 hb),
          show Real.sqrt (4 * Real.pi) ≠ 0 by positivity]

private theorem torusHeatKernel_le_ratio_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (z : Torus2) : torusHeatKernel a z ≤ (b / a) * torusHeatKernel b z := by
  have hb := ha.trans_le hab
  rw [torusHeatKernel, Fin.prod_univ_two, torusHeatKernel, Fin.prod_univ_two]
  calc
    _ ≤ ((Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 0)) *
          ((Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 1)) :=
      mul_le_mul (circleHeatKernel_le_sqrt_ratio_mul ha hab _)
        (circleHeatKernel_le_sqrt_ratio_mul ha hab _) (circleHeatKernel_pos a ha _).le
        (mul_nonneg (by positivity) (circleHeatKernel_pos b hb _).le)
    _ = _ := by
      rw [show (Real.sqrt b / Real.sqrt a) * circleHeatKernel b (z 0) *
          (Real.sqrt b / Real.sqrt a * circleHeatKernel b (z 1)) =
        (Real.sqrt b / Real.sqrt a) ^ 2 * (circleHeatKernel b (z 0) * circleHeatKernel b (z 1))
        by ring, div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]

private theorem circleHeatKernel_le_squared_double {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d z ≤ 4 * Real.sqrt (Real.pi * d) * (circleHeatKernel (2 * d) z) ^ 2 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    let g := circleGaussianTerm (2 * d) x
    have hd₂ : 0 < 2 * d := by positivity
    have hg : Summable g := summable_circleGaussianTerm hd₂ x
    have hgn (j : ℤ) : 0 ≤ g j := circleGaussianTerm_nonneg _ _ _
    have hsq (j : ℤ) : circleGaussianTerm d x j = g j * g j := by
      dsimp only [g, circleGaussianTerm]
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hd]
      ring
    have hterm (j : ℤ) : circleGaussianTerm d x j ≤ (∑' l, g l) * g j := by
      rw [hsq]
      exact mul_le_mul_of_nonneg_right (hg.le_tsum j (fun _ _ => hgn _)) (hgn j)
    have hsum := (summable_circleGaussianTerm hd x).tsum_le_tsum hterm (hg.mul_left _)
    rw [tsum_mul_left, ← pow_two] at hsum
    rw [circleHeatKernel_coe d x hd, circleHeatKernel_coe (2 * d) x hd₂]
    change (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' j, circleGaussianTerm d x j) ≤
      4 * Real.sqrt (Real.pi * d) * ((Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' j, g j) ^ 2
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' j, g j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
        rw [show 4 * Real.pi * d = 4 * (Real.pi * d) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow, inv_pow,
          Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi * (2 * d))]
        rw [show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        have hp : 0 < Real.pi * d := by positivity
        have hsq := Real.sq_sqrt hp.le
        field_simp [ne_of_gt hd, Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 hp)]
        linear_combination -((∑' j, g j) ^ 2) * hsq

private theorem sqrt_torusHeatKernel_le_mul_double {d : ℝ} (hd : 0 < d) (z : Torus2) :
    Real.sqrt (torusHeatKernel d z) ≤ 4 * Real.sqrt (Real.pi * d) * torusHeatKernel (2 * d) z := by
  have hd₂ : 0 < 2 * d := by positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
    (torusHeatKernel_pos hd₂ _).le)).1
  rw [Real.sq_sqrt (torusHeatKernel_pos hd _).le, torusHeatKernel, Fin.prod_univ_two,
    torusHeatKernel, Fin.prod_univ_two]
  calc
    _ ≤ (4 * Real.sqrt (Real.pi * d) * circleHeatKernel (2 * d) (z 0) ^ 2) *
        (4 * Real.sqrt (Real.pi * d) * circleHeatKernel (2 * d) (z 1) ^ 2) :=
      mul_le_mul (circleHeatKernel_le_squared_double hd _) (circleHeatKernel_le_squared_double hd _)
        (circleHeatKernel_pos d hd _).le (by positivity)
    _ = _ := by ring

private theorem norm_scalarTerminalGradientKernel_apply_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (k : Fin 2) (y x : Torus2) (w : 𝔤) :
    ‖covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x w‖ ≤
      ‖covariantGradient S.bracket (B t) (fun z => p s y t z w) x‖ := by
  have hP : ContDiff ℝ 1 (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  let A := ContinuousLinearMap.apply ℝ 𝔤 w
  have hApply : torusPartial k (fun z => p s y t z w) x = torusPartial k (p s y t) x w := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := (hP.differentiable (by simp) ξ).hasFDerivAt
    have h := A.hasFDerivAt.comp ξ hD
    change HasFDerivAt ((A ∘ p s y t) ∘ torusProj) _ ξ at h
    change torusPartial k (A ∘ p s y t) (torusProj ξ) = _
    rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hD.differentiableAt,
      h.fderiv]
    rfl
  rw [covDTerminalKernel, add_apply, ContinuousLinearMap.comp_apply, ← hApply]
  exact PiLp.norm_apply_le (covariantGradient S.bracket (B t) (fun z => p s y t z w) x) k

private theorem flat_heat_convolution_translate {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_lagLocalized_curvatureKernel_le
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ ≤ ‖q s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hr.2 hc.1).trans (by simpa only [one_mul] using hc.2)

private theorem norm_oneFormDiagonal_terminalGrad_smul_le {T s t M W C : ℝ}
    (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
    (hp : IsCovHeatKernel S.bracket T B p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hM : 0 < M) {χ : ℝ → ℝ} (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hband : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16)
    (hGrad : ∀ (y x : Torus2) (w : 𝔤),
      ‖covariantGradient S.bracket (B t) (fun z => p s y t z w) x‖ ≤
        C * W * ‖w‖ * Real.sqrt (torusHeatKernel (t - s) (x - y)) / (t - s))
    (hCW : 0 ≤ C * W) (k : Fin 2) (y x : Torus2) :
    ‖χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)‖ ≤
        (16 * Real.sqrt Real.pi * (C * W) * M) * torusHeatKernel (2 * (t - s)) (x - y) := by
  let d := t - s
  have hd : 0 < d := sub_pos.2 hst
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hScale : 1 / Real.sqrt d ≤ 4 * M := by
    rw [div_le_iff₀ hsqd]
    apply (sq_le_sq₀ (by norm_num) (by positivity)).1
    rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
    exact (show (1 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 2 * M ^ 2 * d by
      have h := hband.1
      change 1 / 16 ≤ M ^ 2 * d at h
      nlinarith only [h])
  have hCoeff :
      C * W * Real.sqrt (torusHeatKernel d (x - y)) / d ≤
        (16 * Real.sqrt Real.pi * (C * W) * M) * torusHeatKernel (2 * d) (x - y) := by
    have hK : 0 ≤ torusHeatKernel (2 * d) (x - y) :=
      (torusHeatKernel_pos (by positivity) _).le
    calc
      _ ≤ C * W * (4 * Real.sqrt (Real.pi * d) * torusHeatKernel (2 * d) (x - y)) / d :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sqrt_torusHeatKernel_le_mul_double hd _) hCW) hd.le
      _ = (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) *
          (Real.sqrt d / d) := by rw [Real.sqrt_mul Real.pi_pos.le]; ring
      _ = (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) *
          (1 / Real.sqrt d) := by
        congr 1
        apply (div_eq_div_iff hd.ne' hsqd.ne').2
        simp only [← pow_two, Real.sq_sqrt hd.le, one_mul]
      _ ≤ (4 * Real.sqrt Real.pi * (C * W) * torusHeatKernel (2 * d) (x - y)) * (4 * M) :=
        mul_le_mul_of_nonneg_left hScale (mul_nonneg
          (mul_nonneg (by positivity) hCW) hK)
      _ = _ := by ring
  let G := covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x
  have hRaw : ‖G‖ ≤ C * W * Real.sqrt (torusHeatKernel d (x - y)) / d := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
      (mul_nonneg hCW (Real.sqrt_nonneg _)) hd.le)
    intro w
    exact ((norm_scalarTerminalGradientKernel_apply_le S hp hs hst ht k y x w).trans
      (hGrad y x w)).trans_eq (by ring)
  have hc := hχ (M ^ 2 * d) (mul_nonneg (sq_nonneg _) hd.le)
  change ‖χ (M ^ 2 * d) • oneFormDiagonalKernel G‖ ≤ _
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
    ((norm_oneFormDiagonalKernel_le G).trans (hRaw.trans hCoeff))

/-- Pointwise flat heat majorant for the actual differentiated Duhamel row,
with its curvature dependence expressed by full-interval integrals. -/
theorem exists_norm_derivativeDuhamelCurvatureKernel_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernel S.bracket T B p → IsCovHeatKernelCurv S S.bracket T B q →
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N s₁ t : ℝ}, 0 < M → 0 < N → 0 < s₁ → s₁ < t → t ≤ T →
        ∀ y₁ x : Torus2, ‖derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N s₁ y₁ t x‖ ≤
          C * Real.exp (L * J) * (1 + L * W) * M * (max M N ^ 2)⁻¹ *
            torusHeatKernel (2 * (t - s₁)) (x - y₁) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_covariantGradient_isCovHeatKernel_le_weightedCurvature01L2
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  refine ⟨512 * Real.sqrt Real.pi * C, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p q hp hq Lcurv Jcurv Wcurv
  obtain ⟨_, _, _, _, _, _, hLoss⟩ := hI.curvatureLoss_le_fullInterval hκ
  let W₀ := 1 + Lcurv * Wcurv
  let D := Real.exp (Lcurv * Jcurv)
  have hL : 0 ≤ Lcurv := by dsimp only [Lcurv]; positivity
  have hW : 0 < W₀ := by
    dsimp only [W₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL (Real.sqrt_nonneg _))
  have hD : 0 < D := Real.exp_pos _
  intro k ρ χ hρ hχ hSupp ε M N s₁ t hM hN hs₁ hs₁t ht y₁ x
  let d := t - s₁
  have hd : 0 < d := sub_pos.2 hs₁t
  let K := duhamelLagWindow M N s₁ t
  let F (s : ℝ) (y : Torus2) :=
    (χ (M ^ 2 * (t - s)) • oneFormDiagonalKernel
      (covDTerminalKernel (kernelConnection S.bracket (B t) k) k (p s y t) x)).comp
        (lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁)
  let P := 16 * Real.sqrt Real.pi * (C * W₀) * M * D
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hK : MeasurableSet K := measurableSet_duhamelLagWindow M N s₁ t
  have hBound (s : ℝ) (hs : s ∈ K) : ‖∫ y : Torus2, F s y‖ ≤
      2 * P * torusHeatKernel (2 * d) (x - y₁) := by
    let d₀ := t - s
    let d₁ := s - s₁
    have hd₀ : 0 < d₀ := (by positivity : 0 < (M ^ 2)⁻¹ / 16).trans_le
      (bounds_of_mem_dyadicLag hM hs.1).1
    have hd₁ : 0 < d₁ := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le
      (bounds_of_mem_dyadicLag hN hs.2).1
    have hs₁s := sub_pos.1 hd₁
    have hst := sub_pos.1 hd₀
    have hs₀ := hs₁.trans hs₁s
    have hsT := hst.le.trans ht
    have hGrad' (y z : Torus2) (w : 𝔤) :
        ‖covariantGradient S.bracket (B t) (fun u => p s y t u w) z‖ ≤
          C * W₀ * ‖w‖ * Real.sqrt (torusHeatKernel d₀ (z - y)) / d₀ := by
      have hl : t - s ≤ 1 := (sub_le_self _ hs₀.le).trans (ht.trans hT)
      have hW' : 1 + Lcurv * Real.sqrt (weightedCurvature01L2Sq S B s t) ≤ W₀ :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((hLoss hs₀ hst ht).2.1)) hL) 1
      exact (hGrad S S.bracket S.bracket_act S.inner_bracket_left hI.1.2.1 hp
        hs₀ hst ht hl y z w).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hW' hC.le) (norm_nonneg w)) (Real.sqrt_nonneg _)) hd₀.le)
    have hJ' :
        (∫ r in s₁..s, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ≤ Jcurv :=
      (hLoss hs₁ hs₁s hsT).1
    let H (y : Torus2) := torusHeatKernel (2 * d₀) (x - y) * torusHeatKernel d₁ (y - y₁)
    have hCont : Continuous H :=
      ((continuous_torusHeatKernel (by positivity : 0 < 2 * d₀)).comp
        (continuous_const.sub continuous_id)).mul
        ((continuous_torusHeatKernel hd₁).comp (continuous_id.sub continuous_const))
    have hBochner : Integrable (fun y : Torus2 => P * H y) volume :=
      (hCont.const_mul P).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hPoint (y : Torus2) : ‖F s y‖ ≤ P * H y := by
      have hp' := norm_oneFormDiagonal_terminalGrad_smul_le S hp hs₀ hst ht hM hχ hs.1
        hGrad' (mul_nonneg hC.le hW.le) k y x
      have hq' : ‖lagLocalizedCovariantHeatKernel q ρ χ ε N s y s₁ y₁‖ ≤
          D * torusHeatKernel d₁ (y - y₁) :=
        (norm_lagLocalized_curvatureKernel_le q hρ hχ ε N s s₁ hs₁s.le y y₁).trans
          ((norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hI.1.2.1 hq
            hs₁ hs₁s hsT y₁ y).trans (mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hJ' hL))
              (torusHeatKernel_pos hd₁ _).le))
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_trans (mul_le_mul hp' hq'
        (norm_nonneg _) (mul_nonneg (by positivity)
          (torusHeatKernel_pos (by positivity : 0 < 2 * d₀) _).le)) ?_)
      apply le_of_eq
      dsimp only [P, H]
      ring
    have hTime : d₁ + 2 * d₀ ≤ 2 * d := by dsimp only [d, d₀, d₁] at *; linarith only [hd₁]
    have hRatio : (2 * d) / (d₁ + 2 * d₀) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).2
      dsimp only [d, d₀, d₁] at *
      linarith only [hd₀]
    calc
      _ ≤ ∫ y : Torus2, P * H y := norm_integral_le_of_norm_le hBochner (ae_of_all _ hPoint)
      _ = P * torusHeatKernel (d₁ + 2 * d₀) (x - y₁) := by
        rw [integral_const_mul]
        congr 1
        exact flat_heat_convolution_translate hd₁ (by positivity) x y₁
      _ ≤ P * (((2 * d) / (d₁ + 2 * d₀)) * torusHeatKernel (2 * d) (x - y₁)) :=
        mul_le_mul_of_nonneg_left (torusHeatKernel_le_ratio_mul (by positivity) hTime _) hP
      _ ≤ 2 * P * torusHeatKernel (2 * d) (x - y₁) := by
        rw [← mul_assoc, mul_comm 2 P]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hP)
          (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le
  have hVol := volume_duhamelLagWindow_le hM hN (s₁ := s₁) (t := t)
  let μ := (volume : Measure ℝ).restrict K
  have : IsFiniteMeasure μ := ⟨by
    change (volume : Measure ℝ).restrict K univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hVol.trans_lt ENNReal.ofReal_lt_top⟩
  have hReal : μ.real univ ≤ 16 * (max M N ^ 2)⁻¹ := by
    change ((volume : Measure ℝ).restrict K).real univ ≤ _
    rw [measureReal_restrict_apply_univ, measureReal_def]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * (max M N ^ 2)⁻¹)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol
  rw [derivativeDuhamelCurvatureKernel_eq_setIntegral S B p q k ρ hSupp ε hM hN s₁ y₁ t x]
  calc
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * μ.real univ :=
      norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem hK hBound)
    _ ≤ (2 * P * torusHeatKernel (2 * d) (x - y₁)) * (16 * (max M N ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hReal ((mul_nonneg (by positivity)
        (torusHeatKernel_pos (by positivity : 0 < 2 * d) _).le))
    _ = _ := by dsimp only [P, d, W₀, D]; ring

private theorem integral_torusHeatKernel_sub (d : ℝ) (hd : 0 < d) (x : Torus2) :
    (∫ y : Torus2, torusHeatKernel d (x - y)) = 1 := by
  let τ := d.toNNReal
  have hτ : (τ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
    (show (0 : ℝ) < τ by rw [hτ]; exact hd) (ContinuousMap.const Torus2 (1 : ℝ)) x
  rw [flatHeatEvolution_const] at h
  simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ] using h.symm

private theorem exists_torusHeatKernel_four_mul_zero_le_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → torusHeatKernel (4 * d) 0 ≤ C / d := by
  obtain ⟨C, hC, hG⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C, hC, fun {d} hd hD => ?_⟩
  have h₃ : 0 < 3 * d := by positivity
  let f (z : Torus2) := torusHeatKernel (3 * d) ((0 : Torus2) - z)
  have hf : Continuous f := by
    simpa only [f, zero_sub, Function.comp_def] using
      (continuous_torusHeatKernel h₃).comp (continuous_neg : Continuous fun z : Torus2 => -z)
  have hG' (z : Torus2) : torusHeatKernel d z ≤ C / d :=
    (hG hd hD z).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))) hd.le)
  calc
    _ = ∫ z : Torus2, torusHeatKernel d z * f z := by
      change _ = ∫ z : Torus2, torusHeatKernel d z * torusHeatKernel (3 * d) (0 - z)
      rw [integral_torusHeatKernel_mul_sub hd h₃, show d + 3 * d = 4 * d by ring]
    _ ≤ ∫ z : Torus2, (C / d) * f z :=
      integral_mono_of_nonneg
        (ae_of_all _ fun z => mul_nonneg (torusHeatKernel_pos hd _).le
          (torusHeatKernel_pos h₃ _).le)
        ((hf.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
        (ae_of_all _ fun z => mul_le_mul_of_nonneg_right (hG' z) (torusHeatKernel_pos h₃ _).le)
    _ = _ := by
      rw [integral_const_mul]
      change (C / d) * (∫ z : Torus2, torusHeatKernel (3 * d) (0 - z)) = C / d
      rw [integral_torusHeatKernel_sub (3 * d) h₃, mul_one]

/-- The Duhamel row squared mass uses the shorter overlap and the actual
integrated curvature losses, uniformly over the cutoff. -/
theorem exists_lintegral_sq_derivativeDuhamelCurvatureKernel_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernel S.bracket T B p → IsCovHeatKernelCurv S S.bracket T B q →
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N : ℝ}, 0 < M → 0 < N → ∀ t ∈ Icc 0 T, ∀ x : Torus2,
        (∫⁻ r in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
          ‖derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x‖ₑ ^ 2) ≤
          ENNReal.ofReal (C * Real.exp (2 * L * J) * (1 + L * W) ^ 2 / max M N ^ 2) := by
  obtain ⟨C, hC, hPoint⟩ := exists_norm_derivativeDuhamelCurvatureKernel_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD₀, hHeat⟩ := exists_torusHeatKernel_four_mul_zero_le_div
  refine ⟨256 * C ^ 2 * D, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p q hp hq Lcurv Jcurv Wcurv k ρ χ hρ hχ hSupp ε M N hM hN t ht x
  let A := C * Real.exp (Lcurv * Jcurv) * (1 + Lcurv * Wcurv)
  have hA : 0 ≤ A := by dsimp only [A, Lcurv, Wcurv]; positivity
  have hD := hPoint S hI hκ hT hp hq
  let L := (M ^ 2)⁻¹ + (N ^ 2)⁻¹
  let W := (max M N ^ 2)⁻¹
  let V := Icc (t - 16 * L) t
  let K := A * M * W
  let J := K ^ 2 * (D / (L / 16))
  let F (r : ℝ) (y : Torus2) := derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x
  have hL : 0 < L := by dsimp only [L]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖F r y‖ₑ ^ 2) ≤
        V.indicator (fun _ => ENNReal.ofReal J) r := by
    by_cases hb : t - r ∈ Icc (L / 16) (16 * L)
    · have hd : 0 < t - r := (by positivity : 0 < L / 16).trans_le hb.1
      have hD' := (sub_le_self t hr.1.le).trans (ht.2.trans hT)
      have hrV : r ∈ V := ⟨by linarith only [hb.2], hr.2⟩
      let g (y : Torus2) := torusHeatKernel (2 * (t - r)) (x - y)
      have hgc : Continuous g :=
        (continuous_torusHeatKernel (by positivity : 0 < 2 * (t - r))).comp
          (continuous_const.sub continuous_id)
      have hgi : Integrable (fun y => K ^ 2 * g y ^ 2) (volume : Measure Torus2) :=
        ((hgc.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [indicator_of_mem hrV]
      calc
        _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (K ^ 2 * g y ^ 2) := by
          apply lintegral_mono
          intro y
          change ‖F r y‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (K ^ 2 * g y ^ 2)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← mul_pow]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (hD k hρ hχ hSupp ε hM hN hr.1 (sub_pos.1 hd) ht.2 y x) 2)
        _ = ENNReal.ofReal (K ^ 2 * torusHeatKernel (4 * (t - r)) 0) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgi
            (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            integral_const_mul]
          have := integral_torusHeatKernel_sub_sq (show 0 < 2 * (t - r) by positivity) x
          change (∫ y : Torus2, g y ^ 2) = _ at this
          rw [this, show 2 * (2 * (t - r)) = 4 * (t - r) by ring]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((hHeat hd hD').trans (div_le_div_of_nonneg_left hD₀.le (by positivity) hb.1))
          (sq_nonneg _))
    · have hz (y : Torus2) : F r y = 0 :=
        derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p q k ρ hSupp ε hM hN y x hb
      have hzero : ‖(0 : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)‖ₑ ^ (2 : ℕ) = 0 := by
        rw [← ofReal_norm, ContinuousLinearMap.opNorm_zero, ENNReal.ofReal_zero,
          zero_pow (by decide)]
      simp only [hz, hzero, lintegral_zero, zero_le]
  calc
    _ ≤ ∫⁻ r in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal J) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with r hr
      exact hInner r hr
    _ ≤ ∫⁻ r, V.indicator (fun _ => ENNReal.ofReal J) r :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (256 * (K ^ 2 * D)) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * L) := by
        change volume (Icc (t - 16 * L) t) = _
        rw [Real.volume_Icc, _root_.sub_sub_cancel]
      rw [hv, ← ENNReal.ofReal_mul hJ]
      congr 1
      dsimp only [J]
      field_simp [hL.ne']
      ring
    _ ≤ ENNReal.ofReal (256 * A ^ 2 * D * W) := by
      have hM' : M ^ 2 * W ≤ 1 := by
        dsimp only [W]
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_left₀ hM.le (le_max_left M N) 2
      have h' : K ^ 2 ≤ A ^ 2 * W := by
        calc
          _ = (M ^ 2 * W) * (A ^ 2 * W) := by dsimp only [K]; ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hM'
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 256 * ((A ^ 2 * W) * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hD₀.le) (by norm_num)
        _ = _ := by ring
    _ = _ := by
      have hExp : (Real.exp (Lcurv * Jcurv)) ^ 2 = Real.exp (2 * Lcurv * Jcurv) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      congr 1
      dsimp only [A, W]
      rw [mul_pow, mul_pow, hExp]
      ring



/-- The sharp squared-mass estimate applies to each actual Duhamel
adjoint test in the original cylindrical integration domain. -/
theorem exists_norm_sq_closed_derivativeDuhamel_test_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernel S.bracket T B p → IsCovHeatKernelCurv S S.bracket T B q →
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ (k : Fin 2) {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N : ℝ}, 0 < M → 0 < N → ∀ t ∈ Icc 0 T,
        ∀ (x : Torus2) (u : OneFormVal 𝔤),
        let K (r : ℝ) (y : Torus2) := derivativeDuhamelCurvatureKernel S B p q k ρ χ ε M N r y t x
        ∃ a : cylindricalIntervalClosure (OneFormVal 𝔤),
          (a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K z.1 z.2).adjoint u) ∧
          ‖a‖ ^ 2 ≤ ‖u‖ ^ 2 * (C * Real.exp (2 * L * J) * (1 + L * W) ^ 2 / max M N ^ 2) := by
  obtain ⟨C, hC, hMass⟩ := exists_lintegral_sq_derivativeDuhamelCurvatureKernel_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT p q hp hq L J W k ρ χ hρ hSmooth hχ hSupp ε M N hM hN t ht x u K
  obtain ⟨a, ha⟩ := hI.exists_closed_derivativeDuhamel_test hκ hT hp hq hρ hSmooth
    hχ hSupp k ε hM hN ht x u
  refine ⟨a, ha, ?_⟩
  exact norm_sq_closed_test_le K t u a ha (by positivity)
    (hMass S hI hκ hT hp hq k hρ hχ hSupp ε hM hN t ht x)

end YangMillsGlobal
