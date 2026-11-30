/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Heat.CovariantRegularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ForcedCurvatureEnergy
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Ring

/-! # Time-weighted spatial energy of the smooth curvature gradient -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem isClassicalSolOn_covariantGradient_curvature01_Icc
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T)
      (fun r => covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)) := by
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hF : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => F z.1 (torusProj z.2)) (Icc 0 T ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) (by simpa using hB.1) 0 1
  refine ⟨?_, fun t ht x => ?_⟩
  · apply (contDiffOn_piLp 2).mpr
    intro j
    exact contDiffOn_covD_torusLift S.bracket hT (m := (⊤ : ℕ∞)) (u := F)
      hB.1 (by simpa using hF) j
  · have ht' : t ∈ Ioo 0 T := by simpa only [interior_Icc] using ht
    have ha : 0 < t / 2 := half_pos ht'.1
    have hsub : Icc (t / 2) T ⊆ Icc 0 T := Icc_subset_Icc_left ha.le
    have hFheat : IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc (t / 2) T) F :=
      ⟨hF.mono (prod_mono_left hsub), fun r hr => hB.hasDerivAt_curvature (interior_mono hsub hr)⟩
    have hBpos : IsYMFlowOn S (Ioc 0 T) B :=
      ⟨hB.1.mono (prod_mono_left Ioc_subset_Icc_self),
        fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
    have hact (X Y v : 𝔤) : S.bracket (S.bracket X Y) v =
        S.bracket X (S.bracket Y v) - S.bracket Y (S.bracket X v) := by
      exact eq_sub_iff_add_eq.mpr (S.bracket_leibniz X Y v).symm
    have hGrad := isClassicalSolOn_covariantGradient_of_isYMFlowOn S S.bracket hact
      ha ((half_lt_self ht'.1).trans ht'.2) le_rfl hBpos hFheat
    exact hGrad.2 t (by rw [interior_Icc]; exact ⟨half_lt_self ht'.1, ht'.2⟩) x

private theorem continuous_curvatureGradient_reaction_slab
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    let U (r : ℝ) := covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)
    let G (r : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B r) y (U r y)
    Continuous (fun z : Icc (0 : ℝ) T × Torus2 => G z.1 z.2) := by
  intro U G
  have hU : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) U :=
    isClassicalSolOn_covariantGradient_curvature01_Icc S hT hB
  have hUc := continuous_torusLift_slab (f := U) hU.1.continuousOn
  let I := Icc (0 : ℝ) T
  let : NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hF : Continuous (fun z : I × Torus2 => curvature S (B z.1) z.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j)
      (contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) (by simpa using hB.1) i j).continuousOn
  have hGc := ((curvatureHeatAction S.bracket).continuous.comp hF).clm_apply hUc
  exact (hGc.const_smul (2 : ℝ)).congr fun z => by
    simp only [G, curvatureHeatPotential, Pi.smul_apply, smul_apply, Function.comp_apply]

/-- The curvature reaction can be treated as a forcing term in the
time-weighted gradient energy inequality. -/
private theorem sqrt_time_mul_integral_norm_curvatureGradient_le_reaction
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    let U (r : ℝ) := covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)
    let G (r : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B r) y (U r y)
    Real.sqrt (T * (∫ y, ‖U T y‖ ^ 2)) ≤
      Real.sqrt (∫ r in 0..T, ∫ y, ‖U r y‖ ^ 2) +
        ∫ r in 0..T, Real.sqrt r * Real.sqrt (∫ y, ‖G r y‖ ^ 2) := by
  intro U G
  have hU : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) U :=
    isClassicalSolOn_covariantGradient_curvature01_Icc S hT hB
  have hGc : Continuous (fun z : Icc (0 : ℝ) T × Torus2 => G z.1 z.2) :=
    continuous_curvatureGradient_reaction_slab S hT hB
  let R0 : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 := fun _ _ => 0
  have hUforced : IsClassicalSolOn
      (fun r f y => covLapOneForm S.bracket (B r) f y + R0 r y (f y) + G r y)
      (Icc 0 T) U := by
    refine ⟨hU.1, fun t ht x => ?_⟩
    simpa only [R0, zero_apply, add_zero, G, curvatureHeatPotential_apply,
      covLapCurv] using hU.2 t ht x
  have hK : ContDiffOn ℝ 2 (fun _ : ℝ × (Fin 2 → ℝ) => (1 : ℝ)) (Icc 0 T ×ˢ univ) :=
    contDiffOn_const
  have hKd (r : ℝ) (_ : r ∈ Ioo 0 T) (y : Torus2) :
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-flatLap (fun _ : Torus2 => (1 : ℝ)) y) r := by
    simpa [flatLap, torusPartial] using hasDerivAt_const r (1 : ℝ)
  have h := sqrt_integral_timeWeighted_oneForm_forced_energy_le (B := B) (u := U)
    (G := G) (R := R0) (K := fun _ _ => 1) S.bracket S.inner_bracket_left hT
    (hB.1.of_le (by simp)) continuous_const hGc hUforced hK hKd
    (fun _ _ _ => zero_le_one) (right_mem_Icc.mpr hT.le)
  simp only [sub_zero, one_mul, R0, norm_zero, ciSup_const, intervalIntegral.integral_zero,
    Real.exp_zero] at h
  refine (Real.sqrt_le_sqrt (le_add_of_nonneg_right ?_)).trans h
  apply mul_nonneg (by norm_num)
  exact intervalIntegral.integral_nonneg hT.le fun r hr =>
    mul_nonneg hr.1 (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem continuousOn_curvatureGradient_torusIntegral {T : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun z : Icc (0 : ℝ) T × Torus2 => f z.1 z.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc (0 : ℝ) T => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (t : Icc (0 : ℝ) T) x => f t x)
    hf isCompact_univ

private theorem continuous_torus_slice_of_subtype {F : Type*} [TopologicalSpace F] {T : ℝ}
    {f : ℝ → Torus2 → F} (hf : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => f p.1 p.2))
    (r : ℝ) (hr : r ∈ Icc 0 T) : Continuous (f r) := by
  let row (y : Torus2) := ((⟨r, hr⟩ : Icc (0 : ℝ) T), y)
  have hRow : Continuous row := continuous_const.prodMk continuous_id
  exact hf.comp hRow

private theorem intervalIntegral_mul_le_sqrt_sq {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hf₀ : ∀ r ∈ Icc 0 T, 0 ≤ f r) (hg₀ : ∀ r ∈ Icc 0 T, 0 ≤ g r) :
    (∫ r in 0..T, f r * g r) ≤
      Real.sqrt (∫ r in 0..T, f r ^ 2) * Real.sqrt (∫ r in 0..T, g r ^ 2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  have haef : 0 ≤ᵐ[μ] f := ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
    hf₀ r (Ioc_subset_Icc_self hr)
  have haeg : 0 ≤ᵐ[μ] g := ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
    hg₀ r (Ioc_subset_Icc_self hr)
  have hMem (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 T)) : MemLp w 2 μ :=
    (memLp_two_iff_integrable_sq ((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)).2 ((hw.pow 2).intervalIntegrable_of_Icc hT).1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two haef haeg
    (by simpa using hMem f hf) (by simpa using hMem g hg)
  simpa only [μ, intervalIntegral.integral_of_le hT, Real.sqrt_eq_rpow, Real.rpow_two] using h

private theorem sqrt_integral_norm_sq_le_of_norm_bound {F : Type*} [NormedAddCommGroup F]
    {u G : Torus2 → F} (hu : Continuous u) (hG : Continuous G) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖G y‖ ≤ c * ‖u y‖) :
    Real.sqrt (∫ y, ‖G y‖ ^ 2) ≤ c * Real.sqrt (∫ y, ‖u y‖ ^ 2) := calc
  _ ≤ Real.sqrt (∫ y, c ^ 2 * ‖u y‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    apply integral_mono
    · exact (hG.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact ((hu.norm.pow 2).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
    · intro y
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h y) 2
  _ = _ := by rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- The terminal (L^2) curvature-gradient norm times (sqrt{T}) is
controlled by the accumulated gradient energy and the time-weighted
curvature supremum on the same smooth Yang–Mills slab. -/
theorem sqrt_time_mul_curvatureGradient_energy_le (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    let U (r : ℝ) := covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)
    let M (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
    let E (r : ℝ) := ∫ y, ‖U r y‖ ^ 2
    Real.sqrt (T * E T) ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ * Real.sqrt (∫ r in 0..T, r * M r ^ 2)) *
        Real.sqrt (∫ r in 0..T, E r) := by
  intro U M E
  let G (r : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B r) y (U r y)
  let C := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (norm_nonneg _)
  have hU : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc 0 T) U :=
    isClassicalSolOn_covariantGradient_curvature01_Icc S hT hB
  have hUc := continuous_torusLift_slab (f := U) hU.1.continuousOn
  have hGc : Continuous (fun z : Icc (0 : ℝ) T × Torus2 => G z.1 z.2) :=
    continuous_curvatureGradient_reaction_slab S hT hB
  have hMc : ContinuousOn M (Icc 0 T) := (continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB).1
  have hEc : ContinuousOn E (Icc 0 T) :=
    continuousOn_curvatureGradient_torusIntegral (hUc.norm.pow 2)
  have hM (r : ℝ) (hr : r ∈ Icc 0 T) (y : Torus2) : ‖curvature S (B r) y 0 1‖ ≤ M r :=
    (curvatureJet_norm_le_iSup_of_isYMFlowOn S hT hB).1 r hr y
  have hM₀ (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ M r := (norm_nonneg _).trans (hM r hr 0)
  have hE₀ (r : ℝ) : 0 ≤ E r := integral_nonneg fun _ => sq_nonneg _
  have hG (r : ℝ) (hr : r ∈ Icc 0 T) : Real.sqrt (∫ y, ‖G r y‖ ^ 2) ≤
      C * M r * Real.sqrt (E r) := by
    have hGn (y : Torus2) : ‖G r y‖ ≤ C * M r * ‖U r y‖ := calc
      _ ≤ ‖curvatureHeatPotential S S.bracket (B r) y‖ * ‖U r y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((norm_curvatureHeatPotential_bracket_le S (B r) y).trans
          (mul_le_mul_of_nonneg_left (hM r hr y) hC)) (norm_nonneg _)
    have hGs : Continuous (G r) := continuous_torus_slice_of_subtype (f := G) hGc r hr
    have hUs : Continuous (U r) := continuous_torus_slice_of_subtype (f := U) hUc r hr
    exact sqrt_integral_norm_sq_le_of_norm_bound hUs hGs (mul_nonneg hC (hM₀ r hr)) hGn
  let f (r : ℝ) := Real.sqrt r * M r
  let g (r : ℝ) := Real.sqrt (E r)
  have hf : ContinuousOn f (Icc 0 T) := Real.continuous_sqrt.continuousOn.mul hMc
  have hg : ContinuousOn g (Icc 0 T) := Real.continuous_sqrt.comp_continuousOn hEc
  have hCS := intervalIntegral_mul_le_sqrt_sq hT.le hf hg
    (fun r hr => mul_nonneg (Real.sqrt_nonneg r) (hM₀ r hr)) (fun r _ => Real.sqrt_nonneg (E r))
  have hfSq : (∫ r in 0..T, f r ^ 2) = ∫ r in 0..T, r * M r ^ 2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT.le] at hr
    simp only [f, mul_pow, Real.sq_sqrt hr.1]
  have hgSq : (∫ r in 0..T, g r ^ 2) = ∫ r in 0..T, E r :=
    intervalIntegral.integral_congr fun r _ => Real.sq_sqrt (hE₀ r)
  rw [hfSq, hgSq] at hCS
  have hIntegral : (∫ r in 0..T, Real.sqrt r * Real.sqrt (∫ y, ‖G r y‖ ^ 2)) ≤
      C * (∫ r in 0..T, f r * g r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le
    · have hInner := continuousOn_curvatureGradient_torusIntegral
        (f := fun r y => ‖G r y‖ ^ 2) (hGc.norm.pow 2)
      exact (Real.continuous_sqrt.continuousOn.mul
        (Real.continuous_sqrt.comp_continuousOn hInner)).intervalIntegrable_of_Icc hT.le
    · exact (continuousOn_const.mul (hf.mul hg)).intervalIntegrable_of_Icc hT.le
    · intro r hr
      calc
        _ ≤ Real.sqrt r * (C * M r * Real.sqrt (E r)) :=
          mul_le_mul_of_nonneg_left (hG r hr) (Real.sqrt_nonneg r)
        _ = _ := by dsimp [f, g]; ring
  calc
    _ ≤ Real.sqrt (∫ r in 0..T, E r) +
        (∫ r in 0..T, Real.sqrt r * Real.sqrt (∫ y, ‖G r y‖ ^ 2)) :=
      sqrt_time_mul_integral_norm_curvatureGradient_le_reaction S hT hB
    _ ≤ Real.sqrt (∫ r in 0..T, E r) + C *
        (Real.sqrt (∫ r in 0..T, r * M r ^ 2) * Real.sqrt (∫ r in 0..T, E r)) :=
      add_le_add le_rfl (hIntegral.trans (mul_le_mul_of_nonneg_left hCS hC))
    _ = _ := by dsimp [C]; ring

/-- The zeroth frozen curvature norm contains the time-weighted squared
spatial supremum used in the gradient estimate. -/
theorem sqrt_integral_time_mul_curvatureSup_sq_le_curvNorm (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    Real.sqrt (∫ r in 0..T, r * (⨆ y : Torus2, ‖curvature S (B r) y 0 1‖) ^ 2) ≤
      (curvNorm S B (fun r => curvature S (B r)) 0 T 0).toReal := by
  let M (r : ℝ) := ⨆ y : Torus2, ‖curvature S (B r) y 0 1‖
  let P (r : ℝ) := weightedTwoFormSup S B (fun s => curvature S (B s)) [] (1 / 2) 0 r
  let J := ∫ r in 0..T, r * M r ^ 2
  have hJ : 0 ≤ J :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg hr.1 (sq_nonneg _)
  have hWord (r : ℝ) (y : Torus2) :
      twoFormDerivativeWord S B (fun s => curvature S (B s)) [] r y = curvature S (B r) y := rfl
  have hP (r : ℝ) : ENNReal.ofReal (Real.sqrt r * M r) ≤ P r := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg r)]
    simp only [P, weightedTwoFormSup, sub_zero, hWord, twoFormNorm_curvature_eq_norm,
      Real.sqrt_eq_rpow]
    exact mul_le_mul' le_rfl
      (ofReal_iSup_le_iSup_ofReal (fun y : Torus2 => ‖curvature S (B r) y 0 1‖))
  have hIntegral : ENNReal.ofReal J ≤ ∫⁻ r in Icc 0 T, P r ^ (2 : ℝ) := by
    refine (ofReal_intervalIntegral_le_lintegral hT.le
      (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))).trans ?_
    refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
    have hM₀ : 0 ≤ M r := Real.iSup_nonneg fun _ => norm_nonneg _
    have hEq : r * M r ^ 2 = (Real.sqrt r * M r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr.1]
    rw [hEq, ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg r) hM₀),
      show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    exact pow_le_pow_left' (hP r) 2
  have hLp : (∫⁻ r in Icc 0 T, P r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      curvNorm S B (fun r => curvature S (B r)) 0 T 0 := by
    simp only [curvNorm, Finset.sum_range_one, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
      zero_add, zero_div]
    exact le_self_add
  have hBound : ENNReal.ofReal (Real.sqrt J) ≤ curvNorm S B (fun r => curvature S (B r)) 0 T 0 := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) hJ (by norm_num)]
    exact (ENNReal.rpow_le_rpow hIntegral (by norm_num)).trans hLp
  exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top
    (curvNorm_ne_top_of_isYMFlowOn S hT hB)
    (curvNorm_mono_k S B (fun r => curvature S (B r)) 0 T (by decide : 0 ≤ 2)))).mp hBound

/-- The smooth background gradient estimate with the frozen curvature norm
as its loss. -/
theorem sqrt_time_mul_curvatureGradient_energy_le_curvNorm (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    let U (r : ℝ) := covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1)
    let E (r : ℝ) := ∫ y, ‖U r y‖ ^ 2
    Real.sqrt (T * E T) ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (curvNorm S B (fun r => curvature S (B r)) 0 T 0).toReal) *
        Real.sqrt (∫ r in 0..T, E r) := by
  intro U E
  refine (sqrt_time_mul_curvatureGradient_energy_le S hT hB).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sqrt_integral_time_mul_curvatureSup_sq_le_curvNorm S hT hB)
      (mul_nonneg (by norm_num) (norm_nonneg _)))) (Real.sqrt_nonneg _)

/-- The gradient loss on a shorter slab costs one more power in the
full-horizon Grönwall prefactor. -/
theorem gronwallPertLoss_two_mul_curvatureGradient_loss_le (S : YMHSetting n 𝔤 V)
    {C₀ T t : ℝ} (hT : 0 < T) (ht : t ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    (gronwallPertLoss S C₀ T B 2).toReal *
        (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (curvNorm S B (fun r => curvature S (B r)) 0 t 0).toReal) ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) * (gronwallPertLoss S C₀ T B 3).toReal := by
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 2
  let M := gronwallPertLoss S C₀ T B 2
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (norm_nonneg _)
  have hFfin : F ≠ ⊤ := curvNorm_ne_top_of_isYMFlowOn S hT hB
  have hF : (curvNorm S B (fun r => curvature S (B r)) 0 t 0).toReal ≤ F.toReal :=
    ENNReal.toReal_mono hFfin
      ((curvNorm_mono_interval S B (fun r => curvature S (B r)) le_rfl ht 0).trans
        (curvNorm_mono_k S B (fun r => curvature S (B r)) 0 T (by decide : 0 ≤ 2)))
  have hPow : M.toReal * (1 + F.toReal) = (gronwallPertLoss S C₀ T B 3).toReal := by
    have hAdd : (1 + F).toReal = 1 + F.toReal := by
      rw [ENNReal.toReal_add ENNReal.one_ne_top hFfin, ENNReal.toReal_one]
    rw [← hAdd, ← ENNReal.toReal_mul]
    congr 1
    change gronwallFactor C₀ (fun r => curvature S (B r)) 0 T * (1 + F) ^ 2 * (1 + F) =
      gronwallFactor C₀ (fun r => curvature S (B r)) 0 T * (1 + F) ^ (2 + 1)
    rw [pow_succ (1 + F) 2, mul_assoc]
  have hLoss : 1 + c * (curvNorm S B (fun r => curvature S (B r)) 0 t 0).toReal ≤
      (1 + c) * (1 + F.toReal) := calc
    _ ≤ 1 + c * F.toReal := add_le_add le_rfl (mul_le_mul_of_nonneg_left hF hc)
    _ ≤ _ := by nlinarith [ENNReal.toReal_nonneg (a := F)]
  calc
    _ ≤ M.toReal * ((1 + c) * (1 + F.toReal)) :=
      mul_le_mul_of_nonneg_left hLoss ENNReal.toReal_nonneg
    _ = (1 + c) * (M.toReal * (1 + F.toReal)) := by ring
    _ = _ := by rw [hPow]

end YangMillsGlobal

end
