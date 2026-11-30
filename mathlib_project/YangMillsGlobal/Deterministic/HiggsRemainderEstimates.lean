/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import YangMillsGlobal.Deterministic.ConnectionCorrection
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.SystemFlatTrace
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # The deterministic Higgs remainder and current replacement

Identify the remainder equation and its weak zero trace, and estimate the effect of replacing
the total Higgs by the large Higgs in the current (L7054–7057 and L7115–7135).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem tendsto_eLpNorm_sub_of_lpTrace {p r T : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    {u : ℝ → Torus2 → V} {u₀ : Torus2 → V}
    (hu : ∀ t ∈ Ioc 0 T, Continuous (u t)) (htrace : HasLpInitialTrace r T u u₀) :
    Tendsto (fun t => eLpNorm (u t - u₀) (ENNReal.ofReal p) volume)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
  let c := (volume (univ : Set Torus2)) ^
    (1 / (ENNReal.ofReal p).toReal - 1 / (ENNReal.ofReal r).toReal)
  have hc : c ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top _ _)
    rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (hp.le.trans hpr)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr)
  have hUpper : Tendsto (fun t => eLpNorm (u t - u₀) (ENNReal.ofReal r) volume * c)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    have hMul := ENNReal.tendsto_mul (Or.inr hc) (Or.inr ENNReal.zero_ne_top)
    simpa only [Function.comp_def, zero_mul] using
      hMul.comp (htrace.2.prodMk_nhds (tendsto_const_nhds (x := c)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpr)
    ((hu t ht).aestronglyMeasurable.sub htrace.1.aestronglyMeasurable)

private theorem weakTrace_of_lpTrace {r T : ℝ} (hr : 1 ≤ r)
    {u : ℝ → Torus2 → V} {u₀ : Torus2 → V} {U₀ : TestDual V}
    (hu : ∀ t ∈ Ioc 0 T, Continuous (u t)) (htrace : HasLpInitialTrace r T u u₀)
    (hrep : IsRepresentedBy U₀ u₀) : HasWeakInitialTrace T u U₀ := by
  intro φ
  have hc : Continuous (φ : Torus2 → ℝ) :=
    continuous_of_continuous_comp_torusProj
      (show ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) from φ.2).continuous
  obtain ⟨c, hcBound⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  let bound := max c 0
  have hi₀ := (htrace.1.mono_exponent (ENNReal.one_le_ofReal.mpr hr)).integrable le_rfl
  have hi (t : ℝ) (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => (φ : Torus2 → ℝ) x • u t x) volume :=
    (hc.smul (hu t ht)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiφ : Integrable (fun x => (φ : Torus2 → ℝ) x • u₀ x) volume :=
    hi₀.bdd_smul bound hc.aestronglyMeasurable
      (ae_of_all _ fun x => (hcBound ⟨x, mem_univ _, rfl⟩).trans (le_max_left c 0))
  have hsmall := tendsto_eLpNorm_sub_of_lpTrace zero_lt_one hr hu htrace
  have hreal : Tendsto (fun t => (eLpNorm (u t - u₀) 1 volume).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsmall
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hreal.const_mul bound)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hrep φ, ← integral_sub (hi t ht) hiφ]
  calc
    _ ≤ ∫ x, ‖(φ : Torus2 → ℝ) x • u t x - (φ : Torus2 → ℝ) x • u₀ x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, bound * ‖(u t - u₀) x‖ := by
      have hint := ((hu t ht).integrable_of_hasCompactSupport (.of_compactSpace _)).sub hi₀
      apply integral_mono ((hi t ht).sub hiφ).norm (hint.norm.const_mul bound)
      intro x
      simp only [Pi.sub_apply, ← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((hcBound ⟨x, mem_univ _, rfl⟩).trans (le_max_left c 0)) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul, toReal_eLpNorm, lpNorm_one_eq_integral_norm]
      exact (hu t ht).aestronglyMeasurable.sub hi₀.aestronglyMeasurable

/-- Internal (L7054–7057). Identify the expanded equation and weak zero trace of the remainder. -/
theorem higgsRemainder_isClassical_with_weakZeroTrace (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r)
    (hB : IsDeterministicBackground S κ T B₀ B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSplit : IsHiggsDataSplit r H₀ h₀ Hrough₀)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L)
    (hh : IsLargeHiggs S r T B C h₀ h) :
    let w := higgsRemainder H L h
    IsClassicalSolOn (fun t u x => covLap (higgsAct S) (B t) u x +
      higgsRemainderForce S (B t) (C t) (H t) (L t) (h t) (w t) x) (Ioc 0 T) w ∧
      HasWeakInitialTrace T w (0 : TestDual V) := by
  intro w
  obtain ⟨hT, hC, hH, _, hHTrace⟩ := hSol
  obtain ⟨hLClass, ⟨U, hU, hU₀, hUrep⟩, _⟩ := hL
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := (hH.1.sub hLClass.1).sub hh.1.1
  refine ⟨⟨hw, ?_⟩, ?_⟩
  · intro t ht x
    have ht' : t ∈ Ioc 0 T := interior_subset ht
    have hb := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hB.1.2.1.1.of_le (by simp)) ht'
    have hc := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hC.1.of_le (by simp)) ht'
    have hH₂ := contDiff_torus_slice_of_contDiffOn_lift (m := 2) (hH.1.of_le (by simp)) ht'
    have hL₂ := contDiff_torus_slice_of_contDiffOn_lift (m := 2) (hLClass.1.of_le (by simp)) ht'
    have hh₂ := contDiff_torus_slice_of_contDiffOn_lift (m := 2) (hh.1.1.of_le (by simp)) ht'
    have hReg : HasDerivAt (fun s => H s x - L s x)
        (regularHiggsVelocity S (B t) (C t) (H t) (L t) (H t - L t) x) t := by
      rw [regularHiggsVelocity_sub_eq S hb hc hH₂ hL₂ x]
      have hderiv := (hH.2 t ht x).sub (hLClass.2 t ht x)
      dsimp only at hderiv
      rw [deterministicHiggsOperator_sub_higgsCube_eq S hb hc hH₂ x] at hderiv
      rw [covLap_sub_of_contDiff (higgsAct S) hb hH₂ hL₂, Pi.sub_apply]
      convert hderiv using 1
      abel
    have hRem₂ : ContDiff ℝ 2 (w t ∘ torusProj) := (hH₂.sub hL₂).sub hh₂
    beta_reduce
    rw [← higgsRemainderVelocity_eq S hb hc (hL₂.of_le (by norm_num)) hRem₂ x]
    have hLap := congrFun (covLap_sub_of_contDiff (higgsAct S) (A := B t + C t)
      (u := H t - L t) (hb.add hc) (hH₂.sub hL₂) hh₂) x
    have hderiv := hReg.sub (hh.1.2 t ht x)
    change HasDerivAt (fun s => (H s x - L s x) - h s x) _ t
    convert hderiv using 1
    change higgsRemainderVelocity S (B t) (C t) (H t) (L t) (h t) (H t - L t - h t) x = _
    simp only [higgsRemainderVelocity, regularHiggsVelocity, deterministicHiggsOperator,
      hLap, Pi.sub_apply, map_sub]
    abel
  · have hcont {u : ℝ → Torus2 → V}
        (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
          (Ioc 0 T ×ˢ univ)) (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (u t) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_torus_slice_of_contDiffOn_lift hu ht).continuous
    have hhTrace := weakTrace_of_lpTrace hr (hcont hh.1.1) hh.2 hSplit.2.1
    intro φ
    have hn := (hU.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have hnReal : Tendsto (fun t => (negHolderNorm (-κ) (U t - U 0)).toReal)
        (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hn
    have hzero : Tendsto (fun t => (U t - U 0) φ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t =>
        negNormOrderConst * (negHolderNorm (-κ) (U t - U 0)).toReal * cNorm 6 φ) ?_ ?_
      · filter_upwards [hn.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤))]
          with t ht
        exact norm_apply_le_negHolderNorm_mul_cNorm hκ (by linarith) ht.ne φ
      · simpa only [mul_zero, zero_mul] using
          (hnReal.const_mul negNormOrderConst).mul_const (cNorm 6 φ)
    have hLTrace : Tendsto (fun t => ∫ x, (φ : Torus2 → ℝ) x • L t x)
        (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 (Hrough₀ φ)) := by
      rw [← hU₀]
      have hEval : Tendsto (fun t => (U t - U 0) φ + U 0 φ)
          (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 (U 0 φ)) := by
        simpa only [zero_add] using hzero.add (tendsto_const_nhds (x := U 0 φ))
      refine hEval.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using hUrep t ht φ
    have hlim := ((hHTrace φ).sub hLTrace).sub (hhTrace φ)
    have hlim₀ : H₀ φ - Hrough₀ φ - (H₀ - Hrough₀) φ = (0 : TestDual V) φ := by simp
    rw [hlim₀] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hc : Continuous (φ : Torus2 → ℝ) :=
      continuous_of_continuous_comp_torusProj
        (show ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) from φ.2).continuous
    have hi {u : Torus2 → V} (hu : Continuous u) :
        Integrable (fun x => (φ : Torus2 → ℝ) x • u x) volume :=
      (hc.smul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [w, higgsRemainder, regularHiggs, Pi.sub_apply, smul_sub]
    rw [← integral_sub (hi (hcont hH.1 t ht)) (hi (hcont hLClass.1 t ht))]
    exact (integral_sub ((hi (hcont hH.1 t ht)).sub (hi (hcont hLClass.1 t ht)))
      (hi (hcont hh.1.1 t ht))).symm

private theorem unweight_le {t a z c : ℝ} (ht : 0 < t) (hz : t ^ a * z ≤ c) :
    z ≤ c * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2 (by rwa [mul_comm])

private theorem background_divergence_bound (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem background_curvature_norm_finite (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 1 ≠ ⊤ := by
  let F := fun t => curvature S (B t)
  let Q := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t x 0 1‖ₑ
  have hQ : Q ≠ ⊤ := hB.2.1.ne
  have hF (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖F t x 0 1‖ ≤ Q.toReal * t ^ (-((1 + κ) / 2)) := by
    apply unweight_le ht.1
    refine (ENNReal.ofReal_le_iff_le_toReal hQ).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht
      (le_iSup (fun y => ENNReal.ofReal (t ^ ((1 + κ) / 2)) * ‖F t y 0 1‖ₑ) x))
  have hInt {a d : ℝ} (ha : -1 < a) (hd : 0 ≤ d) :
      (∫⁻ t in Ioc 0 T, ENNReal.ofReal (d * t ^ a)) ≠ ⊤ := by
    have hi : IntegrableOn (fun t : ℝ => d * t ^ a) (Ioc 0 T) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) ha).const_mul d).1
    exact ((hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht => mul_nonneg hd (Real.rpow_nonneg ht.1.le _))).1 hi.2).ne
  have hW (a t : ℝ) (ht : t ∈ Ioc 0 T) :
      weightedTwoFormSup S B F [] a 0 t ≤
        ENNReal.ofReal (Q.toReal * t ^ (a - (1 + κ) / 2)) := by
    simp only [weightedTwoFormSup, sub_zero, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    dsimp only [F]
    rw [twoFormNorm_twoFormDerivativeWord_curvature, covariantDerivativeWord]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (hF t ht x) (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ht.1]
    ring
  have hZero : curvNorm S B F 0 T 0 ≠ ⊤ := by
    rw [curvNorm_eq_Ioc]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, covariantDerivativeWords,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ENNReal.add_ne_top]
    constructor
    · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
        (hInt (a := -κ) (by linarith) (sq_nonneg Q.toReal)) ?_)
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      refine (ENNReal.rpow_le_rpow (hW (1 / 2) t ht) (by norm_num)).trans_eq ?_
      rw [show (1 : ℝ) / 2 - (1 + κ) / 2 = -κ / 2 by ring, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.1.le _)),
        mul_pow, ← Real.rpow_mul_natCast ht.1.le]
      norm_num
    · exact ne_top_of_le_ne_top
        (hInt (a := -((1 + κ) / 2)) (by linarith) (ENNReal.toReal_nonneg (a := Q)))
        (setLIntegral_mono' measurableSet_Ioc fun t ht => by simpa only [zero_sub] using hW 0 t ht)
  obtain ⟨D, _, hD⟩ := exists_curvNorm_curvature_succ_le S 0
  have hOneAdd : 1 + curvNorm S B F 0 T 0 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hZero⟩
  refine ne_top_of_le_ne_top ?_ (hD hT hT₁ hB.1.2.1)
  simpa only [Nat.zero_add, pow_one] using
    (ENNReal.add_ne_top.2 ⟨hZero, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (b := 1 + curvNorm S B F 0 T 0) ENNReal.ofReal_ne_top hOneAdd) hZero⟩ :
      curvNorm S B F 0 T 0 +
        ENNReal.ofReal D * (1 + curvNorm S B F 0 T 0) * curvNorm S B F 0 T 0 ≠ ⊤)

private theorem roughHiggs_pointwise_bounds (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B)
    {L : ℝ → Torus2 → V} {L₀ : TestDual V}
    (hL : IsCovHeatPropagation (higgsAct S) κ T B L₀ L) :
    let R := covHolderNorm (higgsAct S) κ (-κ) T B L₀
    R ≠ ⊤ → ∀ t ∈ Ioc 0 T, ∀ x,
      ‖L t x‖ ≤ R.toReal * t ^ (-(κ / 2)) ∧
      ∀ j : Fin 2, ‖covD (higgsAct S) (B t) j (L t) x‖ ≤
        R.toReal * t ^ (-((1 + κ) / 2)) := by
  intro R hR
  let D := fun s i => covD (higgsAct S) (B s) i
  have hL₀ : L₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨U, hU, rfl, _⟩ := hL.2.1
    exact hU.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨_, _, huniq⟩ := exists_isCovHeatPropagation_with_estimate_of_roughEvolution S
    hκ hκ' hT hB.1.2.1 (background_divergence_bound S hB) hL₀
  have hNorm : covHolderNormOf D (-κ) T L ≤ R :=
    le_iInf fun u => le_iInf fun hu => (covHolderNormOf_congr_Ioc _ _ _ (huniq L u hL hu)).le
  intro t ht x
  have hWeight (a : ℝ) (ha : 0 ≤ a) : min (t ^ a) 1 = t ^ a :=
    min_eq_left (Real.rpow_le_one ht.1.le (ht.2.trans hT₁) ha)
  refine ⟨unweight_le ht.1 ((ENNReal.ofReal_le_iff_le_toReal hR).mp ?_), fun j =>
    unweight_le ht.1 ((ENNReal.ofReal_le_iff_le_toReal hR).mp ?_)⟩
  · have h : ENNReal.ofReal (min (t ^ (-(-κ) / 2)) 1) * (⨆ y : Torus2, ‖L t y‖ₑ) ≤
        covHolderNormOf D (-κ) T L :=
      (le_iSup_of_le t (by rw [iSup_pos ht])).trans (le_max_left _ _)
    apply le_trans _ hNorm
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine (mul_le_mul' le_rfl (le_iSup (fun y => ‖L t y‖ₑ) x)).trans ?_
    simpa only [neg_neg, hWeight (κ / 2) (by positivity)] using h
  · have h : ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) *
        (∑ j : Fin 2, ⨆ y : Torus2, ‖D t j (L t) y‖ₑ) ≤ covHolderNormOf D (-κ) T L :=
      (le_iSup_of_le t (by rw [iSup_pos ht])).trans (le_max_right _ _)
    apply le_trans _ hNorm
    rw [neg_neg, add_comm κ 1, hWeight _ (by positivity)] at h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine (mul_le_mul' le_rfl ?_).trans h
    exact (le_iSup (fun y => ‖D t j (L t) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun i => ⨆ y : Torus2, ‖D t i (L t) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem continuousOn_covD_positive_lift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) (j : Fin 2) :
    ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => covD act (B q.1) j (u q.1) (torusProj q.2))
      (Ioc 0 T ×ˢ univ) := by
  intro q hq
  have ht : q.1 ∈ Ioc 0 T := hq.1
  have hl : q.1 / 2 < q.1 := half_lt_self ht.1
  have hs : Icc (q.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ hz => ⟨(half_pos ht.1).trans_le hz.1, hz.2⟩) Subset.rfl
  have hf := (contDiffOn_covD_torusLift act (hl.trans_le ht.2) (m := 0) (B := B) (u := u)
    (contDiffOn_zero.mpr (hB.mono hs)) (by simpa using hu.mono hs) j).continuousOn
  apply (hf q ⟨⟨hl.le, ht.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
    (Ici_mem_nhds hl)), self_mem_nhdsWithin] with z hz hz'
  exact ⟨⟨hz, hz'.1.2⟩, mem_univ _⟩

private theorem enorm_le_mixed_top {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    {f : ℝ → Torus2 → E} (hf : Continuous (fun q : Ioc 0 T × Torus2 => f q.1 q.2))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖f t x‖ₑ ≤ eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) := by
  let N := eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T))
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) (y : Torus2) : ‖f s y‖ₑ ≤ eLpNorm (f s) ⊤ volume := by
    let c := eLpNorm (f s) ⊤ volume
    have hn : Continuous (fun z => ‖f s z‖ₑ) :=
      continuous_enorm.comp (hf.comp ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk
        continuous_id))
    have hae : (fun z => min ‖f s z‖ₑ c) =ᵐ[volume] (fun z => ‖f s z‖ₑ) :=
      (ae_le_eLpNormEssSup (f := f s)).mono fun _ hz =>
        min_eq_left (hz.trans eLpNormEssSup_le_eLpNorm_top)
    exact min_eq_left_iff.mp (congrFun
      ((Continuous.ae_eq_iff_eq volume (hn.min continuous_const) hn).mp hae) y)
  have hc : ContinuousOn (fun s => ‖f s x‖ₑ) (Ioc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_enorm.comp (hf.comp (continuous_id.prodMk continuous_const)))
  have hae : (fun s => min ‖f s x‖ₑ N) =ᵐ[volume.restrict (Ioc 0 T)] (fun s => ‖f s x‖ₑ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_le_eLpNormEssSup (f := fun s => eLpNorm (f s) ⊤ volume)] with s hs h
    rw [enorm_eq_self] at h
    exact min_eq_left ((hspace s hs x).trans (h.trans eLpNormEssSup_le_eLpNorm_top))
  have hd : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq hae (hc.inf continuousOn_const) hc hd ht)

private theorem eLpNorm_two_eq_of_memLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two, one_div]

private theorem largeHiggs_gradient_dissipation (S : YMHSetting n 𝔤 V) {r T : ℝ}
    (hr : 2 ≤ r) (hT : 0 < T) {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V} {h : ℝ → Torus2 → V} (hh : IsLargeHiggs S r T B C h₀ h)
    (hBC : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => (B + C) q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    let diss := fun s => ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2
    IntervalIntegrable diss volume 0 T ∧
      Real.sqrt (∫ s in 0..T, diss s) ≤ (eLpNorm h₀ 2 volume).toReal := by
  classical
  let u := Function.update h 0 h₀
  have hu_eq {t : ℝ} (ht : t ∈ Ioc 0 T) : u t = h t := Function.update_of_ne ht.1.ne' _ _
  have hu₀ : u 0 = h₀ := Function.update_self 0 h₀ h
  let A := B + C
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ) :=
    hh.1.1.congr fun q hq => congrFun (hu_eq hq.1) (torusProj q.2)
  have hu_cont (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (u t) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hu ht).continuous
  have h₀mem : MemLp h₀ 2 volume :=
    hh.2.1.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hr)
  have htrace : HasLpInitialTrace r T u h₀ := by
    refine ⟨hh.2.1, hh.2.2.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hu_eq ht]
  have hdiffN : Tendsto (fun t => lpNorm (u t - h₀) 2 volume) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    have hlim := tendsto_eLpNorm_sub_of_lpTrace (by norm_num : (0 : ℝ) < 2) hr hu_cont htrace
    simpa only [Function.comp_def, ENNReal.ofReal_ofNat, ENNReal.toReal_zero, toReal_eLpNorm] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  have hlimN : Tendsto (fun t => lpNorm (u t) 2 volume) (𝓝[Ioc 0 T] (0 : ℝ))
      (𝓝 (lpNorm h₀ 2 volume)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdiffN
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htMem : MemLp (u t) 2 volume :=
      (hu_cont t ht).memLp_of_hasCompactSupport (.of_compactSpace _)
    have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := u t) h₀mem (by norm_num)
    have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub (f := h₀) htMem (by norm_num)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [h₁, h₂]
  let F := fun t => ∫ x, ‖u t x‖ ^ 2
  have hF_eq (t : ℝ) (ht : t ∈ Icc 0 T) : F t = lpNorm (u t) 2 volume ^ 2 := by
    have hMem : MemLp (u t) 2 volume := by
      rcases ht.1.eq_or_lt with rfl | ht₀
      · rwa [hu₀]
      · exact (hu_cont t ⟨ht₀, ht.2⟩).memLp_of_hasCompactSupport (.of_compactSpace _)
    rw [← toReal_eLpNorm, eLpNorm_two_eq_of_memLp hMem,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hF : ContinuousOn F (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht₀
    · have hF_lim : Tendsto F (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 (F 0)) := by
        rw [hF_eq 0 ht, hu₀]
        refine (hlimN.pow 2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hF_eq s (Ioc_subset_Icc_self hs)).symm
      change Tendsto F (𝓝[Icc 0 T] (0 : ℝ)) (𝓝 (F 0))
      rw [show Icc (0 : ℝ) T = Ioc 0 T ∪ {0} by
        ext s
        simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsT⟩
          exact hs.eq_or_lt.elim (fun e => Or.inr e.symm) (fun h => Or.inl ⟨h, hsT⟩)
        · rintro (⟨hs, hsT⟩ | rfl)
          exacts [⟨hs.le, hsT⟩, ht]]
      rw [nhdsWithin_union, nhdsWithin_singleton]
      exact tendsto_sup.mpr ⟨hF_lim, tendsto_pure_nhds F 0⟩
    · have hPos : ContinuousOn F (Ioc 0 T) := continuousOn_torus_integral
        (f := fun s x => ‖u s x‖ ^ 2) ((continuous_torusLift_slab hu.continuousOn).norm.pow 2)
      apply (hPos t ⟨ht₀, ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀), self_mem_nhdsWithin] with s hs hs'
      exact ⟨hs, hs'.2⟩
  let G := fun s => ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (A s) j (u s) x‖ ^ 2
  have hG : ContinuousOn G (Ioc 0 T) := by
    apply continuousOn_torus_integral
    refine continuous_finsetSum _ fun j _ => ?_
    have hj := continuous_torusLift_slab (f := fun s => covD (higgsAct S) (A s) j (u s))
      (continuousOn_covD_positive_lift (higgsAct S) hBC.continuousOn (hu.of_le (by simp)) j)
    exact hj.norm.pow 2
  let d := fun s x => -backgroundCovDivergence S (B s) (C s) x
  have hEq (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Torus2) : HasDerivAt (fun s => u s x)
      (covLap (higgsAct S) (A t) (u t) x + S.ρStar (d t x) (u t x) - ‖u t x‖ ^ 2 • u t x) t := by
    have ht' := Ioo_subset_Ioc_self ht
    rw [hu_eq ht']
    have hDer := hh.1.2 t (by rwa [interior_Ioc]) x
    beta_reduce at hDer
    simp only [deterministicHiggsOperator, higgsCube, d, map_neg, neg_apply,
      ← sub_eq_add_neg] at hDer ⊢
    apply hDer.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrFun (hu_eq (Ioo_subset_Ioc_self hs)) x
  have hSub : Ioo 0 T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Ioc_self Subset.rfl
  have hGi := higgsDetLarge_intervalIntegrable_dissipation_two S hT.le (hBC.mono hSub)
    (hu.mono hSub) hEq hF hG T ⟨hT.le, le_rfl⟩
  have hGb := higgsDetLarge_integral_gradient_sq_le S hT.le (hBC.mono hSub)
    (hu.mono hSub) hEq hF hG T ⟨hT.le, le_rfl⟩
  change (∫ s in 0..T, G s) ≤ 1 / 2 * F 0 at hGb
  have hGa : G =ᵐ[volume.restrict (Ioc 0 T)]
      (fun s => ∫ x, ∑ j : Fin 2, ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [G, A, Pi.add_apply, hu_eq hs]
  intro diss
  change G =ᵐ[volume.restrict (Ioc 0 T)] diss at hGa
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hGi ⊢
  refine ⟨hGi.congr hGa, ?_⟩
  rw [intervalIntegral.integral_of_le hT.le, ← integral_congr_ae hGa,
    ← intervalIntegral.integral_of_le hT.le]
  rw [hF_eq 0 ⟨le_rfl, hT.le⟩, hu₀] at hGb
  rw [toReal_eLpNorm, ← abs_of_nonneg (lpNorm_nonneg (f := h₀) (p := 2) (μ := volume)),
    ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  linarith only [hGb, sq_nonneg (lpNorm h₀ 2 volume)]

private theorem continuous_higgsCurrent (S : YMHSetting n 𝔤 V) {T : ℝ}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hA : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => u q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ)) :
    Continuous (fun q : Ioc 0 T × Torus2 => deterministicHiggsCurrent S (A q.1) (u q.1) q.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun j =>
    ((((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap.continuous.comp
      (continuous_torusLift_slab hu.continuousOn)).clm_apply
        (continuous_torusLift_slab (f := fun s => covD (higgsAct S) (A s) j (u s))
          (continuousOn_covD_positive_lift (higgsAct S) hA hu j))))

private theorem mixedCurrentNorm_le_add_of_integral_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T q : ℝ} (hT : 0 < T) {J Jh : ℝ → Torus2 → E}
    (hJ : Continuous (fun z : Ioc 0 T × Torus2 => J z.1 z.2))
    (hJh : Continuous (fun z : Ioc 0 T × Torus2 => Jh z.1 z.2)) :
    let N (p : ℝ≥0∞) (a : ℝ) (v : ℝ → Torus2 → E) :=
      eLpNorm (fun t => eLpNorm (fun x => t ^ a • v t x) 2 volume) p
        (volume.restrict (Ioc 0 T))
    let errorSize (s : ℝ) := Real.sqrt (∫ x, ‖J s x - Jh s x‖ ^ 2)
    IntervalIntegrable errorSize volume 0 T →
    IntervalIntegrable (fun s => s * errorSize s ^ 2) volume 0 T →
    (∫ s in 0..T, errorSize s) ≤ q → Real.sqrt (∫ s in 0..T, s * errorSize s ^ 2) ≤ q →
    ∀ (p : ℝ≥0∞) (a : ℝ), (p = 1 ∧ a = 0) ∨ (p = 2 ∧ a = 1 / 2) →
      N p a J ≤ N p a Jh + ENNReal.ofReal q := by
  intro N errorSize hE₁ hE₂ hq₁ hq₂ p a hpa
  let μ := volume.restrict (Ioc 0 T)
  let n (v : ℝ → Torus2 → E) (s : ℝ) := eLpNorm (fun x => s ^ a • v s x) 2 volume
  let g (s : ℝ) := s ^ a * errorSize s
  have hSlice {v : ℝ → Torus2 → E}
      (hv : Continuous (fun z : Ioc 0 T × Torus2 => v z.1 z.2))
      (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (v s) :=
    hv.comp ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
  have hn {v : ℝ → Torus2 → E}
      (hv : Continuous (fun z : Ioc 0 T × Torus2 => v z.1 z.2)) :
      ContinuousOn (n v) (Ioc 0 T) := by
    have hJoint : Continuous (fun z : Ioc 0 T × Torus2 => (z.1 : ℝ) ^ a • v z.1 z.2) :=
      ((continuous_subtype_val.comp continuous_fst).rpow_const
        (fun z => Or.inl z.1.2.1.ne')).smul hv
    have hReal := continuousOn_torus_integral
      (f := fun s x => ‖s ^ a • v s x‖ ^ 2) (hJoint.norm.pow 2)
    refine (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn hReal)).congr ?_
    intro s hs
    exact eLpNorm_two_eq_of_memLp
      (((hSlice hv s hs).const_smul (s ^ a)).memLp_of_hasCompactSupport (.of_compactSpace _))
  have hE_nonneg (s : ℝ) : 0 ≤ errorSize s := Real.sqrt_nonneg _
  have hg_nonneg (s : ℝ) (hs : s ∈ Ioc 0 T) : 0 ≤ g s :=
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (hE_nonneg _)
  have hPoint (s : ℝ) (hs : s ∈ Ioc 0 T) : n J s ≤ n Jh s + ENNReal.ofReal (g s) := by
    have hDiff : MemLp (J s - Jh s) 2 volume :=
      ((hSlice hJ s hs).sub (hSlice hJh s hs)).memLp_of_hasCompactSupport (.of_compactSpace _)
    have hEq : eLpNorm (fun x => s ^ a • (J s x - Jh s x)) 2 volume = ENNReal.ofReal (g s) := by
      change eLpNorm (s ^ a • (J s - Jh s)) 2 volume = _
      rw [eLpNorm_const_smul, eLpNorm_two_eq_of_memLp hDiff, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), ← ENNReal.ofReal_mul
          (Real.rpow_nonneg hs.1.le _)]
      rfl
    rw [← hEq]
    have hsum : (fun x => s ^ a • J s x) =
        (fun x => s ^ a • Jh s x) + fun x => s ^ a • (J s x - Jh s x) := by
      funext x
      simp only [Pi.add_apply, smul_sub]
      abel
    change eLpNorm (fun x => s ^ a • J s x) 2 volume ≤ _
    rw [hsum]
    exact eLpNorm_add_le (by norm_num)
  have hpa' : 1 ≤ p := hpa.elim (fun h => h.1.ge) (fun h => h.1 ▸ (by norm_num))
  have hN : N p a J ≤ N p a Jh + eLpNorm g p μ := by
    change eLpNorm (n J) p μ ≤ eLpNorm (n Jh) p μ + _
    have hmono : eLpNorm (n J) p μ ≤ eLpNorm (n Jh + ENNReal.ofReal ∘ g) p μ := by
      apply eLpNorm_mono_enorm_ae ((hn hJ).aestronglyMeasurable measurableSet_Ioc)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [enorm_eq_self, Pi.add_apply, Function.comp_apply] using hPoint s hs
    exact hmono.trans ((eLpNorm_add_le hpa').trans_eq (by
      rw [eLpNorm_ofReal g ((ae_restrict_mem measurableSet_Ioc).mono hg_nonneg)]))
  apply hN.trans (add_le_add le_rfl ?_)
  rcases hpa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hEq : g = errorSize := by ext s; simp [g]
    rw [hEq]
    have hMem := memLp_one_iff_integrable.mpr hE₁.1
    rw [hMem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, Real.rpow_one, inv_one, Real.norm_of_nonneg (hE_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [intervalIntegral.integral_of_le hT.le, μ] using hq₁)
  · have hg_sq (s : ℝ) (hs : s ∈ Ioc 0 T) : g s ^ 2 = s * errorSize s ^ 2 := by
      simp only [g, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hs.1.le]
    have hg_int : Integrable (fun s => g s ^ 2) μ :=
      hE₂.1.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hg_sq s hs).symm)
    have hg_meas : AEStronglyMeasurable g μ :=
      ((continuousOn_id.rpow_const (fun s (hs : s ∈ Ioc 0 T) => Or.inl hs.1.ne')).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_torus_integral
          (f := fun s x => ‖J s x - Jh s x‖ ^ 2) ((hJ.sub hJh).norm.pow 2)))).aestronglyMeasurable
        measurableSet_Ioc
    rw [eLpNorm_two_eq_of_memLp ((memLp_two_iff_integrable_sq hg_meas).mpr hg_int)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hg_sq)]
    exact ENNReal.ofReal_le_ofReal (by simpa [intervalIntegral.integral_of_le hT.le, μ] using hq₂)

omit [FiniteDimensional ℝ 𝔤] in
private theorem enorm_le_continuity_value
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hu : Continuous (fun q : Ioc 0 T × Torus2 => u q.1 q.2))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ENNReal.ofReal (t ^ (a / 2) * ‖u t x‖) ≤ deterministicContinuityNorm act B T a u := by
  have hw : Continuous (fun q : Ioc 0 T × Torus2 => (q.1 : ℝ) ^ (a / 2) • u q.1 q.2) :=
    ((continuous_subtype_val.comp continuous_fst).rpow_const
      (fun q => Or.inl q.1.2.1.ne')).smul hu
  have h := enorm_le_mixed_top hT (f := fun s y => s ^ (a / 2) • u s y) hw ht x
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
  refine h.trans ?_
  unfold deterministicContinuityNorm
  simpa only [Fin.isValue, Fin.val_zero, Nat.cast_zero, zero_add, weightedDerivativeMixedNorm,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    weightedWordMixedNorm, covariantDerivativeWords,
    covariantDerivativeWord] using
    (le_iSup (fun j : Fin 3 => weightedDerivativeMixedNorm act B T ⊤ ⊤
      (fun s => s ^ (((j : ℕ) + a) / 2)) u j) 0)

private theorem remainder_pointwise_bounds (S : YMHSetting n 𝔤 V) {T W : ℝ} (hT : 0 < T)
    (hW : 0 ≤ W) {B : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → V}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => w q.1 (torusProj q.2))
      (Ioc 0 T ×ˢ univ))
    (hBound : higgsRemainderNorm S T B w ≤ ENNReal.ofReal W) :
    ∀ t ∈ Ioc 0 T, ∀ x, ‖w t x‖ ≤ W ∧
      ∀ j : Fin 2, ‖covD (higgsAct S) (B t) j (w t) x‖ ≤ W * t ^ (-(1 / 2 : ℝ)) := by
  intro t ht x
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff hW).mp
    rw [ofReal_norm]
    have h := enorm_le_mixed_top hT (continuous_torusLift_slab hw.continuousOn) ht x
    have hNorm : weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
        (fun _ => 1) w 0 ≤ higgsRemainderNorm S T B w := le_self_add
    refine h.trans (le_trans ?_ hBound)
    simpa only [weightedDerivativeMixedNorm, weightedWordMixedNorm, covariantDerivativeWords,
      covariantDerivativeWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul] using hNorm
  · intro j
    let weight (s : ℝ) := s ^ (1 / 2 : ℝ)
    let D := fun s => covD (higgsAct S) (B s) j (w s)
    have hD := continuous_torusLift_slab (f := D)
      (continuousOn_covD_positive_lift (higgsAct S) hB hw j)
    have hWeighted : Continuous (fun q : Ioc 0 T × Torus2 => weight q.1 • D q.1 q.2) :=
      ((continuous_subtype_val.comp continuous_fst).rpow_const
        (fun q => Or.inl q.1.2.1.ne')).smul hD
    have hPoint := enorm_le_mixed_top hT (f := fun s y => weight s • D s y) hWeighted ht x
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at hPoint
    have hmem : [j] ∈ covariantDerivativeWords 1 := by
      fin_cases j <;> simp [covariantDerivativeWords]
    have hWord : weightedWordMixedNorm (higgsAct S) B T ⊤ ⊤ weight w [j] ≤
        weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ weight w 1 :=
      List.single_le_sum (fun _ _ => bot_le) _
        (List.mem_map_of_mem (f := weightedWordMixedNorm (higgsAct S) B T ⊤ ⊤ weight w) hmem)
    apply unweight_le ht.1
    apply (ENNReal.ofReal_le_ofReal_iff hW).mp
    exact hPoint.trans (hWord.trans ((le_add_self : _ ≤ higgsRemainderNorm S T B w).trans hBound))

/-- Internal (L7115–7135). Replace the total Higgs by the same large Higgs inside both current
norms. The displayed sum bounds the error in each norm separately. -/
theorem exists_higgsCurrent_replace_large_le (S : YMHSetting n 𝔤 V)
    {κ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 2 ≤ r) (hκr : 1 / r ≤ κ / 2)
    {Ksys : ℝ} (hKsys : 0 < Ksys) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsLargeHiggs S r T B C h₀ h → IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      ∀ W : ℝ, 0 ≤ W →
      let F := fun t => curvature S (B t)
      let A := eLpNorm h₀ (ENNReal.ofReal r) volume
      let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T κ H
      let J := fun t => deterministicHiggsCurrent S (B t + C t) (H t)
      let Jh := fun t => deterministicHiggsCurrent S (B t + C t) (h t)
      let err := ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1 ^ 2) *
        (ENNReal.ofReal (T ^ (-κ / 2)) * R + ENNReal.ofReal W) *
        (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
          ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R)
      R < ⊤ → ENNReal.ofReal (Real.sqrt T) * M ≤ 1 →
      P ≤ ENNReal.ofReal Ksys * (1 + curvNorm S B F 0 T 1) ^ 2 *
        (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * A + R) →
      higgsRemainderNorm S T B (higgsRemainder H L h) ≤ ENNReal.ofReal W →
      (∀ (p : ℝ≥0∞) (a : ℝ), (p = 1 ∧ a = 0) ∨ (p = 2 ∧ a = 1 / 2) →
        weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) J 0 ≤
          weightedDerivativeMixedNorm (oneFormAct S.bracket) B T p 2 (fun t => t ^ a) Jh 0 +
            err) := by
  classical
  obtain ⟨k, hk, hEstimate⟩ := exists_deterministicHiggsCurrent_sub_timeNorms_le S hκ hκ'
  let vol := (volume (univ : Set Torus2)) ^ (1 / 2 - 1 / r)
  let d := vol.toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hr₀ : 0 < r := by linarith
  have hVol : vol ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr)) (measure_ne_top _ _)
  let K := k * (d + 4 * Ksys)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro T hT hT₁ B₀ B C H L h H₀ Hrough₀ h₀ hB hSol hh hL W hW F A R M P J Jh err
    hR hM hP hRem
  let X := curvNorm S B F 0 T 1
  let w := higgsRemainder H L h
  have hX : X ≠ ⊤ := background_curvature_norm_finite S hκ' hT hT₁ hB
  have hA : A ≠ ⊤ := hh.2.1.eLpNorm_ne_top
  have hMfin : M ≠ ⊤ := by
    intro hTop
    rw [hTop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.2 hT))] at hM
    exact ENNReal.one_ne_top (top_le_iff.mp hM)
  have hMreal : Real.sqrt T * M.toReal ≤ 1 := by
    have hm := ENNReal.toReal_mono ENNReal.one_ne_top hM
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_one] at hm
  let U := T ^ (-κ / 2) * R.toReal + W
  let Vbound := T ^ (1 / 2 - 1 / r) * A.toReal + T ^ ((1 - κ) / 2) * R.toReal
  let Pbound := Ksys * (1 + X.toReal) ^ 2 * (T ^ (κ / 2 - 1 / r) * A.toReal + R.toReal)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hVbound : 0 ≤ Vbound := by dsimp [Vbound]; positivity
  have hPbound : 0 ≤ Pbound := by dsimp [Pbound]; positivity
  have hPfin : P ≠ ⊤ := by
    have hWeight : ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_one hT.le hT₁ (sub_nonneg.mpr hκr))
    have hBound := hP.trans (mul_le_mul' le_rfl
      (add_le_add (mul_le_mul' hWeight (le_refl A)) (le_refl R)))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hX⟩)))
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.one_ne_top hA, hR.ne⟩)) hBound
  have hP' : P ≤ ENNReal.ofReal Pbound := by
    have hBase : ENNReal.ofReal (1 + X.toReal) = 1 + X := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hX]
    dsimp only [Pbound]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hKsys.le,
      ENNReal.ofReal_pow (by positivity), hBase, ENNReal.ofReal_add (by positivity)
        ENNReal.toReal_nonneg, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
      ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hR.ne]
    exact hP
  have hP_real : P.toReal ≤ Pbound := by
    simpa only [ENNReal.toReal_ofReal hPbound] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hP'
  have hBs := hB.1.2.1.1
  have hCs := hSol.2.1.1
  have hHs := hSol.2.2.1.1
  have hLs := hL.1.1
  have hhs := hh.1.1
  have hws : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := (hHs.sub hLs).sub hhs
  have hSplit : h + L + w = H := by
    dsimp [w, higgsRemainder, regularHiggs]
    abel
  have hCval (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖C t x‖ ≤ M.toReal := by
    have hc := enorm_le_continuity_value (oneFormAct S.bracket) (B := B) (a := 0) hT
      (continuous_torusLift_slab hCs.continuousOn) ht x
    apply (ENNReal.ofReal_le_iff_le_toReal hMfin).mp
    simpa only [zero_div, Real.rpow_zero, one_mul] using hc
  have hHval (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖H t x‖ ≤ P.toReal * t ^ (-(κ / 2)) := by
    apply unweight_le ht.1
    exact (ENNReal.ofReal_le_iff_le_toReal hPfin).mp
      (enorm_le_continuity_value (higgsAct S) (B := B) (a := κ) hT
        (continuous_torusLift_slab hHs.continuousOn) ht x)
  have hLval := roughHiggs_pointwise_bounds S hκ hκ' hT hT₁ hB hL hR.ne
  have hwval := remainder_pointwise_bounds S hT hW hBs.continuousOn (hws.of_le (by simp)) hRem
  have hAs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => (B + C) z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := hBs.add hCs
  obtain ⟨hDint, hD⟩ := largeHiggs_gradient_dissipation S hr hT hh hAs
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ENNReal.ofReal r)
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hr)
    hh.2.1.aestronglyMeasurable
  have hLptop : A * vol ≠ ⊤ := ENNReal.mul_ne_top hA hVol
  have hD' : Real.sqrt (∫ s in 0..T, ∫ x, ∑ j : Fin 2,
      ‖covD (higgsAct S) (B s + C s) j (h s) x‖ ^ 2) ≤ d * A.toReal := by
    refine hD.trans ?_
    have hLp' : eLpNorm h₀ 2 volume ≤ A * vol := by
      simpa [A, vol, ENNReal.toReal_ofReal hr₀.le] using hLp
    simpa only [ENNReal.toReal_mul, mul_comm A.toReal] using ENNReal.toReal_mono hLptop hLp'
  have hBC : ∀ f ∈ ({B, C} : Set (ℝ → Torus2 → OneFormVal 𝔤)),
      ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    intro f hf
    rcases (show f = B ∨ f = C by simpa using hf) with rfl | rfl
    exacts [hBs.continuousOn, hCs.continuousOn]
  have hFields : ∀ f ∈ ({h, L, w} : Set (ℝ → Torus2 → V)),
      ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ) := by
    intro f hf
    rcases (show f = h ∨ f = L ∨ f = w by simpa using hf) with rfl | rfl | rfl
    all_goals exact ContDiffOn.of_le (by assumption : ContDiffOn ℝ (⊤ : ℕ∞) _ _) (by simp)
  have hEnv (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      ‖C t x‖ ≤ M.toReal ∧ ‖(h + L + w) t x‖ ≤ P.toReal * t ^ (-(κ / 2)) ∧
      ‖L t x‖ ≤ R.toReal * t ^ (-(κ / 2)) ∧ ‖w t x‖ ≤ W ∧
      ∀ j : Fin 2, ‖covD (higgsAct S) (B t) j (L t) x‖ ≤ R.toReal * t ^ (-((1 + κ) / 2)) ∧
        ‖covD (higgsAct S) (B t) j (w t) x‖ ≤ W * t ^ (-(1 / 2 : ℝ)) := by
    rw [hSplit]
    exact ⟨hCval t ht x, hHval t ht x, (hLval t ht x).1, (hwval t ht x).1,
      fun j => ⟨(hLval t ht x).2 j, (hwval t ht x).2 j⟩⟩
  let Q := k * (d * A.toReal * (R.toReal * T ^ ((1 - κ) / 2) + W * Real.sqrt T) +
    P.toReal * (1 + Real.sqrt T * M.toReal) *
      (R.toReal * T ^ (1 / 2 - κ) + W * T ^ ((1 - κ) / 2)))
  have hEst := hEstimate hT hBC hFields (M := M.toReal) (P := P.toReal) (R := R.toReal)
    (W := W) (D := d * A.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hW (by positivity) hDint hD' hEnv
  simp only [hSplit] at hEst
  have hJ := continuous_higgsCurrent S (A := B + C) hAs.continuousOn (hHs.of_le (by simp))
  have hJh := continuous_higgsCurrent S (A := B + C) hAs.continuousOn (hhs.of_le (by simp))
  have hMixed := mixedCurrentNorm_le_add_of_integral_bounds (q := Q) hT hJ hJh
    hEst.1 hEst.2.1 hEst.2.2.1 hEst.2.2.2
  have hFactor (a b : ℝ) : T ^ a * T ^ b = T ^ (a + b) := (Real.rpow_add hT a b).symm
  have hHalf : Real.sqrt T * U = R.toReal * T ^ ((1 - κ) / 2) + W * Real.sqrt T := by
    dsimp [U]
    rw [Real.sqrt_eq_rpow, mul_add, ← mul_assoc, hFactor]
    ring_nf
  have hRemainder : T ^ ((1 - κ) / 2) * U =
      R.toReal * T ^ (1 / 2 - κ) + W * T ^ ((1 - κ) / 2) := by
    dsimp [U]
    rw [mul_add, ← mul_assoc, hFactor]
    ring_nf
  have hData : T ^ ((1 - κ) / 2) * (T ^ (κ / 2 - 1 / r) * A.toReal + R.toReal) = Vbound := by
    dsimp [Vbound]
    rw [mul_add, ← mul_assoc, hFactor]
    ring_nf
  have hHalfA : Real.sqrt T * A.toReal ≤ Vbound := by
    dsimp [Vbound]
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by have := one_div_nonneg.mpr hr₀.le; linarith))
      ENNReal.toReal_nonneg).trans (le_add_of_nonneg_right (by positivity))
  have hQ : Q ≤ K * (1 + X.toReal ^ 2) * U * Vbound := by
    have hx : (1 + X.toReal) ^ 2 ≤ 2 * (1 + X.toReal ^ 2) := by
      nlinarith [sq_nonneg (X.toReal - 1)]
    have hFirst : d * A.toReal * (R.toReal * T ^ ((1 - κ) / 2) + W * Real.sqrt T) ≤
        d * (1 + X.toReal ^ 2) * U * Vbound := by
      rw [← hHalf]
      calc
        _ = d * U * (Real.sqrt T * A.toReal) := by ring
        _ ≤ d * U * Vbound := mul_le_mul_of_nonneg_left hHalfA (by positivity)
        _ ≤ _ := by
          have hnonneg := mul_nonneg (mul_nonneg hd hU) (mul_nonneg (sq_nonneg X.toReal) hVbound)
          nlinarith only [hnonneg]
    have hSecond : P.toReal * (1 + Real.sqrt T * M.toReal) *
        (R.toReal * T ^ (1 / 2 - κ) + W * T ^ ((1 - κ) / 2)) ≤
          (4 * Ksys) * (1 + X.toReal ^ 2) * U * Vbound := by
      rw [← hRemainder]
      calc
        _ ≤ Pbound * 2 * (T ^ ((1 - κ) / 2) * U) := by
          gcongr
          linarith only [hMreal]
        _ = Ksys * (1 + X.toReal) ^ 2 * 2 * U * Vbound := by
          dsimp only [Pbound]
          rw [← hData]
          ring
        _ ≤ _ := by
          calc
            _ ≤ Ksys * (2 * (1 + X.toReal ^ 2)) * 2 * U * Vbound := by gcongr
            _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left (add_le_add hFirst hSecond) hk.le).trans_eq (by
      dsimp only [K]
      ring)
  have herr : ENNReal.ofReal (K * (1 + X.toReal ^ 2) * U * Vbound) = err := by
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hX' : ENNReal.ofReal (1 + X.toReal ^ 2) = 1 + X ^ 2 := by
      rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]
    have hU' : ENNReal.ofReal U = ENNReal.ofReal (T ^ (-κ / 2)) * R + ENNReal.ofReal W := by
      dsimp only [U]
      rw [ENNReal.ofReal_add (by positivity) hW,
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ENNReal.ofReal_toReal hR.ne]
    have hV' : ENNReal.ofReal Vbound = ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
        ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R := by
      dsimp only [Vbound]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
        ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hR.ne]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hK, hX', hU', hV']
  intro p a hpa
  have herror := (ENNReal.ofReal_le_ofReal hQ).trans_eq herr
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm, covariantDerivativeWord]
  exact (hMixed p a hpa).trans (add_le_add le_rfl herror)

private theorem higgsRemainder_finite_first_jets
    (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {T κ : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hfin : deterministicContinuityNorm act B T κ u < ⊤) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      ‖u t x‖ ≤ (deterministicContinuityNorm act B T κ u).toReal * t ^ (-(κ / 2)) ∧
      ∀ j : Fin 2, ‖covD act (B t) j (u t) x‖ ≤
        (deterministicContinuityNorm act B T κ u).toReal * t ^ (-((1 + κ) / 2)) := by
  let jet (j : Fin 3) (s : ℝ) (y : Torus2) := ENNReal.ofReal
    (s ^ ((((j : ℕ) : ℝ) + κ) / 2) * deterministicForceJetSize act (B s) (u s) y j)
  have hNorm := (deterministicContinuityNorm_compare_pointwise_jets (a := κ) act hT hB hu).1
  intro t ht x
  have hj (j : Fin 3) : t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
      deterministicForceJetSize act (B t) (u t) x j ≤
        (deterministicContinuityNorm act B T κ u).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
      ((le_iSup_of_le j (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (jet j t) x)))).trans hNorm)
  constructor
  · apply unweight_le ht.1
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
      using hj 0
  · intro j
    apply unweight_le ht.1
    have hsum : ‖covD act (B t) j (u t) x‖ ≤
        ‖covD act (B t) 0 (u t) x‖ + ‖covD act (B t) 1 (u t) x‖ := by
      fin_cases j
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg ht.1.le _)).trans ?_
    simpa [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]
      using hj 1

private theorem remainder_covLap_eq_flat_add (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    covLap (higgsAct S) A u x =
      (∑ j : Fin 2, torusPartial j (torusPartial j u) x) +
        ((∑ j : Fin 2, covLapFirstOrder S.ρStar.toContinuousLinearMap A j x
          (covD (higgsAct S) A j u x)) -
          covLapDivergencePotential S.ρStar.toContinuousLinearMap A x (u x)) := by
  let act := S.ρStar.toContinuousLinearMap
  have hl := covLap_eq_sum_torusPartial_add act hA hu x
  change covLap (higgsAct S) A u x = _ at hl
  change _ = _ + ((∑ j : Fin 2, covLapFirstOrder act A j x (covD (higgsAct S) A j u x)) -
    covLapDivergencePotential act A x (u x))
  have hCovD (j : Fin 2) : covD (higgsAct S) A j u x =
      torusPartial j u x + act (A x j) (u x) := rfl
  rw [hl, covLapDivergencePotential_eq act hA x]
  simp only [hCovD, covLapFirstOrder, covLapZerothOrder, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, map_add, divFlat, Fin.sum_univ_two, two_smul]
  abel

private theorem remainder_mul_time_bounds {s u v A B a b β : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hβ : a + b ≤ β) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ≤ A * s ^ (-a)) (hv' : v ≤ B * s ^ (-b)) :
    u * v ≤ A * B * s ^ (-β) := by
  calc
    _ ≤ (A * s ^ (-a)) * (B * s ^ (-b)) :=
      mul_le_mul hu hv' hv (mul_nonneg hA (Real.rpow_nonneg hs.le _))
    _ = A * B * s ^ (-(a + b)) := by rw [neg_add, Real.rpow_add hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs₁ (neg_le_neg hβ)) (mul_nonneg hA hB)

private theorem remainder_mixed_top_le {T c : ℝ} {f : ℝ → Torus2 → V}
    (hf : Continuous (fun q : Ioc 0 T × Torus2 => f q.1 q.2))
    (hc : ∀ s ∈ Ioc 0 T, ∀ x, ‖f s x‖ ≤ c) :
    eLpNorm (fun s => eLpNorm (f s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) ≤
      ENNReal.ofReal c := by
  have hspace (s : ℝ) (hs : s ∈ Ioc 0 T) : eLpNorm (f s) ⊤ volume = ⨆ x, ‖f s x‖ₑ := by
    have hcont : Continuous (f s) := hf.comp
      ((continuous_const (y := (⟨s, hs⟩ : Ioc 0 T))).prodMk continuous_id)
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _)))
      (iSup_le fun x => by
        let d := eLpNormEssSup (f s) volume
        have hEq : (fun y => min ‖f s y‖ₑ d) =ᵐ[volume] (fun y => ‖f s y‖ₑ) :=
          (ae_le_eLpNormEssSup (f := f s)).mono fun _ hy => min_eq_left hy
        exact min_eq_left_iff.mp (congrFun ((Continuous.ae_eq_iff_eq volume
          (hcont.enorm.min continuous_const) hcont.enorm).mp hEq) x))
  have hmeas : AEStronglyMeasurable (fun s => eLpNorm (f s) ⊤ volume)
      (volume.restrict (Ioc 0 T)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    change Measurable (fun s : Ioc 0 T => eLpNorm (f s) ⊤ volume)
    simp only [hspace _ (Subtype.property _)]
    have hx (x : Torus2) : Continuous (fun s : Ioc 0 T => ‖f s x‖ₑ) :=
      (hf.comp (continuous_id.prodMk continuous_const)).enorm
    exact (lowerSemicontinuous_iSup fun x => (hx x).lowerSemicontinuous).measurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_enorm_bound ((ae_restrict_mem measurableSet_Ioc).mono ?_)
  intro s hs
  rw [enorm_eq_self, hspace s hs]
  exact iSup_le fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hc s hs x)

private noncomputable def higgsRemainderFlatForce (S : YMHSetting n 𝔤 V)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H h w : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) : V :=
  let act := S.ρStar.toContinuousLinearMap
  ((∑ j : Fin 2, covLapFirstOrder act (B s) j x (covD (higgsAct S) (B s) j (w s) x)) -
    covLapDivergencePotential act (B s) x (w s x)) +
      (deterministicHiggsPerturbation S (B s) (C s) (H s - h s) x -
        (higgsCube (H s x) - higgsCube (h s x)))

private theorem continuousOn_higgsRemainderFlatForce (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H h w : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hh : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      higgsRemainderFlatForce S B C H h w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
  let act := S.ρStar.toContinuousLinearMap
  have hd (j : Fin 2) := contDiffOn_covLapFirstOrder_lift act hB j
  have hp : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential act (B z.1) (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    intro z hz
    have ha := half_lt_self hz.1.1
    have hsub : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
    have hnear : Icc (z.1 / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝[Ioc 0 T ×ˢ univ] z := by
      filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
        (Ici_mem_nhds ha)), self_mem_nhdsWithin] with y hy hy'
      exact ⟨⟨hy, hy'.1.2⟩, hy'.2⟩
    have hZ := contDiffOn_covLapZerothOrder_lift act (ha.trans_le hz.1.2) (m := 0)
      ((hB.of_le (by simp : (0 : ℕ∞ω) + 1 ≤ (⊤ : ℕ∞))).mono hsub)
    have hD (j : Fin 2) := contDiffOn_torusPartial_lift (f := fun s => covLapFirstOrder act (B s) j)
      (ha.trans_le hz.1.2) (m := 0) (((hd j).of_le (by simp)).mono hsub) j
    have hP := hZ.continuousOn.sub (continuousOn_finsetSum Finset.univ
      fun j _ => (hD j).continuousOn)
    exact (hP z ⟨⟨ha.le, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin hnear
  have hAct (j : Fin 2) : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) =>
      act (C z.1 (torusProj z.2) j)) (Ioc 0 T ×ˢ univ) :=
    (act.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)).continuous.comp_continuousOn hC
  have hWh (j : Fin 2) := continuousOn_covD_positive_lift (higgsAct S) hB.continuousOn hw j
  have hRh (j : Fin 2) :=
    continuousOn_covD_positive_lift (higgsAct S) (u := H - h) hB.continuousOn (hH.sub hh) j
  refine ((continuousOn_finsetSum _ fun j _ => (hd j).continuousOn.clm_apply (hWh j)).sub
    (hp.clm_apply hw.continuousOn)).add ?_
  refine ((continuousOn_finsetSum _ fun j _ => ((hAct j).clm_apply (hRh j)).const_smul (2 : ℝ)).add
    (continuousOn_finsetSum _ fun j _ =>
      (hAct j).clm_apply ((hAct j).clm_apply (hH.continuousOn.sub hh.continuousOn)))).sub ?_
  exact ((hH.continuousOn.norm.pow 2).smul hH.continuousOn).sub
    ((hh.continuousOn.norm.pow 2).smul hh.continuousOn)

private theorem exists_higgsRemainderFlatForce_bound (S : YMHSetting n 𝔤 V)
    {κ T M N : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H h w : ℝ → Torus2 → V} (hB : IsDeterministicBackground S κ T B₀ B)
    (hC : ∀ s ∈ Ioc 0 T, ∀ x, ‖C s x‖ ≤ N)
    (hValue : ∀ u ∈ ({H, h, w, H - h} : Set (ℝ → Torus2 → V)),
      ∀ s ∈ Ioc 0 T, ∀ x, ‖u s x‖ ≤ M * s ^ (-(κ / 2)))
    (hJet : ∀ u ∈ ({w, H - h} : Set (ℝ → Torus2 → V)),
      ∀ s ∈ Ioc 0 T, ∀ x (j : Fin 2),
        ‖covD (higgsAct S) (B s) j (u s) x‖ ≤ M * s ^ (-((1 + κ) / 2))) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ s ∈ Ioc 0 T, ∀ x,
      ‖higgsRemainderFlatForce S B C H h w s x‖ ≤ P * s ^ (-(1 / 2 + κ)) := by
  let act := S.ρStar.toContinuousLinearMap
  obtain ⟨D, hD, hCoeff⟩ := exists_weighted_covLapDivergenceCoefficients act hκ hT
    hB.1.2.1 (background_divergence_bound S hB)
  let Q := ‖act‖ * N
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨2 * (D * M) + D * M + (2 * (2 * (Q * M)) + 2 * (Q * (Q * M))) +
    2 * (M * (M * M)), by positivity, fun s hs x => ?_⟩
  have hs₁ := hs.2.trans hT₁
  let σ := s ^ (-(1 / 2 + κ))
  have hSum {f : Fin 2 → V} {A : ℝ} (hf : ∀ j, ‖f j‖ ≤ A) : ‖∑ j, f j‖ ≤ 2 * A := by
    rw [Fin.sum_univ_two, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf 0) (hf 1))
  have hAction (j : Fin 2) : ‖S.ρStar (C s x j)‖ ≤ Q * s ^ (-(0 : ℝ)) := by
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact (act.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le (C s x) j).trans (hC s hs x)) (norm_nonneg _))
  have hRw : ‖w s x‖ ≤ M * s ^ (-(κ / 2)) := hValue w (by simp) s hs x
  have hR : ‖(H s - h s) x‖ ≤ M * s ^ (-(κ / 2)) := hValue (H - h) (by simp) s hs x
  have hDw (j : Fin 2) := hJet w (by simp) s hs x j
  have hDR (j : Fin 2) : ‖covD (higgsAct S) (B s) j (H s - h s) x‖ ≤
      M * s ^ (-((1 + κ) / 2)) := hJet (H - h) (by simp) s hs x j
  have hDrift (j : Fin 2) : ‖covLapFirstOrder act (B s) j x
      (covD (higgsAct S) (B s) j (w s) x)‖ ≤ (D * M) * σ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (remainder_mul_time_bounds hs.1 hs₁
      (by linarith) (norm_nonneg _) hD hM (unweight_le hs.1 ((hCoeff s hs x).1 j)) (hDw j))
  have hZero : ‖covLapDivergencePotential act (B s) x (w s x)‖ ≤ (D * M) * σ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (remainder_mul_time_bounds hs.1 hs₁
      (by linarith) (norm_nonneg _) hD hM (unweight_le hs.1 (hCoeff s hs x).2) hRw)
  have hFirst (j : Fin 2) : ‖(2 : ℝ) • S.ρStar (C s x j)
      (covD (higgsAct S) (B s) j (H s - h s) x)‖ ≤ (2 * (Q * M)) * σ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) zero_le_two
    exact remainder_mul_time_bounds hs.1 hs₁ (by linarith) (norm_nonneg _) hQ hM
      (hAction j) (hDR j)
  have hSecond (j : Fin 2) : ‖S.ρStar (C s x j) (S.ρStar (C s x j) ((H s - h s) x))‖ ≤
      (Q * (Q * M)) * σ := by
    have hInner : ‖S.ρStar (C s x j) ((H s - h s) x)‖ ≤ (Q * M) * s ^ (-(κ / 2)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (remainder_mul_time_bounds hs.1 hs₁
        (by linarith) (norm_nonneg _) hQ hM (hAction j) hR)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (remainder_mul_time_bounds hs.1 hs₁
      (by linarith) (norm_nonneg _) hQ (mul_nonneg hQ hM) (hAction j) hInner)
  have hCube {v : V} (hv : ‖v‖ ≤ M * s ^ (-(κ / 2))) : ‖higgsCube v‖ ≤ (M * (M * M)) * σ := by
    have hSq : ‖v‖ * ‖v‖ ≤ (M * M) * s ^ (-κ) :=
      remainder_mul_time_bounds hs.1 hs₁ (by linarith) (norm_nonneg _) hM hM hv hv
    rw [higgsCube, norm_smul, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_comm (‖v‖ * ‖v‖)]
    exact remainder_mul_time_bounds hs.1 hs₁ (by linarith)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM (mul_nonneg hM hM) hv hSq
  unfold higgsRemainderFlatForce deterministicHiggsPerturbation
  have hBterm := (norm_sub_le _ _).trans (add_le_add (hSum hDrift) hZero)
  have hCterm := (norm_add_le _ _).trans (add_le_add (hSum hFirst) (hSum hSecond))
  have hCubes := (norm_sub_le _ _).trans
    (add_le_add (hCube (hValue H (by simp) s hs x)) (hCube (hValue h (by simp) s hs x)))
  refine ((norm_add_le _ _).trans (add_le_add hBterm
    ((norm_sub_le _ _).trans (add_le_add hCterm hCubes)))).trans_eq ?_
  change _ = _ * σ
  ring

private theorem higgsRemainderNorm_le_of_flatJet (S : YMHSetting n 𝔤 V)
    {κ T A E : ℝ} (hκ : κ < 1 / 2) (hT₁ : T ≤ 1) (hA : 0 < A) (hE : 0 ≤ E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {w : ℝ → Torus2 → V}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hw : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => w z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ))
    (hCoeff : ∀ s ∈ Ioc 0 T, ∀ x (j : Fin 2),
      ‖S.ρStar (B s x j)‖ ≤ E * s ^ (-(κ / 2)))
    (hFlat : ∀ s ∈ Ioc 0 T, ∀ x,
      ‖w s x‖ + Real.sqrt s * (∑ j : Fin 2, ‖torusPartial j (w s) x‖) ≤ A * s ^ (1 / 2 - κ)) :
    ∀ t ∈ Ioc 0 T, higgsRemainderNorm S t B w ≤
      ENNReal.ofReal ((3 + 2 * E) * A * t ^ (1 / 2 - κ)) := by
  intro t ht
  let Vbound := A * t ^ (1 / 2 - κ)
  have hVbound : 0 ≤ Vbound := mul_nonneg hA.le (Real.rpow_nonneg ht.1.le _)
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hVal (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) : ‖w s x‖ ≤ Vbound := by
    have hsum : 0 ≤ ∑ j : Fin 2, ‖torusPartial j (w s) x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg s) hsum)).trans
      ((hFlat s (hsub hs) x).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hA.le
  have hGrad (j : Fin 2) (s : ℝ) (hs : s ∈ Ioc 0 t) (x : Torus2) :
      ‖s ^ (1 / 2 : ℝ) • covD (higgsAct S) (B s) j (w s) x‖ ≤ (1 + E) * Vbound := by
    have hs₁ := (hsub hs).2.trans hT₁
    have hsq : s ^ (1 / 2 : ℝ) * (E * s ^ (-(κ / 2))) ≤ E := by
      calc
        _ = E * s ^ (1 / 2 - κ / 2) := by rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
        _ ≤ E * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hs.1.le hs₁ (by linarith)) hE
        _ = E := mul_one E
    have hP : s ^ (1 / 2 : ℝ) * ‖torusPartial j (w s) x‖ ≤ Vbound := by
      rw [← Real.sqrt_eq_rpow]
      refine (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => norm_nonneg
        (torusPartial i (w s) x)) (Finset.mem_univ j)) (Real.sqrt_nonneg _)).trans ?_
      refine (le_add_of_nonneg_left (norm_nonneg _)).trans ((hFlat s (hsub hs) x).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1.le hs.2 (by linarith)) hA.le
    have hR : ‖S.ρStar (B s x j) (w s x)‖ ≤ (E * s ^ (-(κ / 2))) * Vbound :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hCoeff s (hsub hs) x j) (hVal s hs x) (norm_nonneg _)
          (mul_nonneg hE (Real.rpow_nonneg hs.1.le _)))
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    change s ^ (1 / 2 : ℝ) * ‖torusPartial j (w s) x + S.ρStar (B s x j) (w s x)‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hs.1.le _)).trans ?_
    rw [mul_add, add_mul, one_mul]
    apply add_le_add hP
    exact (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hs.1.le _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq hVbound)
  have hValue := remainder_mixed_top_le
    (continuous_torusLift_slab (hw.continuousOn.mono (prod_mono hsub Subset.rfl))) hVal
  have hJet (j : Fin 2) := remainder_mixed_top_le (f := fun s x =>
      s ^ (1 / 2 : ℝ) • covD (higgsAct S) (B s) j (w s) x)
    (((continuous_subtype_val.comp continuous_fst).rpow_const (fun q => Or.inl q.1.2.1.ne')).smul
      (continuous_torusLift_slab (f := fun s => covD (higgsAct S) (B s) j (w s))
        (continuousOn_covD_positive_lift (higgsAct S)
        (hB.mono (prod_mono hsub Subset.rfl)) (hw.mono (prod_mono hsub Subset.rfl)) j))) (hGrad j)
  simp only [higgsRemainderNorm, weightedDerivativeMixedNorm, weightedWordMixedNorm,
    covariantDerivativeWords, covariantDerivativeWord, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_smul]
  refine (add_le_add hValue (add_le_add (hJet 0) (hJet 1))).trans_eq ?_
  have hJbound : 0 ≤ (1 + E) * Vbound := mul_nonneg (by positivity) hVbound
  rw [← ENNReal.ofReal_add hJbound hJbound,
    ← ENNReal.ofReal_add hVbound (add_nonneg hJbound hJbound)]
  congr 1
  dsimp [Vbound]
  ring

/-- Internal (L7054–7063, L7106). Finite critical jets and the weak zero trace yield
unweighted first-jet decay for the actual remainder before the scalar bootstrap. -/
theorem exists_higgsRemainderNorm_decay_of_finite_jets (S : YMHSetting n 𝔤 V)
    {κ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H L h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hr : 1 ≤ r) (hT₁ : T ≤ 1)
    (hB : IsDeterministicBackground S κ T B₀ B) (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSplit : IsHiggsDataSplit r H₀ h₀ Hrough₀)
    (hL : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L)
    (hh : IsLargeHiggs S r T B C h₀ h)
    (hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hfin : ∀ u ∈ ({H, L, h} : Set (ℝ → Torus2 → V)),
      deterministicContinuityNorm (higgsAct S) B T κ u < ⊤) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ioc 0 T,
      higgsRemainderNorm S t B (higgsRemainder H L h) ≤
        ENNReal.ofReal (D * t ^ (1 / 2 - κ)) := by
  let w := higgsRemainder H L h
  let act := higgsAct S
  let R := H - h
  have hR : L + w = R := by
    dsimp [w, R, higgsRemainder, regularHiggs]
    abel
  have hwEq : w = R - L := by
    dsimp [w, R, higgsRemainder, regularHiggs]
    abel
  have hT := hSol.1
  have hBs := hB.1.2.1.1
  have hCs := hSol.2.1.1
  have hHs := hSol.2.2.1.1
  have hLs := hL.1.1
  have hhs := hh.1.1
  obtain ⟨hw, hTrace⟩ := higgsRemainder_isClassical_with_weakZeroTrace S hκ hκ' hr hB hSol
    hSplit hL hh
  let F := higgsRemainderFlatForce S B C H h w
  have hClass : IsClassicalSolOn (fun t u x =>
      (∑ j : Fin 2, torusPartial j (torusPartial j u) x) + F t x) (Ioc 0 T) w := by
    refine ⟨hw.1, fun t ht x => ?_⟩
    have ht' := interior_subset ht
    have hBt := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hBs.of_le (by simp)) ht'
    have hwt := contDiff_torus_slice_of_contDiffOn_lift (m := 2) (hw.1.of_le (by simp)) ht'
    have hEq := hw.2 t ht x
    change HasDerivAt (fun s => w s x) (covLap act (B t) (w t) x +
      higgsRemainderForce S (B t) (C t) (H t) (L t) (h t) (w t) x) t at hEq
    rw [remainder_covLap_eq_flat_add S hBt hwt x, higgsRemainderForce,
      show L t + w t = H t - h t from congrFun hR t, add_assoc] at hEq
    exact hEq
  let M (u : ℝ → Torus2 → V) := (deterministicContinuityNorm act B T κ u).toReal
  let J := M H + M h + M L
  have hJ : 0 ≤ J := by dsimp [J, M]; positivity
  have hJets (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      (∀ u ∈ ({H, h, w, R} : Set (ℝ → Torus2 → V)), ‖u s x‖ ≤ J * s ^ (-(κ / 2))) ∧
      (∀ u ∈ ({w, R} : Set (ℝ → Torus2 → V)), ∀ j : Fin 2,
        ‖covD act (B s) j (u s) x‖ ≤ J * s ^ (-((1 + κ) / 2))) := by
    have hHj := higgsRemainder_finite_first_jets act hT hBs hHs (hfin H (by simp)) s hs x
    have hhj := higgsRemainder_finite_first_jets act hT hBs hhs (hfin h (by simp)) s hs x
    have hLj := higgsRemainder_finite_first_jets act hT hBs hLs (hfin L (by simp)) s hs x
    have hHt := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hHs.of_le (by simp)) hs
    have hht := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hhs.of_le (by simp)) hs
    have hLt := contDiff_torus_slice_of_contDiffOn_lift (m := 1) (hLs.of_le (by simp)) hs
    have hRv : ‖R s x‖ ≤ (M H + M h) * s ^ (-(κ / 2)) := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add hHj.1 hhj.1)
    have hRj (j : Fin 2) : ‖covD act (B s) j (R s) x‖ ≤
        (M H + M h) * s ^ (-((1 + κ) / 2)) := by
      rw [show R s = H s - h s from rfl, covD_sub_of_contDiff act _ hHt hht, Pi.sub_apply, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hHj.2 j) (hhj.2 j))
    have hwv : ‖w s x‖ ≤ J * s ^ (-(κ / 2)) := by
      rw [hwEq, Pi.sub_apply, Pi.sub_apply, show J = M H + M h + M L from rfl, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add hRv hLj.1)
    have hwj (j : Fin 2) : ‖covD act (B s) j (w s) x‖ ≤ J * s ^ (-((1 + κ) / 2)) := by
      rw [show w s = R s - L s from congrFun hwEq s,
        covD_sub_of_contDiff act _ (u := R s) (hHt.sub hht) hLt, Pi.sub_apply,
        show J = M H + M h + M L from rfl, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hRj j) (hLj.2 j))
    have hMono {p u : ℝ} (hle : p ≤ J) (hu : u ≤ p * s ^ (-(κ / 2))) :
        u ≤ J * s ^ (-(κ / 2)) :=
      hu.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.1.le _))
    constructor
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hMono ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)) hHj.1
      · exact hMono ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
          (le_add_of_nonneg_right ENNReal.toReal_nonneg)) hhj.1
      · exact hwv
      · exact hMono (le_add_of_nonneg_right ENNReal.toReal_nonneg) hRv
    · intro u hu j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact hwj j
      · exact (hRj j).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right ENNReal.toReal_nonneg) (Real.rpow_nonneg hs.1.le _))
  have hCval (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖C s x‖ ≤ (deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp
    simpa only [zero_div, Real.rpow_zero, one_mul] using
      enorm_le_continuity_value (oneFormAct S.bracket) (B := B) (a := 0) hT
        (continuous_torusLift_slab hCs.continuousOn) hs x
  obtain ⟨P, hP, hForce⟩ := exists_higgsRemainderFlatForce_bound S hκ hκ' hT hT₁
    hJ ENNReal.toReal_nonneg hB hCval
    (fun u hu s hs x => (hJets s hs x).1 u hu)
    (fun u hu s hs x j => (hJets s hs x).2 u hu j)
  obtain ⟨K, hK, hFlat⟩ := exists_flatZeroTrace_value_firstJet_le (E := V)
    (a := κ / 2) (β := 1 / 2 + κ) (by linarith) (by linarith) (by linarith) (by linarith)
  have hFc := continuousOn_higgsRemainderFlatForce S hBs hCs.continuousOn
    (hHs.of_le (by simp)) (hhs.of_le (by simp)) (hw.1.of_le (by simp))
  have hDecay := hFlat hT hT₁ hClass hFc hTrace hJ hP
    (fun s hs x => (hJets s hs x).1 w (by simp)) hForce
  obtain ⟨D, hD, hD'⟩ := exists_weighted_norm_ymFlow hκ hT hB.1.2.1
    (background_divergence_bound S hB)
  let ρ := S.ρStar.toContinuousLinearMap
  let E := ‖ρ‖ * D
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let A := K * P + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(3 + 2 * E) * A, by positivity,
    higgsRemainderNorm_le_of_flatJet S hκ' hT₁ hA hE hBs.continuousOn
      (hw.1.of_le (by simp)) ?_ ?_⟩
  · intro s hs x j
    calc
      _ ≤ ‖ρ‖ * ‖B s x j‖ := ρ.le_opNorm _
      _ ≤ ‖ρ‖ * (D * s ^ (-(κ / 2))) := mul_le_mul_of_nonneg_left
        ((PiLp.norm_apply_le (B s x) j).trans (unweight_le hs.1 (hD' s hs x))) (norm_nonneg ρ)
      _ = _ := by dsimp [E]; ring
  · intro s hs x
    have h := (hDecay s hs x).2
    rw [show 1 - (1 / 2 + κ) = 1 / 2 - κ by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hs.1.le _))

end YangMillsGlobal.Proofs

end
