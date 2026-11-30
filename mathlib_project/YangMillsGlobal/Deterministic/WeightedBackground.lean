/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Arithmetic
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Deterministic estimates on weighted backgrounds

The curvature weights of the §5 background (L6155–6165 of `Yang-Mills_Global.tex`)
follow with the doubled exponent from the finite loss in Assumption B (L9184–9190
and the footnote at L10669). We also compare the continuity norms at different
weights and construct the regular linear Higgs evolution with its original trace class.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem negHolderNorm_le_of_lower_exponent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α α' : ℝ} (hα : α < 0) (hα' : α' ≤ α) (u : TestDual E) :
    negHolderNorm α' u ≤ negHolderNorm α u := by
  classical
  unfold negHolderNorm
  by_cases hu : α < 0 ∧ IsDistribution u
  · rw [ite_eq_left ⟨hα'.trans_lt hα, hu.2⟩, ite_eq_left hu]
    refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
    have hpow : t ^ (-α' / 2) ≤ t ^ (-α / 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
    calc
      _ ≤ ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u x‖ₑ :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
      _ ≤ _ := le_iSup_of_le t (le_iSup_of_le ht
        (le_iSup (fun y : Torus2 => ENNReal.ofReal (t ^ (-α / 2)) * ‖heatFlow t u y‖ₑ) x))
  · rw [ite_eq_right hu]
    exact le_top

private theorem isContNegHolderOn_of_lower_exponent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α α' : ℝ} {I : Set ℝ} {u : ℝ → TestDual E}
    (hα : α < 0) (hα' : α' ≤ α) (hu : IsContNegHolderOn α I u) :
    IsContNegHolderOn α' I u := by
  constructor
  · intro t ht
    obtain ⟨hDist, f, v, hv, hlim⟩ := hu.1 t ht
    refine ⟨hDist, f, v, hv, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) (fun i => negHolderNorm_le_of_lower_exponent hα hα' (u t - v i))
  · intro t ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu.2 t ht)
      (fun _ => zero_le) (fun s => negHolderNorm_le_of_lower_exponent hα hα' (u s - u t))

/-- Internal (N1; L9184–9190, L10669 footnote). A Yang–Mills flow from initial-class data with
finite loss factor is a deterministic background with the doubled weight `roughDataWeightOf ϰ`. -/
theorem isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top
    (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hC₀ : 0 ≤ C₀) (hκ : 0 < kappaOf ϰ)
    (hB : IsYMFlowFrom S (kappaOf ϰ) T A₀ B) (hΛ : lossFactor S C₀ ϰ T B < ⊤) :
    IsDeterministicBackground S (roughDataWeightOf ϰ) T A₀ B := by
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := curvature_weights_of_lossFactor_lt_top S hC₀ hB hΛ
  set w := roughDataWeightOf ϰ with hw
  have hκw : kappaOf ϰ ≤ w := by rw [hw, roughDataWeightOf]; linarith
  obtain ⟨hT, hFlow, A, hA, hA₀, hrep⟩ := hB
  refine ⟨⟨hT, hFlow, A, isContNegHolderOn_of_lower_exponent (neg_lt_zero.mpr hκ)
    (neg_le_neg hκw) hA, hA₀, hrep⟩, ?_, ?_⟩
  · refine lt_of_le_of_lt (iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_)
      (ENNReal.ofReal_lt_top (r := C₁))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [twoFormNorm_curvature_eq_norm] using hC₁ t ht x
  · have hComp (i : Fin 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
        t ^ (1 + w / 2) * ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ C₂ := by
      refine le_trans ?_ (hC₂ t ht x)
      rw [show (2 + w) / 2 = 1 + w / 2 by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.1.le _)
      fin_cases i
      · have h := PiLp.norm_apply_le (covDivCurvature S (B t) x) 1
        rwa [covDivCurvature_apply_one, norm_neg] at h
      · have h := PiLp.norm_apply_le (covDivCurvature S (B t) x) 0
        rwa [covDivCurvature_apply_zero] at h
    refine ENNReal.sum_lt_top.mpr fun i _ => lt_of_le_of_lt
      (iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_) (ENNReal.ofReal_lt_top (r := C₂))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.ofReal_le_ofReal (hComp i t ht x)

/-- Internal (N2; L6828–6835). On horizons `T ≤ 1` the continuity norm decreases as the
weight exponent increases. -/
theorem deterministicContinuityNorm_mono_weight {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T a a' : ℝ}
    (hT₁ : T ≤ 1) (ha : a ≤ a') (u : ℝ → Torus2 → E) :
    deterministicContinuityNorm act B T a' u ≤ deterministicContinuityNorm act B T a u := by
  -- Retain the finite-dimensional instance in the prescribed signature.
  suffices h : FiniteDimensional ℝ 𝔤 →
      deterministicContinuityNorm act B T a' u ≤ deterministicContinuityNorm act B T a u from
    h inferInstance
  intro _
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm
  refine iSup_mono fun j => List.sum_le_sum fun w _ => ?_
  let μ := volume.restrict (Ioc 0 T)
  let F (b t : ℝ) : ℝ≥0∞ :=
    eLpNorm (fun x => t ^ (((j : ℕ) + b) / 2) • covariantDerivativeWord act (B t) (u t) w x)
      ⊤ volume
  change eLpNorm (F a') ⊤ μ ≤ eLpNorm (F a) ⊤ μ
  by_cases hF : AEStronglyMeasurable (F a) μ
  · let δ := (a' - a) / 2
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith
    let c (t : ℝ) := ENNReal.ofReal (t ^ δ)
    have hc : Measurable c :=
      (ENNReal.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr hδ)).measurable
    have hEq : F a' =ᵐ[μ] fun t => c t * F a t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
        with t ht
      dsimp only [F, c]
      rw [show (((j : ℕ) : ℝ) + a') / 2 = ((j : ℕ) + a) / 2 + δ by dsimp [δ]; ring,
        add_comm (_ / 2) δ, Real.rpow_add ht.1]
      simp only [mul_smul, ← Pi.smul_def, eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le δ)]
    rw [eLpNorm_congr_ae hEq]
    refine eLpNorm_mono_enorm_ae (hc.aemeasurable.mul hF.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with t ht
    simpa only [enorm_eq_self] using mul_le_of_le_one_left (zero_le (a := F a t))
      (show c t ≤ 1 by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one ht.1.le (ht.2.trans hT₁) hδ))
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

private theorem mem_negHolderSpace_of_lp_datum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {κ r : ℝ}
    (hκ : 0 < κ) (hr : 1 ≤ r) (hκr : 1 / r ≤ κ / 2)
    {f : Torus2 → E} {u : TestDual E} (hf : MemLp f (ENNReal.ofReal r) volume)
    (hu : IsRepresentedBy u f) : u ∈ negHolderSpace (-κ) := by
  let p := ENNReal.ofReal r
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 1 ≤ p := by
    simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hf₁ := hf.integrable hp
  let ε (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : ENNReal.ofReal (ε i) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by dsimp [ε]; positivity)).ne'
  choose g hg hgp using fun i => hf.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (hε i)
  let v (i : ℕ) := torusContinuousTestDual (g i).toContinuousMap
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  obtain ⟨C, hC, hSmooth⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  have hC₀ := zero_le_one.trans hC
  refine mem_negHolderSpace_of_tendsto_negHolderNorm hα
    (u := v) (fun i => torusContinuousTestDual_mem_negHolderSpace hα _) (hu.isDistribution hf₁) ?_
  have hεlim : Tendsto (fun i => ENNReal.ofReal (ε i)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hLimit : Tendsto (fun i => ENNReal.ofReal C * ENNReal.ofReal (ε i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hεlim (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
    (fun _ => zero_le) fun i => ?_
  have hfg := hf.sub (hgp i)
  have hfg₁ := hf₁.sub ((hgp i).integrable hp)
  have hRep : IsRepresentedBy (u - v i) (f - ⇑(g i)) :=
    hu.sub (isRepresentedBy_torusContinuousTestDual (g i).toContinuousMap)
      hf₁ ((hgp i).integrable hp)
  have hNorm : (eLpNorm (f - ⇑(g i)) p volume).toReal =
      (∫ y, ‖(f - ⇑(g i)) y‖ ^ r) ^ (1 / r) := by
    rw [hfg.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
      one_div]
  rw [← neg_sub u (v i), negHolderNorm_neg, negHolderNorm,
    ite_eq_left ⟨hα, hRep.isDistribution hfg₁⟩]
  refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans
    (mul_le_mul_right (hg i) (ENNReal.ofReal C))
  rw [neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
    ← ENNReal.ofReal_toReal hfg.eLpNorm_ne_top, ← ENNReal.ofReal_mul hC₀]
  apply ENNReal.ofReal_le_ofReal
  have hPoint : ‖heatFlow t (u - v i) x‖ ≤
      C * t ^ (-(1 / r)) * (eLpNorm (f - ⇑(g i)) p volume).toReal := by
    rw [hNorm, ← torusHeatKernel_convolution_eq_heatFlow ht.1 hfg₁ hRep x]
    refine ((norm_integral_le_integral_norm _).trans_eq ?_).trans (hSmooth hr ht.1 ht.2 hfg x)
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change ‖torusHeatKernel t (x - y) • (f - ⇑(g i)) y‖ =
        torusHeatKernel t (x - y) • ‖(f - ⇑(g i)) y‖
      rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos ht.1 (x - y)).le, smul_eq_mul]
  calc
    _ ≤ t ^ (κ / 2) * (C * t ^ (-(1 / r)) * (eLpNorm (f - ⇑(g i)) p volume).toReal) :=
      mul_le_mul_of_nonneg_left hPoint (Real.rpow_nonneg ht.1.le _)
    _ = C * t ^ (κ / 2 - 1 / r) * (eLpNorm (f - ⇑(g i)) p volume).toReal := by
      rw [show κ / 2 - 1 / r = κ / 2 + -(1 / r) by ring, Real.rpow_add ht.1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC₀ (Real.rpow_le_one ht.1.le ht.2 (sub_nonneg.mpr hκr)))
      ENNReal.toReal_nonneg

private theorem exists_weightedBackground_covDiv_bound (S : YMHSetting n 𝔤 V)
    {σ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S σ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + σ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + σ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + σ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + σ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + σ) / 2 = 1 + σ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

/-- Internal (U2; L6704–6712 on a background of weight `σ ≥ κ`). The regular linear Higgs
evolution of `Lʳ` data, in the Higgs class `κ`, on a deterministic background of weight `σ`. -/
theorem exists_regularLinearHiggs_with_covHeatPropagation_of_weight (S : YMHSetting n 𝔤 V)
    {κ σ r T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {D₀ : TestDual V} {h₀ : Torus2 → V}
    (hκ : 0 < κ) (hκσ : κ ≤ σ) (hσ : σ < 1 / 2) (hr : 1 ≤ r) (hκr : 1 / r < κ / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hB : IsDeterministicBackground S σ T B₀ B)
    (hh₀ : MemLp h₀ (ENNReal.ofReal r) volume) (hD₀ : IsRepresentedBy D₀ h₀) :
    D₀ ∈ negHolderSpace (-κ) ∧ ∃ Lreg : ℝ → Torus2 → V,
      IsCovHeatPropagation (higgsAct S) κ T B D₀ Lreg ∧
        IsRegularLinearHiggs S r T B h₀ Lreg := by
  have hσ₀ := hκ.trans_le hκσ
  have hσr : 1 / r < σ / 2 := by linarith
  have hData := mem_negHolderSpace_of_lp_datum hκ hr hκr.le hh₀ hD₀
  obtain ⟨hDataσ, Lreg, hL, hReg⟩ :=
    exists_regularLinearHiggs_with_covHeatPropagation S hσ₀ hσ hr hσr hT hT₁ hB hh₀ hD₀
  have hFlow := hB.1.2.1
  have hDF := exists_weightedBackground_covDiv_bound S hB
  refine ⟨hData, Lreg, ⟨hL.1, ?_, ?_⟩, hReg⟩
  · obtain ⟨W, hW, hW₀, g, _, hg⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT.le hT₁ hData
    obtain ⟨_, ⟨K, _, τ, hτ, _, hEst⟩, _⟩ :=
      exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hσ₀ hσ hT hFlow hDF hDataσ
    classical
    let F : C(Ioc 0 T × Torus2, V) :=
      ⟨fun q => Lreg q.1 q.2, continuous_torusLift_slab (f := Lreg) hL.1.1.continuousOn⟩
    let U (t : ℝ) : C(Torus2, V) := if ht : t ∈ Ioc 0 T then F.curry ⟨t, ht⟩ else 0
    have hU : ContinuousOn U (Ioc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr (F.curry.continuous.congr fun t => by
        simp only [Set.domRestrict_apply, U, dite_eq_left t.property])
    have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : U t x = Lreg t x := by
      change (if hs : t ∈ Ioc 0 T then F.curry ⟨t, hs⟩ else 0) x = _
      rw [dite_eq_left ht]
      rfl
    let ε (t : ℝ) := K * (t ^ (1 - 3 * σ / 2) + t ^ (1 / 2 - σ))
    have h₁ : 0 < 1 - 3 * σ / 2 := by linarith
    have h₂ : 0 < 1 / 2 - σ := sub_pos.mpr hσ
    have hε : Tendsto ε (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous ε :=
        continuous_const.mul ((continuous_id.rpow_const fun _ => Or.inr h₁.le).add
          (continuous_id.rpow_const fun _ => Or.inr h₂.le))
      simpa only [ContinuousWithinAt, ε, Real.zero_rpow h₁.ne', Real.zero_rpow h₂.ne',
        add_zero, mul_zero] using hc.continuousAt.continuousWithinAt (s := Ioc (0 : ℝ) T) (x := 0)
    have hEnvelope : ∀ᶠ t in 𝓝[Ioc 0 T] (0 : ℝ), ∀ x, ‖U t x - g t x‖ ≤ ε t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)]
        with t ht htτ x
      rw [hEq t ht x, (hg t ht).1 x]
      exact hEst Lreg hL t ⟨ht.1, htτ.le⟩ x
    obtain ⟨Z, hZ, hZ₀, hRep⟩ :=
      RoughDeTurckResearch.exists_isContNegHolderOn_of_eventually_norm_sub_le
        (neg_lt_zero.mpr hκ) hT.le hW (fun t ht => (hg t ht).2) hU hEnvelope hε
    exact ⟨Z, hZ, hZ₀.trans hW₀, fun t ht => by
      simpa only [funext (hEq t ht)] using hRep t ht⟩
  · obtain ⟨C, hC, hSmooth⟩ :=
      exists_norm_le_rpow_of_isCovHeatPropagation_of_integrable S hσ₀ hσ hT hFlow hDF
    let M := (∫ y, ‖h₀ y‖ ^ r) ^ (1 / r)
    have hM : 0 ≤ M := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
    refine ⟨C * M * T ^ (κ / 2 - 1 / r), fun t ht x => ?_⟩
    calc
      _ ≤ t ^ (κ / 2) * (C * t ^ (-(1 / r)) * M) :=
        mul_le_mul_of_nonneg_left (hSmooth hr hh₀ hD₀ hL ht (ht.2.trans hT₁) x)
          (Real.rpow_nonneg ht.1.le _)
      _ = C * M * t ^ (κ / 2 - 1 / r) := by
        rw [sub_eq_add_neg, Real.rpow_add ht.1]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr hκr.le))
        (mul_nonneg (zero_le_one.trans hC) hM)

end YangMillsGlobal.Proofs

end
