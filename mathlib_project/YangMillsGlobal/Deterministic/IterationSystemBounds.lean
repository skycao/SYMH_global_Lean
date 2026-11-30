/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationBackground
public import YangMillsGlobal.Frozen.Section5.ConnectionEnergyNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.HiggsRemainderNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.IsRegularLinearHiggs

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.SystemShortTimeRegularity
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.Section5.HiggsRemainderBounds
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison

/-! # Deterministic system bounds for the global iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev timePower (t p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ p)

private theorem timePower_mul {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    timePower t p * timePower t q = timePower t (p + q) := by
  rw [timePower, timePower, timePower, Real.rpow_add ht,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]

private theorem timePower_pow {t : ℝ} (ht : 0 < t) (p : ℝ) (k : ℕ) :
    timePower t p ^ k = timePower t (p * k) := by
  rw [timePower, timePower, Real.rpow_mul_natCast ht.le,
    ENNReal.ofReal_pow (Real.rpow_nonneg ht.le _)]

private theorem timePower_le_of_exponent_le {t p q : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hpq : q ≤ p) : timePower t p ≤ timePower t q :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hpq)

private theorem timePower_mul_ofReal {t K p : ℝ} (hK : 0 ≤ K) :
    ENNReal.ofReal K * timePower t p = ENNReal.ofReal (K * t ^ p) :=
  (ENNReal.ofReal_mul hK).symm

private theorem iteration_background_loss (S : YMHSetting n 𝔤 V)
    {C₀ a T KB : ℝ} (hC₀ : 0 ≤ C₀) (ha : 0 < a) (hKB : 0 < KB)
    {κ : ℝ} {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤}
    (hLoss : gronwallPertLoss S C₀ T Bs 100 ≤ timePower T (-a))
    (hBg : IterationBackgroundBounds S κ C₀ a T KB Bs B U L)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (k : ℕ) :
    gronwallPertLoss S C₀ t B k ≤ ENNReal.ofReal (KB ^ (k + 1)) *
      timePower t (-a - a / 10 * k) := by
  have hG : gronwallFactor C₀ (fun s => curvature S (B s)) 0 t ≤
      ENNReal.ofReal KB * timePower t (-a) := by
    refine (hBg.gronwall t ht).trans (mul_le_mul' le_rfl ?_)
    exact (gronwallFactor_le_gronwallPertLoss S C₀ t Bs 100).trans
      ((gronwallPertLoss_mono_horizon S hC₀ Bs 100 ht.2).trans (hLoss.trans
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by linarith)))))
  have hY := hBg.second t ht
  rw [← timePower_mul_ofReal hKB.le] at hY
  unfold gronwallPertLoss
  refine (mul_le_mul' hG (pow_le_pow_left' hY k)).trans_eq ?_
  rw [mul_pow, timePower_pow ht.1, mul_mul_mul_comm, timePower_mul ht.1,
    pow_succ', ENNReal.ofReal_mul hKB.le, ENNReal.ofReal_pow hKB.le]
  congr 2
  ring

private theorem iteration_regular_budget {t T d p : ℝ} {A : ℝ≥0∞}
    (ht : t ∈ Ioc 0 T) (hd : d ≤ 1 / 2)
    (hA : timePower T (1 / 2) * A ≤ timePower T d) :
    timePower t p * A ≤ timePower t (p + (d - 1 / 2)) := by
  have hA' : A ≤ timePower T (d - 1 / 2) := by
    have hh := mul_le_mul' (le_refl (timePower T (-(1 / 2)))) hA
    have hT := ht.1.trans_le ht.2
    rw [← mul_assoc, timePower_mul hT, neg_add_cancel,
      show timePower T 0 = 1 by simp [timePower], one_mul, timePower_mul hT] at hh
    simpa only [sub_eq_add_neg, add_comm] using hh
  calc
    _ ≤ timePower t p * timePower t (d - 1 / 2) :=
      mul_le_mul' le_rfl (hA'.trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (sub_nonpos.mpr hd))))
    _ = _ := timePower_mul ht.1 _ _

private theorem iteration_data_bounds (S : YMHSetting n 𝔤 V)
    {γ₀ γ₁ a ϰ T t : ℝ} (hp : IterationParameterBounds γ₀ γ₁ a ϰ)
    (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V} :
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let A := eLpNorm h₀ (ENNReal.ofReal r) volume
    let R := covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀
    timePower T (1 / 2) * A ≤ timePower T ((γ₀ - 2) / 100) →
    covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ timePower T (-2 * a) →
      timePower t (1 / 2 - 1 / r) * A ≤ timePower t ((γ₀ - 2) / 100 - 1 / r) ∧
      R ≤ timePower t (-2 * a) ∧
      timePower t (1 / 2 - 1 / r) * A + timePower t ((1 - κ) / 2) * R ≤
        2 * timePower t (γ₁ - 4 + 11 * a) := by
  intro κ r A R hA hR
  have hr := hp.inv_r_lt
  have hk := hp.kappa_lt_half
  have ha := hp.a_pos
  have hjet := hp.jet_second_term
  change 1 / r < κ / 2 at hr
  change κ < 1 / 2 at hk
  change (γ₀ - 2) / 50 - 2 / r + κ + 4 * a ≤ 1 at hjet
  have heq : 2 / r = 2 * (1 / r) := (mul_one_div _ _).symm
  have hd : (γ₀ - 2) / 100 ≤ 1 / 2 := by rw [heq] at hjet; linarith
  have hreg := iteration_regular_budget (p := 1 / 2 - 1 / r) ht hd hA
  rw [show 1 / 2 - 1 / r + ((γ₀ - 2) / 100 - 1 / 2) =
    (γ₀ - 2) / 100 - 1 / r by ring] at hreg
  have hrough : R ≤ timePower t (-2 * a) :=
    (covHolderNorm_mono_horizon (higgsAct S) ht.1 ht.2).trans (hR.trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by linarith))))
  refine ⟨hreg, hrough, ?_⟩
  rw [two_mul]
  apply add_le_add
  · exact hreg.trans (timePower_le_of_exponent_le ht.1 ht₁
      (by linarith [hp.regular_smallness_gain]))
  · refine (mul_le_mul' le_rfl hrough).trans ?_
    rw [timePower_mul ht.1]
    exact timePower_le_of_exponent_le ht.1 ht₁ (by linarith [hp.rough_smallness_gain])


omit [FiniteDimensional ℝ 𝔤] in
private theorem iteration_mixedNorm_congr {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T : ℝ} {u v : ℝ → Torus2 → E} (huv : EqOn u v (Ioc 0 T))
    (p q : ℝ≥0∞) (weight : ℝ → ℝ) (j : ℕ) :
    weightedDerivativeMixedNorm act B T p q weight u j =
      weightedDerivativeMixedNorm act B T p q weight v j := by
  unfold weightedDerivativeMixedNorm
  refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [huv hs]

private theorem iteration_classical_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A A' : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E} {T : ℝ}
    {I : Set ℝ} (hI : I ⊆ Ioc 0 T) (hA : ∀ s ∈ I, A s = A' s)
    (hu : IsClassicalSolOn A (Ioc 0 T) u) : IsClassicalSolOn A' I u := by
  refine ⟨hu.1.mono (prod_mono_left hI), fun s hs x => ?_⟩
  rw [← hA s (interior_subset hs)]
  exact hu.2 s (interior_mono hI hs) x

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem iteration_trace_restrict {r T t : ℝ} {u : ℝ → Torus2 → V} {u₀ : Torus2 → V}
    (hu : HasLpInitialTrace r T u u₀) (ht : t ≤ T) : HasLpInitialTrace r t u u₀ :=
  ⟨hu.1, hu.2.mono_left (nhdsWithin_mono 0 (Ioc_subset_Ioc_right ht))⟩

private theorem iteration_background_divergence (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let M (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hM (i : Fin 2) : M i ≠ ⊤ :=
    ((Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt hB.2.2).ne
  refine ⟨(M 1).toReal + (M 0).toReal, fun t ht x => ?_⟩
  have hPoint (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (M i).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (hM i)).mp
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hPoint 1) (hPoint 0)

private theorem iteration_roughHeat_unique (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκhalf : κ < 1 / 2) (hT : 0 < T)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) {u₀ : TestDual V}
    {u v : ℝ → Torus2 → V} (hu : IsCovHeatPropagation (higgsAct S) κ T B u₀ u)
    (hv : IsCovHeatPropagation (higgsAct S) κ T B u₀ v) :
    EqOn u v (Ioc 0 T) := by
  have hu₀ : u₀ ∈ negHolderSpace (-κ) := by
    obtain ⟨U, hU, rfl, _⟩ := hu.2.1
    exact hU.1 0 ⟨le_rfl, hT.le⟩
  exact (exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκhalf hT hB.1.2.1
    (iteration_background_divergence S hB) hu₀).2.2 u v hu hv

private theorem iteration_regularHeat_unique (S : YMHSetting n 𝔤 V)
    {r T : ℝ} (hr : 1 ≤ r) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u v : ℝ → Torus2 → V} {h₀ : Torus2 → V}
    (hu : IsRegularLinearHiggs S r T B h₀ u) (hv : IsRegularLinearHiggs S r T B h₀ v) :
    EqOn u v (Ioc 0 T) := by
  let act := higgsAct S
  let q := ENNReal.ofReal r
  have hq : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hr
  let w := u - v
  have hCont (s : ℝ) (hs : s ∈ Ioc 0 T) : Continuous (w s) :=
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp
      (contDiff_torusLift_slice (hu.1.1.sub hv.1.1) hs).continuous
  have hTrace : Tendsto (fun s => eLpNorm (w s) q volume) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
    have hsum := hu.2.2.add hv.2.2
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun s => ?_)
    change eLpNorm (u s - v s) q volume ≤ _
    rw [← sub_sub_sub_cancel_right (u s) (v s) h₀]
    exact eLpNorm_sub_le hq
  obtain ⟨kernel, hKernel⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hB).1
  intro t ht
  have hContraction (s : ℝ) (hs : s ∈ Ioo 0 t) :
      eLpNorm (w t) q volume ≤ eLpNorm (w s) q volume := by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hsub : Icc s T ⊆ Ioc 0 T := fun _ h => ⟨hs.1.trans_le h.1, h.2⟩
    have hB' := hB.1.mono (prod_mono_left (t := (univ : Set (Fin 2 → ℝ))) hsub)
    have hw' : IsClassicalSolOn (fun b => covLap act (B b)) (Icc s T) w := by
      have hu' := iteration_classical_restrict hsub (fun _ _ => rfl) hu.1
      have hv' := iteration_classical_restrict hsub (fun _ _ => rfl) hv.1
      refine ⟨hu'.1.sub hv'.1, fun b hb x => ?_⟩
      have hSlice := interior_subset hb
      change HasDerivAt (fun r => u r x - v r x) (covLap act (B b) (u b - v b) x) b
      rw [covLap_sub_of_contDiff act
        (contDiff_torusLift_slice (hB'.of_le (by simp)) hSlice)
        (contDiff_torusLift_slice (hu'.1.of_le (by simp)) hSlice)
        (contDiff_torusLift_slice (hv'.1.of_le (by simp)) hSlice), Pi.sub_apply]
      exact (hu'.2 b hb x).sub (hv'.2 b hb x)
    have hInit := contDiff_torusLift_slice (f := w) (hu.1.1.sub hv.1.1) (Ioo_subset_Ioc_self hsT)
    obtain ⟨W, hW, hW₀, hRep⟩ := hKernel.2 s hsT (w s) hInit
    have hEq := eqOn_isClassicalSolOn_covLap act S.inner_rhoStar_left hsT.2 hB' hw' hW
      hW₀.symm (show t ∈ Icc s T from ⟨hs.2.le, ht.2⟩)
    have hFormula : w t = fun x => ∫ y, kernel s y t x (w s y) :=
      hEq.trans (funext (hRep t ⟨hs.2, ht.2⟩))
    rw [hFormula]
    exact eLpNorm_integral_covHeatKernel_apply_le S act S.inner_rhoStar_left hB hKernel
      hs.1 hs.2 ht.2 ⟨w s, hCont s (Ioo_subset_Ioc_self hsT)⟩ hq
  have hle : eLpNorm (w t) q volume ≤ 0 := by
    have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioc 0 T] (0 : ℝ) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ioc_self))
    apply ge_of_tendsto (hTrace.mono_left hFilter)
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs using hContraction s hs
  have hzero := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').mp
    (le_antisymm hle zero_le)
  have heq := ((hCont t ht).ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hzero
  exact sub_eq_zero.mp (show u t - v t = 0 from heq)

private theorem iteration_eLpNorm_top_eq {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    eLpNorm f ⊤ volume = ⨆ x, ‖f x‖ₑ := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x =>
    le_iSup (fun y => ‖f y‖ₑ) x)) (iSup_le fun x => ?_)
  let A := eLpNormEssSup f volume
  have hEq : (fun y => min ‖f y‖ₑ A) =ᵐ[volume] (fun y => ‖f y‖ₑ) :=
    (enorm_ae_le_eLpNormEssSup f volume).mono fun _ hy => min_eq_left hy
  exact min_eq_left_iff.mp (congrFun (((hf.enorm.inf continuous_const).ae_eq_iff_eq
    (volume : Measure Torus2) hf.enorm).mp hEq) x)

omit [FiniteDimensional ℝ 𝔤] in
private theorem iteration_orderZero_mixedNorm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T : ℝ} (hT : 0 < T) {u : ℝ → Torus2 → E} {weight : ℝ → ℝ}
    (hu : Continuous (fun z : Ioc 0 T × Torus2 => weight z.1 • u z.1 z.2)) :
    weightedDerivativeMixedNorm act B T ⊤ ⊤ weight u 0 =
      ⨆ s ∈ Ioc 0 T, ⨆ x, ‖weight s • u s x‖ₑ := by
  let U : C(Ioc 0 T × Torus2, E) := ⟨_, hu⟩
  let g (s : ℝ) := eLpNorm (fun x => weight s • u s x) ⊤ volume
  have hs (s : Ioc 0 T) : g s = ⨆ x, ‖weight s • u s x‖ₑ :=
    iteration_eLpNorm_top_eq (U.curry s).continuous
  have hg : ContinuousOn g (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine U.curry.continuous.enorm.congr (fun s => ?_)
    change ‖U.curry s‖ₑ = g s
    rw [ContinuousMap.enorm_eq_iSup_enorm, hs]
    rfl
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, weightedWordMixedNorm, covariantDerivativeWord]
  change eLpNorm g ⊤ (volume.restrict (Ioc 0 T)) = _
  rw [eLpNorm_exponent_top (hg.aestronglyMeasurable measurableSet_Ioc)]
  refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs' => ?_)) ?_
  · rw [enorm_eq_self, hs ⟨s, hs'⟩]
    exact le_iSup_of_le s (le_iSup_of_le hs' le_rfl)
  · let A := eLpNormEssSup g (volume.restrict (Ioc 0 T))
    have heq : (fun s => min (g s) A) =ᵐ[volume.restrict (Ioc 0 T)] g :=
      (enorm_ae_le_eLpNormEssSup g _).mono fun _ hs' => min_eq_left (by simpa using hs')
    have hClosure : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
      rw [interior_Ioc, closure_Ioo hT.ne]
      exact Ioc_subset_Icc_self
    refine iSup₂_le fun s hs' => ?_
    rw [← hs ⟨s, hs'⟩]
    exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq heq (hg.inf continuousOn_const) hg hClosure hs')

private theorem iteration_orderZero_weight_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T p : ℝ} {u : ℝ → Torus2 → E}
    (hu : Continuous (fun z : Ioc 0 T × Torus2 => u z.1 z.2)) :
    Continuous (fun z : Ioc 0 T × Torus2 => (z.1 : ℝ) ^ p • u z.1 z.2) :=
  (continuous_subtype_val.comp continuous_fst |>.rpow_const
    (fun z => Or.inl z.1.property.1.ne')).smul hu


private theorem iteration_scaled_smallness (S : YMHSetting n 𝔤 V)
    {C₀ κ r a g KB t : ℝ} (hKB : 0 < KB) (ha : 0 < a) (ht : 0 < t) (ht₁ : t ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    (hLoss : gronwallPertLoss S C₀ t B 10 ≤ ENNReal.ofReal (KB ^ 11) * timePower t (-2 * a))
    (hQ : timePower t (1 / 2 - 1 / r) * eLpNorm h₀ (ENNReal.ofReal r) volume +
      timePower t ((1 - κ) / 2) * covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀ ≤
        2 * timePower t (g + 11 * a)) :
    deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
      ENNReal.ofReal ((2 * KB ^ 11) * t ^ g) := by
  unfold deterministicSmallness
  refine (mul_le_mul' hLoss hQ).trans ?_
  rw [← timePower_mul_ofReal (by positivity : 0 ≤ 2 * KB ^ 11),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [mul_mul_mul_comm, timePower_mul ht]
  exact mul_le_mul' (by rw [mul_comm]) (timePower_le_of_exponent_le ht
    ht₁ (by linarith))

private theorem iteration_connection_continuity_bound (S : YMHSetting n 𝔤 V)
    {r κ γ₀ a Ksys KB t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hKsys : 0 < Ksys) (hKB : 0 < KB)
    (hjet : (γ₀ - 2) / 50 - 2 / r + κ + 4 * a ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {C₀ : ℝ} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    {C : ℝ → Torus2 → OneFormVal 𝔤}
    (hLoss : gronwallPertLoss S C₀ t B 10 ≤ ENNReal.ofReal (KB ^ 11) * timePower t (-2 * a))
    (hA : timePower t (1 / 2 - 1 / r) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
      timePower t ((γ₀ - 2) / 100 - 1 / r))
    (hR : covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀ ≤ timePower t (-2 * a))
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal Ksys * gronwallPertLoss S C₀ t B 10 *
        (timePower t (1 / 2 - 2 / r) * eLpNorm h₀ (ENNReal.ofReal r) volume ^ 2 +
         timePower t (1 / 2 - κ) * covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀ ^ 2)) :
    deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal ((2 * (Ksys * KB ^ 11)) * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 -
        2 * a - 2 / r)) := by
  let A := eLpNorm h₀ (ENNReal.ofReal r) volume
  let R := covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀
  let j := -(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 / r
  have hA' : timePower t (1 / 2 - 2 / r) * A ^ 2 ≤ timePower t j := by
    have hh := mul_le_mul' (le_refl (timePower t (-(1 / 2))))
      (pow_le_pow_left' hA 2)
    rw [mul_pow, ← mul_assoc, timePower_pow ht, timePower_mul ht,
      timePower_pow ht, timePower_mul ht] at hh
    rw [show -(1 / 2 : ℝ) + (1 / 2 - 1 / r) * (2 : ℕ) = 1 / 2 - 2 / r by norm_num; ring,
      show -(1 / 2 : ℝ) + ((γ₀ - 2) / 100 - 1 / r) * (2 : ℕ) = j by dsimp [j]; ring] at hh
    exact hh
  have hR' : timePower t (1 / 2 - κ) * R ^ 2 ≤ timePower t j := by
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hR 2)).trans ?_
    rw [timePower_pow ht, timePower_mul ht]
    exact timePower_le_of_exponent_le ht ht₁ (by dsimp only [j]; norm_num; linarith)
  have hSum : timePower t (1 / 2 - 2 / r) * A ^ 2 + timePower t (1 / 2 - κ) * R ^ 2 ≤
      (2 : ℝ≥0∞) * timePower t j := by rw [two_mul]; exact add_le_add hA' hR'
  refine hC.trans ((mul_le_mul' (mul_le_mul' le_rfl hLoss) hSum).trans_eq ?_)
  rw [← timePower_mul_ofReal (by positivity : 0 ≤ 2 * (Ksys * KB ^ 11)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul hKsys.le]
  calc
    _ = (2 * (ENNReal.ofReal Ksys * ENNReal.ofReal (KB ^ 11))) *
        (timePower t (-2 * a) * timePower t j) := by ac_rfl
    _ = _ := by
      rw [timePower_mul ht]
      congr 2
      dsimp only [j]
      ring

private theorem iteration_remainder_coefficient {κ a g KB Krem t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hKB : 0 < KB) (hKrem : 0 < Krem)
    (hg : κ / 2 + 2 * a ≤ g) :
    ENNReal.ofReal Krem * ENNReal.ofReal ((2 * KB ^ 11) * t ^ g) ^ 2 *
      timePower t (-κ / 2) * timePower t (-2 * a) ≤
      ENNReal.ofReal ((Krem * (2 * KB ^ 11) ^ 2) * t ^ g) := by
  have hBase : 0 ≤ 2 * KB ^ 11 := by positivity
  rw [← timePower_mul_ofReal hBase, ← timePower_mul_ofReal (by positivity :
    0 ≤ Krem * (2 * KB ^ 11) ^ 2), ENNReal.ofReal_mul hKrem.le, ENNReal.ofReal_pow hBase,
    mul_pow, timePower_pow ht]
  calc
    _ = (ENNReal.ofReal Krem * ENNReal.ofReal (2 * KB ^ 11) ^ 2) *
        ((timePower t (g * (2 : ℕ)) * timePower t (-κ / 2)) * timePower t (-2 * a)) := by ac_rfl
    _ ≤ _ := by
      rw [timePower_mul ht, timePower_mul ht]
      exact mul_le_mul' le_rfl (timePower_le_of_exponent_le ht ht₁ (by norm_num; linarith))

private theorem iteration_current_coefficient {κ a g KB Krem D t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hKB : 0 < KB) (hKrem : 0 < Krem) (hD : 0 ≤ D)
    (hg : 0 ≤ g + κ / 2 + 2 * a) (hgain : g / 2 ≤ g + 11 * a - a / 5 - κ / 2 - 2 * a) :
    ENNReal.ofReal Krem * (ENNReal.ofReal KB * timePower t (-a / 10)) ^ 2 *
      (timePower t (-κ / 2) * timePower t (-2 * a) + ENNReal.ofReal (D * t ^ g)) *
      (2 * timePower t (g + 11 * a)) ≤
        ENNReal.ofReal ((Krem * KB ^ 2 * (1 + D) * 2) * t ^ (g / 2)) := by
  rw [timePower_mul ht, ← timePower_mul_ofReal hD]
  have hAdd : timePower t (-κ / 2 + -2 * a) + ENNReal.ofReal D * timePower t g ≤
      ENNReal.ofReal (1 + D) * timePower t (-κ / 2 + -2 * a) := by
    rw [ENNReal.ofReal_add zero_le_one hD, ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul' le_rfl
      (timePower_le_of_exponent_le ht ht₁ (by linarith)))
  refine (mul_le_mul' (mul_le_mul' le_rfl hAdd) le_rfl).trans ?_
  rw [mul_pow, timePower_pow ht, ← ENNReal.ofReal_pow hKB.le,
    ← timePower_mul_ofReal (by positivity : 0 ≤ Krem * KB ^ 2 * (1 + D) * 2)]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Krem * KB ^ 2 * (1 + D)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ Krem * KB ^ 2),
    ENNReal.ofReal_mul hKrem.le, ENNReal.ofReal_ofNat]
  calc
    _ = (ENNReal.ofReal Krem * ENNReal.ofReal (KB ^ 2) * ENNReal.ofReal (1 + D) * 2) *
        ((timePower t ((-a / 10) * (2 : ℕ)) * timePower t (-κ / 2 + -2 * a)) *
          timePower t (g + 11 * a)) := by ac_rfl
    _ ≤ _ := by
      rw [timePower_mul ht, timePower_mul ht]
      exact mul_le_mul' le_rfl (timePower_le_of_exponent_le ht ht₁ (by norm_num; linarith))

private theorem iteration_linear_coefficient {a g KB Krem t : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hKB : 0 < KB) (hKrem : 0 < Krem)
    (hgain : g ≤ -(5 / 2 : ℝ) * a + (g + 11 * a) * 2) :
    ENNReal.ofReal Krem * (ENNReal.ofReal (KB ^ 16) * timePower t (-(5 / 2 : ℝ) * a)) *
      (2 * timePower t (g + 11 * a)) ^ 2 ≤
        ENNReal.ofReal ((4 * (Krem * KB ^ 16)) * t ^ g) := by
  rw [mul_pow, timePower_pow ht, ← timePower_mul_ofReal
    (by positivity : 0 ≤ 4 * (Krem * KB ^ 16)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul hKrem.le, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
  calc
    _ = (4 * (ENNReal.ofReal Krem * ENNReal.ofReal (KB ^ 16))) *
        (timePower t (-(5 / 2 : ℝ) * a) * timePower t ((g + 11 * a) * (2 : ℕ))) := by ac_rfl
    _ ≤ _ := by
      rw [timePower_mul ht]
      exact mul_le_mul' le_rfl (timePower_le_of_exponent_le ht ht₁ (by simpa using hgain))


private theorem iteration_rough_heat_weighted_bound (S : YMHSetting n 𝔤 V)
    {κ a T : ℝ} (hκ : 0 < κ) (hκhalf : κ < 1 / 2) (ha : 0 < a)
    (hT : 0 < T) (hT₁ : T ≤ 1)
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) {u₀ : TestDual V}
    {u : ℝ → Torus2 → V} (hu : IsCovHeatPropagation (higgsAct S) κ T B u₀ u)
    (hR : covHolderNorm (higgsAct S) κ (-κ) T B u₀ ≤ timePower T (-2 * a)) :
    weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
      (fun s => s ^ (κ / 2 + 2 * a)) u 0 ≤ 1 := by
  let D := fun s i => covD (higgsAct S) (B s) i
  have hNorm : covHolderNormOf D (-κ) T u ≤ covHolderNorm (higgsAct S) κ (-κ) T B u₀ :=
    le_iInf fun v => le_iInf fun hv => (covHolderNormOf_congr_Ioc D _ _
      (iteration_roughHeat_unique S hκ hκhalf hT hB hu hv)).le
  have hc := continuous_torusLift_slab (f := u) hu.1.1.continuousOn
  rw [iteration_orderZero_mixedNorm_eq _ _ hT (iteration_orderZero_weight_continuous hc)]
  refine iSup₂_le fun s hs => iSup_le fun x => ?_
  have hpoint : timePower s (κ / 2) * ‖u s x‖ₑ ≤ timePower T (-2 * a) := by
    refine le_trans ?_ (hNorm.trans hR)
    unfold covHolderNormOf
    apply le_max_of_le_left
    refine le_iSup_of_le s (le_iSup_of_le hs ?_)
    rw [neg_neg, min_eq_left (Real.rpow_le_one hs.1.le (hs.2.trans hT₁) (by positivity))]
    exact mul_le_mul' le_rfl (le_iSup (fun y => ‖u s y‖ₑ) x)
  rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
  change timePower s (κ / 2 + 2 * a) * ‖u s x‖ₑ ≤ 1
  rw [add_comm (κ / 2), ← timePower_mul hs.1, mul_assoc]
  refine (mul_le_mul' le_rfl (hpoint.trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hs.1 hs.2 (by linarith))))).trans ?_
  rw [timePower_mul hs.1, show 2 * a + -2 * a = 0 by ring]
  simp [timePower]

private theorem iteration_connection_jet (S : YMHSetting n 𝔤 V)
    {t K b : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 t) B)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 t ×ˢ univ))
    (hNorm : deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C ≤
      ENNReal.ofReal (K * t ^ b)) :
    ∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
      ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
        K * t ^ (b - (w.length : ℝ) / 2) := by
  intro w hw x
  let j : Fin 3 := ⟨w.length, by omega⟩
  let act := oneFormAct S.bracket
  have hJet := shortTime_weightedForceJet_le_of_continuityNorm (a := 0) act ht hB.1 hC
    (hNorm.trans_lt ENNReal.ofReal_lt_top) t ⟨ht, le_rfl⟩ x j
  have hWord : ‖covariantDerivativeWord act (B t) (C t) w x‖ ≤
      deterministicForceJetSize act (B t) (C t) x w.length := by
    unfold deterministicForceJetSize
    refine List.single_le_sum ?_ _
      (List.mem_map.mpr ⟨w, mem_covariantDerivativeWords_iff.mpr rfl, rfl⟩)
    rintro _ hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    exact norm_nonneg _
  have hToReal : (deterministicContinuityNorm act B t 0 C).toReal ≤ K * t ^ b := by
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg ht.le b))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  have hJet' : t ^ ((w.length : ℝ) / 2) * deterministicForceJetSize act (B t) (C t) x w.length ≤
      (deterministicContinuityNorm act B t 0 C).toReal := by
    simpa only [j, add_zero] using hJet
  have hWeighted := (mul_le_mul_of_nonneg_left hWord
    (Real.rpow_nonneg ht.le ((w.length : ℝ) / 2))).trans (hJet'.trans hToReal)
  rw [Real.rpow_sub ht, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by simpa only [mul_comm] using hWeighted)

/-- Internal (#103; TeX L7240–7252, L7290–7315 and L7324–7328). One deterministic system
and its Higgs decomposition satisfy the localized estimates on every prefix. -/
theorem exists_iterationSystemBounds_of_background_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {γ₀ γ₁ a KB : ℝ}, IterationParameterBounds γ₀ γ₁ a ϰ → 0 < KB →
      ∃ T₁ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₁ →
        ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤},
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        IterationBackgroundBounds S κ C₀ a T KB Bs B U L →
        ∀ {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
        covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H h Rlin Plin : ℝ → Torus2 → V),
          IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
          deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
          IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ Rlin ∧
          IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Plin ∧
          IsRegularLinearHiggs S r T B h₀ Plin ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
            (fun s => s ^ (κ / 2 + 2 * a)) Rlin 0 ≤ 1 ∧
          weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
            (fun s => s ^ (-(γ₁ - 4))) (H - Rlin - h) 0 ≤ ENNReal.ofReal K ∧
          ∀ t ∈ Ioc 0 T,
            let N := fun (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) =>
              weightedDerivativeMixedNorm (oneFormAct S.bracket) B t p 2 (fun s => s ^ b)
                (fun s => deterministicHiggsCurrent S ((B + C) s) (u s)) 0
            deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
              ENNReal.ofReal (K * t ^ (γ₁ - 4)) ∧
            connectionEnergyNorm S t B C ≤
              ENNReal.ofReal (K * t ^ (-(11 / 10 : ℝ) * a)) * higgsCurrentForceNorm S t B C H ∧
            (∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
              ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
                K * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r - (w.length : ℝ) / 2)) ∧
            higgsRemainderNorm S t B (H - Rlin - h) ≤ ENNReal.ofReal (K * t ^ (γ₁ - 4)) ∧
            (∀ (p : ℝ≥0∞) (b : ℝ), (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2) →
              N p b H ≤ N p b h + ENNReal.ofReal (K * t ^ ((γ₁ - 4) / 2))) ∧
            weightedDerivativeMixedNorm (higgsAct S) B t ⊤ 4 (fun _ => 1) (h - Plin) 0 ≤
              ENNReal.ofReal (K * t ^ (γ₁ - 4)) * eLpNorm h₀ 4 volume := by
  filter_upwards [exists_deterministicSystemSol_with_estimates S,
    exists_deterministicHiggs_remainder_current_and_linear_bounds S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hExist hRemainder hC₀
  filter_upwards [hExist, hRemainder, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S,
    YangMillsGlobal.largeHiggs_eqOn S] with ϰ hExist hRemainder hUnique hLargeUnique
  intro κ r γ₀ γ₁ a KB hp hKB
  obtain ⟨cSys, hcSys, Ksys, hKsys, hSystem⟩ := hExist
  obtain ⟨cRem, hcRem, Krem, hKrem, hRemainder⟩ := hRemainder
  let g := γ₁ - 4
  let A := 2 * KB ^ 11
  let E := Ksys * KB ^ 2
  let J := 2 * (Ksys * KB ^ 11)
  let D := Krem * A ^ 2
  let I := Krem * KB ^ 2 * (1 + D) * 2
  let M := 4 * (Krem * KB ^ 16)
  let K := A + E + J + D + I + M
  have hg : 0 < g := sub_pos.mpr hp.gammaOne_gt
  have ha := hp.a_pos
  have hκ : 0 < κ := hp.kappa_pos
  have hκhalf : κ < 1 / 2 := hp.kappa_lt_half
  have hκa : κ ≤ a := hp.kappa_le_a
  have hr : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 4).trans hp.r_ge_four
  have hκr : 1 / r < κ / 2 := hp.inv_r_lt
  have hA : 0 < A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hAK : A ≤ K := by dsimp only [K]; linarith
  have hEK : E ≤ K := by dsimp only [K]; linarith
  have hJK : J ≤ K := by dsimp only [K]; linarith
  have hDK : D ≤ K := by dsimp only [K]; linarith
  have hIK : I ≤ K := by dsimp only [K]; linarith
  have hMK : M ≤ K := by dsimp only [K]; linarith
  obtain ⟨T₁, hT₁, hCutoff⟩ := exists_iteration_cutoff_internal (m := 1)
    (fun _ => g) (fun _ => A) (fun _ => min cSys cRem)
    (fun _ => hg) (fun _ => hA.le) (fun _ => lt_min hcSys.1 hcRem.1)
  refine ⟨T₁, hT₁, K, hA.trans_le hAK, ?_⟩
  intro T hT Bs B U L hLoss hBg H₀ Hrough₀ h₀ hSplit hRegBudget hRoughBudget
  have hTle : T ≤ 1 := hT.2.trans (hT₁.2.trans (by norm_num))
  obtain ⟨B₀, hB⟩ := hBg.background
  let R (t : ℝ) := covHolderNorm (higgsAct S) κ (-κ) t B Hrough₀
  let Q (t : ℝ) := timePower t (1 / 2 - 1 / r) * eLpNorm h₀ (ENNReal.ofReal r) volume +
    timePower t ((1 - κ) / 2) * R t
  let F (s : ℝ) := curvature S (B s)
  let small (t : ℝ) := deterministicSmallness S C₀ κ r t B h₀ Hrough₀
  have hLoss10 (t : ℝ) (ht : t ∈ Ioc 0 T) :
      gronwallPertLoss S C₀ t B 10 ≤ ENNReal.ofReal (KB ^ 11) * timePower t (-2 * a) := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat, show -a - a / 10 * 10 = -2 * a by ring]
      using iteration_background_loss S hC₀ ha hKB hLoss hBg ht 10
  have hSmall (t : ℝ) (ht : t ∈ Ioc 0 T) : small t ≤ ENNReal.ofReal (A * t ^ g) :=
    iteration_scaled_smallness S hKB ha ht.1 (ht.2.trans hTle) (hLoss10 t ht)
      (iteration_data_bounds S hp ht (ht.2.trans hTle) hRegBudget hRoughBudget).2.2
  have hCut (t : ℝ) (ht : t ∈ Ioc 0 T) : small t ≤ ENNReal.ofReal (min cSys cRem) :=
    (hSmall t ht).trans (ENNReal.ofReal_le_ofReal (hCutoff t ⟨ht.1, ht.2.trans hT.2⟩ 0))
  obtain ⟨C, H, Rlin, h, _, hSol, hCfin, hHfin, hRlin, hh, hh₀, _, _, _, _⟩ :=
    hRemainder hT.1 hTle hB hSplit
      ((hCut T ⟨hT.1, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  obtain ⟨_, Plin, hPlin, hReg⟩ :=
    exists_regularLinearHiggs_with_covHeatPropagation S hκ hκhalf hr hκr hT.1 hTle hB
      hSplit.1 hSplit.2.1
  have hLinRough := iteration_rough_heat_weighted_bound S hκ hκhalf ha hT.1 hTle hB
    hRlin hRoughBudget
  refine ⟨C, H, h, Rlin, Plin, hSol, hh, hh₀, hCfin, hHfin, hRlin, hPlin, hReg, hLinRough, ?_⟩
  -- The unweighted estimate on each prefix controls the remainder at its right endpoint.
  suffices hLocal : ∀ t ∈ Ioc 0 T,
      let N := fun (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) =>
        weightedDerivativeMixedNorm (oneFormAct S.bracket) B t p 2 (fun s => s ^ b)
          (fun s => deterministicHiggsCurrent S ((B + C) s) (u s)) 0
      small t ≤ ENNReal.ofReal (K * t ^ g) ∧
      connectionEnergyNorm S t B C ≤
        ENNReal.ofReal (K * t ^ (-(11 / 10 : ℝ) * a)) * higgsCurrentForceNorm S t B C H ∧
      (∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
        ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
          K * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r - (w.length : ℝ) / 2)) ∧
      higgsRemainderNorm S t B (H - Rlin - h) ≤ ENNReal.ofReal (K * t ^ g) ∧
      (∀ (p : ℝ≥0∞) (b : ℝ), (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2) →
        N p b H ≤ N p b h + ENNReal.ofReal (K * t ^ (g / 2))) ∧
      weightedDerivativeMixedNorm (higgsAct S) B t ⊤ 4 (fun _ => 1) (h - Plin) 0 ≤
        ENNReal.ofReal (K * t ^ g) * eLpNorm h₀ 4 volume by
    refine ⟨?_, hLocal⟩
    let u := H - Rlin - h
    have hu := (hSol.2.2.1.1.sub hRlin.1.1).sub hh.1.1
    have hc := continuous_torusLift_slab (f := u) hu.continuousOn
    change weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun s => s ^ (-g)) u 0 ≤ _
    rw [iteration_orderZero_mixedNorm_eq _ _ hT.1 (iteration_orderZero_weight_continuous hc)]
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have hUnweighted : weightedDerivativeMixedNorm (higgsAct S) B t ⊤ ⊤
        (fun _ => 1) u 0 ≤ ENNReal.ofReal (K * t ^ g) :=
      le_self_add.trans (hLocal t ht).2.2.2.1
    have hct := continuous_torusLift_slab (f := u)
      (hu.continuousOn.mono (prod_mono_left (Ioc_subset_Ioc_right ht.2)))
    have hEq := iteration_orderZero_mixedNorm_eq (higgsAct S) B ht.1
      (weight := fun _ => 1) (by simpa only [one_smul] using hct)
    rw [hEq] at hUnweighted
    have hpt : ‖u t x‖ₑ ≤ ENNReal.ofReal (K * t ^ g) := by
      simpa only [one_smul] using (le_iSup_of_le t
        (le_iSup_of_le (show t ∈ Ioc 0 t from ⟨ht.1, le_rfl⟩) (le_iSup _ x))).trans hUnweighted
    rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    change timePower t (-g) * ‖u t x‖ₑ ≤ ENNReal.ofReal K
    refine (mul_le_mul' le_rfl hpt).trans_eq ?_
    rw [← timePower_mul_ofReal (hA.trans_le hAK).le, mul_left_comm, timePower_mul ht.1,
      neg_add_cancel]
    simp [timePower]
  intro t ht N
  have ht₁ := ht.2.trans hTle
  have hbt := isDeterministicBackground_mono_horizon hB ht.1 ht.2
  have hst := isDeterministicSystemSol_mono_horizon hSol ht.1 ht.2
  have hCft := (deterministicContinuityNorm_mono_horizon
    (oneFormAct S.bracket) B 0 C ht.2).trans_lt hCfin
  have hHft := (deterministicContinuityNorm_mono_horizon
    (higgsAct S) B κ H ht.2).trans_lt hHfin
  have htData := iteration_data_bounds S hp ht ht₁ hRegBudget hRoughBudget
  -- The A-026 witness on the prefix agrees with the restriction of the S5 witness.
  obtain ⟨Ct, Ht, hSys, _, _, hCtNorm, hHtNorm, hEnergy⟩ :=
    hSystem ht.1 ht₁ hbt hSplit
      ((hCut t ht).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hFinite := deterministicSystem_estimate_rhs_lt_top (K := Ksys) hC₀ ht.1 (hCut t ht)
  have hEqSys := hUnique ht.1 ht₁ hbt hst hSys hCft (hCtNorm.trans_lt hFinite.1)
    hHft (hHtNorm.trans_lt hFinite.2)
  have hCEq : EqOn C Ct (Ioc 0 t) := fun _ hs => (hEqSys _ hs).1
  have hHEq : EqOn H Ht (Ioc 0 t) := fun _ hs => (hEqSys _ hs).2
  have hNormEq := deterministicContinuityNorm_congr_of_eqOn (oneFormAct S.bracket) B 0
    (fun s hs => hCEq hs)
  have hConnNorm := iteration_connection_continuity_bound S ht.1 ht₁ hKsys hKB
    hp.jet_second_term (hLoss10 t ht) htData.1 htData.2.1 hCtNorm
  rw [← hNormEq] at hConnNorm
  have hJet := iteration_connection_jet S ht.1 hJ hbt.1.2.1 hst.2.1.1 hConnNorm
  have hEnergyCoeff :
      gronwallFactor C₀ F 0 t * (1 + curvNorm S B F 0 t 0) ≤
        ENNReal.ofReal (KB ^ 2) * timePower t (-(11 / 10 : ℝ) * a) := by
    refine (mul_le_mul' le_rfl (add_le_add le_rfl
      (curvNorm_mono_k S B F 0 t (by decide : 0 ≤ 2)))).trans ?_
    simpa only [gronwallPertLoss, pow_one, Nat.reduceAdd, Nat.cast_one, mul_one,
      show -a - a / 10 = -(11 / 10 : ℝ) * a by ring] using
      iteration_background_loss S hC₀ ha hKB hLoss hBg ht 1
  have hEnergyEq : connectionEnergyNorm S t B C = connectionEnergyNorm S t B Ct :=
    iSup_congr fun j => iteration_mixedNorm_congr _ _ hCEq _ _ _ j
  have hCurrentEq : higgsCurrentForceNorm S t B C H = higgsCurrentForceNorm S t B Ct Ht := by
    have hEq : EqOn (fun s => deterministicHiggsCurrent S (B s + C s) (H s))
        (fun s => deterministicHiggsCurrent S (B s + Ct s) (Ht s)) (Ioc 0 t) := fun s hs => by
      simp only [hCEq hs, hHEq hs]
    exact congrArg₂ (· + ·) (iteration_mixedNorm_congr _ _ hEq _ _ _ 0)
      (iteration_mixedNorm_congr _ _ hEq _ _ _ 0)
  have hCoefficient {d p : ℝ} (hd : d ≤ K) :
      ENNReal.ofReal (d * t ^ p) ≤ ENNReal.ofReal (K * t ^ p) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg ht.1.le _))
  refine ⟨(hSmall t ht).trans (hCoefficient hAK), ?_, ?_, ?_⟩
  · rw [hEnergyEq, hCurrentEq]
    apply hEnergy.trans
    rw [mul_assoc (ENNReal.ofReal Ksys)]
    refine mul_le_mul' ((mul_le_mul' le_rfl hEnergyCoeff).trans ?_) le_rfl
    rw [← timePower_mul_ofReal (hA.trans_le hAK).le, ← mul_assoc, ← ENNReal.ofReal_mul hKsys.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hEK) le_rfl
  · intro w hw x
    exact (hJet w hw x).trans (mul_le_mul_of_nonneg_right hJK (Real.rpow_nonneg ht.1.le _))
  · obtain ⟨Cr, Hr, Lr, hLarge, Lreg, hSr, hCrFin, hHrFin, hLr,
      hLargeSol, _, hLreg, hRem, hCurrent, hLinear⟩ :=
        hRemainder ht.1 ht₁ hbt hSplit
          ((hCut t ht).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have hEqRem := hUnique ht.1 ht₁ hbt hst hSr hCft hCrFin hHft hHrFin
    have hCrEq : EqOn C Cr (Ioc 0 t) := fun _ hs => (hEqRem _ hs).1
    have hHrEq : EqOn H Hr (Ioc 0 t) := fun _ hs => (hEqRem _ hs).2
    have hLarge' : IsLargeHiggs S r t B Cr h₀ h :=
      ⟨iteration_classical_restrict (Ioc_subset_Ioc_right ht.2) (fun s hs => by rw [hCrEq hs])
          hh.1, iteration_trace_restrict hh.2 ht.2⟩
    have hhEq : EqOn h hLarge (Ioc 0 t) := fun _ hs =>
      hLargeUnique ht.1 ht₁ hbt hSr hLarge' hLargeSol _ hs
    have hLrEq := iteration_roughHeat_unique S hκ hκhalf ht.1 hbt
      (isCovHeatPropagation_mono_horizon ht.1 ht.2 hRlin) hLr
    have hReg' : IsRegularLinearHiggs S r t B h₀ Plin :=
      ⟨iteration_classical_restrict (Ioc_subset_Ioc_right ht.2) (fun _ _ => rfl) hReg.1,
        iteration_trace_restrict hReg.2 ht.2⟩
    have hRegEq := iteration_regularHeat_unique S hr ht.1 hbt.1.2.1 hReg' hLreg
    have hRemEq : EqOn (H - Rlin - h) (Hr - Lr - hLarge) (Ioc 0 t) := fun s hs => by
      simp only [Pi.sub_apply, hHrEq hs, hLrEq hs, hhEq hs]
    have hNormRemEq : higgsRemainderNorm S t B (H - Rlin - h) =
        higgsRemainderNorm S t B (Hr - Lr - hLarge) :=
      congrArg₂ (· + ·) (iteration_mixedNorm_congr _ _ hRemEq _ _ _ 0)
        (iteration_mixedNorm_congr _ _ hRemEq _ _ _ 1)
    have hRemD : higgsRemainderNorm S t B (Hr - Lr - hLarge) ≤ ENNReal.ofReal (D * t ^ g) := by
      have hBound := iteration_remainder_coefficient (κ := κ) (a := a) (g := g) ht.1 ht₁ hKB hKrem
        (by have := hp.current_gamma_gain; dsimp only [g]; linarith)
      exact hRem.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
        (pow_le_pow_left' (hSmall t ht) 2)) le_rfl) htData.2.1).trans hBound)
    refine ⟨?_, ?_, ?_⟩
    · rw [hNormRemEq]
      exact hRemD.trans (hCoefficient hDK)
    · intro p b hp'
      have hJH : EqOn (fun s => deterministicHiggsCurrent S ((B + C) s) (H s))
          (fun s => deterministicHiggsCurrent S (B s + Cr s) (Hr s)) (Ioc 0 t) := fun s hs => by
        simp only [Pi.add_apply, hCrEq hs, hHrEq hs]
      have hJh : EqOn (fun s => deterministicHiggsCurrent S ((B + C) s) (h s))
          (fun s => deterministicHiggsCurrent S (B s + Cr s) (hLarge s)) (Ioc 0 t) := fun s hs => by
        simp only [Pi.add_apply, hCrEq hs, hhEq hs]
      dsimp only [N]
      rw [iteration_mixedNorm_congr _ _ hJH, iteration_mixedNorm_congr _ _ hJh]
      refine (hCurrent _ (mul_nonneg hD (Real.rpow_nonneg ht.1.le _)) hRemD p b hp').trans ?_
      apply add_le_add le_rfl
      have hPoly : 1 + curvNorm S B F 0 t 1 ^ 2 ≤
          (ENNReal.ofReal KB * timePower t (-a / 10)) ^ 2 := by
        have hY := hBg.second t ht
        rw [← timePower_mul_ofReal hKB.le] at hY
        calc
          _ ≤ (1 + curvNorm S B F 0 t 1) ^ 2 := by
            rw [add_sq, one_pow]
            exact add_le_add le_self_add le_rfl
          _ ≤ (1 + curvNorm S B F 0 t 2) ^ 2 :=
            pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B F 0 t (by decide : 1 ≤ 2))) 2
          _ ≤ _ := pow_le_pow_left' hY 2
      have hgain : g / 2 ≤ g + 11 * a - a / 5 - κ / 2 - 2 * a := by linarith
      have hBound := iteration_current_coefficient ht.1 ht₁ hKB hKrem hD
        (by positivity : 0 ≤ g + κ / 2 + 2 * a) hgain
      exact (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hPoly)
        (add_le_add (mul_le_mul' le_rfl htData.2.1) le_rfl)) htData.2.2).trans
        (hBound.trans (hCoefficient hIK))
    · have hEq : EqOn (h - Plin) (hLarge - Lreg) (Ioc 0 t) := fun s hs => by
        simp only [Pi.sub_apply, hhEq hs, hRegEq hs]
      rw [iteration_mixedNorm_congr _ _ hEq]
      refine hLinear.trans (mul_le_mul' ?_ le_rfl)
      have hLoss15 : gronwallPertLoss S C₀ t B 15 ≤
          ENNReal.ofReal (KB ^ 16) * timePower t (-(5 / 2 : ℝ) * a) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, show -a - a / 10 * 15 = -(5 / 2 : ℝ) * a by ring]
          using iteration_background_loss S hC₀ ha hKB hLoss hBg ht 15
      have hBound := iteration_linear_coefficient ht.1 ht₁ hKB hKrem
        (show g ≤ -(5 / 2 : ℝ) * a + (g + 11 * a) * 2 by linarith)
      rw [mul_assoc (ENNReal.ofReal Krem)]
      change ENNReal.ofReal Krem * gronwallPertLoss S C₀ t B 15 * Q t ^ 2 ≤ _
      exact (mul_le_mul' (mul_le_mul' le_rfl hLoss15)
        (pow_le_pow_left' htData.2.2 2)).trans (hBound.trans (hCoefficient hMK))

end YangMillsGlobal.Proofs

end
