/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.IsClosedStep
public import YangMillsGlobal.Frozen.Section11.IsPrepared
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsRemainderNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.RoughPropagation

import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationBackground
import YangMillsGlobal.Deterministic.IterationSystemBounds
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section5.DeterministicSystemUniqueness
import YangMillsGlobal.Frozen.Section5.LargeHiggsAprioriBounds
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higgs heat value estimates on a selected short slab -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs.RoughDeTurckResearch

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A classical Higgs heat solution on a closed slab realizes the propagation
from its represented zero slice. -/
theorem isCovHeatPropagation_of_classical_higgs (S : YMHSetting n 𝔤 V)
    {κ T M : ℝ} (hκ : 0 < κ) (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hv : IsClassicalSolOn
      (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)) (Icc 0 T) v)
    (hRep : IsRepresentedBy H₀ (v 0))
    (hValue : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ M) :
    IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v := by
  let f := roughDeTurckPathSlice v
  let W (t : ℝ) := torusContinuousTestDual (f t)
  have hf : ContinuousOn f (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let G : C(Icc (0 : ℝ) T × Torus2, V) :=
      ⟨_, continuous_torusLift_slab hv.1.continuousOn⟩
    exact G.curry.continuous.congr fun t => ContinuousMap.ext fun x =>
      (roughDeTurckPathSlice_apply (G.curry t).continuous x).symm
  have hfEq (t : ℝ) (ht : t ∈ Icc 0 T) : ⇑(f t) = v t := by
    exact funext (roughDeTurckPathSlice_apply (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hv.1 ht).continuous))
  have hW (t : ℝ) : IsRepresentedBy (W t) (f t) := isRepresentedBy_torusContinuousTestDual _
  refine ⟨⟨hv.1.mono (prod_mono_left Ioc_subset_Icc_self),
    fun t ht => hv.2 t (interior_mono Ioc_subset_Icc_self ht)⟩, ⟨W, ⟨?_, ?_⟩, ?_, ?_⟩, M, hValue⟩
  · intro t _
    exact torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) _
  · intro t ht
    exact tendsto_negHolderNorm_sub_of_isRepresentedBy (neg_lt_zero.mpr hκ)
      (hf t ht).tendsto hW (hW t)
  · exact ((hfEq 0 ⟨le_rfl, hT.le⟩) ▸ hW 0).testDual_eq hRep
  · intro t ht
    exact (hfEq t (Ioc_subset_Icc_self ht)) ▸ hW t

private theorem norm_higgsHeat_le_of_initial_value_bound (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → V} {s t M : ℝ} (hst : s ≤ t)
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2)) (Icc s t ×ˢ univ))
    (hv : IsClassicalSolOn
      (fun r => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B r)) (Icc s t) v)
    (hM : ∀ y, ‖v s y‖ ≤ M) (x : Torus2) : ‖v t x‖ ≤ M := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  obtain ⟨u, _, hu, huc⟩ := Proofs.kernel_bundle_classical hst hv
  have hSmooth (r : ℝ) (hr : r ∈ Ioo s t) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice hB (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hdom := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap
    act S.inner_rhoStar_left hst hSmooth huc x
  rw [congrFun (hu t ⟨hst, le_rfl⟩) x] at hdom
  refine hdom.trans ((Proofs.pointwise_flatHeat_mono _ (g := ContinuousMap.const Torus2 M)
    (fun y => ?_) x).trans_eq ?_)
  · change ‖u s y‖ ≤ M
    rw [congrFun (hu s ⟨le_rfl, hst⟩) y]
    exact hM y
  · rw [flatHeatEvolution_const, ContinuousMap.const_apply]

/-- Restart the actual rough linear Higgs propagation at a positive time in
the first half of the selected slab. Uniqueness identifies the restart with the
original propagation on the first half of its new interval. The maximum
principle then carries the midpoint bound to the end of the shifted slab. -/
theorem exists_rough_higgs_heat_restart_with_weighted_value (S : YMHSetting n 𝔤 V)
    {κ a T M : ℝ} (hκ : 0 < κ) (ha : 0 < a) (haT : a ≤ T / 2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 (a + T)) B)
    {H₀ Hₐ : TestDual V} {L : ℝ → Torus2 → V}
    (hL : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ L)
    (hHₐ : IsRepresentedBy Hₐ (L a))
    (hLValue : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖L t x‖ ≤ M) :
    ∃ v : ℝ → Torus2 → V,
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        κ T (fun t => B (a + t)) Hₐ v ∧
      (∀ t ∈ Icc 0 (T / 2), v t = L (a + t)) ∧
      ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ (2 : ℝ) ^ (κ / 2) * M := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let B' (t : ℝ) := B (a + t)
  have hm : 0 < T / 2 := ha.trans_le haT
  have hT : 0 < T := by linarith only [hm]
  have haIn : a ∈ Ioc 0 T := ⟨ha, haT.trans (half_le_self hT.le)⟩
  obtain ⟨p, hp⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S
    (add_pos ha hT) hB).1
  obtain ⟨u, hu, hu₀, _⟩ := hp.2 a ⟨ha, lt_add_of_pos_right a hT⟩ (L a)
    (contDiff_torusLift_slice hL.1.1 haIn)
  let v (t : ℝ) := u (a + t)
  have hSub : Icc (0 : ℝ) T ⊆ (fun t => a + t) ⁻¹' Icc a (a + T) :=
    fun _ ht => ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 a⟩
  have huShift := hu.comp_const_add a
  have hv : IsClassicalSolOn (fun t => covLap act (B' t)) (Icc 0 T) v :=
    ⟨huShift.1.mono (prod_mono_left hSub), fun t ht => huShift.2 t (interior_mono hSub ht)⟩
  have hB' : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B' z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ) :=
    hB.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hz => ⟨⟨ha.trans_le (hSub hz.1).1, (hSub hz.1).2⟩, hz.2⟩)
  have hSmall : Icc a (a + T / 2) ⊆ Ioc 0 T :=
    fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans (by linarith only [haT])⟩
  have hHalf : Icc a (a + T / 2) ⊆ Icc a (a + T) :=
    fun _ ht => ⟨ht.1, ht.2.trans (add_le_add_right (half_le_self hT.le) a)⟩
  have hEq : EqOn u L (Icc a (a + T / 2)) :=
    eqOn_isClassicalSolOn_covLap act S.inner_rhoStar_left (lt_add_of_pos_right a hm)
      (hB.1.mono (prod_mono_left (fun _ ht => ⟨ha.trans_le ht.1, (hHalf ht).2⟩)))
      ⟨hu.1.mono (prod_mono_left hHalf), fun t ht => hu.2 t (interior_mono hHalf ht)⟩
      ⟨hL.1.1.mono (prod_mono_left hSmall), fun t ht => hL.1.2 t (interior_mono hSmall ht)⟩ hu₀
  have hvEq (t : ℝ) (ht : t ∈ Icc 0 (T / 2)) : v t = L (a + t) :=
    hEq ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 a⟩
  have hEarly (t : ℝ) (ht : t ∈ Ioc 0 (T / 2)) (x : Torus2) :
      t ^ (κ / 2) * ‖v t x‖ ≤ M := by
    rw [hvEq t (Ioc_subset_Icc_self ht)]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le
      (le_add_of_nonneg_left ha.le) (half_pos hκ).le) (norm_nonneg _)).trans
      (hLValue (a + t) (hSmall ⟨le_add_of_nonneg_right ht.1.le, add_le_add_right ht.2 a⟩) x)
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _)).trans
    (hEarly (T / 2) ⟨hm, le_rfl⟩ 0)
  have hMid : 0 < (T / 2) ^ (κ / 2) := Real.rpow_pos_of_pos hm _
  have hFactor : 1 ≤ (2 : ℝ) ^ (κ / 2) :=
    Real.one_le_rpow (by norm_num) (half_pos hκ).le
  have hValue (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ (κ / 2) * ‖v t x‖ ≤ (2 : ℝ) ^ (κ / 2) * M := by
    by_cases htMid : t ≤ T / 2
    · have hCap : M ≤ (2 : ℝ) ^ (κ / 2) * M := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hFactor hM)
      exact (hEarly t ⟨ht.1, htMid⟩ x).trans hCap
    have hLate : Icc (T / 2) t ⊆ Icc (0 : ℝ) T :=
      fun _ hr => ⟨hm.le.trans hr.1, hr.2.trans ht.2⟩
    have hNorm := norm_higgsHeat_le_of_initial_value_bound S (le_of_not_ge htMid)
      (hB'.mono (prod_mono_left hLate))
      ⟨hv.1.mono (prod_mono_left hLate), fun r hr => hv.2 r (interior_mono hLate hr)⟩
      (fun y => (le_div_iff₀ hMid).2 (by rw [mul_comm]; exact hEarly (T / 2) ⟨hm, le_rfl⟩ y)) x
    have hPower : t ^ (κ / 2) ≤ (2 : ℝ) ^ (κ / 2) * (T / 2) ^ (κ / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm.le, show 2 * (T / 2) = T by ring]
      exact Real.rpow_le_rpow ht.1.le ht.2 (half_pos hκ).le
    calc
      _ ≤ t ^ (κ / 2) * (M / (T / 2) ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg ht.1.le _)
      _ ≤ ((2 : ℝ) ^ (κ / 2) * (T / 2) ^ (κ / 2)) * (M / (T / 2) ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_right hPower (div_nonneg hM hMid.le)
      _ = _ := by field_simp [hMid.ne']
  have hv₀ : v 0 = L a := by simpa only [v, add_zero] using hu₀
  exact ⟨v, isCovHeatPropagation_of_classical_higgs S hκ hT hv (hv₀.symm ▸ hHₐ) hValue,
    hvEq, hValue⟩

/-- A continuous local Higgs remainder propagates with its uniform value
bound. This uses the scalar covariant heat equation for the actual datum. -/
theorem exists_higgs_heat_of_continuous_with_weighted_value (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {H₀ : TestDual V} {f : C(Torus2, V)} (hf : IsRepresentedBy H₀ f) :
    ∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v ∧
      ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ T ^ (κ / 2) * ‖f‖ := by
  have hMem : H₀ ∈ negHolderSpace (-κ) := by
    rw [hf.testDual_eq (isRepresentedBy_torusContinuousTestDual f)]
    exact torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) f
  obtain ⟨v, hv⟩ :=
    (exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB hDF hMem).1
  refine ⟨v, hv, fun t ht x => ?_⟩
  have hSup : ‖v t x‖ ≤ ‖f‖ :=
    (norm_le_flatHeatEvolution_of_isCovHeatPropagation_of_continuous
      S hκ hκ' hT hB hDF f hf hv ht x).trans <|
    (Proofs.pointwise_flatHeat_mono _ (g := ContinuousMap.const Torus2 ‖f‖)
      (fun y => f.norm_coe_le_norm y) x).trans_eq
      (by rw [flatHeatEvolution_const, ContinuousMap.const_apply])
  exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (half_pos hκ).le) hSup
    (norm_nonneg _) (Real.rpow_nonneg hT.le _)

/-- For a slice in the second half of the deterministic slab, the parabolic
continuity bound gives a uniform bound for the Higgs datum at that slice.
Its heat propagation on the restart background then obeys the weighted cap. -/
theorem exists_late_deterministic_higgs_heat_with_weighted_value (S : YMHSetting n 𝔤 V)
    {κ a T M : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (ha : a ∈ Icc (T / 2) T) (hM : 0 ≤ M)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V} {H₀ Hₐ : TestDual V}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hDet : IsDeterministicSystemSol S T B C H H₀)
    (hNorm : deterministicContinuityNorm (higgsAct S) B T κ H ≤ ENNReal.ofReal M)
    (hRep : IsRepresentedBy Hₐ (H a))
    {B' : ℝ → Torus2 → OneFormVal 𝔤} (hB' : IsYMFlowOn S (Ioc 0 T) B')
    (hDF' : ∃ K : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B' t) x‖ ≤ K) :
    ∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B' Hₐ v ∧
      ∀ s ∈ Ioc 0 T, ∀ x, s ^ (κ / 2) * ‖v s x‖ ≤ (2 : ℝ) ^ (κ / 2) * M := by
  have haIn : a ∈ Ioc 0 T := ⟨(half_pos hT).trans_le ha.1, ha.2⟩
  have hHC := hDet.2.2.1.1
  have hfCont : Continuous (H a) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hHC haIn).continuous
  let f : C(Torus2, V) := ⟨H a, hfCont⟩
  have hPow : 0 < a ^ (κ / 2) := Real.rpow_pos_of_pos haIn.1 _
  have hBound (x : Torus2) : a ^ (κ / 2) * ‖H a x‖ ≤ M := by
    let J (j : Fin 3) (t : ℝ) (y : Torus2) :=
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (H t) y j)
    have hJet := (le_iSup_of_le (0 : Fin 3) (le_iSup_of_le a (le_iSup_of_le haIn
      (le_iSup (J 0 a) x)))).trans
      (Proofs.deterministicContinuityNorm_compare_pointwise_jets
        (a := κ) (higgsAct S) hT hB.1 hHC).1
    apply (ENNReal.ofReal_le_ofReal_iff hM).1
    exact (by
      simpa only [J, Fin.val_zero, Nat.cast_zero, zero_add, deterministicForceJetSize,
        covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, covariantDerivativeWord] using hJet.trans hNorm)
  have hfNorm : ‖f‖ ≤ M / a ^ (κ / 2) :=
    (ContinuousMap.norm_le f (div_nonneg hM hPow.le)).2
      fun x => (le_div_iff₀ hPow).2 (by rw [mul_comm]; exact hBound x)
  obtain ⟨v, hv, hValue⟩ :=
    exists_higgs_heat_of_continuous_with_weighted_value S hκ hκ' hT hB' hDF'
      (f := f) hRep
  refine ⟨v, hv, fun s hs x => (hValue s hs x).trans ?_⟩
  have hPower : T ^ (κ / 2) ≤ (2 : ℝ) ^ (κ / 2) * a ^ (κ / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) haIn.1.le]
    exact Real.rpow_le_rpow hT.le (by linarith only [ha.1]) (half_pos hκ).le
  calc
    _ ≤ ((2 : ℝ) ^ (κ / 2) * a ^ (κ / 2)) * (M / a ^ (κ / 2)) :=
      mul_le_mul hPower hfNorm (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hPow.ne']

/-- A bound on the covariant Hölder norm of the linear Higgs slice bounds the
weighted values of its actual propagation. Uniqueness on the shifted slab
identifies every candidate in the defining infimum. -/
theorem exists_higgs_heat_with_weighted_value_of_covHolderNorm_le (S : YMHSetting n 𝔤 V)
    {κ T M : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1) (hM : 0 ≤ M)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {H₀ : TestDual V}
    (hNorm : covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      κ (-κ) T B H₀ ≤ ENNReal.ofReal M) :
    ∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B H₀ v ∧
      ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ M := by
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hFin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm
  have hEx : ∃ v, IsCovHeatPropagation act κ T B H₀ v := by
    by_contra hEmpty
    apply hFin
    exact iInf_eq_top.2 fun v => iInf_eq_top.2 fun hv => (hEmpty ⟨v, hv⟩).elim
  obtain ⟨v, hv⟩ := hEx
  obtain ⟨W, hW, hW₀, _⟩ := hv.2.1
  have hMem : H₀ ∈ negHolderSpace (-κ) := by
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, hT.le⟩
  have hUnique :=
    (exists_isCovHeatPropagation_with_estimate_of_roughEvolution S hκ hκ' hT hB hDF hMem).2.2
  let normOf := covHolderNormOf (fun s i => covD act (B s) i) (-κ) T
  have hEq : covHolderNorm act κ (-κ) T B H₀ = normOf v := by
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    refine le_iInf fun w => le_iInf fun hw => ?_
    exact (covHolderNormOf_congr_Ioc _ _ _ (hUnique v w hv hw)).le
  have hBound : normOf v ≤ ENNReal.ofReal M := hEq ▸ hNorm
  refine ⟨v, hv, fun t ht x =>
    (weighted_norm_le_toReal_covHolderNormOf hκ.le ht (ht.2.trans hT₁)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound) x).trans ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal hM)

/-- The selected slab's deterministic Higgs, linear stochastic Higgs, and
continuous remainder propagate as one field. The linear cap is read from its
covariant Hölder norm, and the remainder uses scalar heat domination. -/
theorem exists_higgs_heat_of_deterministic_stochastic_split (S : YMHSetting n 𝔤 V)
    {κ T M N : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1) (hN : 0 ≤ N)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    {D₀ Z₀ R₀ : TestDual V} {d : ℝ → Torus2 → V} {f : C(Torus2, V)}
    (hd : IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B D₀ d)
    (hDet : ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖d t x‖ ≤ M)
    (hLin : covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      κ (-κ) T B Z₀ ≤ ENNReal.ofReal N)
    (hRem : IsRepresentedBy R₀ f) :
    ∃ v,
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B (D₀ + Z₀ + R₀) v ∧
      ∀ t ∈ Ioc 0 T, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ M + N + T ^ (κ / 2) * ‖f‖ := by
  obtain ⟨z, hz, hzValue⟩ :=
    exists_higgs_heat_with_weighted_value_of_covHolderNorm_le S hκ hκ' hT hT₁ hN hB hDF hLin
  obtain ⟨r, hr, hrValue⟩ :=
    exists_higgs_heat_of_continuous_with_weighted_value S hκ hκ' hT hB hDF hRem
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 ht).of_le (by simp)
  refine ⟨d + z + r,
    Proofs.IsCovHeatPropagation.add hκ hSmooth
      (Proofs.IsCovHeatPropagation.add hκ hSmooth hd hz) hr,
    fun t ht x => ?_⟩
  have hWeight := Real.rpow_nonneg ht.1.le (κ / 2)
  change t ^ (κ / 2) * ‖d t x + z t x + r t x‖ ≤ _
  calc
    _ ≤ t ^ (κ / 2) * (‖d t x‖ + ‖z t x‖ + ‖r t x‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left
        (norm_add_le _ _) _)) hWeight
    _ = t ^ (κ / 2) * ‖d t x‖ + t ^ (κ / 2) * ‖z t x‖ + t ^ (κ / 2) * ‖r t x‖ := by
      simp only [mul_add]
    _ ≤ _ := add_le_add (add_le_add (hDet t ht x) (hzValue t ht x)) (hrValue t ht x)

private theorem enorm_le_mixedTopNorm_on_positive_slab {T : ℝ} (hT : 0 < T)
    {v : ℝ → Torus2 → V} (hv : Continuous (fun q : Ioc 0 T × Torus2 => v q.1 q.2))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ‖v t x‖ₑ ≤
      eLpNorm (fun s => eLpNorm (v s) ⊤ volume) ⊤ (volume.restrict (Ioc 0 T)) := by
  let F : C(Ioc (0 : ℝ) T × Torus2, V) := ⟨_, hv⟩
  let N (s : ℝ) := eLpNorm (v s) ⊤ volume
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hN (s : Ioc (0 : ℝ) T) : N s = ‖F.curry s‖ₑ := by
    have hs : Continuous (v s) := (F.curry s).continuous
    change eLpNorm (v s) ⊤ volume = _
    rw [eLpNorm_exponent_top hs.aestronglyMeasurable, ContinuousMap.enorm_eq_iSup_enorm]
    refine le_antisymm (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ (le_iSup _))) ?_
    refine iSup_le fun y => ?_
    let M := eLpNormEssSup (v s) volume
    have heq : (fun z => min ‖v s z‖ₑ M) =ᵐ[volume] (fun z => ‖v s z‖ₑ) :=
      (ae_le_eLpNormEssSup (f := v s)).mono fun _ hz => min_eq_left hz
    exact min_eq_left_iff.mp (congrFun ((Continuous.ae_eq_iff_eq volume
      (hs.enorm.min continuous_const) hs.enorm).mp heq) y)
  have hn : Continuous (fun s : Ioc (0 : ℝ) T => N s) :=
    F.curry.continuous.enorm.congr (fun s => (hN s).symm)
  have hNc : ContinuousOn N (Ioc 0 T) := continuousOn_iff_continuous_domRestrict.mpr hn
  have hNm : AEStronglyMeasurable N μ :=
    (aemeasurable_restrict_of_measurable_subtype
      measurableSet_Ioc hn.measurable).aestronglyMeasurable
  change ‖v t x‖ₑ ≤ eLpNorm N ⊤ μ
  rw [eLpNorm_exponent_top hNm]
  let M := eLpNormEssSup N μ
  have hAE : (fun s => min (N s) M) =ᵐ[μ] N :=
    (ae_le_eLpNormEssSup (f := N) (μ := μ)).mono fun s hs => by
      rw [enorm_eq_self] at hs
      exact min_eq_left hs
  have hClosure : Ioc (0 : ℝ) T ⊆ closure (interior (Ioc 0 T)) := by
    rw [interior_Ioc, closure_Ioo hT.ne]
    exact Ioc_subset_Icc_self
  have htN : N t ≤ M := min_eq_left_iff.mp
    (Measure.eqOn_of_ae_eq hAE (hNc.inf continuousOn_const) hNc hClosure ht)
  refine le_trans ?_ htN
  rw [hN ⟨t, ht⟩, ContinuousMap.enorm_eq_iSup_enorm]
  exact le_iSup (fun y => ‖F.curry ⟨t, ht⟩ y‖ₑ) x

/-- For a continuous Higgs field on the positive slab, a bound on the
zeroth-order mixed norm bounds every weighted pointwise value, including the
terminal slice. -/
theorem weighted_higgs_value_le_of_mixedNorm_le (S : YMHSetting n 𝔤 V)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → V} {w : ℝ → ℝ}
    (hv : Continuous (fun q : Ioc 0 T × Torus2 => v q.1 q.2))
    (hw : ContinuousOn w (Ioc 0 T)) (hw₀ : ∀ t ∈ Ioc 0 T, 0 ≤ w t)
    (hNorm : weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ w v 0 ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    w t * ‖v t x‖ ≤ M := by
  have hW : Continuous (fun q : Ioc 0 T × Torus2 => w q.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hw).comp continuous_fst
  have h := enorm_le_mixedTopNorm_on_positive_slab hT
    (v := fun s y => w s • v s y) (hW.smul hv) ht x
  rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (hw₀ t ht)] at h
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  refine h.trans ?_
  simpa only [weightedDerivativeMixedNorm, weightedWordMixedNorm, covariantDerivativeWords,
    covariantDerivativeWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] using hNorm

/-- The Section 5 remainder norm bounds the actual value of the remainder
at every positive time. -/
theorem norm_higgsRemainder_le_of_higgsRemainderNorm_le (S : YMHSetting n 𝔤 V)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → V} (hv : Continuous (fun q : Ioc 0 T × Torus2 => v q.1 q.2))
    (hNorm : higgsRemainderNorm S T B v ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) : ‖v t x‖ ≤ M := by
  have hValue : weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun _ => 1) v 0 ≤
      higgsRemainderNorm S T B v := le_self_add
  simpa only [one_mul] using weighted_higgs_value_le_of_mixedNorm_le S hT hM hv
    continuousOn_const (fun _ _ => zero_le_one) (hValue.trans hNorm) ht x

/-- TeX L15489–15503. Apply the deterministic iteration estimates to the
admissible background used by the actual prepared field. Finite-norm
uniqueness identifies the comparison solution with the prepared one on the
entire positive slab, so the early-time decomposition is of the actual Higgs. -/
theorem exists_prepared_higgs_split_with_remainder_bound (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ γ₁ : ℝ in 𝓝[>] 4,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ∀ Krough > (0 : ℝ), ∃ e ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {z : Split 𝔤 V} {d : Prepared S} {T : ℝ≥0}, (T : ℝ) ∈ Ioc 0 e →
          IsPrepared S ϰ T z d → PreparedSlabBounds S C₀ ϰ a γ₀ T z d →
          (∃ U L, RoughAdmissibleWitness S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
            d.Bplus z.Aminus d.B U L d.g (d.g 0) ∧
            RoughSameGaugeHeatBounds S (kappaOf ϰ) C₀ T (T ^ (-2 * a)) Krough
              d.Bplus d.B d.g (d.g 0)) →
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          (∃ B₀, IsDeterministicBackground S (kappaOf ϰ) T B₀ d.B) ∧
          ∃ h L : ℝ → Torus2 → V,
            IsLargeHiggs S (rOf ϰ) T d.B d.C h₀ h ∧ h 0 = h₀ ∧
            IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) T d.B d.Hrough L ∧
            (∀ t ∈ Ioc (0 : ℝ) T, ∀ x,
              t ^ (kappaOf ϰ / 2) * ‖L t x‖ ≤ (T : ℝ) ^ (-2 * a)) ∧
            ∀ t ∈ Ioc (0 : ℝ) T,
              higgsRemainderNorm S t d.B (d.H - L - h) ≤ ENNReal.ofReal (K * t ^ (γ₁ - 4)) ∧
              ∀ x, ‖d.H t x - L t x - h t x‖ ≤ K * t ^ (γ₁ - 4) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Proofs.exists_iterationSystemBounds_of_background_internal S] with C₀ hC₀ hSystem
  filter_upwards [Proofs.eventually_iterationParameterBounds_internal] with γ₀ hp
  filter_upwards [hp] with γ₁ hp
  filter_upwards [hp] with a hp
  filter_upwards [hp, hSystem, deterministicSystemSol_eqOn_of_continuityNorm_lt_top S]
    with ϰ hp hSystem hUni
  intro Krough hKrough
  let κ := kappaOf ϰ
  let r := rOf ϰ
  obtain ⟨KB, hKB, hBackground⟩ :=
    Proofs.exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hp hKrough
  obtain ⟨e, he, K, hK, hBuild⟩ := hSystem hp hKB
  refine ⟨e, he, K, hK, ?_⟩
  intro z d T hT hPrep hSlab hWitness h₀
  have hT₁ : (T : ℝ) ≤ 1 := hT.2.trans (he.2.trans (by norm_num))
  obtain ⟨_, _, _, _, hSmooth, _, _, _, hInit, _, _, _, hSol, hC, hH, _⟩ := hPrep
  obtain ⟨_, _, hSplit, _, hLoss, hJets, hReg, hRough, _⟩ := hSlab
  obtain ⟨U, P, hW, hHeat⟩ := hWitness
  obtain ⟨X, hX, hX₀, _⟩ := hW.2.2.2.2.2.2.2.2.1.2.1
  have hAminus : z.Aminus ∈ negHolderSpace (-κ) := hX₀ ▸ hX.1 0 ⟨le_rfl, hT.1.le⟩
  have hBg := hBackground ⟨hT.1, hT.2.trans he.2⟩
    (show IsSmoothYMFlowFrom S (d.Bplus 0) d.Bplus from ⟨hSmooth.1, rfl⟩)
    hAminus hLoss hJets ⟨hW, hHeat⟩
  obtain ⟨C, H, h, L, _, hSol', hh, hh₀, hC', hH', hL, _, _, _, _, hEst⟩ :=
    hBuild hT hLoss hBg hSplit hReg hRough
  obtain ⟨B₀, hBg₀⟩ := hBg.background
  have hPaths := hUni hT.1 hT₁ hBg₀ hSol' hSol hC' hC hH' hH
  have hh' : IsLargeHiggs S r T d.B d.C h₀ h := by
    refine ⟨⟨hh.1.1, fun s hs x => ?_⟩, hh.2⟩
    simpa only [(hPaths s (interior_subset hs)).1] using hh.1.2 s hs x
  have hMem : d.Hrough ∈ negHolderSpace (-κ) := by
    obtain ⟨W, hW, hW₀, _⟩ := hL.2.1
    rw [← hW₀]
    exact hW.1 0 ⟨le_rfl, hT.1.le⟩
  have hFlow := hInit.1.2.1
  have hUniL := (exists_isCovHeatPropagation_with_estimate_of_roughEvolution
    S hp.kappa_pos hp.kappa_lt_half hT.1 hFlow hInit.2.2 hMem).2.2
  obtain ⟨p, hpL, hpValue⟩ := exists_higgs_heat_with_weighted_value_of_covHolderNorm_le
    S hp.kappa_pos hp.kappa_lt_half hT.1 hT₁ (Real.rpow_nonneg hT.1.le _)
    hFlow hInit.2.2 hRough
  have hValue (s : ℝ) (hs : s ∈ Ioc 0 (T : ℝ)) (x : Torus2) :
      s ^ (κ / 2) * ‖L s x‖ ≤ (T : ℝ) ^ (-2 * a) := by
    rw [hUniL L p hL hpL s hs]
    exact hpValue s hs x
  refine ⟨⟨B₀, hBg₀⟩, h, L, hh', hh₀, hL, hValue, fun t ht => ?_⟩
  have hRem := (hEst t ht).2.2.2.1
  have hEq : higgsRemainderNorm S t d.B (d.H - L - h) =
      higgsRemainderNorm S t d.B (H - L - h) := by
    unfold higgsRemainderNorm weightedDerivativeMixedNorm weightedWordMixedNorm
    congr 1 <;> apply congrArg List.sum <;> apply List.map_congr_left <;> intro w _ <;>
      apply eLpNorm_congr_ae <;>
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs <;>
      simp only [Pi.sub_apply, (hPaths s (Ioc_subset_Ioc_right ht.2 hs)).2]
  have hNorm := hEq.trans_le hRem
  refine ⟨hNorm, fun x => ?_⟩
  have hSub : Ioc (0 : ℝ) t ⊆ Ioc 0 (T : ℝ) := Ioc_subset_Ioc_right ht.2
  have hSlab := ((hSol.2.2.1.1.sub hL.1.1).sub hh'.1.1).mono (prod_mono_left hSub)
  have hCont : Continuous (fun p : Ioc (0 : ℝ) t × Torus2 => (d.H - L - h) p.1 p.2) :=
    continuous_torusLift_slab hSlab.continuousOn
  exact norm_higgsRemainder_le_of_higgsRemainderNorm_le S ht.1
    (mul_nonneg hK.le (Real.rpow_nonneg ht.1.le _)) hCont hNorm ⟨ht.1, le_rfl⟩ x

/-- TeX L15400 and L15485–15519. For the actual closed step, the scalar
propagation of the three certified input pieces is the propagation from
the Higgs field of that step at the chosen time. -/
theorem exists_higgs_heat_of_closedStep_with_weighted_value (S : YMHSetting n 𝔤 V)
    {ϰ τ t D Z : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (ht : t ∈ Ioc 0 τ) (hZ : 0 ≤ Z)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual (NoiseSpace 𝔤 V)} {u : StepPath S}
    (hClosed : IsClosedStep S ϰ τ χ ρ d w u)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 τ) B)
    (hDF : ∃ C : ℝ, ∀ s ∈ Ioc 0 τ, ∀ x : Torus2,
      s ^ ((2 + kappaOf ϰ) / 2) * ‖covDivCurvature S (B s) x‖ ≤ C)
    {D₀ : TestDual V} {v : ℝ → Torus2 → V} {f : C(Torus2, V)}
    (hD₀ : IsRepresentedBy D₀ (d.H t))
    (hv : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) τ B D₀ v)
    (hD : ∀ s ∈ Ioc 0 τ, ∀ x, s ^ (kappaOf ϰ / 2) * ‖v s x‖ ≤ D)
    (hLin : covHolderNorm (higgsAct S) (kappaOf ϰ) (-(kappaOf ϰ)) τ B (u.Z t) ≤
      ENNReal.ofReal Z)
    (hRem : IsRepresentedBy ((u.state t).Hminus - u.Z t) f) :
    ∃ q, IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) τ B (u.H t) q ∧
      ∀ s ∈ Ioc 0 τ, ∀ x, s ^ (kappaOf ϰ / 2) * ‖q s x‖ ≤ D + Z + τ ^ (kappaOf ϰ / 2) * ‖f‖ := by
  obtain ⟨_, _, _, _, _, _, _, hState⟩ := hClosed
  obtain ⟨_, hPlus, _, hRep⟩ := hState t ht
  rw [hPlus] at hRep
  have hEq : D₀ + u.Z t + ((u.state t).Hminus - u.Z t) = u.H t := by
    rw [← IsRepresentedBy.testDual_eq hRep hD₀]
    abel
  obtain ⟨q, hq, hValue⟩ := exists_higgs_heat_of_deterministic_stochastic_split
    S hκ hκ' hτ hτ₁ hZ hB hDF hv hD hLin hRem
  exact ⟨q, hEq ▸ hq, hValue⟩

private theorem eLpNorm_toReal_eq_integral_rpow_root
    {V : Type*} [NormedAddCommGroup V] {f : Torus2 → V} {r : ℝ}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) volume) :
    (eLpNorm f (ENNReal.ofReal r) volume).toReal =
      (∫ x, ‖f x‖ ^ r) ^ (1 / r) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hr]) ENNReal.ofReal_ne_top]
  rw [show (ENNReal.ofReal r).toReal = r from ENNReal.toReal_ofReal hr.le]
  rw [ENNReal.toReal_ofReal]
  · simp [one_div]
  · exact Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) _

/-- Internal #104 estimate for the actual large Higgs slice. The heat propagation is the
linear evolution from the continuous slice `h a` on the shifted initial-class background;
the nonlinear path `h` enters only through the proved large-Higgs Lp contraction. -/
theorem eventually_exists_largeHiggs_shifted_covHeat_weighted_bound
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)}
          {B Cdet : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B →
          IsDeterministicSystemSol S T B Cdet H H₀ →
          IsLargeHiggs S r T B Cdet h₀ h →
          ∀ {Bshift : ℝ → ℝ → Torus2 → OneFormVal 𝔤},
            (∀ a ∈ Ioc 0 T, ∃ A₀ : TestDual (OneFormVal 𝔤),
              IsInitialClassFlow S κ T A₀ (Bshift a)) →
            ∀ a ∈ Ioc 0 T,
              ∃ f : C(Torus2, V), (∀ x, f x = h a x) ∧
              ∃ v : ℝ → Torus2 → V,
                IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
                  κ T (Bshift a) (torusContinuousTestDual f) v ∧
                ∀ s ∈ Ioc 0 T, ∀ x : Torus2,
                  s ^ (κ / 2) * ‖v s x‖ ≤
                    C * T ^ (κ / 2 - 1 / r) *
                      (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal := by
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioc 0 (1 / 2) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hNear, largeHiggs_apriori_bounds S] with ϰ hϰ hApriori
  dsimp only at hApriori
  let κ := kappaOf ϰ
  let r := rOf ϰ
  have hκ : 0 < κ := by dsimp [κ, kappaOf]; exact pow_pos hϰ.1 64
  have hκhalf : κ < 1 / 2 := by
    have hpow62 : ϰ ^ (62 : ℕ) ≤ 1 :=
      pow_le_one₀ hϰ.1.le (hϰ.2.trans (by norm_num))
    have hpow2 : ϰ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hϰ.1.le hϰ.2 2
    have hpow64 : ϰ ^ (64 : ℕ) ≤ 1 / 4 := by
      calc
        ϰ ^ (64 : ℕ) = ϰ ^ (62 : ℕ) * ϰ ^ (2 : ℕ) := by
          rw [← pow_add]
        _ ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
          mul_le_mul hpow62 hpow2 (pow_nonneg hϰ.1.le _) (by norm_num)
        _ = 1 / 4 := by norm_num
    dsimp [κ, kappaOf]
    nlinarith
  have hr2 : 2 ≤ r := by
    change 2 ≤ (ϰ ^ (128 : ℕ))⁻¹
    rw [le_inv_comm₀ (by norm_num) (pow_pos hϰ.1 128)]
    calc
      ϰ ^ (128 : ℕ) = ϰ ^ (127 : ℕ) * ϰ := by rw [pow_succ]
      _ ≤ 1 * ϰ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ hϰ.1.le (hϰ.2.trans (by norm_num))) hϰ.1.le
      _ ≤ 1 / 2 := by simpa using hϰ.2
      _ ≤ 2⁻¹ := by norm_num
  have hr1 : 1 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hpow64le : ϰ ^ (64 : ℕ) ≤ 1 / 2 := hκhalf.le
  have hκr : 1 / r ≤ κ / 2 := by
    have hR : r = (ϰ ^ (128 : ℕ))⁻¹ := by
      change ϰ ^ (-128 : ℤ) = (ϰ ^ (128 : ℕ))⁻¹
      rfl
    have hK : κ = ϰ ^ (64 : ℕ) := by rfl
    rw [one_div, hR, hK, inv_inv]
    have hpow : ϰ ^ (128 : ℕ) = ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ) := by
      rw [← pow_add]
    rw [hpow]
    calc
      ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ) ≤
          (1 / 2 : ℝ) * ϰ ^ (64 : ℕ) :=
        mul_le_mul_of_nonneg_right hpow64le (pow_nonneg hϰ.1.le _)
      _ = ϰ ^ (64 : ℕ) / 2 := by ring
  obtain ⟨K, hK, hLargeBounds⟩ := hApriori
  obtain ⟨C, hC, hFlat⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁ B₀ B Cdet H h H₀ h₀ hBG hSys hLarge Bshift hShift a ha
  let hContract := hLargeBounds hT hT₁ hBG hSys hLarge |>.1
  have hRpow (t : ℝ) (ht : t ∈ Ioc 0 T) :
      eLpNorm (h t) (ENNReal.ofReal r) volume ≤
        eLpNorm h₀ (ENNReal.ofReal r) volume := by
    have hp : 1 ≤ ENNReal.ofReal r := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr1
    exact hContract (ENNReal.ofReal r) hp t ht
  have hf0 : MemLp h₀ (ENNReal.ofReal r) volume := hLarge.2.1
  have hf0ne : eLpNorm h₀ (ENNReal.ofReal r) volume ≠ ⊤ := hf0.eLpNorm_ne_top
  have hSliceContinuous (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (fun x => h t x) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hLarge.1.1 ht).continuous
  let f : C(Torus2, V) := ⟨fun x => h a x, hSliceContinuous a ha⟩
  have hfLp : MemLp (fun x : Torus2 => h a x) (ENNReal.ofReal r) volume :=
    ((hSliceContinuous a ha).memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) volume).mono_exponent le_top
  have hroot : (∫ y, ‖h a y‖ ^ r) ^ (1 / r) ≤
      (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal := by
    rw [← eLpNorm_toReal_eq_integral_rpow_root hrpos hfLp]
    exact ENNReal.toReal_mono hf0ne (hRpow a ha)
  obtain ⟨A₀, hInitial⟩ := hShift a ha
  rcases hInitial with ⟨⟨_, hB, ⟨W, hW, hW₀, hRepB⟩⟩, hF, hDF⟩
  have hRep : IsRepresentedBy (torusContinuousTestDual f) (fun x => h a x) := by
    change IsRepresentedBy (torusContinuousTestDual f) (fun x => f x)
    exact isRepresentedBy_torusContinuousTestDual f
  have hHolder : torusContinuousTestDual f ∈ negHolderSpace (-κ) :=
    torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) f
  obtain ⟨v, hv⟩ := (existsUnique_isCovHeatPropagation S hκ hκhalf hT hB
    ⟨W, hW, hRepB⟩ hF hDF hHolder).1
  refine ⟨f, ?_, v, hv, ?_⟩
  · intro x
    rfl
  intro s hs x
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2.trans hT₁
  have hfInt : Integrable (fun y => h a y) := hfLp.integrable (by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr1)
  have hDom := norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
    S hκ hκhalf hT hB hDF hfInt hRep hv hs x
  have hFlat := hFlat hr1 hs0 hs1 (f := fun y => h a y) hfLp x
  have hNorm : ‖v s x‖ ≤
      C * s ^ (-(1 / r)) * (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := hDom.trans hFlat
  have hexp : 0 ≤ κ / 2 - 1 / r := by linarith
  have htime : s ^ (κ / 2 - 1 / r) ≤ T ^ (κ / 2 - 1 / r) :=
    Real.rpow_le_rpow hs0.le hs.2 hexp
  have hroot0 : 0 ≤ (∫ y, ‖h a y‖ ^ r) ^ (1 / r) :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg (h a y)) _) _
  have hNorm0 : 0 ≤ (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := by linarith
  have hWeighted : s ^ (κ / 2) * ‖v s x‖ ≤
      C * s ^ (κ / 2 - 1 / r) * (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := by
    calc
      s ^ (κ / 2) * ‖v s x‖ ≤
          s ^ (κ / 2) *
            (C * s ^ (-(1 / r)) * (∫ y, ‖h a y‖ ^ r) ^ (1 / r)) :=
        mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hs0.le _)
      _ = C * (s ^ (κ / 2) * s ^ (-(1 / r))) *
          (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := by ring
      _ = C * s ^ (κ / 2 + -(1 / r)) *
          (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := by rw [← Real.rpow_add hs0]
      _ = _ := by rw [show κ / 2 + -(1 / r) = κ / 2 - 1 / r by ring]
  calc
    _ ≤ C * s ^ (κ / 2 - 1 / r) * (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := hWeighted
    _ = (C * (∫ y, ‖h a y‖ ^ r) ^ (1 / r)) * s ^ (κ / 2 - 1 / r) := by ring
    _ ≤ (C * (∫ y, ‖h a y‖ ^ r) ^ (1 / r)) * T ^ (κ / 2 - 1 / r) :=
      mul_le_mul_of_nonneg_left htime (mul_nonneg hC0 hroot0)
    _ = C * T ^ (κ / 2 - 1 / r) * (∫ y, ‖h a y‖ ^ r) ^ (1 / r) := by ring
    _ ≤ C * T ^ (κ / 2 - 1 / r) *
        (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal :=
      mul_le_mul_of_nonneg_left hroot (mul_nonneg hC0 (Real.rpow_nonneg hT.le _))

section CapPreparation

local notation "Conn" => OneFormVal 𝔤

/-- An actual cap preparation supplies a represented initial-class flow at every
positive selected time, for the exact translated background `Bext (t + ·)`. -/
theorem capPreparation_shifted_initialClassFlow
    (S : YMHSetting n 𝔤 V) {C₀ ϰ : ℝ} {cap : ℝ≥0}
    {τ : ℝ} {z : Split 𝔤 V} {d : Prepared S}
    {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hκ : 0 < kappaOf ϰ) (hcap : (cap : ℝ) ≤ 1)
    (hτ : 0 < τ) (hτcap : τ ≤ (cap : ℝ)) :
    ∀ t ∈ Ioc 0 τ, ∃ A₀ : TestDual Conn,
      IsRepresentedBy A₀ (Bext t) ∧
      IsInitialClassFlow S (kappaOf ϰ) τ A₀ (fun s => Bext (t + s)) := by
  have hCapFlow : IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext :=
    hPrep.2.2.1
  have hExt : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hCapFlow.1.2.1
  intro t ht
  have hShift : IsYMFlowOn S (Icc 0 τ) (fun s => Bext (t + s)) := by
    refine ⟨hExt.1.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq => ?_), fun s hs x => ?_⟩
    · exact ⟨⟨add_pos_of_pos_of_nonneg ht.1 hq.1.1,
        by nlinarith [ht.2, hq.1.2, hτcap]⟩, hq.2⟩
    · rw [interior_Icc] at hs
      have hts : t + s ∈ interior (Ioc (0 : ℝ) (2 * (cap : ℝ))) := by
        rw [interior_Ioc]
        refine ⟨add_pos ht.1 hs.1, ?_⟩
        calc
          t + s < t + τ := by nlinarith [hs.2]
          _ ≤ 2 * (cap : ℝ) := by nlinarith [ht.2, hτcap]
      simpa only [Function.comp_def, one_smul] using
        (hExt.2 (t + s) hts x).scomp s ((hasDerivAt_id s).const_add t)
  have hτone : τ ≤ 1 := hτcap.trans hcap
  have hShiftPos : IsYMFlowOn S (Ioc 0 τ) (fun s => Bext (t + s)) :=
    ⟨hShift.1.mono (prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun s hs => hShift.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  obtain ⟨A, hA, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
    (neg_neg_of_pos hκ) (I := Icc 0 τ) (B := fun s => Bext (t + s)) hShift.1
  obtain ⟨M, N, _, _, hBounds⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hτ hShift
  refine ⟨A 0, ?_, ?_⟩
  · simpa only [add_zero] using hRep 0 ⟨le_rfl, hτ.le⟩
  · refine ⟨⟨hτ, hShiftPos, ⟨A, hA, rfl,
      fun s hs => hRep s (Ioc_subset_Icc_self hs)⟩⟩, ⟨M, ?_⟩, ⟨N, ?_⟩⟩
    · intro s hs x
      refine (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one hs.1.le (hs.2.trans hτone)
          (by positivity)) (Real.sqrt_nonneg _)).trans ?_
      simpa only [one_mul, twoFormNorm] using (hBounds s (Ioc_subset_Icc_self hs) x).1
    · intro s hs x
      refine (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one hs.1.le (hs.2.trans hτone)
          (by positivity)) (norm_nonneg _)).trans ?_
      simpa only [one_mul] using (hBounds s (Ioc_subset_Icc_self hs) x).2

omit [FiniteDimensional ℝ 𝔤] in
/-- A covariant heat propagation depends on the background only through its
positive-time generator. -/
theorem covHeatPropagation_congr_of_background_eqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T : ℝ}
    {B B' : ℝ → Torus2 → Conn} {u₀ : TestDual E} {v : ℝ → Torus2 → E}
    (hv : IsCovHeatPropagation act κ T B u₀ v)
    (hEq : EqOn B B' (Ioc 0 T)) :
    IsCovHeatPropagation act κ T B' u₀ v := by
  change IsPropagationFrom (fun t => covLap act (B t)) κ T u₀ v at hv
  change IsPropagationFrom (fun t => covLap act (B' t)) κ T u₀ v
  rcases hv with ⟨⟨hSmooth, hEquation⟩, hTrace, hBound⟩
  refine ⟨⟨hSmooth, fun t ht x => ?_⟩, hTrace, hBound⟩
  change HasDerivAt (fun r => v r x) (covLap act (B' t) (v t) x) t
  rw [← hEq (interior_subset ht)]
  exact hEquation t ht x

/-- Transfer a propagation on a prepared background to the cap's extension at
any shorter positive horizon, using only the cap's positive-time `EqOn`. -/
theorem capPreparation_transfer_covHeatPropagation
    (S : YMHSetting n 𝔤 V) {C₀ ϰ : ℝ} {cap : ℝ≥0} {T : ℝ}
    {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hTcap : T ≤ (cap : ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ : ℝ} {u₀ : TestDual E}
    {v : ℝ → Torus2 → E}
    (hv : IsCovHeatPropagation act κ T d.B u₀ v) :
    IsCovHeatPropagation act κ T Bext u₀ v := by
  apply covHeatPropagation_congr_of_background_eqOn act hv
  intro s hs
  have hsCap : s ∈ Ioc 0 (cap : ℝ) := ⟨hs.1, hs.2.trans hTcap⟩
  exact (hPrep.2.1 hsCap).symm

/-- Restrict a propagation on `d.B` from the cap horizon to the selected
positive horizon, then transfer it to the cap's exact extension. -/
theorem capPreparation_restrict_transfer_covHeatPropagation
    (S : YMHSetting n 𝔤 V) {C₀ ϰ : ℝ} {cap : ℝ≥0} {τ : ℝ}
    {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hτ : 0 < τ) (hτcap : τ ≤ (cap : ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ : ℝ} {u₀ : TestDual E}
    {v : ℝ → Torus2 → E}
    (hv : IsCovHeatPropagation act κ cap d.B u₀ v) :
    IsCovHeatPropagation act κ τ Bext u₀ v := by
  exact capPreparation_transfer_covHeatPropagation S hPrep hτcap act
    (Proofs.isCovHeatPropagation_mono_horizon hτ hτcap hv)

omit [FiniteDimensional ℝ V] in
private theorem representedBy_add_continuous_higgs
    {u v : TestDual V} {f g : Torus2 → V}
    (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v g)
    (hf : Continuous f) (hg : Continuous g) : IsRepresentedBy (u + v) (f + g) := by
  intro φ
  simp only [LinearMap.add_apply, hu φ, hv φ, Pi.add_apply, smul_add]
  exact (integral_add
    (integrable_testFunction_smul φ (integrable_of_continuous_torus hf))
    (integrable_testFunction_smul φ (integrable_of_continuous_torus hg))).symm

/-- Internal deterministic slice packet for #104. It composes the prepared
large-Higgs heat slice, the cap's actual rough linear propagation, and the
measured continuous remainder. For late slices it restarts the actual smooth
deterministic field directly and pays the `2^(κ/2)` factor from `t ≥ τ/2`.
The containing packet obtains the large-Higgs heat and value bounds from
the prepared deterministic estimates. -/
theorem exists_actual_prepared_deterministic_higgs_slice_restart_cap
    (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₁ τ : ℝ} {cap : ℝ≥0}
    {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → OneFormVal 𝔤}
    {h₀ : Torus2 → V}
    {h L : ℝ → Torus2 → V} {K Cw Kh : ℝ}
    (hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hcap₁ : (cap : ℝ) ≤ 1) (hτ : 0 < τ) (hτcap : τ ≤ (cap : ℝ))
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hr : 1 ≤ rOf ϰ) (hκr : 1 / rOf ϰ ≤ kappaOf ϰ / 2) (ha : 0 < a)
    (hK : 0 ≤ K) (hCw : 0 ≤ Cw) (hKh : 0 ≤ Kh)
    (hSys : IsDeterministicSystemSol S (cap : ℝ) d.B d.C d.H d.H₀)
    (hLarge : IsLargeHiggs S (rOf ϰ) (cap : ℝ) d.B d.C h₀ h)
    (hL : IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) (cap : ℝ) d.B d.Hrough L)
    (hLValue : ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
      s ^ (kappaOf ϰ / 2) * ‖L s x‖ ≤ (cap : ℝ) ^ (-2 * a))
    (hRemValue : ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
      ‖d.H s x - L s x - h s x‖ ≤ K * s ^ (γ₁ - 4))
    (hLpValue : ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
      s ^ (1 / rOf ϰ) * ‖h s x‖ ≤ Kh * (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal)
    (hHHeat : ∀ t ∈ Ioc (0 : ℝ) τ,
      ∃ fH : C(Torus2, V), (∀ x, fH x = h t x) ∧
        ∃ vH : ℝ → Torus2 → V,
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) τ
            (fun s => Bext (t + s)) (torusContinuousTestDual fH) vH ∧
          ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x,
            s ^ (kappaOf ϰ / 2) * ‖vH s x‖ ≤
              Cw * τ ^ (kappaOf ϰ / 2 - 1 / rOf ϰ) *
                (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) τ) :
    ∃ Ht : TestDual V, IsRepresentedBy Ht (d.H t) ∧
      ∃ v : ℝ → Torus2 → V,
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) τ
          (fun s => Bext (t + s)) Ht v ∧
        ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x,
          s ^ (kappaOf ϰ / 2) * ‖v s x‖ ≤
            (Cw + 2 * Kh) * τ ^ (kappaOf ϰ / 2 - 1 / rOf ϰ) *
                (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal +
              (2 : ℝ) ^ (kappaOf ϰ / 2) * τ ^ (-2 * a) +
              K * τ ^ (kappaOf ϰ / 2) * t ^ (γ₁ - 4) := by
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let p := κ / 2
  let β := 1 / r
  let α := κ / 2 - 1 / r
  let A := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  let R := (Cw + 2 * Kh) * τ ^ α * A + 2 ^ p * τ ^ (-2 * a) +
    K * τ ^ p * t ^ (γ₁ - 4)
  have hτcapPos : 0 < (cap : ℝ) := hτ.trans_le hτcap
  have hβpos : 0 < β := one_div_pos.mpr (zero_lt_one.trans_le hr)
  have hβnonneg : 0 ≤ β := hβpos.le
  have hβle : β ≤ 1 := (div_le_iff₀ (by linarith : 0 < r)).2 (by simpa [β] using hr)
  have hα : 0 ≤ α := by dsimp [α, β]; linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hCapPower : (cap : ℝ) ^ (-2 * a) ≤ τ ^ (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos hτ hτcap (by linarith)
  obtain ⟨Ainit, hRepAinit, hInit⟩ := capPreparation_shifted_initialClassFlow
    S hPrep hκ hcap₁ hτ hτcap t ht
  have hBshift : IsYMFlowOn S (Ioc 0 τ) (fun s => Bext (t + s)) := hInit.1.2.1
  have hDFshift : ∃ C : ℝ, ∀ s ∈ Ioc 0 τ, ∀ x,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (Bext (t + s)) x‖ ≤ C := hInit.2.2
  have hBfull : IsYMFlowOn S (Ioc 0 (t + τ)) Bext := by
    have hFlowExt : IsInitialClassFlow S (kappaOf ϰ) (2 * (cap : ℝ)) d.A₀ Bext :=
      hPrep.2.2.1
    have hYM : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hFlowExt.1.2.1
    have htop : t + τ ≤ 2 * (cap : ℝ) := by nlinarith [ht.2, hτcap]
    have hsub : Ioc (0 : ℝ) (t + τ) ⊆ Ioc 0 (2 * (cap : ℝ)) :=
      Ioc_subset_Ioc_right htop
    exact ⟨hYM.1.mono (prod_mono_left hsub), fun s hs =>
      hYM.2 s (interior_mono hsub hs)⟩
  have hLτ : IsCovHeatPropagation (higgsAct S) κ τ Bext d.Hrough L :=
    capPreparation_restrict_transfer_covHeatPropagation S hPrep hτ hτcap
      (higgsAct S) hL
  have hLValueτ : ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x, s ^ p * ‖L s x‖ ≤ τ ^ (-2 * a) := by
    intro s hs x
    have hsCap : s ∈ Ioc (0 : ℝ) (cap : ℝ) := ⟨hs.1, hs.2.trans hτcap⟩
    exact (hLValue s hsCap x).trans hCapPower
  have hRslab : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => (d.H - L - h) q.1 (torusProj q.2))
      (Ioc (0 : ℝ) τ ×ˢ univ) := by
    have hsub : Ioc (0 : ℝ) τ ⊆ Ioc 0 (cap : ℝ) := Ioc_subset_Ioc_right hτcap
    exact ((hSys.2.2.1.1.sub hL.1.1).sub hLarge.1.1).mono (prod_mono_left hsub)
  have hRcont : Continuous
      (fun q : Ioc (0 : ℝ) τ × Torus2 => (d.H - L - h) q.1 q.2) :=
    continuous_torusLift_slab hRslab.continuousOn
  have hRcontSlice : Continuous (fun x : Torus2 => d.H t x - L t x - h t x) := by
    have htI : Continuous (fun x : Torus2 => ((⟨t, ht⟩ : Ioc (0 : ℝ) τ), x)) :=
      continuous_const.prodMk continuous_id
    exact hRcont.comp htI
  have hContL : Continuous (L t) :=
    continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hLτ.1.1 ht).continuous
  have hRnonneg_t : 0 ≤ K * t ^ (γ₁ - 4) :=
    mul_nonneg hK (Real.rpow_nonneg ht.1.le _)
  let fR : C(Torus2, V) := ⟨fun x => d.H t x - L t x - h t x, hRcontSlice⟩
  have hfRnorm : ‖fR‖ ≤ K * t ^ (γ₁ - 4) :=
    (ContinuousMap.norm_le fR hRnonneg_t).2 (fun x => hRemValue t
      ⟨ht.1, ht.2.trans hτcap⟩ x)
  have hRemRep : IsRepresentedBy (torusContinuousTestDual fR) (fun x => fR x) :=
    isRepresentedBy_torusContinuousTestDual fR
  obtain ⟨vR, hvR, hvRvalue⟩ := exists_higgs_heat_of_continuous_with_weighted_value
    S hκ hκ' hτ hBshift hDFshift hRemRep
  have hRweighted (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) τ) (x : Torus2) :
      s ^ p * ‖vR s x‖ ≤ K * τ ^ p * t ^ (γ₁ - 4) := by
    calc
      _ ≤ τ ^ p * ‖fR‖ := hvRvalue s hs x
      _ ≤ τ ^ p * (K * t ^ (γ₁ - 4)) :=
        mul_le_mul_of_nonneg_left hfRnorm (Real.rpow_nonneg hτ.le _)
      _ = _ := by ring
  have hSmooth (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) τ) :
      ContDiff ℝ (⊤ : ℕ∞) ((fun r => Bext (t + r)) s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r => Bext (t + r)) (I := Ioc 0 τ)
      (t := s) hBshift.1 hs
  by_cases hEarly : t ≤ τ / 2
  · obtain ⟨fH, hfH, vH, hvH, hvHvalue⟩ := hHHeat t ht
    obtain ⟨w, _, _, hRepTrace⟩ := hLτ.2.1
    let HtL := w t
    have hRepL : IsRepresentedBy HtL (L t) := hRepTrace t ht
    obtain ⟨vL, hvL, -, hvLvalue⟩ := exists_rough_higgs_heat_restart_with_weighted_value
      S hκ ht.1 hEarly hBfull hLτ hRepL hLValueτ
    let fHdual := torusContinuousTestDual fH
    have hRepH : IsRepresentedBy fHdual (h t) := by
      have hfun : (⇑fH : Torus2 → V) = h t := funext hfH
      exact hfun ▸ isRepresentedBy_torusContinuousTestDual fH
    have hRepSum : IsRepresentedBy (fHdual + HtL + torusContinuousTestDual fR)
        (fun x => h t x + L t x + fR x) := by
      exact representedBy_add_continuous_higgs
        (representedBy_add_continuous_higgs hRepH hRepL
          (continuous_of_continuous_comp_torusProj
            (contDiff_torusLift_slice hLarge.1.1 ⟨ht.1, ht.2.trans hτcap⟩).continuous)
          hContL)
        hRemRep
        ((continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice hLarge.1.1 ⟨ht.1, ht.2.trans hτcap⟩).continuous).add
          hContL)
        hRcontSlice
    have hRepHslice : IsRepresentedBy
        (fHdual + HtL + torusContinuousTestDual fR) (d.H t) := by
      have hfun : (fun x => h t x + L t x + fR x) = d.H t := by
        funext x
        change h t x + L t x + (d.H t x - L t x - h t x) = d.H t x
        abel
      rw [← hfun]
      exact hRepSum
    have hLweighted (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) τ) (x : Torus2) :
        s ^ p * ‖vL s x‖ ≤ 2 ^ p * τ ^ (-2 * a) := hvLvalue s hs x
    have hBound (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) τ) (x : Torus2) :
        s ^ p * ‖vH s x + vL s x + vR s x‖ ≤
          Cw * τ ^ α * A + 2 ^ p * τ ^ (-2 * a) + K * τ ^ p * t ^ (γ₁ - 4) := by
      calc
        _ ≤ s ^ p * (‖vH s x‖ + ‖vL s x‖ + ‖vR s x‖) := by
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
            (Real.rpow_nonneg hs.1.le _)
        _ = s ^ p * ‖vH s x‖ + s ^ p * ‖vL s x‖ + s ^ p * ‖vR s x‖ := by ring
        _ ≤ Cw * τ ^ α * A + 2 ^ p * τ ^ (-2 * a) + K * τ ^ p * t ^ (γ₁ - 4) :=
          add_le_add (add_le_add (hvHvalue s hs x) (hLweighted s hs x))
            (hRweighted s hs x)
    refine ⟨fHdual + HtL + torusContinuousTestDual fR, hRepHslice, ?_⟩
    refine ⟨vH + vL + vR,
      Proofs.IsCovHeatPropagation.add hκ hSmooth
        (Proofs.IsCovHeatPropagation.add hκ hSmooth hvH hvL) hvR, ?_⟩
    intro s hs x
    have hcoeff : Cw * τ ^ (κ / 2 - 1 / r) *
        (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal ≤
        (Cw + 2 * Kh) * τ ^ (κ / 2 - 1 / r) *
        (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal := by
      have hbase : Cw ≤ Cw + 2 * Kh := by linarith
      have hfac : 0 ≤ τ ^ (κ / 2 - 1 / r) *
          (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal :=
        mul_nonneg (Real.rpow_nonneg hτ.le _) hA
      calc
        _ = Cw * (τ ^ (κ / 2 - 1 / r) *
            (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal) := by ring
        _ ≤ (Cw + 2 * Kh) * (τ ^ (κ / 2 - 1 / r) *
            (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal) :=
          mul_le_mul_of_nonneg_right hbase hfac
        _ = _ := by ring
    calc
      _ ≤ Cw * τ ^ α * A + 2 ^ p * τ ^ (-2 * a) + K * τ ^ p * t ^ (γ₁ - 4) :=
        hBound s hs x
      _ ≤ R := by
        dsimp [R]
        exact add_le_add (add_le_add hcoeff le_rfl) le_rfl
  · have hLate : τ / 2 ≤ t := le_of_not_ge hEarly
    have htCap : t ∈ Ioc (0 : ℝ) (cap : ℝ) := ⟨ht.1, ht.2.trans hτcap⟩
    have hHcont : Continuous (d.H t) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hSys.2.2.1.1 htCap).continuous
    let fH : C(Torus2, V) := ⟨d.H t, hHcont⟩
    have hRepHcont : IsRepresentedBy (torusContinuousTestDual fH) (⇑fH) :=
      isRepresentedBy_torusContinuousTestDual fH
    have hRepH : IsRepresentedBy (torusContinuousTestDual fH) (d.H t) := by
      exact (show (⇑fH : Torus2 → V) = d.H t from rfl) ▸ hRepHcont
    have hβpow : 0 < t ^ β := Real.rpow_pos_of_pos ht.1 β
    have hppow : 0 < t ^ p := Real.rpow_pos_of_pos ht.1 p
    have hHnorm (x : Torus2) : ‖h t x‖ ≤ Kh * A / t ^ β :=
      (le_div_iff₀ hβpow).2 (by simpa only [mul_comm] using hLpValue t htCap x)
    have hLnorm (x : Torus2) : ‖L t x‖ ≤ (cap : ℝ) ^ (-2 * a) / t ^ p :=
      (le_div_iff₀ hppow).2 (by simpa only [mul_comm] using hLValue t htCap x)
    have hMnonneg : 0 ≤ Kh * A / t ^ β + (cap : ℝ) ^ (-2 * a) / t ^ p +
        K * t ^ (γ₁ - 4) := by
      apply add_nonneg
      · exact add_nonneg
          (div_nonneg (mul_nonneg hKh hA) hβpow.le)
          (div_nonneg (Real.rpow_nonneg hτcapPos.le _) hppow.le)
      · exact mul_nonneg hK (Real.rpow_nonneg ht.1.le _)
    have hPoint (x : Torus2) : ‖d.H t x‖ ≤
        Kh * A / t ^ β + (cap : ℝ) ^ (-2 * a) / t ^ p + K * t ^ (γ₁ - 4) := by
      calc
        _ = ‖h t x + L t x + (d.H t x - L t x - h t x)‖ := by congr 1; abel
        _ ≤ ‖h t x‖ + ‖L t x‖ + ‖d.H t x - L t x - h t x‖ := by
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ _ := add_le_add (add_le_add (hHnorm x) (hLnorm x))
          (hRemValue t htCap x)
    have hfNorm : ‖fH‖ ≤ Kh * A / t ^ β + (cap : ℝ) ^ (-2 * a) / t ^ p +
        K * t ^ (γ₁ - 4) := (ContinuousMap.norm_le fH hMnonneg).2 hPoint
    obtain ⟨v, hv, hvvalue⟩ := exists_higgs_heat_of_continuous_with_weighted_value
      S hκ hκ' hτ hBshift hDFshift (f := fH) hRepHcont
    have hTime : τ ≤ 2 * t := by linarith [hLate]
    have hBetaTime : τ ^ β ≤ (2 * t) ^ β :=
      Real.rpow_le_rpow hτ.le hTime hβnonneg
    have hBetaMul : (2 * t) ^ β = 2 ^ β * t ^ β :=
      Real.mul_rpow (by norm_num) ht.1.le
    have hBetaRatio : τ ^ β / t ^ β ≤ 2 ^ β :=
      (div_le_iff₀ hβpow).2 (hBetaTime.trans_eq hBetaMul)
    have hBetaTwo : 2 ^ β ≤ (2 : ℝ) := by
      calc
        2 ^ β ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) hβle
        _ = 2 := by norm_num
    have hRatioH : τ ^ p / t ^ β ≤ 2 * τ ^ α := by
      have hsplit : τ ^ p = τ ^ α * τ ^ β := by
        rw [← Real.rpow_add hτ]
        congr 1
        dsimp [α, β, p]
        ring
      calc
        _ = τ ^ α * (τ ^ β / t ^ β) := by rw [hsplit]; ring
        _ ≤ τ ^ α * 2 ^ β :=
          mul_le_mul_of_nonneg_left hBetaRatio (Real.rpow_nonneg hτ.le _)
        _ ≤ τ ^ α * 2 :=
          mul_le_mul_of_nonneg_left hBetaTwo (Real.rpow_nonneg hτ.le _)
        _ = 2 * τ ^ α := by ring
    have hHpTerm : τ ^ p * (Kh * A / t ^ β) ≤ 2 * Kh * τ ^ α * A := by
      calc
        _ = Kh * A * (τ ^ p / t ^ β) := by ring
        _ ≤ Kh * A * (2 * τ ^ α) :=
          mul_le_mul_of_nonneg_left hRatioH (mul_nonneg hKh hA)
        _ = _ := by ring
    have hpTime : τ ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow hτ.le hTime hp.le
    have hpMul : (2 * t) ^ p = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht.1.le
    have hpRatio : τ ^ p / t ^ p ≤ 2 ^ p :=
      (div_le_iff₀ hppow).2 (hpTime.trans_eq hpMul)
    have hCapTerm : 0 ≤ (cap : ℝ) ^ (-2 * a) := Real.rpow_nonneg hτcapPos.le _
    have hLpTerm : τ ^ p * ((cap : ℝ) ^ (-2 * a) / t ^ p) ≤
        2 ^ p * τ ^ (-2 * a) := by
      calc
        _ = (cap : ℝ) ^ (-2 * a) * (τ ^ p / t ^ p) := by ring
        _ ≤ (cap : ℝ) ^ (-2 * a) * 2 ^ p :=
          mul_le_mul_of_nonneg_left hpRatio hCapTerm
        _ ≤ 2 ^ p * τ ^ (-2 * a) := by
          rw [mul_comm ((cap : ℝ) ^ (-2 * a))]
          exact mul_le_mul_of_nonneg_left hCapPower (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
    refine ⟨torusContinuousTestDual fH, hRepH, v, hv, ?_⟩
    intro s hs x
    have hTotal : s ^ p * ‖v s x‖ ≤ τ ^ p * ‖fH‖ := hvvalue s hs x
    calc
      _ ≤ τ ^ p * (Kh * A / t ^ β + (cap : ℝ) ^ (-2 * a) / t ^ p +
          K * t ^ (γ₁ - 4)) :=
        hTotal.trans (mul_le_mul_of_nonneg_left hfNorm (Real.rpow_nonneg hτ.le _))
      _ = τ ^ p * (Kh * A / t ^ β) + τ ^ p * ((cap : ℝ) ^ (-2 * a) / t ^ p) +
          K * τ ^ p * t ^ (γ₁ - 4) := by simp only [mul_add]; ring
      _ ≤ 2 * Kh * τ ^ α * A + 2 ^ p * τ ^ (-2 * a) +
          K * τ ^ p * t ^ (γ₁ - 4) := add_le_add (add_le_add hHpTerm hLpTerm) le_rfl
      _ ≤ (Cw + 2 * Kh) * τ ^ (κ / 2 - 1 / r) *
            (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal +
          (2 : ℝ) ^ (κ / 2) * τ ^ (-2 * a) +
          K * τ ^ (κ / 2) * t ^ (γ₁ - 4) := by
        have hbase : 2 * Kh ≤ Cw + 2 * Kh := by linarith
        have hfac : 0 ≤ τ ^ α * A := mul_nonneg (Real.rpow_nonneg hτ.le _) hA
        have hfirst : 2 * Kh * τ ^ α * A ≤ (Cw + 2 * Kh) * τ ^ α * A := by
          calc
            _ = (2 * Kh) * (τ ^ α * A) := by ring
            _ ≤ (Cw + 2 * Kh) * (τ ^ α * A) := mul_le_mul_of_nonneg_right hbase hfac
            _ = _ := by ring
        exact add_le_add (add_le_add hfirst le_rfl) le_rfl

/-- Consume the actual deterministic split from the prepared-slab estimate.
The large-Higgs pointwise profile is recovered from the proved Section 5
mixed-norm estimate, and the shifted heat profile is recovered from the
proved shifted large-Higgs estimate using the cap's actual initial-class
flow on each selected slice. -/
theorem eventually_exists_prepared_deterministic_higgs_slice_restart_from_split
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ Cw Kh : ℝ, 1 ≤ Cw ∧ 0 < Kh ∧
        ∀ {C₀ a γ₁ : ℝ} {cap : ℝ≥0} {τ : ℝ}
          {z : Split 𝔤 V} {d : Prepared S}
          {Bext : ℝ → Torus2 → OneFormVal 𝔤}
          (_ha : 0 < a) (_hcap₁ : (cap : ℝ) ≤ 1)
          (_hτ : 0 < τ) (_hτcap : τ ≤ (cap : ℝ))
          (_hPrep : IsCapPreparation S C₀ ϰ cap z d Bext)
          (_hSys : IsDeterministicSystemSol S (cap : ℝ) d.B d.C d.H d.H₀)
          {K : ℝ} (_hK : 0 ≤ K),
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          (hSplit :
            (∃ B₀, IsDeterministicBackground S κ (cap : ℝ) B₀ d.B) ∧
            ∃ h L : ℝ → Torus2 → V,
              IsLargeHiggs S r (cap : ℝ) d.B d.C h₀ h ∧ h 0 = h₀ ∧
              IsCovHeatPropagation (higgsAct S) κ (cap : ℝ) d.B d.Hrough L ∧
              (∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
                s ^ (κ / 2) * ‖L s x‖ ≤ (cap : ℝ) ^ (-2 * a)) ∧
              ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ),
                (higgsRemainderNorm S s d.B (d.H - L - h) ≤
                  ENNReal.ofReal (K * s ^ (γ₁ - 4)) ∧
                  ∀ x, ‖d.H s x - L s x - h s x‖ ≤ K * s ^ (γ₁ - 4))) →
          ∀ t ∈ Ioc (0 : ℝ) τ,
            ∃ Ht : TestDual V, IsRepresentedBy Ht (d.H t) ∧
              ∃ v : ℝ → Torus2 → V,
                IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
                  κ τ (fun s => Bext (t + s)) Ht v ∧
                ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x,
                  s ^ (κ / 2) * ‖v s x‖ ≤
                    (Cw + 2 * Kh) * τ ^ (κ / 2 - 1 / r) *
                        (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal +
                      (2 : ℝ) ^ (κ / 2) * τ ^ (-2 * a) +
                      K * τ ^ (κ / 2) * t ^ (γ₁ - 4) := by
  have hNear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioc 0 (1 / 2) :=
    Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hNear, largeHiggs_apriori_bounds S,
    eventually_exists_largeHiggs_shifted_covHeat_weighted_bound S]
    with ϰ hϰ hApriori hShifted
  dsimp only at hApriori hShifted
  let κ := kappaOf ϰ
  let r := rOf ϰ
  have hκ : 0 < κ := by dsimp [κ, kappaOf]; exact pow_pos hϰ.1 64
  have hκhalf : κ < 1 / 2 := by
    have hpow62 : ϰ ^ (62 : ℕ) ≤ 1 :=
      pow_le_one₀ hϰ.1.le (hϰ.2.trans (by norm_num))
    have hpow2 : ϰ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hϰ.1.le hϰ.2 2
    have hpow64 : ϰ ^ (64 : ℕ) ≤ 1 / 4 := by
      calc
        ϰ ^ (64 : ℕ) = ϰ ^ (62 : ℕ) * ϰ ^ (2 : ℕ) := by rw [← pow_add]
        _ ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
          mul_le_mul hpow62 hpow2 (pow_nonneg hϰ.1.le _) (by norm_num)
        _ = 1 / 4 := by norm_num
    dsimp [κ, kappaOf]
    nlinarith
  have hr₂ : 2 ≤ r := by
    change 2 ≤ (ϰ ^ (128 : ℕ))⁻¹
    rw [le_inv_comm₀ (by norm_num) (pow_pos hϰ.1 128)]
    calc
      ϰ ^ (128 : ℕ) = ϰ ^ (127 : ℕ) * ϰ := by rw [pow_succ]
      _ ≤ 1 * ϰ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ hϰ.1.le (hϰ.2.trans (by norm_num))) hϰ.1.le
      _ ≤ 1 / 2 := by simpa using hϰ.2
      _ ≤ 2⁻¹ := by norm_num
  have hr : 1 ≤ r := by linarith
  have hκr : 1 / r ≤ κ / 2 := by
    have hR : r = (ϰ ^ (128 : ℕ))⁻¹ := by
      change ϰ ^ (-128 : ℤ) = (ϰ ^ (128 : ℕ))⁻¹
      rfl
    have hK : κ = ϰ ^ (64 : ℕ) := by rfl
    rw [one_div, hR, hK, inv_inv]
    have hpow : ϰ ^ (128 : ℕ) = ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ) := by
      rw [← pow_add]
    rw [hpow]
    calc
      ϰ ^ (64 : ℕ) * ϰ ^ (64 : ℕ) ≤
          (1 / 2 : ℝ) * ϰ ^ (64 : ℕ) :=
        mul_le_mul_of_nonneg_right hκhalf.le (pow_nonneg hϰ.1.le _)
      _ = ϰ ^ (64 : ℕ) / 2 := by ring
  obtain ⟨Kh, hKh, hLargeBounds⟩ := hApriori
  obtain ⟨Cw, hCw, hShiftBounds⟩ := hShifted
  refine ⟨Cw, Kh, hCw, hKh, ?_⟩
  intro C₀ a γ₁ cap τ z d Bext ha hcap₁ hτ hτcap hPrep hSys K hK h₀ hSplit
  rcases hSplit with ⟨⟨B₀, hBG⟩, hRest⟩
  rcases hRest with ⟨h, L, hLarge, hh₀, hL, hLValue, hRemValue⟩
  have hCapPos : 0 < (cap : ℝ) := hτ.trans_le hτcap
  have hAprioriCap := hLargeBounds hCapPos hcap₁ hBG hSys hLarge
  have hLpENorm : eLpNorm h₀ (ENNReal.ofReal r) volume ≠ ⊤ :=
    hLarge.2.1.eLpNorm_ne_top
  let A := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hMixReal : weightedDerivativeMixedNorm (higgsAct S) d.B (cap : ℝ)
        ⊤ ⊤ (fun s => s ^ (1 / r)) h 0 ≤ ENNReal.ofReal (Kh * A) := by
    have hMix := hAprioriCap.2.1
    have hEq : ENNReal.ofReal Kh * eLpNorm h₀ (ENNReal.ofReal r) volume =
        ENNReal.ofReal (Kh * A) := by
      rw [← ENNReal.ofReal_toReal hLpENorm, ← ENNReal.ofReal_mul hKh.le]
    rw [hEq] at hMix
    exact hMix
  have hSlabContinuous : Continuous
      (fun q : Ioc (0 : ℝ) (cap : ℝ) × Torus2 => h q.1 q.2) :=
    continuous_torusLift_slab hLarge.1.1.continuousOn
  have hWeight : ContinuousOn (fun s : ℝ => s ^ (1 / r))
      (Ioc (0 : ℝ) (cap : ℝ)) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  have hWeightNonneg : ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), 0 ≤ s ^ (1 / r) :=
    fun s hs => Real.rpow_nonneg hs.1.le _
  have hLpValue : ∀ s ∈ Ioc (0 : ℝ) (cap : ℝ), ∀ x,
      s ^ (1 / r) * ‖h s x‖ ≤ Kh * A := by
    intro s hs x
    exact weighted_higgs_value_le_of_mixedNorm_le S hCapPos
      (mul_nonneg hKh.le hA) hSlabContinuous hWeight hWeightNonneg hMixReal hs x
  have hBGu : IsDeterministicBackground S κ τ B₀ d.B :=
    Proofs.isDeterministicBackground_mono_horizon hBG hτ hτcap
  have hSysu : IsDeterministicSystemSol S τ d.B d.C d.H d.H₀ :=
    Proofs.isDeterministicSystemSol_mono_horizon hSys hτ hτcap
  have hSub : Ioc (0 : ℝ) τ ⊆ Ioc 0 (cap : ℝ) := Ioc_subset_Ioc_right hτcap
  have hLargeu : IsLargeHiggs S r τ d.B d.C h₀ h := by
    refine ⟨⟨hLarge.1.1.mono (prod_mono_left hSub),
      fun s hs x => hLarge.1.2 s (interior_mono hSub hs) x⟩,
      ⟨hLarge.2.1, ?_⟩⟩
    exact hLarge.2.2.mono_left (nhdsWithin_mono 0 hSub)
  have hInitial : ∀ b ∈ Ioc (0 : ℝ) τ,
      ∃ A₀ : TestDual (OneFormVal 𝔤),
        IsInitialClassFlow S κ τ A₀ (fun s => Bext (b + s)) := by
    intro b hb
    obtain ⟨A₀, _, hFlow⟩ := capPreparation_shifted_initialClassFlow
      S hPrep hκ hcap₁ hτ hτcap b hb
    exact ⟨A₀, hFlow⟩
  have hShiftCap := hShiftBounds hτ (hτcap.trans hcap₁)
    hBGu hSysu hLargeu (Bshift := fun b s => Bext (b + s)) hInitial
  have hHHeat : ∀ t ∈ Ioc (0 : ℝ) τ,
      ∃ fH : C(Torus2, V), (∀ x, fH x = h t x) ∧
        ∃ vH : ℝ → Torus2 → V,
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ τ
            (fun s => Bext (t + s)) (torusContinuousTestDual fH) vH ∧
          ∀ s ∈ Ioc (0 : ℝ) τ, ∀ x,
            s ^ (κ / 2) * ‖vH s x‖ ≤
              Cw * τ ^ (κ / 2 - 1 / r) * A := by
    intro t ht
    simpa only [A] using hShiftCap t ht
  intro t ht
  simpa only [A] using exists_actual_prepared_deterministic_higgs_slice_restart_cap
    S hPrep hcap₁ hτ hτcap hκ hκhalf hr hκr ha hK (zero_le_one.trans hCw) hKh.le
    hSys hLarge hL
    hLValue (fun s hs x => (hRemValue s hs).2 x) hLpValue hHHeat ht

end CapPreparation

end YangMillsGlobal
