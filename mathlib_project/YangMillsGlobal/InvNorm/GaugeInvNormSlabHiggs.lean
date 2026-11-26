module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.CovariantHolderNormBounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.YMFlow.DeTurck.RoughDifference
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Higgs heat value estimates on a selected short slab -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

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

end YangMillsGlobal
