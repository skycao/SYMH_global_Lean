/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationBackground
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.IsRegularLinearHiggs
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Section5.HiggsFourDissipation
import YangMillsGlobal.Frozen.Section5.LargeHiggsDecrease
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.RoughBackgroundHeatLpBounds
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothHeatComparison

/-! # Transfer of the deterministic cubic Higgs pairing -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev torusMass : ℝ := (2 * Real.pi) ^ 2

private theorem one_le_torusMass : 1 ≤ torusMass := by
  unfold torusMass
  nlinarith [Real.pi_gt_three]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_four_le_of_exponent {f : Torus2 → V} {p : ℝ≥0∞}
    (hp : 4 ≤ p) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal torusMass * eLpNorm f p volume := by
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf).trans ?_
  rw [torus_volume_univ, mul_comm (ENNReal.ofReal torusMass),
    ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le one_le_torusMass)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow_of_exponent_le one_le_torusMass ?_).trans_eq (Real.rpow_one _)))
  norm_num
  linarith [inv_nonneg.mpr (ENNReal.toReal_nonneg (a := p))]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_continuous_memLp {f : Torus2 → V} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp f q volume :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem pairing_nhds_prefix {T : ℝ} (hT : 0 < T) :
    𝓝[>] (0 : ℝ) ≤ 𝓝[Ioc 0 T] 0 :=
  le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ioc_self))

private theorem pairing_linear_four_le (S : YMHSetting n 𝔤 V) {r T : ℝ} (hr : 4 ≤ r)
    (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {f : Torus2 → V} {u : ℝ → Torus2 → V} (hu : IsRegularLinearHiggs S r T B f u)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    eLpNorm (u t) 4 volume ≤ eLpNorm f 4 volume := by
  let act := higgsAct S
  have hr₄ : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa using ENNReal.ofReal_le_ofReal hr
  have hTrace := hu.2.2.mono_left (pairing_nhds_prefix hT)
  have hFour : Tendsto (fun s => eLpNorm (u s - f) 4 volume) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hUpper := ENNReal.Tendsto.const_mul hTrace
      (Or.inr (ENNReal.ofReal_ne_top (r := torusMass)))
    rw [mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    have hc := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1.1 (Ioo_subset_Ioc_self hs)).continuous
    exact pairing_four_le_of_exponent hr₄ (hc.aestronglyMeasurable.sub hu.2.1.aestronglyMeasurable)
  have hLimit := hFour.add (tendsto_const_nhds (x := eLpNorm f 4 volume))
  rw [zero_add] at hLimit
  -- Start the contraction at a positive time and then take the strong trace limit.
  obtain ⟨kernel, hKernel⟩ := (existsUnique_isCovHeatKernel_of_liftedEvolution S hT hB).1
  apply ge_of_tendsto hLimit
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
  have hsub : Icc s T ⊆ Ioc 0 T := fun _ h => ⟨hs.1.trans_le h.1, h.2⟩
  have hu' : IsClassicalSolOn (fun b => covLap act (B b)) (Icc s T) u :=
    ⟨hu.1.1.mono (prod_mono_left hsub), fun b hb => hu.1.2 b (interior_mono hsub hb)⟩
  have hInit := contDiff_torusLift_slice hu.1.1 (Ioo_subset_Ioc_self hsT)
  obtain ⟨U, hU, hU₀, hRep⟩ := hKernel.2 s hsT (u s) hInit
  have heq := eqOn_isClassicalSolOn_covLap act S.inner_rhoStar_left hsT.2
    (hB.1.mono (prod_mono_left hsub)) hu' hU hU₀.symm
    (show t ∈ Icc s T from ⟨hs.2.le, ht.2⟩)
  have hFormula : u t = fun x => ∫ y, kernel s y t x (u s y) :=
    heq.trans (funext (hRep t ⟨hs.2, ht.2⟩))
  rw [hFormula]
  refine (eLpNorm_integral_covHeatKernel_apply_le S act S.inner_rhoStar_left hB hKernel
    hs.1 hs.2 ht.2 ⟨u s, continuous_of_continuous_comp_torusProj hInit.continuous⟩
    (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
  change eLpNorm (u s) 4 volume ≤ _
  simpa only [sub_add_cancel] using
    eLpNorm_add_le (f := u s - f) (g := f) (μ := volume) (p := 4) (by norm_num)

private theorem pairing_smooth_background (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T) (hT₁ : T ≤ 1) {Bs : ℝ → Torus2 → OneFormVal 𝔤}
    (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    (∃ B₀, IsDeterministicBackground S κ T B₀ Bs) ∧
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (Bs t) x‖ ≤ D := by
  let f : C(Icc (0 : ℝ) T × Torus2, OneFormVal 𝔤) :=
    ⟨_, continuous_torusLift_slab hBs.1.continuousOn⟩
  let W (s : ℝ) := torusContinuousTestDual (f.curry (projIcc 0 T hT.le s))
  have hW : IsContNegHolderOn (-κ) (Icc 0 T) W := by
    refine ⟨fun s _ => torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) _, ?_⟩
    intro s _
    exact tendsto_negHolderNorm_sub_of_isRepresentedBy (neg_lt_zero.mpr hκ)
      ((f.curry.continuous.comp (continuous_projIcc (h := hT.le))).continuousAt.continuousWithinAt)
      (fun _ => isRepresentedBy_torusContinuousTestDual _)
      (isRepresentedBy_torusContinuousTestDual _)
  have hF := contDiffOn_curvature_torusLift S hT (m := 1) (hBs.1.of_le (by simp)) 0 1
  let F (s : ℝ) (x : Torus2) := curvature S (Bs s) x 0 1
  let G (j : Fin 2) (s : ℝ) (x : Torus2) := covD S.bracket (Bs s) j (F s) x
  let F' : C(Icc (0 : ℝ) T × Torus2, 𝔤) :=
    ⟨_, continuous_torusLift_slab (f := F) hF.continuousOn⟩
  let G' (j : Fin 2) : C(Icc (0 : ℝ) T × Torus2, 𝔤) :=
    ⟨_, continuous_torusLift_slab (f := G j)
      (contDiffOn_covD_torusLift S.bracket hT (m := 0) (u := F)
        (hBs.1.of_le (by simp)) (by simpa using hF) j).continuousOn⟩
  have hBound {s : ℝ} (hs : s ∈ Ioc 0 T) (j : Fin 2) (x : Torus2) :
      ‖G j s x‖ ≤ ‖G' j‖ :=
    ContinuousMap.norm_coe_le_norm (G' j) (⟨s, Ioc_subset_Icc_self hs⟩, x)
  have hWeighted {s b : ℝ} (hs : s ∈ Ioc 0 T) (hb : 0 ≤ b) {y : 𝔤} {K : ℝ}
      (hy : ‖y‖ ≤ K) : ENNReal.ofReal (s ^ b) * ‖y‖ₑ ≤ ENNReal.ofReal K := by
    rw [← ofReal_norm]
    exact (mul_le_mul' (ENNReal.ofReal_le_one.2
      (Real.rpow_le_one hs.1.le (hs.2.trans hT₁) hb)) (ENNReal.ofReal_le_ofReal hy)).trans_eq
      (one_mul _)
  have hFlow : IsYMFlowOn S (Ioc 0 T) Bs :=
    ⟨hBs.1.mono (prod_mono_left Ioc_subset_Icc_self),
      fun s hs => hBs.2 s (interior_mono Ioc_subset_Icc_self hs)⟩
  refine ⟨⟨W 0, ⟨hT, hFlow, W, hW, rfl, ?_⟩, ?_, ?_⟩,
    ‖G' 0‖ + ‖G' 1‖, ?_⟩
  · intro s hs
    rw [show W s = torusContinuousTestDual (f.curry ⟨s, Ioc_subset_Icc_self hs⟩) by
      simp only [W, projIcc_of_mem hT.le (Ioc_subset_Icc_self hs)]]
    exact isRepresentedBy_torusContinuousTestDual (f.curry ⟨s, Ioc_subset_Icc_self hs⟩)
  · exact (iSup₂_le fun s hs => iSup_le fun x => hWeighted hs (by positivity)
      (ContinuousMap.norm_coe_le_norm F' (⟨s, Ioc_subset_Icc_self hs⟩, x))).trans_lt
      ENNReal.ofReal_lt_top
  · refine (Finset.sum_le_sum fun j _ => iSup₂_le fun s hs =>
      iSup_le fun x => hWeighted hs (by positivity) (hBound hs j x)).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  · intro s hs x
    have hdiv : ‖covDivCurvature S (Bs s) x‖ ≤ ‖G' 0‖ + ‖G' 1‖ := by
      calc
        _ ≤ ‖covDivCurvature S (Bs s) x 0‖ + ‖covDivCurvature S (Bs s) x 1‖ :=
          norm_oneFormVal_le _
        _ = ‖G 1 s x‖ + ‖G 0 s x‖ := by
          rw [covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
        _ ≤ _ := (add_le_add (hBound hs 1 x) (hBound hs 0 x)).trans_eq (add_comm _ _)
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_one hs.1.le (hs.2.trans hT₁) (by positivity)) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hdiv)

private theorem pairing_negHolder_le_lp (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {κ r : ℝ}
    (hκ : 0 < κ) (hr : 1 ≤ r) (hrκ : 1 / r ≤ κ / 2) :
    ∃ M ≥ (1 : ℝ), ∀ {f : Torus2 → V} {u : TestDual V},
      MemLp f (ENNReal.ofReal r) volume → IsRepresentedBy u f →
      negHolderNorm (-κ) u ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal r) volume := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨M, hM, hKernel⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  refine ⟨M, hM, fun {f u} hf hu => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hp : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hf₁ := hf.integrable hp
  have hReal : (eLpNorm f (ENNReal.ofReal r) volume).toReal = (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _), one_div]
  rw [negHolderNorm, ite_eq_left ⟨neg_lt_zero.mpr hκ, hu.isDistribution hf₁⟩]
  refine iSup₂_le fun s hs => iSup_le fun x => ?_
  have hPt : ‖heatFlow s u x‖ ≤
      M * s ^ (-(1 / r)) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
    rw [hReal, ← torusHeatKernel_convolution_eq_heatFlow hs.1 hf₁ hu x]
    refine ((norm_integral_le_integral_norm _).trans_eq ?_).trans (hKernel hr hs.1 hs.2 hf x)
    exact integral_congr_ae (ae_of_all _ fun y => by
      change ‖torusHeatKernel s (x - y) • f y‖ = torusHeatKernel s (x - y) • ‖f y‖
      rw [norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos hs.1 _).le, smul_eq_mul])
  rw [neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _),
    ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_mul (zero_le_one.trans hM)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ s ^ (κ / 2) * (M * s ^ (-(1 / r)) * (eLpNorm f (ENNReal.ofReal r) volume).toReal) :=
      mul_le_mul_of_nonneg_left hPt (Real.rpow_nonneg hs.1.le _)
    _ = M * s ^ (κ / 2 - 1 / r) * (eLpNorm f (ENNReal.ofReal r) volume).toReal := by
      rw [sub_eq_add_neg, Real.rpow_add hs.1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (zero_le_one.trans hM)
        (Real.rpow_le_one hs.1.le hs.2 (sub_nonneg.mpr hrκ))) ENNReal.toReal_nonneg

private theorem pairing_pullback_datum (S : YMHSetting n 𝔤 V) {κ r T : ℝ}
    (hκ : 0 < κ) (hr : 1 ≤ r) (hrκ : 1 / r ≤ κ / 2) (hT : 0 < T)
    {g₀ : Torus2 → S.G} {P₀ D₀ : TestDual V} {f : Torus2 → V}
    (hAct : IsGaugeActionHiggs S κ g₀ P₀ D₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hu : IsCovHeatPropagation (higgsAct S) κ T B D₀ u)
    (hReg : IsRegularLinearHiggs S r T B f u) :
    let f' := fun x => S.ρ (g₀ x)⁻¹ (f x)
    MemLp f' (ENNReal.ofReal r) volume ∧ IsRepresentedBy P₀ f' ∧
      eLpNorm f' 4 volume = eLpNorm f 4 volume := by
  classical
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  intro f'
  let A (x : Torus2) := S.representationOperator (g₀ x)⁻¹
  obtain ⟨L, hL⟩ := S.exists_holderWith_representationOperator (S.isHolderGauge_inv hAct.1)
  have hAc : Continuous A := hL.continuous (Real.toNNReal_pos.mpr (by linarith [hAct.1.1]))
  have hIso {v : Torus2 → V} (hv : AEStronglyMeasurable v volume) (p : ℝ≥0∞) :
      AEStronglyMeasurable (fun x => A x (v x)) volume ∧
      eLpNorm (fun x => A x (v x)) p volume = eLpNorm v p volume := by
    have hm : AEStronglyMeasurable (fun x => A x (v x)) volume :=
      (continuous_fst.clm_apply continuous_snd :
        Continuous (fun z : (V →L[ℝ] V) × V => z.1 z.2)).comp_aestronglyMeasurable
        (hAc.aestronglyMeasurable.prodMk hv)
    exact ⟨hm, eLpNorm_congr_norm_ae hm hv (.of_forall fun x => (S.ρ (g₀ x)⁻¹).norm_map _)⟩
  have hf := hReg.2.1
  have hnorm := hIso hf.aestronglyMeasurable (ENNReal.ofReal r)
  have hf' : MemLp f' (ENNReal.ofReal r) volume := by
    exact hnorm.2.trans_lt hf.eLpNorm_lt_top
  have hr' : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  let v₀ := integralTestDual f' (hf'.integrable hr')
  have hRep₀ := isRepresentedBy_integralTestDual f' (hf'.integrable hr')
  refine ⟨hf', ?_, (hIso hf.aestronglyMeasurable 4).2⟩
  obtain ⟨W, hW, hW₀, hWRep⟩ := hu.2.1
  let w (s : ℝ) : C(Torus2, V) := if hs : s ∈ Ioc 0 T then
    ⟨u s, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hu.1.1 hs).continuous⟩ else 0
  have hw {s : ℝ} (hs : s ∈ Ioc 0 T) : ⇑(w s) = u s := by
    simp only [w, dite_eq_left hs, ContinuousMap.coe_mk]
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 T :=
    mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ioc_self
  have hLim : Tendsto (fun s => negHolderNorm (-κ) (continuousFieldDual (w s) - D₀))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (hW.2 0 ⟨le_rfl, hT.le⟩).mono_left
      ((pairing_nhds_prefix hT).trans (nhdsWithin_mono _ Ioc_subset_Icc_self))
    rw [hW₀] at h
    refine h.congr' (hNear.mono fun s hs => ?_)
    exact congrArg (fun U => negHolderNorm (-κ) (U - D₀))
      ((hWRep s hs).testDual_eq (hw hs ▸ isRepresentedBy_continuousFieldDual (w s)))
  let v (s : ℝ) := mulContinuousField A hAc (w s)
  -- The inverse gauge trace and the strong Lʳ trace identify the same distribution.
  have hPull := S.tendsto_negHolderNorm_gaugeInv_higgs_trace hAct
    (hW₀ ▸ hW.1 0 ⟨le_rfl, hT.le⟩) (fun _ : ℝ => g₀) (fun _ => hAc)
    (by simp [holderNormLtOne, hκ, show κ < 1 by linarith [hAct.1.1]])
    w (fun s => continuousFieldDual (w s)) (fun _ => isRepresentedBy_continuousFieldDual _) hLim
  obtain ⟨M, _, hM⟩ := pairing_negHolder_le_lp V hκ hr hrκ
  have hDataLim : Tendsto (fun s => negHolderNorm (-κ) (continuousFieldDual (v s) - v₀))
      (𝓝[>] 0) (𝓝 0) := by
    have hTrace := hReg.2.2.mono_left (pairing_nhds_prefix hT)
    have hUpper := ENNReal.Tendsto.const_mul hTrace (Or.inr (ENNReal.ofReal_ne_top (r := M)))
    rw [mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (.of_forall fun _ => zero_le) (hNear.mono fun s hs => ?_)
    have hsLp := (pairing_continuous_memLp (w s).continuous (ENNReal.ofReal r)).sub hf
    have hDiff : ⇑(v s) - f' = fun x => A x ((⇑(w s) - f) x) :=
      funext fun x => (map_sub (A x) _ _).symm
    have hIso' := hIso hsLp.aestronglyMeasurable (ENNReal.ofReal r)
    have hpullLp : MemLp (⇑(v s) - f') (ENNReal.ofReal r) volume := by
      rw [hDiff]
      exact hIso'.2.trans_lt hsLp.eLpNorm_lt_top
    refine (hM hpullLp ((isRepresentedBy_continuousFieldDual (v s)).sub hRep₀
      (integrable_of_continuous_torus (v s).continuous) (hf'.integrable hr'))).trans_eq ?_
    rw [hDiff, hIso'.2, hw hs]
  have hzero : negHolderNorm (-κ) (P₀ - v₀) ≤ 0 := by
    have hsum := hPull.add hDataLim
    rw [zero_add] at hsum
    apply ge_of_tendsto hsum
    apply Eventually.of_forall
    intro s
    have h := negHolderNorm_sub_triangle (neg_lt_zero.mpr hκ) hAct.2.1.1
      (hRep₀.isDistribution (hf'.integrable hr')) (isDistribution_continuousFieldDual (v s))
    rwa [← neg_sub (continuousFieldDual (v s)) P₀, negHolderNorm_neg] at h
  have heq : P₀ = v₀ :=
    sub_eq_zero.mp ((negHolderNorm_eq_zero_iff (neg_lt_zero.mpr hκ)).mp (le_antisymm hzero bot_le))
  exact heq ▸ hRep₀

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem pairing_mixed_le_iff (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {t e : ℝ} (ht : 0 < t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ → Torus2 → V}
    (hu : Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => u z.1 z.2)) {M : ℝ≥0∞} :
    weightedDerivativeMixedNorm act B t ⊤ p (fun s => s ^ e) u 0 ≤ M ↔
      ∀ s ∈ Ioc 0 t, ENNReal.ofReal (s ^ e) * eLpNorm (u s) p volume ≤ M := by
  have hw : Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => (z.1 : ℝ) ^ e) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const fun z => Or.inl z.1.property.1.ne'
  simp only [weightedDerivativeMixedNorm, covariantDerivativeWords, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  refine (roughHeatLp_weightedWordMixedNorm_le_iff act B ht hp []
    (fun s => s ^ e) u (hw.smul hu)).trans ?_
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  change eLpNorm (s ^ e • u s) p volume ≤ M ↔ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (Real.rpow_nonneg hs.1.le _)]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem pairing_unweight {t e M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {f : Torus2 → V} {p : ℝ≥0∞}
    (hLe : ENNReal.ofReal (t ^ e) * eLpNorm f p volume ≤ ENNReal.ofReal M) :
    lpNorm f p volume ≤ M * t ^ (-e) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _),
    ENNReal.toReal_ofReal hM, toReal_eLpNorm] at h
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by simpa [mul_comm] using h)

private theorem pairing_comparison_loss (S : YMHSetting n 𝔤 V) {C₀ κ a T t : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1)
    (hgain : 1 / 3 ≤ (1 - κ) / 2 - (201 / 100 : ℝ) * a)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤)
    (hLoss : gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a))) :
    (1 + curvNorm S Bs (fun s => curvature S (Bs s)) 0 t 1) *
        ENNReal.ofReal (t ^ ((1 - κ) / 2) * T ^ (-2 * a)) ≤
      ENNReal.ofReal (t ^ (1 / 3 : ℝ)) := by
  let F (k : ℕ) := 1 + curvNorm S Bs (fun s => curvature S (Bs s)) 0 t k
  have hp : F 1 ^ 100 ≤ ENNReal.ofReal (t ^ (-a)) := calc
    _ ≤ F 2 ^ 100 := pow_le_pow_left'
      (add_le_add_right
        (curvNorm_mono_k S Bs (fun s => curvature S (Bs s)) 0 t (by decide : 1 ≤ 2)) 1) _
    _ ≤ gronwallPertLoss S C₀ t Bs 100 := by
      rw [gronwallPertLoss]
      simpa only [one_mul] using mul_le_mul' (one_le_gronwallFactor hC₀ _ _ _) (le_refl (F 2 ^ 100))
    _ ≤ _ := ((gronwallPertLoss_mono_horizon S hC₀ Bs 100 ht.2).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (neg_nonpos.mpr ha)))
  have hpow : (ENNReal.ofReal (t ^ (-a / 100))) ^ (100 : ℕ) = ENNReal.ofReal (t ^ (-a)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul_natCast ht.1.le]
    congr 2
    push_cast
    ring
  have hF : F 1 ≤ ENNReal.ofReal (t ^ (-a / 100)) :=
    (ENNReal.rpow_le_rpow_iff (z := (100 : ℕ)) (by norm_num)).mp
      (by simpa only [ENNReal.rpow_natCast, hpow] using hp)
  refine (mul_le_mul' hF (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by linarith)) (Real.rpow_nonneg ht.1.le _)))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← mul_assoc, ← Real.rpow_add ht.1,
    ← Real.rpow_add ht.1, show -a / 100 + (1 - κ) / 2 + -2 * a =
      (1 - κ) / 2 - (201 / 100 : ℝ) * a by ring]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ hgain)

private theorem pairing_absorb {γ κ c ε M : ℝ}
    (hγ : 4 < γ) (hκ : κ < 1) (hc : 0 < c) (hε : 0 < ε) (hM : 0 ≤ M)
    (hgain : -1 + κ ≤ (((γ - 4) / 2) * (γ + 2) - (γ - 1)) / 3) :
    ∃ K > (0 : ℝ), ∀ {t X Δ : ℝ}, t ∈ Ioc 0 1 → 0 ≤ X → 0 ≤ Δ →
      (torusMass < X → c * X ^ (γ + 2) * t ≤ Δ) →
      M * X ^ (γ - 1) * t ^ ((γ - 4) / 2) ≤ ε * Δ + K * t ^ (-1 + κ) := by
  let b := (γ - 4) / 2
  let p := (γ - 1) / 3
  let A := M / (ε * c)
  let K := 1 + M * torusMass ^ (γ - 1) + M * A ^ p
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hA : 0 ≤ A := div_nonneg hM (by positivity)
  have hK₁ : M * torusMass ^ (γ - 1) ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hM (Real.rpow_nonneg hA p)]
  have hK₂ : M * A ^ p ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hM (Real.rpow_nonneg (zero_le_one.trans one_le_torusMass) (γ - 1))]
  have hK : 0 < K := by positivity
  refine ⟨K, hK, ?_⟩
  intro t X Δ ht hX hΔ hDrop
  have htd (v : ℝ) : 0 ≤ t ^ v := Real.rpow_nonneg ht.1.le v
  have hεΔ : 0 ≤ ε * Δ := mul_nonneg hε.le hΔ
  by_cases hXlarge : torusMass < X
  -- Splitting at the balance of the two powers gives the complementary Young exponent.
  · by_cases hthreshold : A * t ^ (b - 1) ≤ X ^ (3 : ℝ)
    · have hAux : M * t ^ b ≤ (ε * c) * X ^ (3 : ℝ) * t := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hthreshold (mul_nonneg hε.le hc.le)) ht.1.le
        have hAeq : (ε * c) * A = M := by
          dsimp only [A]
          rw [← mul_div_assoc, mul_div_cancel_left₀ _ (mul_pos hε hc).ne']
        have htPow : t ^ (b - 1) * t = t ^ b := by
          calc
            _ = t ^ (b - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add ht.1, sub_add_cancel]
        rwa [← mul_assoc (ε * c) A, hAeq, mul_assoc M, htPow] at h
      calc
        _ ≤ ((ε * c) * X ^ (3 : ℝ) * t) * X ^ (γ - 1) := by
          rw [mul_right_comm M]
          exact mul_le_mul_of_nonneg_right hAux (Real.rpow_nonneg hX _)
        _ = ε * (c * X ^ (γ + 2) * t) := by
          have hpow : X ^ (3 : ℝ) * X ^ (γ - 1) = X ^ (γ + 2) := by
            rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one one_le_torusMass |>.trans hXlarge),
              show 3 + (γ - 1) = γ + 2 by ring]
          calc
            _ = ε * (c * (X ^ (3 : ℝ) * X ^ (γ - 1)) * t) := by ring
            _ = _ := by rw [hpow]
        _ ≤ ε * Δ + K * t ^ (-1 + κ) :=
          (mul_le_mul_of_nonneg_left (hDrop hXlarge) hε.le).trans
            (le_add_of_nonneg_right (mul_nonneg hK.le (htd _)))
    · have hpow : X ^ (γ - 1) ≤ (A * t ^ (b - 1)) ^ p := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hX (3 : ℝ)) (le_of_not_ge hthreshold) hp
        rwa [← Real.rpow_mul hX, show 3 * p = γ - 1 by dsimp [p]; ring] at h
      have hexp : -1 + κ ≤ (b - 1) * p + b := by
        dsimp [b, p]
        nlinarith only [hgain]
      calc
        _ ≤ M * (A * t ^ (b - 1)) ^ p * t ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM) (htd b)
        _ = (M * A ^ p) * t ^ ((b - 1) * p + b) := by
          rw [Real.mul_rpow hA (htd _), ← Real.rpow_mul ht.1.le, ← mul_assoc,
            mul_assoc (M * A ^ p), ← Real.rpow_add ht.1]
        _ ≤ K * t ^ (-1 + κ) := mul_le_mul hK₂
          (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 hexp) (htd _) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left hεΔ
  · calc
      _ ≤ (M * torusMass ^ (γ - 1)) * t ^ b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX (le_of_not_gt hXlarge) (by linarith)) hM)
        (htd b)
      _ ≤ K * t ^ (-1 + κ) := mul_le_mul hK₁
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by dsimp [b]; linarith))
        (htd _) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left hεΔ

private theorem pairing_comparison_slice (S : YMHSetting n 𝔤 V) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {t α K D : ℝ} {F z : ℝ≥0∞} (ht : 0 < t) (hK : 0 ≤ K) (hD : 0 ≤ D)
    {pull w v : ℝ → Torus2 → V}
    (hv : Continuous (fun s : Ioc (0 : ℝ) t × Torus2 => v s.1 s.2))
    (hpull : Continuous (fun s : Ioc (0 : ℝ) t × Torus2 => pull s.1 s.2))
    (hcomp : RoughDeltaBounds (higgsAct S) B t α 4 (ENNReal.ofReal K) F z pull w v)
    (hLoss : F * z ≤ ENNReal.ofReal (t ^ (1 / 3 : ℝ)))
    (hRef : ∀ s ∈ Ioc 0 t,
      ENNReal.ofReal (s ^ (α / 2)) * eLpNorm (v s) 4 volume ≤ ENNReal.ofReal D) :
    lpNorm (pull t - v t) 4 volume ≤ K * D * t ^ (1 / 3 - α / 2) := by
  have hFour : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hV := (pairing_mixed_le_iff (higgsAct S) B ht hFour hv).2 hRef
  have hcomp' := hcomp.1
  simp only [Nat.cast_zero, zero_add] at hcomp'
  rw [mul_assoc (ENNReal.ofReal K) F z] at hcomp'
  have hBound := hcomp'.trans (mul_le_mul' (mul_le_mul' le_rfl hLoss) hV)
  rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg ht.le _))]
    at hBound
  have h := (pairing_mixed_le_iff (higgsAct S) B ht hFour (hpull.sub hv)).1 hBound t ⟨ht, le_rfl⟩
  have hReal := pairing_unweight ht (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg ht.le _)) hD) h
  change lpNorm (pull t - v t) 4 volume ≤ _ at hReal
  refine hReal.trans_eq ?_
  calc
    _ = K * D * (t ^ (1 / 3 : ℝ) * t ^ (-(α / 2))) := by ring
    _ = _ := by rw [← Real.rpow_add ht, sub_eq_add_neg]

/-- Internal (#103, TeX L7590–7604). The reference propagation of the pulled-back
regular Higgs datum has spatial L⁴ norm at most that of the initial datum. -/
theorem eLpNorm_four_referencePropagation_le_internal (S : YMHSetting n 𝔤 V) :
    ∀ {κ r T : ℝ}, 0 < κ → κ < 1 / 2 → 4 ≤ r → 1 / r < κ / 2 →
      T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs B : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
      ∀ {g₀ : Torus2 → S.G} {H₀ Hrough₀ P₀ : TestDual V} {h₀ : Torus2 → V}
        {P Plin : ℝ → Torus2 → V},
      IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) →
      IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P →
      IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Plin →
      IsRegularLinearHiggs S r T B h₀ Plin →
      ∀ t ∈ Ioc 0 T, eLpNorm (P t) 4 volume ≤ eLpNorm h₀ 4 volume := by
  intro κ r T hκ hκhalf hr hκr hT Bs B hBs g₀ H₀ Hrough₀ P₀ h₀ P Plin hActP hP hPlin hPlinReg
  have hr' : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 4).trans hr
  obtain ⟨hf, hP₀, hIso₀⟩ := pairing_pullback_datum S hκ hr' hκr.le hT.1 hActP hPlin hPlinReg
  have hBsClosed : IsYMFlowOn S (Icc 0 T) Bs :=
    ⟨hBs.1.1.mono (prod_mono_left Icc_subset_Ici_self),
      fun s hs => hBs.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  obtain ⟨⟨Bs₀, hBs₀⟩, hBsD⟩ := pairing_smooth_background S hκ hT.1 hT.2 hBsClosed
  obtain ⟨hPspace, P', hP', hP'Reg⟩ := exists_regularLinearHiggs_with_covHeatPropagation
    S hκ hκhalf hr' hκr hT.1 hT.2 hBs₀ hf hP₀
  have hBsFlow : IsYMFlowOn S (Ioc 0 T) Bs := hBs₀.1.2.1
  have hPeq := (exists_isCovHeatPropagation_with_estimate_of_roughEvolution
    S hκ hκhalf hT.1 hBsFlow hBsD hPspace).2.2 P P' hP hP'
  intro t ht
  rw [hPeq t ht, ← hIso₀]
  exact pairing_linear_four_le S hr hT.1 hBsFlow hP'Reg ht

/-- Internal (#103; le:iteration_deterministic_bounds_mid5, L7566–7607).
On the supplied deterministic path, transfer the initial-norm-weighted cubic Higgs pairing
to the reference gauge, with the printed fourth-norm power drop and a uniform time error. -/
theorem iteration_higgsPairing_transfer_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∀ {γ₀ γ₁ a Krough : ℝ}, IterationParameterBounds γ₀ γ₁ a ϰ → 0 < Krough →
      ∀ {K₂ : ℝ}, 0 < K₂ →
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∀ ε > (0 : ℝ), ∃ K > (0 : ℝ),
        ∀ {T : ℝ}, T ∈ Ioc 0 T₀ →
        ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsSmoothYMFlowFrom S (Bs 0) Bs →
        ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
        gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
          {g₀ : Torus2 → S.G} {KB : ℝ},
        (RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
          RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀) →
        IterationBackgroundBounds S κ C₀ a T KB Bs B U L →
        ∀ {H₀ Hrough₀ P₀ Q₀ : TestDual V} {h₀ : Torus2 → V} {P Q : ℝ → Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        IsGaugeActionHiggs S κ g₀ Q₀ Hrough₀ →
        IsGaugeActionHiggs S κ g₀ P₀ (H₀ - Hrough₀) →
        IsCovHeatPropagation (higgsAct S) κ T Bs Q₀ Q →
        IsCovHeatPropagation (higgsAct S) κ T Bs P₀ P →
        ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) →
        weightedDerivativeMixedNorm (higgsAct S) Bs T ⊤ 4 (fun s => s ^ (κ / 2)) Q 0 ≤
          ENNReal.ofReal (T ^ (-a)) →
        covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
        ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H h Rlin Plin : ℝ → Torus2 → V},
        IsDeterministicSystemSol S T B C H H₀ →
        IsLargeHiggs S r T B C h₀ h → h 0 = h₀ →
        IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ Rlin →
        IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Plin →
        IsRegularLinearHiggs S r T B h₀ Plin →
        weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
          (fun s => s ^ (κ / 2 + 2 * a)) Rlin 0 ≤ 1 →
        (∀ t ∈ Ioc 0 T, deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
          ENNReal.ofReal (K₂ * t ^ (γ₁ - 4))) →
        (∀ t ∈ Ioc 0 T,
          weightedDerivativeMixedNorm (higgsAct S) B t ⊤ 4 (fun _ => 1) (h - Plin) 0 ≤
            ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) * eLpNorm h₀ 4 volume) →
        ∀ t ∈ Ioc 0 T,
          let X := (eLpNorm h₀ 4 volume).toReal
          let Δ₄ := X ^ γ₁ - (eLpNorm (h t) 4 volume).toReal ^ γ₁
          X ^ (γ₁ - 4) * |∫ x, ‖h t x‖ ^ 2 * inner ℝ (h t x) (Rlin t x)| ≤
            ε * Δ₄ + K * t ^ (-1 + κ) +
              X ^ (γ₁ - 4) * |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)| := by
  obtain ⟨c, hc, hDrop⟩ := YangMillsGlobal.largeHiggs_drops_and_deterministicDecrease_le S
  filter_upwards [hDrop, eventually_ge_atTop (0 : ℝ)] with C₀ hDrop hC₀
  filter_upwards [hDrop] with ϰ hDrop
  intro κ r γ₀ γ₁ a Krough hp hKrough Ksys hKsys
  have hκ : 0 < κ := hp.kappa_pos
  have hκhalf : κ < 1 / 2 := hp.kappa_lt_half
  have hr : 4 ≤ r := hp.r_ge_four
  have hκr : 1 / r < κ / 2 := hp.inv_r_lt
  have hγ := hp.gammaOne_gt
  have ha := hp.a_pos
  let b := γ₁ - 4
  have hb : 0 < b := sub_pos.mpr hγ
  let act := higgsAct S
  obtain ⟨c₁, hc₁, hDrop⟩ := hDrop
  obtain ⟨T₀, hT₀cap, hSmall⟩ := exists_iteration_cutoff_internal
    (fun _ : Fin 1 => b) (fun _ => Ksys) (fun _ => c₁) (fun _ => hb)
    (fun _ => hKsys.le) (fun _ => hc₁.1)
  let M := (2 + Ksys) ^ 2 * Ksys * torusMass + 5 * Krough
  have hM : 0 ≤ M := by positivity
  refine ⟨T₀, hT₀cap, ?_⟩
  intro ε hε
  obtain ⟨K, hK, hAbsorb⟩ := pairing_absorb hγ (by linarith) (hc γ₁ 4 (by linarith) (by norm_num))
    hε hM hp.pairing_young
  refine ⟨K, hK, ?_⟩
  intro T hT Bs hBs u₀ _ hLoss _ B U L g g₀ KB hWitness hBg H₀ Hrough₀ P₀ Q₀ h₀ P Q
    hSplit hActQ hActP hQ hP _ hQBudget _ C H h Rlin Plin hSol hh hzero hRlin hPlin hPlinReg
    hRlinBound hSmallPrefix hApproxPrefix
  have hTone := hT.2.trans (hT₀cap.2.trans (by norm_num : (1 / 128 : ℝ) ≤ 1))
  have hT₀ := hT.1
  obtain ⟨B₀, hB₀⟩ := hBg.background
  have hB : IsYMFlowOn S (Ioc 0 T) B := hB₀.1.2.1
  have hSmallness : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ :=
    (hSmallPrefix T ⟨hT₀, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (hSmall T hT 0))
  obtain ⟨hBochner, ⟨_, hDiss⟩, _⟩ := hDrop hT₀ hTone hB₀ hSol hSplit hh hzero hSmallness
  have hPfour := eLpNorm_four_referencePropagation_le_internal S hκ hκhalf hr hκr
    ⟨hT₀, hTone⟩ hBs hActP hP hPlin hPlinReg
  have hFour : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hQpoint := (pairing_mixed_le_iff act Bs hT₀ hFour
    (continuous_torusLift_slab (f := Q) hQ.1.1.continuousOn)).1 hQBudget
  have hRpoint := (pairing_mixed_le_iff act B hT₀ (by simp)
    (continuous_torusLift_slab (f := Rlin) hRlin.1.1.continuousOn)).1 hRlinBound
  have hr₄ : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hh₀₄ : MemLp h₀ 4 volume :=
    (pairing_four_le_of_exponent hr₄ hSplit.1.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSplit.1.eLpNorm_lt_top)
  let X := (eLpNorm h₀ 4 volume).toReal
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hXcast : ENNReal.ofReal X = eLpNorm h₀ 4 volume := ENNReal.ofReal_toReal hh₀₄.eLpNorm_ne_top
  intro t ht
  let Δ := X ^ γ₁ - (eLpNorm (h t) 4 volume).toReal ^ γ₁
  let I (u v : Torus2 → V) := ∫ x, ‖u x‖ ^ 2 * inner ℝ (u x) (v x)
  change X ^ b * |I (h t) (Rlin t)| ≤ ε * Δ + K * t ^ (-1 + κ) + X ^ b * |I (P t) (Q t)|
  have ht₀ := ht.1
  have ht₁ := ht.2.trans hTone
  have htI := Ioc_subset_Icc_self ht
  have htPow (p : ℝ) : 0 ≤ t ^ p := Real.rpow_nonneg ht₀.le p
  have hΔ : 0 ≤ Δ := by
    have hdrop := hDiss γ₁ hγ.le t htI
    dsimp only at hdrop
    rw [hzero, ENNReal.ofReal_ofNat] at hdrop
    have hdis : 0 ≤ higgsFourDissipation S t (B + C) h := by
      unfold higgsFourDissipation
      exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity
    exact (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      hdis).trans hdrop
  have hLower : torusMass < X → c γ₁ 4 * X ^ (γ₁ + 2) * t ≤ Δ := by
    intro hlarge
    have hvol := pairing_four_le_of_exponent hr₄ hSplit.1.aestronglyMeasurable
    have hReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSplit.1.eLpNorm_ne_top) hvol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans one_le_torusMass)] at hReal
    have hlargeR : 1 ≤ (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal := by
      by_contra! hsmall
      have := mul_lt_mul_of_pos_left hsmall (zero_lt_one.trans_le one_le_torusMass)
      linarith
    have h := hBochner γ₁ 4 (by linarith) (by norm_num) hr
      (by dsimp only; rwa [hzero]) t htI
    simpa [hzero] using h
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hSmooth {u : ℝ → Torus2 → V}
      (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
      Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => u z.1 z.2) :=
    continuous_torusLift_slab (hu.continuousOn.mono (prod_mono_left hsub))
  have hSlice {u : ℝ → Torus2 → V}
      (hu : Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => u z.1 z.2)) : Continuous (u t) :=
    hu.comp ((continuous_const (y := (⟨t, ht₀, le_rfl⟩ : Ioc (0 : ℝ) t))).prodMk continuous_id)
  have hhS := hSmooth hh.1.1
  have hRS := hSmooth hRlin.1.1
  have hUS := hSmooth hPlin.1.1
  have hPS := hSmooth hP.1.1
  have hQS := hSmooth hQ.1.1
  have hUMem := pairing_continuous_memLp (hSlice hUS) 4
  have hhMem := pairing_continuous_memLp (hSlice hhS) 4
  have hRMem := pairing_continuous_memLp (hSlice hRS) 4
  have hPReal : lpNorm (P t) 4 volume ≤ X := ENNReal.toReal_mono hh₀₄.eLpNorm_ne_top (hPfour t ht)
  have hUReal : lpNorm (Plin t) 4 volume ≤ X :=
    ENNReal.toReal_mono hh₀₄.eLpNorm_ne_top (pairing_linear_four_le S hr hT₀ hB hPlinReg ht)
  have hApprox : lpNorm (h t - Plin t) 4 volume ≤ Ksys * X * t ^ b := by
    have happrox := hApproxPrefix t ht
    have hMixed : weightedDerivativeMixedNorm act B t ⊤ 4 (fun s => s ^ (0 : ℝ)) (h - Plin) 0 ≤
        ENNReal.ofReal (Ksys * t ^ b * X) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hKsys.le (htPow b)), hXcast]
      simpa only [Real.rpow_zero] using happrox
    have hpoint := (pairing_mixed_le_iff act B ht₀ hFour (hhS.sub hUS)).1 hMixed t ⟨ht₀, le_rfl⟩
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul, Pi.sub_apply] at hpoint
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpoint
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Ksys * t ^ b * X), mul_right_comm Ksys] at hreal
  have hhReal : lpNorm (h t) 4 volume ≤ (1 + Ksys) * X := by
    have hsum : lpNorm (h t) 4 volume ≤
        lpNorm (h t - Plin t) 4 volume + lpNorm (Plin t) 4 volume := by
      simpa only [sub_add_cancel] using
        lpNorm_add_le (f := h t - Plin t) (g := Plin t) (hhMem.sub hUMem) hFour
    have hloss := Real.rpow_le_one ht₀.le ht₁ hb.le
    nlinarith only [hsum, hApprox, hUReal,
      mul_le_of_le_one_right (mul_nonneg hKsys.le hX) hloss]
  have hRReal : lpNorm (Rlin t) 4 volume ≤ torusMass * t ^ (-(κ / 2 + 2 * a)) := by
    have h := (pairing_four_le_of_exponent le_top hRMem.aestronglyMeasurable)
    have h' := mul_le_mul' (le_refl (ENNReal.ofReal (t ^ (κ / 2 + 2 * a)))) h
    rw [← mul_left_comm] at h'
    refine pairing_unweight ht₀ (zero_le_one.trans one_le_torusMass) ?_
    exact h'.trans (by simpa using mul_le_mul' (le_refl (ENNReal.ofReal torusMass)) (hRpoint t ht))
  have hQReal : lpNorm (Q t) 4 volume ≤ t ^ (-(κ / 2) - a) := by
    have h := pairing_unweight ht₀ (Real.rpow_nonneg hT₀.le _) (hQpoint t ht)
    refine h.trans ?_
    rw [sub_eq_add_neg, Real.rpow_add ht₀, mul_comm (t ^ (-(κ / 2)))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht₀ ht.2 (neg_nonpos.mpr ha.le)) (htPow _)
  let pull (u : ℝ → Torus2 → V) (s : ℝ) (x : Torus2) := S.ρ (g s x)⁻¹ (u s x)
  have hPullS {u : ℝ → Torus2 → V}
      (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ)) :
      Continuous (fun z : Ioc (0 : ℝ) t × Torus2 => pull u z.1 z.2) :=
    hSmooth (S.contDiffOn_ρ_gaugeInv_apply_lift hWitness.1.2.2.2.1 hu)
  have hPU := hPullS hPlin.1.1
  have hPR := hPullS hRlin.1.1
  have hPullU : lpNorm (pull Plin t) 4 volume ≤ X := by
    have heq := eLpNorm_congr_norm_ae (p := 4) (μ := volume)
      (hSlice hPU).aestronglyMeasurable hUMem.aestronglyMeasurable
      (.of_forall fun x => (S.ρ (g t x)⁻¹).norm_map (Plin t x))
    rw [← toReal_eLpNorm, heq]
    exact hUReal
  have hCompareLoss := pairing_comparison_loss S hC₀ ha.le ht ht₁ hp.heat_comparison_gain Bs hLoss
  have hCompP := (hWitness.2 t ht 0 (by norm_num) 4 hFour).1 P₀ (H₀ - Hrough₀) P Plin hActP
    (isCovHeatPropagation_mono_horizon ht₀ ht.2 hP)
    (isCovHeatPropagation_mono_horizon ht₀ ht.2 hPlin)
  have hCompQ := (hWitness.2 t ht κ ⟨hκ.le, hκhalf.le⟩ 4 hFour).1 Q₀ Hrough₀ Q Rlin hActQ
    (isCovHeatPropagation_mono_horizon ht₀ ht.2 hQ)
    (isCovHeatPropagation_mono_horizon ht₀ ht.2 hRlin)
  have hPError : lpNorm (pull Plin t - P t) 4 volume ≤ Krough * X * t ^ (1 / 3 : ℝ) := by
    have h := pairing_comparison_slice S ht₀ hKrough.le hX hPS hPU hCompP hCompareLoss
      (fun s hs => by
        simpa only [hXcast, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          using hPfour s (hsub hs))
    simpa only [zero_div, sub_zero] using h
  have hQError : lpNorm (pull Rlin t - Q t) 4 volume ≤ Krough * t ^ (1 / 3 - κ / 2 - a) := by
    have h := pairing_comparison_slice S ht₀ hKrough.le (Real.rpow_nonneg hT₀.le _)
      hQS hPR hCompQ hCompareLoss (fun s hs => hQpoint s (hsub hs))
    refine h.trans ?_
    calc
      _ ≤ Krough * t ^ (-a) * t ^ (1 / 3 - κ / 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ht₀ ht.2 (neg_nonpos.mpr ha.le)) hKrough.le) (htPow _)
      _ = _ := by
        rw [mul_right_comm Krough, mul_assoc, ← Real.rpow_add ht₀, ← sub_eq_add_neg]
  have hAbs₁ := (abs_abs_sub_abs_le_abs_sub (I (h t) (Rlin t)) (I (Plin t) (Rlin t))).trans
    (abs_integral_higgsCubicPairing_sub_le_L4 hhMem hUMem hRMem hRMem)
  have hAbs₂ := (abs_abs_sub_abs_le_abs_sub (I (P t) (Q t)) (I (pull Plin t) (pull Rlin t))).trans
    (abs_integral_higgsCubicPairing_sub_le_L4 (pairing_continuous_memLp (hSlice hPS) 4)
      (pairing_continuous_memLp (hSlice hPU) 4) (pairing_continuous_memLp (hSlice hQS) 4)
      (pairing_continuous_memLp (hSlice hPR) 4))
  have hGauge : I (pull Plin t) (pull Rlin t) = I (Plin t) (Rlin t) :=
    integral_higgsCubicPairing_gauge_eq S (fun x => (g t x)⁻¹) (Plin t) (Rlin t)
  have hErr₁ : abs (|I (h t) (Rlin t)| - |I (Plin t) (Rlin t)|) ≤
      ((2 + Ksys) ^ 2 * Ksys * torusMass) * X ^ 3 * t ^ (b / 2) := by
    simp only [sub_self, lpNorm_zero, mul_zero, add_zero] at hAbs₁
    have hnorm : lpNorm (h t) 4 volume + lpNorm (Plin t) 4 volume ≤ (2 + Ksys) * X := by
      linarith only [hhReal, hUReal]
    refine hAbs₁.trans ((mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (add_nonneg lpNorm_nonneg lpNorm_nonneg) hnorm 2)
      hApprox lpNorm_nonneg (by positivity))
      hRReal lpNorm_nonneg (by positivity)).trans ?_)
    calc
      _ = ((2 + Ksys) ^ 2 * Ksys * torusMass) * X ^ 3 * t ^ (b - (κ / 2 + 2 * a)) := by
        rw [sub_eq_add_neg b, Real.rpow_add ht₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁
        (by dsimp [b]; linarith [hp.current_error_gain, hκ])) (by positivity)
  have hErr₂ : abs (|I (P t) (Q t)| - |I (Plin t) (Rlin t)|) ≤
      (5 * Krough) * X ^ 3 * t ^ (b / 2) := by
    have hnorm : lpNorm (P t) 4 volume + lpNorm (pull Plin t) 4 volume ≤ 2 * X := by linarith
    have hPError' : lpNorm (P t - pull Plin t) 4 volume ≤ Krough * X * t ^ (1 / 3 : ℝ) := by
      simpa only [← neg_sub (pull Plin t) (P t), lpNorm_neg] using hPError
    have hQError' : lpNorm (Q t - pull Rlin t) 4 volume ≤ Krough * t ^ (1 / 3 - κ / 2 - a) := by
      simpa only [← neg_sub (pull Rlin t) (Q t), lpNorm_neg] using hQError
    rw [← hGauge]
    refine hAbs₂.trans ((add_le_add (mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (add_nonneg lpNorm_nonneg lpNorm_nonneg) hnorm 2)
      hPError' lpNorm_nonneg (by positivity))
      hQReal lpNorm_nonneg (by positivity))
      (mul_le_mul (pow_le_pow_left₀ lpNorm_nonneg hPullU 3) hQError'
        lpNorm_nonneg (pow_nonneg hX 3))).trans ?_)
    calc
      _ = (5 * Krough) * X ^ 3 * t ^ (1 / 3 - κ / 2 - a) := by
        rw [sub_eq_add_neg (-(κ / 2)) a, Real.rpow_add ht₀ (-(κ / 2)) (-a),
          sub_eq_add_neg (1 / 3 - κ / 2), sub_eq_add_neg (1 / 3 : ℝ),
          Real.rpow_add ht₀, Real.rpow_add ht₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁
        (by dsimp [b]; linarith [hp.pairing_heat_error])) (by positivity)
  have hDiff : |I (h t) (Rlin t)| - |I (P t) (Q t)| ≤ M * X ^ 3 * t ^ (b / 2) := by
    have h₁ := (le_abs_self _).trans hErr₁
    have h₂ := (neg_le_abs _).trans hErr₂
    dsimp only [M]
    rw [add_mul, add_mul]
    linarith only [h₁, h₂]
  have hWeight := mul_le_mul_of_nonneg_left hDiff (Real.rpow_nonneg hX b)
  have hXpow : X ^ b * X ^ 3 = X ^ (γ₁ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg hX hb.le (by positivity)]
    congr 1
    dsimp [b]
    ring
  have hCombine : X ^ b * (M * X ^ 3 * t ^ (b / 2)) = M * X ^ (γ₁ - 1) * t ^ (b / 2) := by
    calc
      _ = M * (X ^ b * X ^ 3) * t ^ (b / 2) := by ring
      _ = _ := by rw [hXpow]
  rw [mul_sub, hCombine] at hWeight
  have hFinal := hAbsorb ⟨ht₀, ht₁⟩ hX hΔ hLower
  linarith only [hWeight, hFinal]

end YangMillsGlobal.Proofs

end
