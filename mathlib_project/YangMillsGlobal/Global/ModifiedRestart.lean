/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.IsLAdmissible
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTReal
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTau
public import YangMillsGlobal.Frozen.Section11.ModifiedTimeSteps
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.Frozen.Section11.RestartInput
public import YangMillsGlobal.Frozen.Section11.RestartMapsIsPathMeasurable
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Global.OrdinaryIteration
public import YangMillsGlobal.Global.SoftAssembly

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryRestart
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification

/-! # Deterministic launch and slab interfaces for the hard global theorem -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#95; TeX L15353–15357). The real initial level of the zero-carrier split. -/
@[expose] noncomputable def hardInitialLevel_internal
    (S : YMHSetting n 𝔤 V) (ϰ a ε₀ δ γ₀ : ℝ)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V) : ℝ :=
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let NA := globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ 0 A₀
  let NH := globalCovHolderNorm S (higgsAct S) κ (-κ) ε₀ δ r γ₀ 0 Φ₀
  (10 : ℝ) ^ (1 / 10 : ℝ) + NA.toReal ^ (1 / a) + NH.toReal ^ (1 / a)

/-- Internal (#95; TeX L15355). Both global covariant norms are finite for little
negative-Hölder initial data on the zero carrier. -/
theorem hardZeroInitialNorms_finite_internal
    (S : YMHSetting n 𝔤 V) {γ₀ ϰ ε₀ δ : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hδ : 0 < δ)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ)) :
    globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
        (rOf ϰ) γ₀ 0 A₀ < ⊤ ∧
      globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
        (rOf ϰ) γ₀ 0 Φ₀ < ⊤ := by
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) ((0 : Torus2 → OneFormVal 𝔤) ∘ torusProj) :=
    contDiff_const
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hSmooth).1
  let R := (min (timeScale1 S ε₀ δ (rOf ϰ) γ₀ 0 0) (timeScale2 S ε₀ 0)).toReal
  have hR : R ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos ((timeScale_pos S (rOf ϰ) γ₀ hε₀ hδ hSmooth).ne')
      (AdmissibleRestart.min_timeScale_ne_top S ε₀ δ (rOf ϰ) γ₀ 0 0), ?_⟩
    have h : min (timeScale1 S ε₀ δ (rOf ϰ) γ₀ 0 0) (timeScale2 S ε₀ 0) ≤
        ENNReal.ofReal ε₀ :=
      (min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε₀ δ
        (rOf ϰ) γ₀ 0 0)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal hε₀.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 R) B :=
    ⟨hB.1.1.mono (prod_mono_left Icc_subset_Ici_self),
      fun t ht => hB.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  obtain ⟨K, _, hK⟩ := exists_uniform_covariantHeatJetOrderTwoNormCurv_le_of_isYMFlowOn_Icc
    S hκ hκ' hR.1 hR.2 hBI hA₀
  have hCurv : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) R B A₀ ≤
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) R B A₀ := by
    unfold covHolderNormCurv covariantHeatJetOrderTwoNormCurv
    refine le_iInf fun f => le_iInf fun hf => iInf_le_of_le f (iInf_le_of_le hf (le_max_left _ _))
  obtain ⟨v, _, hv⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hBI.1
  have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ hR hBI
    (hv 0 ⟨le_rfl, hR.1.le⟩)
  obtain ⟨_, _, hNorm⟩ := hInit.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' hR.2 hΦ₀
  constructor
  · unfold globalCovHolderNormCurv
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := K))
    exact iInf_le_of_le B (iInf_le_of_le hB (hCurv.trans (hK R ⟨hR.1, le_rfl⟩)))
  · unfold globalCovHolderNorm
    exact lt_of_le_of_lt (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) hNorm

/-- Internal (#95; TeX L15353–15357). The zero-carrier launch has energy ten
and is admissible at the real initial level. -/
theorem hardZeroInitialSplit_internal
    (S : YMHSetting n 𝔤 V) {γ₀ γ₁ a ϰ ε₀ δ : ℝ}
    (hγ₁ : 4 < γ₁) (ha : 0 < a)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hδ : 0 < δ)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ)) :
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let L₀ := hardInitialLevel_internal S ϰ a ε₀ δ γ₀ A₀ Φ₀
    covEnergy S r γ₁ 3 0 0 = 10 ∧ 1 ≤ L₀ ∧
      globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ 0 A₀ ≤ ENNReal.ofReal L₀ ^ a ∧
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε₀ δ r γ₀ 0 Φ₀ ≤ ENNReal.ofReal L₀ ^ a := by
  obtain ⟨hNA, hNH⟩ := hardZeroInitialNorms_finite_internal (γ₀ := γ₀) S
    hκ hκ' hε₀ hε₁ hδ A₀ Φ₀ hA₀ hΦ₀
  dsimp only
  let L₀ := hardInitialLevel_internal S ϰ a ε₀ δ γ₀ A₀ Φ₀
  let NA := globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ 0 A₀
  let NH := globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ 0 Φ₀
  have hTen : 1 ≤ (10 : ℝ) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hL : 1 ≤ L₀ :=
    hTen.trans ((le_add_of_nonneg_right (Real.rpow_nonneg NA.toReal_nonneg _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg NH.toReal_nonneg _)))
  have norm_le {N : ℝ≥0∞} (hN : N < ⊤) (hRoot : N.toReal ^ (1 / a) ≤ L₀) :
      N ≤ ENNReal.ofReal L₀ ^ a := by
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hL) ha.le, ← ENNReal.ofReal_toReal hN.ne]
    apply ENNReal.ofReal_le_ofReal
    calc
      N.toReal = (N.toReal ^ (1 / a)) ^ a := by
        rw [one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg ha.ne']
      _ ≤ L₀ ^ a := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hRoot ha.le
  refine ⟨?_, hL, norm_le hNA ?_, norm_le hNH ?_⟩
  · have hFlat : curvature S (0 : Torus2 → OneFormVal 𝔤) = 0 := by
      funext x i j
      simp [curvature, torusPartial]
    have hγ₁pos : 0 < γ₁ := (by norm_num : (0 : ℝ) < 4).trans hγ₁
    simp [covEnergy, hFlat, twoFormNorm, eLpNorm_fun_zero, ENNReal.zero_rpow_of_pos hγ₁pos]
  · change NA.toReal ^ (1 / a) ≤ (10 : ℝ) ^ (1 / 10 : ℝ) +
      NA.toReal ^ (1 / a) + NH.toReal ^ (1 / a)
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg NH.toReal_nonneg _))
  · change NH.toReal ^ (1 / a) ≤ (10 : ℝ) ^ (1 / 10 : ℝ) +
      NA.toReal ^ (1 / a) + NH.toReal ^ (1 / a)
    exact le_add_of_nonneg_left (by positivity)

/-- Internal (#95; R-058). Round the deterministic launch level up to an
admissible natural level for the initial restart state. -/
theorem hardZeroInitialSplit_ceil_admissible_internal
    (S : YMHSetting n 𝔤 V) {γ₀ γ₁ a ϰ ε₀ δ : ℝ}
    (hγ₁ : 4 < γ₁) (ha : 0 < a)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hδ : 0 < δ)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ)) :
    let L₀ := hardInitialLevel_internal S ϰ a ε₀ δ γ₀ A₀ Φ₀
    IsLAdmissible S ϰ a ε₀ δ γ₀ ⌈L₀⌉₊ ⟨0, 0, A₀, Φ₀⟩ := by
  obtain ⟨_, hL, hNA, hNH⟩ := hardZeroInitialSplit_internal (γ₀ := γ₀) S
    hγ₁ ha hκ hκ' hε₀ hε₁ hδ A₀ Φ₀ hA₀ hΦ₀
  let L₀ := hardInitialLevel_internal S ϰ a ε₀ δ γ₀ A₀ Φ₀
  have hCeil : L₀ ≤ (⌈L₀⌉₊ : ℝ) := Nat.le_ceil _
  have hOne : 1 ≤ ⌈L₀⌉₊ := by exact_mod_cast hL.trans hCeil
  have hCeilENN : ENNReal.ofReal L₀ ≤ (⌈L₀⌉₊ : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hCeil
  have hPow := ENNReal.rpow_le_rpow hCeilENN ha.le
  exact ⟨hOne, contDiff_const, contDiff_const, hNA.trans hPow, hNH.trans hPow⟩

section SlabEvaluation

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#95; TeX L14224–14236). The tested totals on a stopped slab are
measurable in the trace of the filtration at the physical observation time. -/
theorem measurable_closedStepTotal_on_stoppedSlab_internal
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {b : Ω → RestartState S ϰ a ε δ γ₀} (hb : Measurable[hσ.measurableSpace] b)
    {M : RestartMaps S ϰ a ε δ γ₀} (hM : M.IsPathMeasurable)
    (t : ℝ≥0) (φ : testFunctions) :
    let I := stoppedSlab σ τ t
    Measurable[(𝓕 t).comap (Subtype.val : I → Ω), borel Conn]
      (fun ω : I => (M.path (restartInput W σ b ω.1)).A
        ((t - (σ ω.1).untopD 0 : ℝ≥0) : ℝ) φ) ∧
    Measurable[(𝓕 t).comap (Subtype.val : I → Ω), borel V]
      (fun ω : I => (M.path (restartInput W σ b ω.1)).H
        ((t - (σ ω.1).untopD 0 : ℝ≥0) : ℝ) φ) := by
  let I := stoppedSlab σ τ t
  let elapsed (ω : I) : ℝ≥0 := t - (σ ω.1).untopD 0
  let input (ω : I) := (b ω.1, clippedOrdinaryRestartPath W σ t ω.1)
  have hClock : Measurable[(𝓕 t).comap (Subtype.val : I → Ω)] (fun ω : I => σ ω.1) :=
    measurable_stoppedHistory_on_stoppedSlab hσ hσ.measurable
  have hState : Measurable[(𝓕 t).comap (Subtype.val : I → Ω)] (fun ω : I => b ω.1) :=
    measurable_stoppedHistory_on_stoppedSlab hσ hb
  have hNoise := hW.measurable_clippedOrdinaryRestartPath hσ t
  let : MeasurableSpace Ω := 𝓕 t
  have hElapsed : Measurable elapsed := measurable_const.sub (hClock.untopD 0)
  have hInput : Measurable (fun ω : I => (elapsed ω, input ω)) :=
    hElapsed.prodMk (hState.prodMk (hNoise.comp measurable_subtype_coe))
  have hPrefix (ω : I) (i : ℝ≥0 × testFunctions × Noise) (hi : i.1 ≤ elapsed ω) :
      testedWienerPath (shiftNoise W σ) ω.1 i = (input ω).2 i := by
    have hBefore : σ ω.1 < (t : WithTop ℝ≥0) := ω.2.1
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (hBefore.trans_le le_top).ne
    have hst : s ≤ t := WithTop.coe_le_coe.mp (hs.trans_le hBefore.le)
    apply testedWienerPath_shiftNoise_eq_clipped hs.symm hst i
    simpa only [elapsed, ← hs, WithTop.untopD_coe] using hi
  have hA (ω : I) : (M.path (restartInput W σ b ω.1)).A (elapsed ω) =
      (M.path (input ω)).A (elapsed ω) :=
    (hM.2.2 (b ω.1) _ _ (elapsed ω) (hPrefix ω)).1
  have hH (ω : I) : (M.path (restartInput W σ b ω.1)).H (elapsed ω) =
      (M.path (input ω)).H (elapsed ω) :=
    (hM.2.2 (b ω.1) _ _ (elapsed ω) (hPrefix ω)).2.1
  change Measurable[_, borel Conn] (fun ω : I =>
    (M.path (restartInput W σ b ω.1)).A (elapsed ω) φ) ∧
    Measurable[_, borel V] (fun ω : I => (M.path (restartInput W σ b ω.1)).H (elapsed ω) φ)
  simpa only [hA, hH] using
    ⟨(hM.1 φ StepPath.A (Or.inl rfl)).comp hInput,
      (hM.2.1 φ StepPath.H (Or.inl rfl)).comp hInput⟩

end SlabEvaluation

section SlabTraces

open Proofs

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#95; TeX L13501–13513). A positive-time field with a uniformly
vanishing difference from a represented path has the same initial trace. -/
private theorem preparedPart_trace_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ T : ℝ} {f g : ℝ → Torus2 → E}
    {v : ℝ → TestDual E} {v₀ : TestDual E} (hκ : 0 < κ) (hT : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ))
    (hg : ContinuousOn (Function.uncurry g) (Ioc 0 T ×ˢ univ))
    (hv : IsContNegHolderOn (-κ) (Icc 0 T) v) (hv₀ : v 0 = v₀)
    (hrep : ∀ t ∈ Ioc 0 T, IsRepresentedBy (v t) (g t))
    (hzero : HasUniformZeroInitialTrace T (f - g)) :
    ∃ u : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) u ∧
      u 0 = v₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (u t) (f t) := by
  classical
  let lift (a : ℝ → Torus2 → E)
      (ha : ContinuousOn (Function.uncurry a) (Ioc 0 T ×ˢ univ)) :
      C(Ioc (0 : ℝ) T × Torus2, E) :=
    ⟨fun p => a p.1 p.2,
      ha.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2, mem_univ _⟩)⟩
  let F (t : ℝ) : C(Torus2, E) := if ht : t ∈ Ioc 0 T then (lift f hf).curry ⟨t, ht⟩ else 0
  let G (t : ℝ) : C(Torus2, E) := if ht : t ∈ Ioc 0 T then (lift g hg).curry ⟨t, ht⟩ else 0
  have hF t (ht : t ∈ Ioc 0 T) : ⇑(F t) = f t := by
    simp only [F, dite_eq_left ht]
    rfl
  have hG t (ht : t ∈ Ioc 0 T) : ⇑(G t) = g t := by
    simp only [G, dite_eq_left ht]
    rfl
  have hFc : ContinuousOn F (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (lift f hf).curry.continuous.congr fun t => ?_
    simp only [domRestrict_apply, F, dite_eq_left t.2]
  have hEnorm : Tendsto (fun t => ‖F t - G t‖ₑ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [ContinuousMap.enorm_eq_iSup_enorm]
    congr 1
    funext x
    rw [ContinuousMap.sub_apply, show F t x = f t x from congrFun (hF t ht) x,
      show G t x = g t x from congrFun (hG t ht) x, Pi.sub_apply]
    rfl
  have hNorm : Tendsto (fun t => ‖F t - G t‖) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, toReal_enorm, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hEnorm
  obtain ⟨u, hu, hu₀, huRep⟩ := RoughDeTurckResearch.exists_isContNegHolderOn_of_tendsto_norm_sub
    (neg_lt_zero.mpr hκ) hT.le hv (fun t ht => (hG t ht).symm ▸ hrep t ht) hFc hNorm
  exact ⟨u, hu, hu₀.trans hv₀, fun t ht => hF t ht ▸ huRep t ht⟩

/-- Internal (#95; TeX L13501–13513, L14224–14236). The two prepared smooth
parts have closed negative-Hölder traces on any positive slab within the cap. -/
theorem preparedSmoothParts_have_closedTraces_internal (S : YMHSetting n 𝔤 V)
    {C₀ ϰ a γ₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hκ : 0 < kappaOf ϰ) (hκ' : 2 * kappaOf ϰ < 1 / 2)
    {cap : ℝ≥0} {T : ℝ} (hT : 0 < T) (hTcap : T ≤ (cap : ℝ)) (hT₁ : T ≤ 1)
    {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hprep : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hslab : PreparedSlabBounds S C₀ ϰ a γ₀ cap z d) :
    ∃ (Bdet : ℝ → TestDual Conn) (Hdet : ℝ → TestDual V),
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Bdet ∧ Bdet 0 = d.A₀ ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Hdet ∧ Hdet 0 = d.H₀ ∧
      ∀ t ∈ Ioc 0 T,
        IsRepresentedBy (Bdet t) (d.B t + d.C t) ∧ IsRepresentedBy (Hdet t) (d.H t) := by
  obtain ⟨_, _, _, _, _, _, _, _, hFlowCap, _, _, _, hSolCap, hNCCap, hNHCap, _⟩ := hprep.1
  have hInitial := hslab.1.mono_horizon hT hTcap
  have hB := hFlowCap.mono_horizon hT hTcap
  have hFlow := hB.1.2.1
  have hSol := isDeterministicSystemSol_mono_horizon hSolCap hT hTcap
  have hNC := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNCCap
  have hNH := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNHCap
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    change 2 * kappaOf ϰ ≤ 1
    linarith
  have hLoss := (lossFactor_mono_time S hC₀ hWeight d.B hTcap).trans_lt
    (hslab.2.1.trans_lt ENNReal.ofReal_lt_top)
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1 hLoss
  have hκHalf : kappaOf ϰ < 1 / 2 := by linarith
  have hκDouble : 0 < 2 * kappaOf ϰ := by positivity
  have hκle : kappaOf ϰ ≤ 2 * kappaOf ϰ := by linarith
  obtain ⟨base, hBase, hBase₀, hBaseRep⟩ := hB.1.2.2
  obtain ⟨v, hvκ⟩ := (existsUnique_isCovHeatPropagation S hκ hκHalf hT hFlow
    ⟨base, hBase, hBaseRep⟩ hB.2.1 hB.2.2 hInitial.2.1).1
  have hv : IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T d.B d.H₀ v :=
    isCovHeatPropagation_mono_class hκ hκle hvκ
  have hVZero : IsCovHeatPropagation (higgsAct S) (2 * kappaOf ϰ) T d.B (d.H₀ - d.H₀) 0 := by
    rw [sub_self]
    exact isCovHeatPropagation_zero (higgsAct S) hκDouble d.B
  have hVNorm :=
    (deterministicContinuityNorm_mono_weight (higgsAct S) d.B hT₁ hκle d.H).trans_lt hNH
  have hVTrace := deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S
    hκDouble hκ' hT hT₁ hBg hSol hv hVZero hNC hVNorm
  have hVClose : HasUniformZeroInitialTrace T (d.H - v) := by
    change HasUniformZeroInitialTrace T (d.H - v - 0) at hVTrace
    simpa only [sub_zero] using hVTrace
  have hContB := continuousOn_torus_slab_of_lift (f := Function.uncurry d.B) hFlow.1.continuousOn
  have hContC := continuousOn_torus_slab_of_lift (f := Function.uncurry d.C) hSol.2.1.1.continuousOn
  have hContH := continuousOn_torus_slab_of_lift (f := Function.uncurry d.H)
    hSol.2.2.1.1.continuousOn
  have hContV := continuousOn_torus_slab_of_lift (f := Function.uncurry v) hv.1.1.continuousOn
  have hBClose : HasUniformZeroInitialTrace T (d.B + d.C - d.B) := by
    simpa only [add_sub_cancel_left] using hSol.2.2.2.1
  obtain ⟨Bdet, hBdet, hBdet₀, hBRep⟩ := preparedPart_trace_internal
    (f := d.B + d.C) hκ hT (hContB.add hContC) hContB hBase hBase₀ hBaseRep hBClose
  obtain ⟨vBase, hVBase, hVBase₀, hVBaseRep⟩ := hvκ.2.1
  obtain ⟨Hdet, hHdet, hHdet₀, hHRep⟩ := preparedPart_trace_internal
    hκ hT hContH hContV hVBase hVBase₀ hVBaseRep hVClose
  exact ⟨Bdet, Hdet, hBdet, hBdet₀, hHdet, hHdet₀, fun t ht => ⟨hBRep t ht, hHRep t ht⟩⟩

end SlabTraces

/-- Internal (#95; TeX L14146–14160). Moving a represented continuous field
from the rough part to the smooth part preserves the endpoint total. -/
theorem representedEndpoint_transfer_total_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {plus rough transfer plus' : TestDual E} {f : Torus2 → E} {v : C(Torus2, E)}
    (hf : Integrable f) (hPlus : IsRepresentedBy plus f)
    (hTransfer : IsRepresentedBy transfer ⇑v) (hPlus' : IsRepresentedBy plus' (f + ⇑v)) :
    plus' + (rough - transfer) = plus + rough := by
  have hSum : IsRepresentedBy (plus + transfer) (f + ⇑v) := by
    intro φ
    rw [LinearMap.add_apply, hPlus φ, hTransfer φ, ← integral_add
      (integrable_testFunction_smul φ hf)
      (integrable_testFunction_smul φ (integrable_of_continuous_torus v.continuous))]
    simp only [Pi.add_apply, smul_add]
  rw [hPlus'.testDual_eq hSum]
  abel

/-- Internal (#95; clock recursion). Every finite-index clock value is the
coercion of its nonnegative real projection. -/
theorem stoppedClock_eq_coe_untopD_internal
    {Ω : Type*} (θ : ℕ → Ω → WithTop ℝ≥0) (d : ℕ → Ω → ℝ≥0)
    (hzero : ∀ ω, θ 0 ω = 0)
    (hadd : ∀ m ω, θ (m + 1) ω = θ m ω + (d m ω : WithTop ℝ≥0)) (ω : Ω) :
    ∀ m, θ m ω = (((θ m ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
  intro m
  induction m with
  | zero => simp [hzero]
  | succ m ih =>
    have hs : θ (m + 1) ω = (((θ m ω).untopD 0 + d m ω : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_add, ← ih, hadd]
    simp only [hs, WithTop.untopD_coe]

/-- Internal (#95; TeX L14224–14240). Positive durations and divergence give
one full-measure event with a strictly increasing cofinal finite clock. -/
theorem stoppedClock_of_positive_durations_internal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : ℕ → Ω → WithTop ℝ≥0) (d : ℕ → Ω → ℝ≥0)
    (hzero : ∀ ω, θ 0 ω = 0)
    (hadd : ∀ m ω, θ (m + 1) ω = θ m ω + (d m ω : WithTop ℝ≥0))
    (hpos : ∀ m, ∀ᵐ ω ∂P, 0 < d m ω)
    (hdiv : ∀ᵐ ω ∂P, Tendsto (fun m => θ m ω) atTop (𝓝 ⊤)) :
    (∀ ω m, θ m ω = (((θ m ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0)) ∧
    ∀ᵐ ω ∂P,
      let e : ℕ → ℝ≥0 := fun m => (θ m ω).untopD 0
      StrictMono e ∧ e 0 = 0 ∧
        (∀ r : ℝ≥0, ∃ m, r ≤ e m) ∧
        ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) = (d m ω : ℝ) := by
  refine ⟨fun ω m => stoppedClock_eq_coe_untopD_internal θ d hzero hadd ω m, ?_⟩
  filter_upwards [ae_all_iff.mpr hpos, hdiv] with ω hposω hdivω
  let e (m : ℕ) := (θ m ω).untopD 0
  have he (m : ℕ) : θ m ω = (e m : WithTop ℝ≥0) :=
    stoppedClock_eq_coe_untopD_internal θ d hzero hadd ω m
  have hsucc (m : ℕ) : e (m + 1) = e m + d m ω := by
    apply WithTop.coe_injective
    rw [← he (m + 1), WithTop.coe_add, ← he m, hadd]
  change StrictMono e ∧ e 0 = 0 ∧ (∀ r : ℝ≥0, ∃ m, r ≤ e m) ∧
    ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) = (d m ω : ℝ)
  refine ⟨strictMono_nat_of_lt_succ (fun m => ?_), by simp [e, hzero], ?_, fun m => ?_⟩
  · rw [hsucc]
    exact lt_add_of_pos_right _ (hposω m)
  · intro r
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hdivω).1 (r : WithTop ℝ≥0)
      (WithTop.coe_lt_top r)).exists
    rw [he m] at hm
    exact ⟨m, (WithTop.coe_lt_coe.mp hm).le⟩
  · rw [hsucc, NNReal.coe_add, add_sub_cancel_left]

/-- Internal (#95; compact slab bound). A continuous negative-Hölder path on a
closed bounded interval has a finite uniform norm bound. -/
theorem exists_nnreal_bound_of_isContNegHolderOn_Icc_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} (hα : α < 0) {u : ℝ → TestDual E}
    (hu : IsContNegHolderOn α (Icc a b) u) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, negHolderNorm α (u t) ≤ (C : ℝ≥0∞) := by
  classical
  let bound (t : ℝ) := (negHolderNorm α (u t)).toNNReal + 1
  let U (t : ℝ) := {s | negHolderNorm α (u s) ≤ (bound t : ℝ≥0∞)}
  have hU (t : ℝ) (ht : t ∈ Icc a b) : U t ∈ 𝓝[Icc a b] t := by
    filter_upwards [eventually_mem_nhdsWithin,
      ENNReal.tendsto_nhds_zero.mp (hu.2 t ht) 1 one_pos] with s hs hst
    have hd := (hu.1 s hs).1
    have htDist := (hu.1 t ht).1
    have hnorm := negHolderNorm_add_le_of_isDistribution hα (hd.sub htDist) htDist
    rw [sub_add_cancel] at hnorm
    change negHolderNorm α (u s) ≤ (((negHolderNorm α (u t)).toNNReal + 1 : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add, ENNReal.coe_one,
      ENNReal.coe_toNNReal (negHolderNorm_ne_top_of_mem_negHolderSpace hα (hu.1 t ht)), add_comm]
    exact hnorm.trans (add_le_add hst le_rfl)
  obtain ⟨centers, _, hcover⟩ := isCompact_Icc.elim_nhdsWithin_subcover U hU
  refine ⟨centers.sup bound, fun t ht => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hcover ht)
  exact hts.trans (ENNReal.coe_le_coe.mpr (Finset.le_sup (f := bound) hs))

/-- Internal (#95; slab translation). Translate a relative-time closed trace to
its physical slab, including the right limit at the restart time. -/
theorem regularNegHolderSlab_translate_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} (hα : α < 0) (hab : a < b) {u : ℝ → TestDual E}
    (hu : IsContNegHolderOn α (Icc 0 (b - a)) u) :
    RegularNegHolderSlab α a b (fun t => u (t - a)) ∧
      IsRightLimitNegHolder α (fun t => u (t - a)) a (u 0) := by
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : t - a ∈ Icc 0 (b - a) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  have hshift (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun s : ℝ => negHolderNorm α (u (s - a) - u (t - a)))
        (𝓝[Icc a b] t) (𝓝 0) :=
    (hu.2 _ (hmem t ht)).comp
      ((continuous_id.sub continuous_const).continuousWithinAt.tendsto_nhdsWithin
        (fun {_} hs => hmem _ hs))
  have hleft (t : ℝ) (ht : t ∈ Ioc a b) : 𝓝[<] t ≤ 𝓝[Icc a b] t := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds ht.1),
      (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)] with s hs hst
    exact ⟨hs, (mem_Iio.mp hst).le.trans ht.2⟩
  have hright (t : ℝ) (ht₁ : a ≤ t) (ht₂ : t < b) : 𝓝[>] t ≤ 𝓝[Icc a b] t := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ht₂),
      (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t)] with s hs hst
    exact ⟨ht₁.trans (mem_Ioi.mp hst).le, hs⟩
  obtain ⟨C, hC⟩ := exists_nnreal_bound_of_isContNegHolderOn_Icc_internal hα hu
  refine ⟨⟨fun t ht => ⟨hu.1 _ (hmem t ⟨ht.1.le, ht.2⟩),
      (hshift t ⟨ht.1.le, ht.2⟩).mono_left (hleft t ht)⟩,
    fun t ht => (hshift t ⟨ht.1.le, ht.2.le⟩).mono_left (hright t ht.1.le ht.2),
    ⟨C, fun t ht => hC _ (hmem t ⟨ht.1.le, ht.2⟩)⟩⟩, ?_⟩
  refine ⟨hu.1 0 ⟨le_rfl, sub_nonneg.mpr hab.le⟩, ?_⟩
  simpa only [sub_self] using (hshift a ⟨le_rfl, hab.le⟩).mono_left (hright a le_rfl hab)

section ModifiedSolution

open Modified

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- Internal endpoint specialization of the Wave A transfer identity. -/
theorem modifiedSplitAt_represents_total_sub_internal
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) (s : ℝ≥0)
    (hA : Integrable ((D.base.path i).state s).Aplus)
    (hArep : IsRepresentedBy
      ((D.base.path i).A s - ((D.base.path i).state s).Aminus)
      ((D.base.path i).state s).Aplus)
    (hHrep : IsRepresentedBy
      ((D.base.path i).H s - ((D.base.path i).state s).Hminus)
      ((D.base.path i).state s).Hplus) :
    let z := modifiedSplitAt D k i s
    IsRepresentedBy ((D.base.path i).A s - z.Aminus) z.Aplus ∧
      IsRepresentedBy ((D.base.path i).H s - z.Hminus) z.Hplus := by
  dsimp only [modifiedSplitAt]
  split
  · let z := (D.base.path i).state s
    let v := D.transfer i
    let transfer := torusContinuousTestDual v
    have hv : Integrable ⇑v := integrable_of_continuous_torus v.continuous
    have hTransfer : IsRepresentedBy transfer ⇑v := isRepresentedBy_integralTestDual _ hv
    let plus := integralTestDual (z.Aplus + ⇑v) (hA.add hv)
    have hPlus : IsRepresentedBy plus (z.Aplus + ⇑v) :=
      isRepresentedBy_integralTestDual _ (hA.add hv)
    have htotal :=
      representedEndpoint_transfer_total_internal (rough := z.Aminus) hA hArep hTransfer hPlus
    rw [sub_add_cancel] at htotal
    change IsRepresentedBy ((D.base.path i).A s - (z.Aminus - transfer))
      (z.Aplus + ⇑v) ∧ _
    rw [← htotal, add_sub_cancel_right]
    exact ⟨hPlus, hHrep⟩
  · exact ⟨hArep, hHrep⟩

/-- Internal adapter shared by #95 and #104. Launch compatibility identifies
the prescribed totals with the initial state. The readback includes the right
endpoint on one common full-measure event. -/
theorem exists_globalSolution_of_modifiedTimeSteps_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε δ γ₀ C₀ Krough : ℝ} (hκ : 0 < kappaOf ϰ)
    (χ ρ : ℝ → ℝ) (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (hW : IsCylindricalWiener 𝓕 P W)
    (hcomplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    (b₀ : Ω → RestartState S ϰ a ε δ γ₀)
    (hstart : ∀ᵐ ω ∂P,
      let z := (b₀ ω).val.1
      IsRepresentedBy (A₀ - z.Aminus) z.Aplus ∧
        IsRepresentedBy (Φ₀ - z.Hminus) z.Hplus)
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (hRun : modifiedTimeSteps C₀ Krough χ ρ P W b₀ D k R)
    (hdiv : ∀ᵐ ω ∂P, Tendsto (fun m => R.t m ω) atTop (𝓝 ⊤)) :
    ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V),
      IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ R.t ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ Ioc (0 : ℝ) (R.tau D W (m + 1) ω),
        A ω (R.tReal m ω + s) = (D.base.path (R.runInput W m ω)).A s ∧
        Φ ω (R.tReal m ω + s) = (D.base.path (R.runInput W m ω)).H s := by
  obtain ⟨⟨hzero, hstate₀, hadd, hmeas, hstep⟩, _, hpath, _, hprep⟩ := hRun
  have hzeroω (ω : Ω) : R.t 0 ω = 0 := congrFun hzero ω
  have hfinite := stoppedClock_eq_coe_untopD_internal R.t
    (fun m => R.tauNN D W (m + 1)) hzeroω hadd
  obtain ⟨_, hclock⟩ := stoppedClock_of_positive_durations_internal P R.t
    (fun m => R.tauNN D W (m + 1)) hzeroω hadd
    (fun m => (hstep m).mono fun _ hs => hs.1) hdiv
  let u (m : ℕ) (ω : Ω) := D.base.path (R.runInput W m ω)
  let slabA (m : ℕ) (t : ℝ≥0) (ω : stoppedSlab (R.t m) (R.t (m + 1)) t) :=
    (u m ω.1).A ((t - (R.t m ω.1).untopD 0 : ℝ≥0) : ℝ)
  let slabΦ (m : ℕ) (t : ℝ≥0) (ω : stoppedSlab (R.t m) (R.t (m + 1)) t) :=
    (u m ω.1).H ((t - (R.t m ω.1).untopD 0 : ℝ≥0) : ℝ)
  let vA (ω : Ω) (m : ℕ) (t : ℝ) := (u m ω).A (t - R.tReal m ω)
  let vΦ (ω : Ω) (m : ℕ) (t : ℝ) := (u m ω).H (t - R.tReal m ω)
  have had (m : ℕ) (t : ℝ≥0) (φ : testFunctions) :
      Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab (R.t m) (R.t (m + 1)) t → Ω),
        borel (OneFormVal 𝔤)] (fun ω => slabA m t ω φ) ∧
      Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab (R.t m) (R.t (m + 1)) t → Ω), borel V]
        (fun ω => slabΦ m t ω φ) :=
    measurable_closedStepTotal_on_stoppedSlab_internal hW (R.stop m) (hmeas m).1 hpath t φ
  have hslab (ω : Ω) (m : ℕ) (t : ℝ≥0) (ht : ω ∈ stoppedSlab (R.t m) (R.t (m + 1)) t) :
      slabA m t ⟨ω, ht⟩ = vA ω m t ∧ slabΦ m t ⟨ω, ht⟩ = vΦ ω m t := by
    have hlt : R.t m ω < (t : WithTop ℝ≥0) := ht.1
    rw [hfinite ω m, WithTop.coe_lt_coe] at hlt
    simp only [slabA, slabΦ, vA, vΦ, ModifiedPublicRun.tReal, NNReal.coe_sub hlt.le, and_self]
  have hα : -kappaOf ϰ < 0 := neg_lt_zero.mpr hκ
  obtain ⟨A, Φ, hA, hΦ, hsol⟩ := exists_isGlobalSYMHSol_of_regularStoppedSlabs
    S hκ ρ hcomplete W A₀ Φ₀ hA₀ hΦ₀ R.t R.stop hzeroω slabA slabΦ vA vΦ
    (fun m t φ => (had m t φ).1) (fun m t φ => (had m t φ).2) (by
      filter_upwards [hclock, ae_all_iff.mpr hstep, hstart] with ω hclockω hstepω hstartω
      let e (m : ℕ) := (R.t m ω).untopD 0
      obtain ⟨he, he₀, hcof, hinc⟩ := hclockω
      change e 0 = 0 at he₀
      have hlt (m : ℕ) : (e m : ℝ) < (e (m + 1) : ℝ) :=
        NNReal.coe_lt_coe.mpr (he (Nat.lt_succ_self m))
      have hlen (m : ℕ) : (e (m + 1) : ℝ) - e m = R.tau D W (m + 1) ω := hinc m
      have hclosed (m : ℕ) : IsClosedStep S ϰ (R.tau D W (m + 1) ω) χ ρ
          (D.base.plan (R.state m ω)) (shiftNoise W (R.t m) ω) (u m ω) :=
        (hstepω m).2.2.2.2.1
      have hregA (m : ℕ) := regularNegHolderSlab_translate_internal hα (hlt m)
        ((hlen m).symm ▸ (hclosed m).2.2.2.1)
      have hregΦ (m : ℕ) := regularNegHolderSlab_translate_internal hα (hlt m)
        ((hlen m).symm ▸ (hclosed m).2.2.2.2.1)
      have hrep (m : ℕ) :
          let z := (R.state m ω).val.1
          IsRepresentedBy
              (glueStoppedSlabs R.t (fun _ => A₀) slabA 0 (e m) ω - z.Aminus) z.Aplus ∧
            IsRepresentedBy
              (glueStoppedSlabs R.t (fun _ => Φ₀) slabΦ 0 (e m) ω - z.Hminus) z.Hplus := by
        cases m with
        | zero => simpa only [he₀, glueStoppedSlabs_zero, hstate₀] using hstartω
        | succ j =>
          let s := R.tauNN D W (j + 1) ω
          let i := R.runInput W j ω
          obtain ⟨hpos, hleCap, _, _, _, _, _, _, hstate, hsplit, _⟩ := hstepω j
          have hs : (s : ℝ) ∈ Ioc 0 (R.tau D W (j + 1) ω) :=
            ⟨NNReal.coe_pos.mpr hpos, le_rfl⟩
          obtain ⟨hplus, _, hArep, hHrep⟩ := (hclosed j).2.2.2.2.2.2.2 _ hs
          have hcap : (s : ℝ) ∈ Ioc 0 (stateCap S ϰ a ε δ γ₀ i.1 : ℝ) :=
            ⟨hs.1, NNReal.coe_le_coe.mpr hleCap⟩
          obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, hDet, _⟩ := (hprep i.1).1.1
          have hcontB := continuousOn_torus_slab_of_lift
            (f := Function.uncurry (D.base.plan i.1).B) hB.1.2.1.1.continuousOn
          have hcontC := continuousOn_torus_slab_of_lift
            (f := Function.uncurry (D.base.plan i.1).C) hDet.2.1.1.continuousOn
          have hintegrable : Integrable ((D.base.path i).state s).Aplus := by
            rw [show ((D.base.path i).state s).Aplus = _ from hplus]
            exact integrable_of_continuous_torus ((hcontB.add hcontC).comp_continuous
              (continuous_const.prodMk continuous_id) (fun x => ⟨hcap, mem_univ x⟩))
          have hend := modifiedSplitAt_represents_total_sub_internal D k i s hintegrable hArep hHrep
          have hnext : (R.state (j + 1) ω).val.1 = modifiedSplitAt D k i s :=
            (congrArg (fun b : RestartState S ϰ a ε δ γ₀ => b.val.1) hstate).trans hsplit
          have hj : (e (j + 1) : ℝ) ∈ Ioc (e j : ℝ) (e (j + 1)) := ⟨hlt j, le_rfl⟩
          have hAg := glueStoppedSlabs_toNNReal_eq_of_mem_Ioc
            (v := vA ω) (initial := fun _ => A₀) (cemetery := 0) he (hfinite ω)
            (fun m t ht => (hslab ω m t ht).1) hj
          have hΦg := glueStoppedSlabs_toNNReal_eq_of_mem_Ioc
            (v := vΦ ω) (initial := fun _ => Φ₀) (cemetery := 0) he (hfinite ω)
            (fun m t ht => (hslab ω m t ht).2) hj
          rw [Real.toNNReal_coe] at hAg hΦg
          dsimp only [vA, vΦ, ModifiedPublicRun.tReal] at hAg hΦg
          change _ = (u j ω).A ((e (j + 1) : ℝ) - e j) at hAg
          change _ = (u j ω).H ((e (j + 1) : ℝ) - e j) at hΦg
          dsimp only
          rw [hAg, hΦg, hlen, hnext]
          exact hend
      refine ⟨e, he, he₀, hcof, hfinite ω, hslab ω, fun m => ⟨(hregA m).1, (hregΦ m).1⟩, ?_⟩
      intro m
      let d := D.base.plan (R.state m ω)
      obtain ⟨Aplus, Hplus, hAplus, hHplus, _, hgA, hgΦ, _⟩ := (hprep (R.state m ω)).1.1
      rw [hAplus.testDual_eq (hrep m).1, sub_add_cancel] at hgA
      rw [hHplus.testDual_eq (hrep m).2, sub_add_cancel] at hgΦ
      obtain ⟨hinit, hA₀trace, hΦ₀trace, _, _, hlim, _⟩ := hclosed m
      refine ⟨d.g 0, d.A₀, d.H₀, hgA, hgΦ, (hlen m).symm ▸ hinit,
        hA₀trace ▸ (hregA m).2, hΦ₀trace ▸ (hregΦ m).2, ?_⟩
      rw [hlen m]
      simpa only [vA, vΦ, ModifiedPublicRun.tReal, e, add_sub_cancel_left] using hlim)
  refine ⟨A, Φ, hsol, ?_⟩
  filter_upwards [hclock, hA, hΦ] with ω hclockω hAω hΦω
  obtain ⟨he, _, _, hinc⟩ := hclockω
  intro m s hs
  have ht : R.tReal m ω + s ∈
      Ioc (R.tReal m ω) (R.tReal (m + 1) ω) :=
    ⟨lt_add_of_pos_right _ hs.1, le_sub_iff_add_le'.mp (hs.2.trans_eq (hinc m).symm)⟩
  refine ⟨(congrFun hAω _).trans ?_, (congrFun hΦω _).trans ?_⟩
  · simpa only [vA, u, add_sub_cancel_left] using
      glueStoppedSlabs_toNNReal_eq_of_mem_Ioc (v := vA ω) he (hfinite ω)
        (fun m t ht => (hslab ω m t ht).1) ht
  · simpa only [vΦ, u, add_sub_cancel_left] using
      glueStoppedSlabs_toNNReal_eq_of_mem_Ioc (v := vΦ ω) he (hfinite ω)
        (fun m t ht => (hslab ω m t ht).2) ht

end ModifiedSolution

end YangMillsGlobal

end
