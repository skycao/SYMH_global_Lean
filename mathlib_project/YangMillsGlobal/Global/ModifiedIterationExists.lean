/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Frozen.Section11.TauSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.ModifiedIterationChain
import YangMillsGlobal.Global.ModifiedIterationMaps
import YangMillsGlobal.Global.ModifiedIterationTerms
import YangMillsGlobal.Global.OrdinaryAdjacentBasic
import YangMillsGlobal.Global.OrdinaryCertificateClosure
import YangMillsGlobal.Global.OrdinaryCloseAndSelectFive
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryPacketC7
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinaryStepEnergyTwo
import YangMillsGlobal.LocalTheory.WeightedSchauder

/-! # Existence of the modified iteration on a common ordinary base -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

private theorem initialClassFlow_of_capPreparation {S : YMHSetting n 𝔤 V}
    {C₀ ϰ : ℝ} {T : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (h : IsCapPreparation S C₀ ϰ T z d Bext) :
    IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B := by
  obtain ⟨_, hEq, hExt, _⟩ := h
  have hT : 0 < (T : ℝ) := by
    have := hExt.1.1
    linarith
  obtain ⟨⟨_, hFlow, A, hA, hTrace, hRep⟩, ⟨C, hCurv⟩, D, hDiv⟩ :=
    hExt.mono_horizon hT (by linarith)
  refine ⟨⟨hT, ⟨hFlow.1.congr (fun q hq => congrFun (hEq hq.1).symm (torusProj q.2)), ?_⟩,
    A, hA, hTrace, fun t ht => hEq ht ▸ hRep t ht⟩,
    ⟨C, fun t ht x => hEq ht ▸ hCurv t ht x⟩, D, fun t ht x => hEq ht ▸ hDiv t ht x⟩
  intro t ht x
  rw [← hEq (interior_subset ht)]
  apply (hFlow.2 t ht x).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
  exact congrFun (hEq hs).symm x

private theorem stepEnergyBounds_mono_error {S : YMHSetting n 𝔤 V}
    {ϰ γ₁ c₄ cᵣ Kmid C C' t : ℝ} {d : Prepared S} {z zd : Split 𝔤 V}
    {U : TestDual Conn} {Z : TestDual V} (ht : 0 ≤ t) (hC : C ≤ C')
    (h : StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C t d z zd U Z) :
    StepEnergyBounds S ϰ γ₁ c₄ cᵣ Kmid C' t d z zd U Z := by
  intro hγ
  obtain ⟨hFin, hFin', hExists, hRows⟩ := h hγ
  refine ⟨hFin, hFin', hExists, fun h Hplus v vlin hTransfer => ?_⟩
  obtain ⟨hMid, hReplace, hFinal⟩ := hRows h Hplus v vlin hTransfer
  have hError := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht (-1 + kappaOf ϰ))
  dsimp only at hMid hReplace hFinal ⊢
  exact ⟨by linarith only [hMid, hError], by linarith only [hReplace, hError],
    by linarith only [hFinal, hError]⟩

/-- Internal (#98; TeX L14134–14258). The modified scheme exists for every admissible coefficient
record on one fixed ordinary base, from the natural initial level `⌈L̃₀⌉` (R-058). -/
theorem modifiedConstructionFrom_internal_thm (S : YMHSetting n 𝔤 V) :
    ModifiedConstructionFrom.{uLaw, _, _} S := by
  intro χ hχ
  have hClose := ordinaryCloseAndSelect_internal_thm.{uLaw, _, _} S
  have hClose := hClose χ hχ
  have hPrep := selectPreparationForIteration_uniform_internal_thm S
  have hLarge := modifiedLargeHiggsFrom_internal_thm S
  have hMaps := modifiedMapsFrom_internal_thm.{uLaw, _, _} S χ hχ
  have hParams := Proofs.eventually_iterationParameterBounds_internal
  unfold selectPreparationForIteration_uniform_internal at hPrep
  unfold ModifiedLargeHiggsFrom at hLarge
  filter_upwards [hClose, hPrep, hLarge, hMaps, eventually_ge_atTop (0 : ℝ)]
    with C₀ hClose hPrep hLarge hMaps hC₀
  filter_upwards [hClose, hPrep, hLarge, hMaps, hParams] with γ₀ hClose hPrep hLarge hMaps hParams
  filter_upwards [hClose, hMaps, hParams] with γ₁ hClose hMaps hParams
  filter_upwards [hClose, hPrep, hLarge, hMaps, hParams]
    with a hClose hPrep hLarge hMaps hParams
  filter_upwards [hClose, hPrep, hLarge, hMaps, hParams, (tau_smallness S).2 C₀ hC₀]
    with ϰ hClose hPrep hLarge hMaps hParams hSmall
  obtain ⟨εClose, hεClose, hClose⟩ := hClose
  obtain ⟨Krough, hKrough, εPrep, hεPrep, hPrep⟩ := hPrep
  obtain ⟨εLarge, hεLarge, hLarge⟩ := hLarge
  obtain ⟨εMaps, hεMaps, hMaps⟩ := hMaps Krough hKrough
  obtain ⟨εSmall, hεSmall, _⟩ := hSmall
  let ε₀ := min εClose (min εPrep (min εLarge (min εMaps εSmall)))
  have hε₀ : 0 < ε₀ := lt_min hεClose (lt_min hεPrep (lt_min hεLarge.1 (lt_min hεMaps.1 hεSmall)))
  have hεAll : ε₀ ≤ εClose ∧ ε₀ ≤ εPrep ∧ ε₀ ≤ εLarge ∧ ε₀ ≤ εMaps ∧ ε₀ ≤ εSmall := by
    simpa only [ε₀, le_min_iff] using le_refl ε₀
  obtain ⟨hCloseBound, hPrepBound, hLargeBound, hMapsBound, _⟩ := hεAll
  refine ⟨Krough, hKrough, ε₀, ⟨hε₀, hLargeBound.trans hεLarge.2⟩, ?_⟩
  intro ε hε δ hδ ρ hρ
  have hεSource : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨hε.1, hε.2.trans (hLargeBound.trans hεLarge.2)⟩
  obtain ⟨d, Bext, hd, hRoughMeas, hPrep⟩ := hPrep ε ⟨hε.1, hε.2.trans hPrepBound⟩ δ hδ
  obtain ⟨base, E, hPlan, hCont, hCausal, hPathMeas, hE, hFull, hPath⟩ :=
    hClose ε ⟨hε.1, hε.2.trans hCloseBound⟩ δ hδ.1 ρ hρ Krough hKrough d Bext hd hRoughMeas hPrep
  have hdBase : MeasurablePreparation S base.plan base.continuation := by
    simpa only [hPlan, hCont] using hd
  have hRoughBase : ∀ φ, Measurable[_, borel V] (fun b => (base.plan b).Hrough φ) := by
    simpa only [hPlan] using hRoughMeas
  have hPrepBase (b : RestartState S ϰ a ε δ γ₀) :
      let T := stateCap S ϰ a ε δ γ₀ b
      IsCapPreparation S C₀ ϰ T b.val.1 (base.plan b) (base.continuation b) ∧
      PreparedSlabBounds S C₀ ϰ a γ₀ T b.val.1 (base.plan b) ∧
      HasIterationWitness S C₀ ϰ a Krough T b.val.1 (base.plan b) := by
    simpa only [hPlan, hCont] using hPrep b
  obtain ⟨large, hLargeMeas, hLargeOn⟩ := hLarge ε ⟨hε.1, hε.2.trans hLargeBound⟩ δ hδ.1
    base hdBase hRoughBase (fun b => ⟨(hPrepBase b).1, (hPrepBase b).2.1⟩)
  have hBase : OrdinaryBaseData.{uLaw, _, _} base large γ₁ χ ρ C₀ Krough E := by
    refine ⟨hdBase, hRoughBase, hLargeMeas, fun b => ?_, hCausal, hPathMeas, hE, hFull, ?_⟩
    · obtain ⟨hCap, hSlab, hRough⟩ := hPrepBase b
      exact ⟨hCap, hSlab, hRough, hLargeOn b, initialClassFlow_of_capPreparation hCap⟩
    · simpa only [hPlan, hCont] using hPath
  refine ⟨base, large, E, ?_⟩
  intro k hk hChange
  obtain ⟨D, Emod, hDBase, hDLarge, hMod, hMeas, hCausalMod⟩ :=
    hMaps ε ⟨hε.1, hε.2.trans hMapsBound⟩ δ hδ.1 ρ hρ base large E hBase k hk hChange
  have hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E := by
    simpa only [OrdinaryMapData, hDBase, hDLarge, hk] using hBase
  have hParamsK : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ := by
    simpa only [hk] using hParams
  refine ⟨D, Emod, hDBase, hDLarge, hOrd, hMod, hCausalMod, ?_⟩
  intro Ω mΩ P hP 𝓕 hRight W hW hNull L₀ _ z hz _ _
  let b₀ : RestartState S ϰ a ε δ γ₀ := ⟨(z, ⌈L₀⌉₊), hz⟩
  obtain ⟨R, hRun, hPartial⟩ := modifiedChainFrom_internal_thm.{uLaw, _, _} S
    hParamsK hεSource hδ.1 hOrd hMod hMeas hCausalMod P 𝓕 W hW hNull b₀
  obtain ⟨firstTerms, forecastRows, hTerms⟩ := modifiedTermsFrom_internal_thm.{uLaw, _, _} S
    hParamsK hεSource hδ.1 hχ hρ hOrd P 𝓕 W hW hNull R hRun hPartial
  exact ⟨{ R with firstTerms := firstTerms, forecastRows := forecastRows }, hRun, hPartial, hTerms⟩

/-- Internal (#98; TeX L14134–14258, L14601–14641). The existence statement of the modified
scheme, with the ordinary C3, C4, C6 and C7 rows on the same base. -/
theorem modifiedConstructionCandidate_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedConstructionCandidate.{uLaw, _, _} S := by
  intro χ hχ
  have hBuild := modifiedConstructionFrom_internal_thm.{uLaw, _, _} S χ hχ
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  -- Apply the uniform C4 and C6 inputs at the rough budget chosen by hBuild.
  have hRem := closedStepRemaindersAtThreshold_internal_thm S χ hχ
  have hBasic := ordinaryAdjacentBasic_uniform_internal_thm S χ hχ
  have hEnergy := restartEnergyAndReplacement_uniform_internal_thm S χ hχ
  have hChange := expectationOneStepAt_of_closeAndSelect_internal.{uLaw, _, _} S χ hχ
  filter_upwards [hBuild, hTail, hRem, hBasic, hEnergy, hChange, eventually_ge_atTop (0 : ℝ)]
    with C₀ hBuild hTail hRem hBasic hEnergy hChange hC₀
  filter_upwards [hBuild, hRem, hBasic, hEnergy, hChange,
    self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hBuild hRem hBasic hEnergy hChange hγ₀
  filter_upwards [hBuild, hEnergy, hChange] with γ₁ hBuild hEnergy hChange
  obtain ⟨hγ₁, hChange⟩ := hChange
  filter_upwards [hBuild, hRem, hBasic, hEnergy, hChange] with a hBuild hRem hBasic hEnergy hChange
  filter_upwards [hBuild, hTail, hRem, hBasic, hEnergy, hChange,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with ϰ hBuild hTail hRem hBasic hEnergy hChange hϰ
  have hβRoom : 2 * deltaLossOf ϰ < 1 - lambdaOf ϰ := by
    have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
    have hΔ : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    have hΛ : lambdaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
    linarith only [hΔ, hΛ, hϰ.2]
  have hγ₀pos : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
  obtain ⟨Krough, hKrough, εBuild, hεBuild, hBuild⟩ := hBuild
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  obtain ⟨εRem, hεRem, Krem, hKrem, hRem⟩ := hRem
  obtain ⟨εBasic, hεBasic, hBasic⟩ := hBasic
  obtain ⟨c₄, hc₄, cᵣ, hcᵣ, hEnergy⟩ := hEnergy
  obtain ⟨Kmid, hKmid, εEnergy, hεEnergy, hEnergy⟩ := hEnergy Krough hKrough
  obtain ⟨εChange, hεChange, hChange⟩ := hChange
  let ε₀ := min εBuild (min T₀ (min εRem (min εBasic (min εEnergy εChange))))
  have hε₀ : 0 < ε₀ :=
    lt_min hεBuild.1 (lt_min hT₀.1 (lt_min hεRem (lt_min hεBasic (lt_min hεEnergy hεChange))))
  have hεAll : ε₀ ≤ εBuild ∧ ε₀ ≤ T₀ ∧ ε₀ ≤ εRem ∧ ε₀ ≤ εBasic ∧ ε₀ ≤ εEnergy ∧ ε₀ ≤ εChange := by
    simpa only [ε₀, le_min_iff] using le_refl ε₀
  obtain ⟨hBuildBound, hTailBound, hRemBound, hBasicBound, hEnergyBound, hChangeBound⟩ := hεAll
  refine ⟨ε₀, ⟨hε₀, hBuildBound.trans hεBuild.2⟩, ?_⟩
  intro ε hε
  obtain ⟨Cchange, hCchange, hChange⟩ :=
    hChange Krough hKrough ε ⟨hε.1, hε.2.trans hChangeBound⟩ 1 zero_lt_one
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange Kmid⟩
  obtain ⟨Cb, hCb, hBasic⟩ := hBasic ε ⟨hε.1, hε.2.trans hBasicBound⟩
    γ₁ Krough 1 Krem hγ₁ hKrough zero_lt_one hKrem
  obtain ⟨Ce, hCe, hEnergy⟩ := hEnergy ε ⟨hε.1, hε.2.trans hEnergyBound⟩
    Cb 1 Krem hCb zero_lt_one hKrem hγ₁
  refine ⟨k, rfl, hc₄, hcᵣ, hKmid, hCchange Kmid hKmid, Krough, c, 1, hKrough, hc,
    zero_lt_one, Krem, (), max Cb Ce, hKrem, hCe.trans_le (le_max_right ..), ?_⟩
  intro ρ hρ δ hδ
  have hBasic := hBasic ρ hρ
  have hEnergy := hEnergy ρ hρ
  obtain ⟨base, large, E, hBuild⟩ := hBuild ε ⟨hε.1, hε.2.trans hBuildBound⟩ δ hδ ρ hρ
  obtain ⟨D, Emod, _, _, hOrd, hMod, hCausalMod, hRun⟩ := hBuild k rfl (hCchange Kmid hKmid)
  refine ⟨D, E, Emod, hOrd, hMod, hCausalMod, ?_⟩
  intro Ω mΩ P hP 𝓕 hRight W hW hNull
  obtain ⟨hMeas, hRoughMeas, _, hData, hCausal, hPathMeas, hE, hFull, hPath⟩ := hOrd
  have hPrep b := And.intro (hData b).1 (And.intro (hData b).2.1 (hData b).2.2.1)
  have hClose := And.intro (Eq.refl D.base.plan) (And.intro (Eq.refl D.base.continuation)
    (And.intro hCausal (And.intro hPathMeas (And.intro hE (And.intro @hFull hPath)))))
  have hEnd : RestartEndpointAt k.γ₁ P 𝓕 W D.base :=
    RestartEndpointAt_of_closeAndSelect_internal P 𝓕 W hW D.base.plan D.base.continuation
      hMeas hRoughMeas hPrep D.base E hClose
  have hRemainder : remainderAt_candidate χ ρ Krem P 𝓕 W D.base := by
    intro σ hσ hFinite b hb
    have hSection (q : RestartState S ϰ a ε δ γ₀) :
        ∀ᵐ p ∂(P.map (testedWienerPath W)), (q, p) ∈ E :=
      (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
        (hE.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW q)
    have hStopped := hW.ae_ordinaryRestart_mem_of_ae_ae hσ hFinite hb hE
      (Eventually.of_forall hSection)
    filter_upwards [hStopped] with x hx
    let i := restartInput W σ b x
    let τ := D.base.duration i
    let w := shiftNoise W σ x
    have hRegular : RegularNoisePath w :=
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
    obtain ⟨hτ, hτCap, hLifetime, hCertified, hLinear, hClosed, _, _⟩ := hPath (b x) w hRegular hx
    have hPrepared := (hData (b x)).1.1
    obtain ⟨hInitial, hLoss, hSplit, hHiggs, _⟩ := (hData (b x)).2.1
    have ht : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    have htCap := NNReal.coe_le_coe.mpr hτCap
    obtain ⟨hκ, hκHalf, _⟩ := hPrepared.exponents_internal
    have hWeight : roughDataWeightOf ϰ ≤ 1 := by
      change 2 * kappaOf ϰ ≤ 1
      linarith only [hκHalf]
    have hLossτ := ((lossFactor_mono_time S hC₀ hWeight _ htCap).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htCap
        (show 0 ≤ deltaLossOf ϰ from pow_nonneg hϰ.1.le _)))
    have hHiggsτ := ((max_le_max le_rfl
      (covHolderNorm_le_of_horizon_le (higgsAct S) htCap (D.base.plan (b x)).B
        (D.base.plan (b x)).Hrough)).trans hHiggs).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le ht htCap
        (inv_nonneg.mpr hγ₀pos.le)))
    obtain ⟨u, huClosed, huRem⟩ := hRem ε ⟨hε.1, hε.2.trans hRemBound⟩ δ hδ.1 ρ hρ
      (b x).property hτ hτCap hPrepared (hInitial.mono_horizon ht htCap) hLossτ hSplit hHiggsτ
      hLinear hCertified
    refine ⟨hτ, hτCap, hLifetime, hCertified, hClosed, fun β hβ hβ' t ht' => ?_⟩
    obtain ⟨_, _, hU, hZ, hState⟩ := closedRestart_eqOn_internal_thm S
      (u := D.base.path i) hκ hκHalf hτ hτCap hPrepared hClosed huClosed t ht'
    change RemainderAtSplit S ϰ ε δ γ₀ (Krem β) τ β
      ((D.base.path i).state t) ((D.base.path i).U t) ((D.base.path i).Z t)
    rw [hState, hU, hZ]
    exact huRem β hβ hβ' t ht'
  refine ⟨⟨?_, hEnd, hRemainder, ?_, ?_⟩, ?_⟩
  · intro σ hσ hFinite b hb
    have hCap (x : Ω) := ordinaryRestart_preparedCap_range_internal
      ⟨hε.1, hε.2.trans hTailBound⟩ (b x) (hData (b x)).1.1
    apply hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull σ hσ hFinite b hb hCap
      (D.base.plan ∘ b) (D.base.continuation ∘ b) (fun x => (hData (b x)).1)
    let : MeasurableSpace Ω := hσ.measurableSpace
    have hProd {X : Type} [MeasurableSpace X] : Measurable (fun q : Ω × X => (b q.1, q.2)) :=
      (hb.comp measurable_fst).prodMk measurable_snd
    exact ⟨fun φ => ⟨(hMeas.1 φ).1.comp hb, (hMeas.1 φ).2.comp hb⟩,
      fun F hF => (hMeas.2.1 F hF).comp hProd, hMeas.2.2.1.comp hProd,
      hMeas.2.2.2.1.comp hProd, hMeas.2.2.2.2.1.comp hProd,
      fun F hF => (hMeas.2.2.2.2.2.1 F hF).comp hProd, hMeas.2.2.2.2.2.2.comp hProd⟩
  · intro _ σ hσ hFinite b hb
    obtain ⟨hπ, hNext, hEndpoint⟩ := hEnd hγ₁ σ hσ hFinite b hb
    have hπFinite : ∀ᵐ x ∂P, restartEnd D.base W σ b x ≠ ⊤ := hFinite.mono fun _ hx =>
      WithTop.add_ne_top.mpr ⟨hx, WithTop.coe_ne_top⟩
    filter_upwards [hEndpoint, hRemainder σ hσ hFinite b hb,
      hRemainder _ hπ hπFinite _ hNext] with x hx hFirst hSecond
    let p := adjacentSlabs W σ b D.base x
    have hPrep₁ := hPrep p.first.1
    have hPrep₂ := hPrep p.second.1
    obtain ⟨hτ, hτCap, _, _, hClosed₁, hRem₁⟩ := hFirst
    obtain ⟨ht, htCap, _, _, hClosed₂, _⟩ := hSecond
    have hz : p.second.1.val.1 = (D.base.path p.first).state (D.base.duration p.first) := hx.1
    have hBasic := hBasic δ hδ (b₁ := p.first.1) (b₂ := p.second.1) hτ hτCap
      hPrep₁.1 hPrep₂.1 hPrep₁.2.1 hPrep₂.2.1 hPrep₁.2.2 hPrep₂.2.2 hClosed₁ hz
      (hRem₁ _ le_rfl hβRoom)
    have hRemAt (β : ℝ) (hβ : 2 * deltaLossOf ϰ ≤ β) (hβ' : β < 1 - lambdaOf ϰ) :
        RemainderAtSplit S ϰ ε δ γ₀ (Krem β) (D.base.duration p.first) β p.second.1.val.1
          ((D.base.path p.first).U (D.base.duration p.first))
          ((D.base.path p.first).Z (D.base.duration p.first)) := by
      rw [hz]
      exact hRem₁ β hβ hβ' _ ⟨NNReal.coe_pos.mpr hτ, le_rfl⟩
    have hStep := hEnergy δ hδ (z₂ := p.second.1.val.1) (L := p.second.1.val.2)
      p.second.1.property hτ ht htCap hPrep₂.1 hPrep₂.2.1 hPrep₂.2.2 hClosed₂ hBasic hRemAt
    refine ⟨hPrep₁.2.1, hPrep₂.2.1, ?_, ?_⟩
    · obtain ⟨hCurv, hL2, hDiss, hTime, hScale, hConn, hHiggs, hRemConn, hRemHiggs⟩ := hBasic
      have hLe := le_max_left Cb Ce
      exact ⟨fun s hs => (hCurv s hs).trans hLe,
        fun s hs => (hL2 s hs).trans (mul_le_mul_of_nonneg_right hLe (by positivity)),
        hDiss.trans (mul_le_mul_of_nonneg_right hLe (le_min (by positivity) ENNReal.toReal_nonneg)),
        hTime.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hLe) le_rfl),
        hScale.trans (mul_le_mul_of_nonneg_right hLe (by positivity)),
        hConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hRemConn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity))),
        hRemHiggs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLe (by positivity)))⟩
    · exact stepEnergyBounds_mono_error (D.base.duration p.second).coe_nonneg
        (le_max_right ..) hStep
  · exact hChange δ hδ ρ hρ D.base.plan D.base.continuation hMeas hRoughMeas hPrep
      D.base E hClose P 𝓕 W hW hNull Kmid hKmid
  · intro L₀ hL₀ z hz hA hH
    obtain ⟨R, hR⟩ := hRun P 𝓕 W hW hNull L₀ hL₀ z hz hA hH
    exact ⟨R, hR, trivial⟩

end YangMillsGlobal.Modified
