/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Main.IsSYMHLimitOn
public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernel
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.TraceTransfer
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.LocalAssemblyAdapters
import YangMillsGlobal.LocalTheory.LocalAssemblyDetBlockFinite
import YangMillsGlobal.LocalTheory.LocalAssemblyNegHolder
import YangMillsGlobal.LocalTheory.LocalAssemblyRemainders
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.LocalCutoffRecovery
import YangMillsGlobal.LocalTheory.LocalLimitTransfer
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.YMFlow.Bracket

/-! # Conditional assembly of covariant local well-posedness

The enhancement event supplies the size and Cauchy estimates for the guarded cutoff fixed
points. The regularized solutions recovered from those fixed points give the canonical family
for the limit, with both initial traces in the closed negative Hölder space.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

open CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

private theorem localAssembly_measurable_event_inter
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (hE : MeasurableSet E) {good : Ω → Prop} (hGood : ∀ᵐ ω ∂P, good ω) :
    ∃ E' : Set Ω, E' ⊆ E ∧ MeasurableSet E' ∧ P E' = P E ∧ ∀ ω ∈ E', good ω := by
  classical
  obtain ⟨N, hCover, hN, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
  refine ⟨E \ N, sdiff_subset, hE.diff hN, measure_sdiff_null' ?_, ?_⟩
  · exact measure_mono_null inter_subset_right hNull
  · exact fun ω hω => not_not.mp fun hBad => hω.2 (hCover hBad)

private theorem localAssembly_exists_connectionBase (S : YMHSetting n 𝔤 V)
    {T κ : ℝ} {A₀ : TestDual Conn} {H₀ : TestDual V}
    {B C : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V}
    (hκ : 0 < κ) (hB : IsYMFlowFrom S κ T A₀ B)
    (hSol : IsDeterministicSystemSol S T B C H H₀) :
    ∃ a : ℝ → TestDual Conn, IsContNegHolderOn (-κ) (Icc 0 T) a ∧ a 0 = A₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (a t) (fun x => B t x + C t x) := by
  classical
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let lift (f : ℝ → Torus2 → Conn)
      (hf : ContinuousOn (Function.uncurry f) (Ioc 0 T ×ˢ univ)) :
      C(Ioc (0 : ℝ) T × Torus2, Conn) :=
    ⟨fun z => f z.1 z.2,
      hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun z => ⟨z.1.2, mem_univ _⟩)⟩
  let base := lift B (continuousOn_torus_slab_of_lift hB.2.1.1.continuousOn)
  let correction := lift C (continuousOn_torus_slab_of_lift hSol.2.1.1.continuousOn)
  let b (t : ℝ) : C(Torus2, Conn) := if ht : t ∈ Ioc 0 T then base.curry ⟨t, ht⟩ else 0
  let a (t : ℝ) : C(Torus2, Conn) :=
    if ht : t ∈ Ioc 0 T then (base + correction).curry ⟨t, ht⟩ else 0
  have hb t (ht : t ∈ Ioc 0 T) : ⇑(b t) = B t := by
    simp only [b, dite_eq_left ht]
    rfl
  have ha t (ht : t ∈ Ioc 0 T) : ⇑(a t) = fun x => B t x + C t x := by
    simp only [a, dite_eq_left ht]
    rfl
  have haCont : ContinuousOn a (Ioc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (base + correction).curry.continuous.congr fun t => ?_
    simp only [domRestrict_apply, a, dite_eq_left t.2]
  let ε (t : ℝ) := (⨆ x : Torus2, ‖C t x‖ₑ).toReal
  have hε : Tendsto ε (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [ε, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hSol.2.2.2.1
  have hEnv : ∀ᶠ t in 𝓝[Ioc 0 T] (0 : ℝ), ∀ x, ‖a t x - b t x‖ ≤ ε t := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hFinite : (⨆ x : Torus2, ‖C t x‖ₑ) ≠ ⊤ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (iSup_le fun x => ?_) (ENNReal.ofReal_lt_top
        (r := ‖correction.curry ⟨t, ht⟩‖))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        ((correction.curry ⟨t, ht⟩).norm_coe_le_norm x)
    intro x
    rw [congrFun (ha t ht), congrFun (hb t ht), add_sub_cancel_left, ← toReal_enorm]
    exact ENNReal.toReal_mono hFinite (le_iSup (fun x : Torus2 => ‖C t x‖ₑ) x)
  obtain ⟨w, hw, hw₀, hRep⟩ := hB.2.2
  obtain ⟨z, hz, hz₀, hRepZ⟩ :=
    RoughDeTurckResearch.exists_isContNegHolderOn_of_eventually_norm_sub_le
      (neg_lt_zero.mpr hκ) hB.1.le hw (fun t ht => (hb t ht).symm ▸ hRep t ht)
      haCont hEnv hε
  exact ⟨z, hz, hz₀.trans hw₀, fun t ht => ha t ht ▸ hRepZ t ht⟩

private theorem localAssembly_represented_sum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : TestDual F}
    {f g : C(Torus2, F)} (h : C(Torus2, F))
    (hf : IsRepresentedBy a f) (hg : IsRepresentedBy b g) :
    IsRepresentedBy (a + b + torusContinuousTestDual h) (fun x => f x + g x + h x) := by
  rw [hf.testDual_eq (isRepresentedBy_torusContinuousTestDual f),
    hg.testDual_eq (isRepresentedBy_torusContinuousTestDual g), ← map_add, ← map_add]
  exact isRepresentedBy_torusContinuousTestDual (f + g + h)

private theorem localAssembly_tendstoNegHolderUniformlyOn_mono {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} {I J : Set ℝ} {l : Filter ι}
    {f : ι → ℝ → TestDual F} {g : ℝ → TestDual F} (hIJ : I ⊆ J)
    (h : TendstoNegHolderUniformlyOn α J f g l) :
    TendstoNegHolderUniformlyOn α I f g l := by
  unfold TendstoNegHolderUniformlyOn at h ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun _ => iSup₂_le fun t ht =>
      le_iSup_of_le t (le_iSup_of_le (hIJ ht) le_rfl)

/-- Internal (#105; conditional on the #106 Job 16 event `hEvent`). The cutoff enhancement event
suffices for the local well-posedness assembly. Not the source theorem; see
`covariant_local_wellposedness_internal`. -/
theorem covariant_local_wellposedness_of_enhancementEvent (S : YMHSetting n 𝔤 V)
    (hEvent : ∀ χ : ℝ → ℝ, χ ∈ dyadicCutoffClass →
      ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
          ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
            I.Admissible C₀ ϰ T₀ →
            let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
            ∃ E₀ E : Set Ω,
              MeasurableSet E₀ ∧ I.P E₀ = 1 ∧
              MeasurableSet E ∧ E ⊆ E₀ ∧
              ENNReal.ofReal (1 - c⁻¹ * Real.exp (-c * I.T ^ (-c))) ≤ I.P E ∧
              (∀ ω ∈ E₀, U ω < ⊤ ∧ I.LinearFacts ϰ ω ∧ SoftLimit I ϰ ω ∧
                Tendsto (fun mm : ℕ × ℕ =>
                  enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2))
                  atTop (𝓝 0)) ∧
              (∀ ω ∈ E, U ω ≤ ENNReal.ofReal (I.T ^ (-lambda1Of ϰ)))) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∃ c₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c : ℝ, 0 < c ∧
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (𝓕 : Filtration ℝ≥0 mΩ) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
          IsCylindricalWiener 𝓕 P W →
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
            {B : ℝ → Torus2 → OneFormVal 𝔤} {ρ : ℝ → ℝ},
            0 < T → T ≤ c₀ → ρ ∈ mollifierClass →
            InitialClass S (kappaOf ϰ) T A₀ H₀ →
            IsInitialClassFlow S (kappaOf ϰ) T A₀ B →
            let κ := kappaOf ϰ
            ENNReal.ofReal (T ^ (deltaLossOf ϰ)) * lossFactor S C₀ ϰ T B ≤ 1 →
            ENNReal.ofReal T * (covHolderNorm (higgsAct S) κ (-κ) T B H₀) ^ γ₀ ≤ 1 →
            ∃ E : Set Ω, MeasurableSet E ∧
              ENNReal.ofReal (1 - c⁻¹ * Real.exp (-c * T ^ (-c))) ≤ P E ∧
              ∀ ω ∈ E, ∃ (A : ℝ → TestDual (OneFormVal 𝔤)) (H : ℝ → TestDual V),
                IsContNegHolderOn (-κ) (Icc 0 T) A ∧ A 0 = A₀ ∧
                IsContNegHolderOn (-κ) (Icc 0 T) H ∧ H 0 = H₀ ∧
                IsSYMHLimitOn S κ ρ T A₀ H₀ (W ω) A H := by
  classical
  obtain ⟨χ, hχ⟩ := dyadicCutoffClass_nonempty
  filter_upwards [hEvent χ hχ, localPropMain S,
    exists_deterministicSystemSol_with_strong_trace_of_local_data S,
    isDeterministicBackground_of_local_loss_smallness S, localAssembly_detBlockSize_lt_top S,
    isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S] with C₀
    hEvent hMain hStrong hBackground hDet hRecovery
  filter_upwards [hMain, hStrong, hDet] with γ₀ hMain hStrong hDet
  filter_upwards [hEvent, hMain, hStrong, hBackground, hDet, hRecovery,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)] with ϰ
    hEvent hMain hStrong hBackground hDet hRecovery hϰ
  obtain ⟨Te, hTe, c, hc, hEvent⟩ := hEvent
  obtain ⟨Tm, hTm, K, _, hMain⟩ := hMain χ hχ
  obtain ⟨Ts, hTs, hStrong⟩ := hStrong
  obtain ⟨Td, hTd, hDet⟩ := hDet χ hχ
  refine ⟨min (min Te Tm) (min Ts Td),
    ⟨lt_min (lt_min hTe.1 hTm.1) (lt_min hTs.1 hTd.1),
      (min_le_left _ _).trans ((min_le_left _ _).trans hTe.2)⟩, c, hc, ?_⟩
  intro Ω mΩ P hProb 𝓕 W hW T A₀ H₀ B ρ hT hTmin hρ hInitial hB κ hLoss hHiggsSize
  obtain ⟨hTLeft, hTRight⟩ := le_min_iff.mp hTmin
  obtain ⟨hTEvent, hTMain⟩ := le_min_iff.mp hTLeft
  obtain ⟨hTStrong, hTDet⟩ := le_min_iff.mp hTRight
  have hShort := hTEvent.trans hTe.2
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκHalf : κ < 1 / 2 := by
    have hκle : κ ≤ ϰ :=
      pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
    exact hκle.trans_lt (hϰ.2.trans (by norm_num))
  have hκOne : κ < 1 := hκHalf.trans (by norm_num)
  obtain ⟨hBg, hLossBound⟩ := hBackground hT hB hLoss
  obtain ⟨hSplit, hData, ⟨C, H, hSol, hNC, hNH, hHTrace⟩, v, hv⟩ :=
    hStrong hT hTStrong hInitial hB hLoss hHiggsSize
  have hFlow := hB.1.2.1
  obtain ⟨q, hq⟩ := (YangMillsGlobal.existsUnique_isCovHeatKernelCurv S hT hFlow).1
  obtain ⟨p, hp⟩ := (YangMillsGlobal.existsUnique_isCovHeatKernel S hT hFlow).1
  obtain ⟨p', hp'⟩ := (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction
    (oneFormAct S.bracket) (oneFormAct_skew S.bracket S.inner_bracket_left) hFlow.1).1
  have hDetFinite := hDet hT hTDet hB.1 hLossBound hq hp hSplit
    ((le_max_right _ _).trans hData) hSol hNC hNH hv
  let I : Inputs S χ Ω :=
    ⟨P, 𝓕, W, T, A₀, B, q, p', p, ρ⟩
  have hI : I.Admissible C₀ ϰ Te :=
    ⟨hProb, hW, ⟨hT, hTEvent⟩, hρ, hB, hLossBound, hq, hp', hp⟩
  obtain ⟨E₀, E, _, _, hE, hEE₀, hMass, hOnE₀, hSize⟩ := hEvent I hI
  have hLinearEq := ae_cutoffLinearSum_classical_internal S hW hκ hκOne hB hq hp hχ hρ hT hShort
  have hLinearLim :=
    ae_cutoffLinearSum_closed_negHolderLimit S hW hκ hκOne hT hShort hB hq hp hχ hρ
  obtain ⟨E', hE'E, hE', hMass', hLinear⟩ :=
    localAssembly_measurable_event_inter hE (hLinearEq.and hLinearLim)
  refine ⟨E', hE', hMass' ▸ hMass, ?_⟩
  obtain ⟨aBase, hABase, hABaseZero, hABaseRep⟩ :=
    localAssembly_exists_connectionBase S hκ hB.1 hSol
  obtain ⟨hBase, hHBase, hHBaseZero, hHBaseRep⟩ := hHTrace
  intro ω hω
  have hωE := hE'E hω
  obtain ⟨hFiniteSize, _, _, hCauchy⟩ := hOnE₀ ω (hEE₀ hωE)
  obtain ⟨_, _, hFixed⟩ :=
    hMain (W ω) hρ hT hTMain hB.1 hLossBound hq hp' hp hSplit hData (hSize ω hωE) hCauchy
  obtain ⟨f, fLim, hFixed, hx, hh, hy, hz, hRem,
      qc, qh, qm, hqc, hqh, hqm, _, hRemLim⟩ := hFixed C H hSol hNC hNH v hv
  let D := I.D ϰ ω
  have hQuad m :
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticConn ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticHiggsCurrent ∧
      VanishesEarly T (1 / 16) (D m).ansatz.quadraticMixed :=
    (cutoffEnhancedAnsatz_vanishesEarly S B T hχ ρ q p (W ω) m).2.2
  have hBoundFinite {a : ℝ≥0∞}
      (ha : a ≤ ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) :
      a < ⊤ :=
    ha.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  obtain ⟨RA, RH, RALim, RHLim, hRZero, hRSum, hRA, hRH⟩ :=
    localAssembly_exists_closedRemainders S D f fLim qc qh qm hT hShort hϰ
      (fun m => (hFixed m).1) hQuad (fun m => hBoundFinite (hRem m).2) (hBoundFinite hRemLim)
      hqc hqh hqm hx hh hy hz
  obtain ⟨hLinearEq, aLin, hLin, aLinLim, hLinLim, hLinZero, hLinRep,
    hALinLim, hALinZero, hHLinLim, hHLinZero, hALin, hHLin⟩ := hLinear ω hω
  choose ξ ζ hξ hζ hLA hLH hEarly hJet using hLinearEq
  have hRecover (m : ℕ) := hRecovery (m := m) (p' := p') (W ω) (f m) (RA m) (RH m)
    hT hShort hχ hρ hB hBg hLossBound hq hp' hp hSol hNC hNH
    ⟨hBase, hHBase, hHBaseZero, hHBaseRep⟩ hv
    ((le_iSup (fun m => enhancedDataSize S B ϰ T (D m)) m).trans_lt hFiniteSize)
    hDetFinite ENNReal.ofReal_lt_top (hFixed m).1 (hFixed m).2.1 (hFixed m).2.2
    (hLA m) (hLH m) (hEarly m) (hJet m) (fun x ht => (hRZero x ht).1 m) (fun z hz => by
      have hlf (a : Conn) : (yInl a : Y).fst = a := rfl
      have hrf (b : V) : (yInr b : Y).fst = 0 := rfl
      have hls (a : Conn) : (yInl a : Y).snd = 0 := rfl
      have hrs (b : V) : (yInr b : Y).snd = b := rfl
      simpa only [D, I, Inputs.D, localRemY, WithLp.add_fst, WithLp.add_snd, hlf, hrf, hls, hrs,
        add_zero, zero_add, Pi.add_apply] using hRSum z hz m)
  choose Aε Hε hSolCut hDecomp using hRecover
  obtain ⟨a, A, _, hA, hAZero, ha, haLim⟩ :=
    localAssembly_negHolder aBase aLinLim aLin RA RALim hκ hT hABase hALinLim hALinZero
      (fun m => ⟨(hLinZero m).1, (hLinZero m).2.1⟩) hALin
      (fun x ht => ⟨fun m => ((hRZero x ht).1 m).1, (hRZero x ht).2.1⟩) hRA
  obtain ⟨b, Hlim, _, hH, hHZero, hb, hbLim⟩ :=
    localAssembly_negHolder hBase hLinLim hLin RH RHLim hκ hT hHBase hHLinLim hHLinZero
      (fun m => (hLinZero m).2.2) hHLin
      (fun x ht => ⟨fun m => ((hRZero x ht).1 m).2, (hRZero x ht).2.2⟩) hRH
  have hRep (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IsRepresentedBy (a m t) (Aε m t) ∧ IsRepresentedBy (b m t) (Hε m t) := by
    have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hAε : Aε m t = fun x =>
        B t x + C t x + (cutoffLinearSum T χ ρ q p (W ω) m t x).fst + RA m (⟨t, ht'⟩, x) :=
      funext fun x => (hDecomp m t ht x).1
    have hHε : Hε m t = fun x =>
        H t x + (cutoffLinearSum T χ ρ q p (W ω) m t x).snd + RH m (⟨t, ht'⟩, x) :=
      funext fun x => (hDecomp m t ht x).2
    rw [ha m t ht', hb m t ht', hAε, hHε]
    have hContB := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hFlow.1 ht).continuous
    have hContC := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hSol.2.1.1 ht).continuous
    have hContH := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hSol.2.2.1.1 ht).continuous
    let L := cutoffLinearSum T χ ρ q p (W ω) m
    have hContLA := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun s x => (L s x).fst) (hLA m).1 ht).continuous
    have hContLH := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := fun s x => (L s x).snd) (hLH m).1 ht).continuous
    exact ⟨localAssembly_represented_sum (f := ⟨_, hContB.add hContC⟩) (g := ⟨_, hContLA⟩)
        ((RA m).curry ⟨t, ht'⟩) (hABaseRep t ht) (hLinRep m t ht).1,
      localAssembly_represented_sum (f := ⟨_, hContH⟩) (g := ⟨_, hContLH⟩)
        ((RH m).curry ⟨t, ht'⟩) (hHBaseRep t ht) (hLinRep m t ht).2⟩
  refine ⟨A, Hlim, hA, hAZero.trans hABaseZero, hH, hHZero.trans hHBaseZero,
    isSYMHLimitOn_of_canonicalFamily S ξ Aε ζ Hε a b hκ hκHalf hρ hB hq hp
      ?_ ?_ hRep (localAssembly_tendstoNegHolderUniformlyOn_mono Ioc_subset_Icc_self haLim)
      (localAssembly_tendstoNegHolderUniformlyOn_mono Ioc_subset_Icc_self hbLim)⟩
  · intro m
    simpa only [zpow_neg, zpow_natCast] using And.intro (hξ m) (hζ m)
  · intro m
    simpa only [zpow_neg, zpow_natCast] using hSolCut m

end YangMillsGlobal.Proofs

end
