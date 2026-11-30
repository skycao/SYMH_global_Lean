/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Global.ModifiedIteration

import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Frozen.Section8.LocalPropMain
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.OrdinaryRemainder
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.LocalAssemblyRemainders
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.LocalCutoffRecovery
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Spatial sup bounds for the modified iteration's positive-time remainders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#98; TeX L9228–9232, L15451–15454, L15513–15516). On one almost-sure event
per step, both ordinary residuals have continuous representatives at every positive slice
through the selected endpoint. Their spatial sup norms share a mollifier-uniform bound. -/
@[expose] def interiorRemainderGoal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
  ∀ᶠ γ₁ : ℝ in 𝓝[>] 4, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
  ∃ c₄max cᵣmax : ℝ, 0 < c₄max ∧ 0 < cᵣmax ∧
  ∀ c₄ ∈ Ioc 0 c₄max, ∀ cᵣ ∈ Ioc 0 cᵣmax, ∀ Krough > (0 : ℝ),
  ∃ KmidMin > (0 : ℝ), ∀ Kmid ≥ KmidMin,
  ∃ ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∀ ε ∈ Ioc 0 ε₀,
  ∃ CchangeMin > (0 : ℝ), ∀ Cchange ≥ CchangeMin,
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  ∃ Crem > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ ρ ∈ mollifierClass, ∀ δ ∈ Ioc 0 δ₀,
  ∀ (D : ModifiedData S ϰ a ε δ γ₀) (E : Set (Input S ϰ a ε δ γ₀)),
    OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
    ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual Noise),
      IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
      ∀ (L₀ : ℝ), 1 ≤ L₀ → ∀ (z : Split 𝔤 V) (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
        z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
        ∀ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
          IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R →
          ∀ m : ℕ, ∀ᵐ x ∂P,
            let u := D.base.path (R.runInput W m x)
            let τ := R.τNN D W (m + 1) x
            let bound := Crem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)
            ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
              ∃ (A : C(Torus2, Conn)) (H : C(Torus2, V)),
                IsRepresentedBy ((u.state t).Aminus - u.U t) A ∧
                IsRepresentedBy ((u.state t).Hminus - u.Z t) H ∧ ‖A‖ ≤ bound ∧ ‖H‖ ≤ bound

/-- Internal (#98). Extract the cutoff equations and the first spatial jet used in recovery. -/
private theorem interiorRemainder_cutoffLinear (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    (hT : 0 < T) (hFacts : PathwiseLinearFacts S ϰ T χ ρ d w) (m : ℕ) :
    let e := ((2 : ℝ) ^ m)⁻¹
    let L := cutoffLinearSum T χ ρ d.q d.p w m
    ∃ (ξ : ℝ → Torus2 → Conn) (ζ : ℝ → Torus2 → V),
      IsNoiseApprox ρ e T d.q (fun t => noiseConn (w t)) ξ ∧
      IsNoiseApprox ρ e T d.p (fun t => noiseHiggs (w t)) ζ ∧
      IsClassicalSolOn (fun t l x => covLapCurv S S.bracket (d.B t) l x + ξ t x)
        (Ioc 0 T) (fun t x => (L t x).fst) ∧
      IsClassicalSolOn (fun t l x => covLap (higgsAct S) (d.B t) l x + ζ t x)
        (Ioc 0 T) (fun t x => (L t x).snd) ∧
      (∃ δ > 0, ∀ t ∈ Ioc 0 T, t < δ → L t = 0) ∧
      ContinuousOn (fun p : ℝ × Torus2 => (L p.1 p.2, fun j => torusPartial j (L p.1) p.2))
        (Icc (e ^ 2) T ×ˢ univ) := by
  intro e L
  obtain ⟨ξ, ζ, hξ, hζ, _, _, _, _, _, _, hLA, hLH, hSmooth, hEarly, _⟩ := hFacts m
  have he : 0 < e := by dsimp [e]; positivity
  have hLift : CutoffEnhancement.LiftSmooth T L := by
    rw [show L = linSum T (m + 1) (dataAt S ϰ T χ ρ d w m).ansatz.linear from
      (localAssembly_cappedLinear_eq S d.B ϰ T χ ρ d.q d.p' d.p w m).symm]
    unfold linSum CutoffEnhancement.LiftSmooth
    exact ContDiffOn.sum fun j _ => (hSmooth j).1
  refine ⟨ξ, ζ, hξ, hζ, hLA, hLH, ⟨e ^ 2, sq_pos_of_pos he, ?_⟩, ?_⟩
  · exact fun t ht hlt => hEarly t ⟨ht.1.le, hlt.le⟩
  let b := min (e ^ 2) T / 2
  have hb : 0 < b := half_pos (lt_min (sq_pos_of_pos he) hT)
  have hb₁ := (half_lt_self (lt_min (sq_pos_of_pos he) hT)).le
  have hbT : b < T := (half_lt_self (lt_min (sq_pos_of_pos he) hT)).trans_le (min_le_right _ _)
  have hLift' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => L p.1 (torusProj p.2))
      (Icc b T ×ˢ univ) := hLift.mono fun _ hp => ⟨⟨hb.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  apply ContinuousOn.mono _
    (prod_mono (Icc_subset_Icc_left (hb₁.trans (min_le_left _ _))) Subset.rfl)
  apply continuousOn_torus_slab_of_lift
  refine hLift'.continuousOn.prodMk (continuousOn_pi.2 fun j => ?_)
  exact (contDiffOn_torusPartial_lift (f := L) hbT (m := 0) (hLift'.of_le (by simp)) j).continuousOn

/-- Internal (#98). A uniform pointwise bound on the cutoff remainders bounds every limit slice. -/
private theorem interiorRemainder_curry_norm_le {E : Type*} [NormedAddCommGroup E]
    {T M : ℝ} {R : ℕ → C(Icc (0 : ℝ) T × Torus2, E)} {F : C(Icc (0 : ℝ) T × Torus2, E)}
    (hLim : Tendsto R atTop (𝓝 F)) (hM : 0 ≤ M)
    (t : Icc (0 : ℝ) T) (hR : ∀ m y, ‖R m (t, y)‖ ≤ M) :
    ‖F.curry t‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).2
  intro y
  exact le_of_tendsto' ((continuous_norm.comp (continuous_eval_const (t, y))).tendsto F |>.comp
    hLim) (fun m => hR m y)

/-- Internal (#98). Evaluate a slab supremum at a positive slice and spatial point. -/
private theorem interiorRemainder_enorm_le {E : Type*} [NormedAddCommGroup E]
    {T t : ℝ} {M : ℝ≥0∞} {f : ℝ → Torus2 → E}
    (ht : t ∈ Ioc 0 T) (y : Torus2)
    (h : (⨆ s ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖f s x‖ₑ) ≤ M) :
    ‖f t y‖ₑ ≤ M :=
  (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun x => ‖f t x‖ₑ) y))).trans h

/-- Internal (#98; TeX L9230–9232). On every positive slice through the endpoint of a
certified closed step, both residuals have continuous representatives with the stated
spatial sup norm bound. The constants are fixed before the mollifier and the slab data. -/
theorem interiorRemainder_of_closedStep (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∃ Crem > (0 : ℝ),
      ∀ {a : ℝ} {τ cap : ℝ≥0} {b : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise} {ρ : ℝ → ℝ} {u : StepPath S},
        0 < τ → τ ≤ cap → (τ : ℝ) ≤ e → ρ ∈ mollifierClass →
        IsPrepared S ϰ cap b d → PreparedSlabBounds S C₀ ϰ a γ₀ cap b d →
        PathwiseLinearFacts S ϰ τ χ ρ d w →
        certifiedAt S ϰ cap τ χ ρ d Bext w → IsClosedStep S ϰ τ χ ρ d w u →
        let bound := Crem * (τ : ℝ) ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)
        ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
          ∃ (A : C(Torus2, Conn)) (H : C(Torus2, V)),
            IsRepresentedBy ((u.state t).Aminus - u.U t) A ∧
            IsRepresentedBy ((u.state t).Hminus - u.Z t) H ∧ ‖A‖ ≤ bound ∧ ‖H‖ ≤ bound := by
  classical
  intro χ hχ
  filter_upwards [localPropMain S, localFixedPoint_deterministic_witness S,
    isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S,
    exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hMain hDet hRecover hWeights hC₀
  filter_upwards [hMain, hDet, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hMain hDet hγ₀
  filter_upwards [hMain, hDet, hRecover, hWeights,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 64 by norm_num),
    eventually_deterministicSmallness_le_of_assumptions S hγ₀] with
    ϰ hMain hDet hRecover hWeights hϰ hSmall
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκle : κ ≤ ϰ := pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
  have hκσ : κ ≤ roughDataWeightOf ϰ := by change κ ≤ 2 * κ; linarith
  have hσ : roughDataWeightOf ϰ < 1 / 2 := by change 2 * κ < 1 / 2; linarith [hϰ.2]
  obtain ⟨c, hc, Kdet, _, hSolve⟩ := hWeights (roughDataWeightOf ϰ) hκσ hσ
  obtain ⟨Ts, hTs, hSmall⟩ := hSmall c hc.1
  obtain ⟨Tm, hTm, Kloc, hKloc, hMain⟩ := hMain χ hχ
  obtain ⟨Td, hTd, _, _, hDet⟩ := hDet χ hχ
  let e := min Tm (min Td Ts)
  let actA := oneFormAct S.bracket
  let actH := higgsAct S
  refine ⟨e, lt_min hTm.1 (lt_min hTd.1 hTs.1), Kloc, hKloc, ?_⟩
  intro a τ cap b d Bext w ρ u hτ hτcap hTe hρ hPrep hSlab hFacts hCert hClosed bound
  let T : ℝ := τ
  have hT : 0 < T := NNReal.coe_pos.mpr hτ
  have hTcap : T ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hεm : T ≤ Tm := hTe.trans (min_le_left _ _)
  have hεd : T ≤ Td := hTe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : T ≤ Ts := hTe.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hShort := hεm.trans hTm.2
  have hT₁ := hShort.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
  obtain ⟨_, hLossCap, hSplit, hDataCap, _⟩ := hSlab
  have hWeight : roughDataWeightOf ϰ ≤ 1 := hσ.le.trans (by norm_num)
  have hLoss := ((lossFactor_mono_time S hC₀ hWeight _ hTcap).trans hLossCap).trans
    (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hT hTcap
      (pow_nonneg hϰ.1.le _)))
  have hγ₀pos : 0 ≤ γ₀ := (by norm_num : (0 : ℝ) ≤ 2).trans hγ₀.le
  have hData := ((max_le_max le_rfl
    (covHolderNorm_le_of_horizon_le actH hTcap d.B d.Hrough)).trans hDataCap).trans
      (ENNReal.ofReal_le_ofReal
        (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hT hTcap (inv_nonneg.mpr hγ₀pos)))
  obtain ⟨_, _, _, _, _, _, _, _, hFlowCap, _, _, _, hSolCap, hNCCap, hNHCap, hqCap, hp'Cap,
    hpCap⟩ := hPrep
  have hB := hFlowCap.mono_horizon hT hTcap
  have hSol := isDeterministicSystemSol_mono_horizon hSolCap hT hTcap
  have hNC := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNCCap
  have hNH := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNHCap
  have hq := IsCovHeatKernelCurv.mono_horizon S S.bracket hTcap hqCap
  have hp' : IsCovHeatKernel actA T d.B d.p' := IsFundamentalSolOn.mono_horizon hTcap hp'Cap
  have hp : IsCovHeatKernel actH T d.B d.p := IsFundamentalSolOn.mono_horizon hTcap hpCap
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  have hSmall' := hSmall hT hεs hLoss hData
  obtain ⟨Cw, Hw, hSolw, _, hTracew, hBoundC, hBoundH, _⟩ := hSolve hT hT₁ hBg hSplit hSmall'
  have hFin := deterministicSystem_estimate_rhs_lt_top (K := Kdet) hC₀ hT hSmall'
  have hw := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hT hT₁ hB.1 hLoss
    hSol hSolw hNC (hBoundC.trans_lt hFin.1) hNH (hBoundH.trans_lt hFin.2)
  obtain ⟨Hdist, hHdist, hHdist₀, hHdistRep⟩ := hTracew
  have hTrace : ∃ b : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) b ∧
      b 0 = d.H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (b t) (d.H t) :=
    ⟨Hdist, hHdist, hHdist₀, fun t ht => (hw t ht).2.symm ▸ hHdistRep t ht⟩
  obtain ⟨⟨hSize, hCauchy, _⟩, _⟩ := hCert
  obtain ⟨_, ⟨v, hv⟩, hFixed⟩ :=
    hMain w hρ hT hεm hB.1 hLoss hq hp' hp hSplit hData hSize hCauchy
  obtain ⟨C', H', hSol', hNC', hNH', _, hDet⟩ :=
    hDet hT hεd hB.1 hLoss hq hp hSplit hData
  have hPair := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hT hT₁ hB.1 hLoss
    hSol hSol' hNC hNC' hNH hNH'
  have hDetFinite : detBlockSize S d.B T ϰ (deterministicConnBlocks S d.B d.q χ d.C d.H)
      (deterministicHiggsBlocks S d.B d.p χ d.C d.H v) < ⊤ := by
    rw [detBlockSize_congr_Ioc S d.q d.p χ v hPair]
    exact (hDet v hv).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.mpr ⟨((le_max_left _ _).trans hData).trans_lt ENNReal.ofReal_lt_top,
        ((le_max_right _ _).trans hData).trans_lt ENNReal.ofReal_lt_top⟩))
  obtain ⟨f, fLim, hFixed, hx, hh, hy, hz, hRem, qc, qh, qm, hqc, hqh, hqm, _, hRemLim⟩ :=
    hFixed d.C d.H hSol hNC hNH v hv
  let Data := dataAt S ϰ T χ ρ d w
  have hQuad (m : ℕ) : VanishesEarly T (1 / 16) (Data m).ansatz.quadraticConn ∧
      VanishesEarly T (1 / 16) (Data m).ansatz.quadraticHiggsCurrent ∧
      VanishesEarly T (1 / 16) (Data m).ansatz.quadraticMixed :=
    (cutoffEnhancedAnsatz_vanishesEarly S d.B T hχ ρ d.q d.p w m).2.2
  obtain ⟨RA, RH, RALim, RHLim, hRZero, hRSum, hRA, hRH⟩ :=
    localAssembly_exists_closedRemainders S Data f fLim qc qh qm hT hShort hϰ
      (fun m => (hFixed m).1) hQuad
      (fun m => (hRem m).2.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
      (hRemLim.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
      hqc hqh hqm hx hh hy hz
  choose ξ ζ hξ hζ hLA hLH hEarly hJet using interiorRemainder_cutoffLinear S hT hFacts
  have hCut (m : ℕ) :=
    have hSizeFinite : enhancedDataSize S d.B ϰ T (Data m) < ⊤ :=
      ((le_iSup (fun k => enhancedDataSize S d.B ϰ T (Data k)) m).trans hSize).trans_lt
        ENNReal.ofReal_lt_top
    hRecover (m := m) (ρ := ρ) (χ := χ) (ξ := ξ m) (ζ := ζ m) (p' := d.p')
      w (f m) (RA m) (RH m) hT hShort hχ hρ hB hBg hLoss hq hp' hp hSol hNC hNH
      hTrace hv hSizeFinite hDetFinite ENNReal.ofReal_lt_top
      (hFixed m).1 (hFixed m).2.1 (hFixed m).2.2 (hLA m) (hLH m) (hEarly m) (hJet m)
      (fun x ht => (hRZero x ht).1 m) (fun q hpos => by
        have hlf (a : Conn) : (yInl a : Noise).fst = a := rfl
        have hrf (b : V) : (yInr b : Noise).fst = 0 := rfl
        have hls (a : Conn) : (yInl a : Noise).snd = 0 := rfl
        have hrs (a : V) : (yInr a : Noise).snd = a := rfl
        simpa only [Data, dataAt, localRemY, WithLp.add_fst, WithLp.add_snd, hlf, hrf, hls, hrs,
          add_zero, zero_add, Pi.add_apply] using hRSum q hpos m)
  choose Aε Hε hSolCut hDecomp using hCut
  have hRep := closedStep_remainders_of_cutoffFamily_internal S hκ hClosed hB hSol hq hp
    (by simpa only [zpow_neg, zpow_natCast] using hξ)
    (by simpa only [zpow_neg, zpow_natCast] using hζ)
    (by simpa only [zpow_neg, zpow_natCast] using hSolCut) hDecomp hRA hRH
  have hbound : 0 ≤ bound := mul_nonneg hKloc.le (Real.rpow_nonneg hT.le _)
  intro t ht
  let time : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
  refine ⟨RALim.curry time, RHLim.curry time, (hRep t ht).1, (hRep t ht).2, ?_, ?_⟩
  · apply interiorRemainder_curry_norm_le hRA hbound time
    intro m y
    have hSum := (hRSum (time, y) ht.1 m).1.tsum_eq
    have hAmplitude := interiorRemainder_enorm_le ht y (le_self_add.trans (hRem m).1)
    exact (ENNReal.ofReal_le_ofReal_iff hbound).1 (by
      rw [ofReal_norm, ← hSum]
      simpa only [Data, dataAt, Pi.add_apply, one_div, ← ENNReal.ofReal_mul hKloc.le] using
        hAmplitude)
  · apply interiorRemainder_curry_norm_le hRH hbound time
    intro m y
    have hSum := (hRSum (time, y) ht.1 m).2.tsum_eq
    have hAmplitude := interiorRemainder_enorm_le ht y (le_add_self.trans (hRem m).1)
    exact (ENNReal.ofReal_le_ofReal_iff hbound).1 (by
      rw [ofReal_norm, ← hSum]
      simpa only [Data, dataAt, Pi.add_apply, one_div, ← ENNReal.ofReal_mul hKloc.le] using
        hAmplitude)

/-- Internal (#98; TeX L9228–9232). The positive-slice remainder export on a modified run. -/
theorem interiorRemainderGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    interiorRemainderGoal.{uLaw, _, _} S := by
  classical
  unfold interiorRemainderGoal
  intro χ hχ
  filter_upwards [interiorRemainder_of_closedStep S χ hχ] with C₀ hRemainder
  filter_upwards [hRemainder] with γ₀ hRemainder
  apply Eventually.of_forall
  intro γ₁
  apply Eventually.of_forall
  intro a
  filter_upwards [hRemainder] with ϰ hRemainder
  obtain ⟨e, he, Crem, hCrem, hRemainder⟩ := hRemainder
  let ε₀ := min e (10 ^ (-10 : ℤ))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min he (by norm_num), min_le_right _ _⟩
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough _ =>
    ⟨1, zero_lt_one, fun Kmid _ => ⟨ε₀, hε₀, fun ε hε =>
      ⟨1, zero_lt_one, fun Cchange _ => ?_⟩⟩⟩⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨Crem, hCrem, 1, zero_lt_one, ?_⟩
  intro ρ hρ δ _ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW _ L₀ _ z hz _ _ R hRun m
  obtain ⟨_, _, _, hPrepare, _, _, hEm, hFull, hPath⟩ := hOrd
  have hSection (b : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ y ∂(P.map (testedWienerPath W)), (b, y) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW b)
  have hHit : ∀ᵐ x ∂P, R.runInput W m x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae (R.stop m) (clock_ne_top hRun.1 m)
      (hRun.1.2.2.2.1 m).1 hEm (Eventually.of_forall hSection)
  filter_upwards [hRun.1.2.2.2.2 m, hHit] with x hx hmem
  let i := R.runInput W m x
  let τ := R.τNN D W (m + 1) x
  let cap := stateCap S ϰ a ε δ γ₀ i.1
  let w := shiftNoise W (R.t m) x
  obtain ⟨hτ, hτcap, _, hCert, hClosed, _⟩ := hx
  have hw : RegularNoisePath w :=
    ⟨hW.isDistribution_shiftNoise (R.t m) x, hW.continuous_shiftNoise (R.t m) x⟩
  obtain ⟨_, _, _, _, hFacts, _, _, _⟩ := hPath i.1 w hw hmem
  obtain ⟨hPrep, hSlab, _, _, _⟩ := hPrepare i.1
  have hCap : (cap : ℝ) ≤ ε := by
    dsimp only [cap, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hτe : (τ : ℝ) ≤ e :=
    ((NNReal.coe_le_coe.mpr hτcap).trans hCap).trans (hε.2.trans (min_le_left _ _))
  exact hRemainder hτ hτcap hτe hρ hPrep.1 hSlab hFacts hCert hClosed

end YangMillsGlobal.Modified
