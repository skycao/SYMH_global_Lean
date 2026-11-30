/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section11.CertifiedAt
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.IsClosedStep
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.PreparedSlabBounds
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section11.StepPath
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
public import YangMillsGlobal.Global.InitialClassHorizon
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
public import YangMillsGlobal.Heat.RoughPropagation

import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.OrdinaryRestartContinuation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-slab gauge connection perturbation (#104)

The packet below extracts the actual positive-time connection splitting from a closed step and
cap preparation. It also bounds the certified linear trace on the selected short horizon.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem linearLimit_conn_eq_internal {S : YMHSetting n 𝔤 V} {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    {U U' : ℝ → TestDual (OneFormVal 𝔤)} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    U s = U' s := by
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  obtain ⟨_, _, _, _, A, _, hRep, hALimit, _⟩ := h
  obtain ⟨_, _, _, _, A', _, hRep', hA'Limit, _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique
    (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hALimit φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA'Limit φ).congr
      fun j => ?_)
  have heq := ((hRep j).2.2.2.2 s hs).1.testDual_eq ((hRep' j).2.2.2.2 s hs).1
  exact congrArg (fun f : TestDual (OneFormVal 𝔤) => f φ) heq.symm

private theorem linearLimit_higgs_eq_internal {S : YMHSetting n 𝔤 V} {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    {U U' : ℝ → TestDual (OneFormVal 𝔤)} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    Z s = Z' s := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨_, _, _, _, _, H, hRep, _, hHLimit⟩ := h
  obtain ⟨_, _, _, _, _, H', hRep', _, hH'Limit⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique
    (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hHLimit φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hH'Limit φ).congr
      fun j => ?_)
  have heq := ((hRep j).2.2.2.2 s hs).2.testDual_eq ((hRep' j).2.2.2.2 s hs).2
  exact congrArg (fun f : TestDual V => f φ) heq.symm

/-! The hypotheses are the exact pathwise fields carried by `RunStepData`, supplied as
projections so this module does not import the modified map construction and create a cycle. -/

/-- The certified connection heat-jet bound has a single constant for all
selected slabs and positive slice times. -/
private theorem exists_firstSlabPerturbation_and_linearJet_uniform_internal
    {S : YMHSetting n 𝔤 V} :
    ∃ Cjet : ℝ, 0 < Cjet ∧
    ∀ (C₀ ϰ : ℝ) (cap τ : ℝ≥0) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (z : Split 𝔤 V) (Bext : ℝ → Torus2 → OneFormVal 𝔤)
    (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (u : StepPath S)
    (fullA : ℝ → TestDual (OneFormVal 𝔤)) {t : ℝ},
    certifiedAt S ϰ cap τ χ ρ d Bext w →
    IsClosedStep S ϰ (τ : ℝ) χ ρ d w u →
    IsCapPreparation S C₀ ϰ cap z d Bext →
    (τ : ℝ) ≤ (cap : ℝ) → EqOn u.U fullA (Icc 0 (τ : ℝ)) →
    0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 →
    (cap : ℝ) ≤ 1 → 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ →
    t ∈ Ioc 0 (τ : ℝ) →
    ∃ Bslice Cslice : C(Torus2, OneFormVal 𝔤),
      (∀ x, Bslice x = d.B t x) ∧ (∀ x, Cslice x = d.C t x) ∧
      u.A t - torusContinuousTestDual Bslice =
        u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) ∧
    Bext t = d.B t ∧
    u.U t = fullA t ∧
    covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
      (fun s => Bext (t + s)) (u.Z t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) ∧
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
        (fun s => Bext (t + s)) (u.U t) ≤
        ENNReal.ofReal (Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
          (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2)) := by
  obtain ⟨Cjet, hCjet, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨Cjet, hCjet, ?_⟩
  intro C₀ ϰ cap τ χ ρ d z Bext w u fullA t hCert hClosed hCap hTauCap hFullA hκ hκ' hCapOne hC₀ ht
  classical
  obtain ⟨_, ⟨Ucert, Zcert, hLinCert, hCertBound⟩⟩ := hCert
  obtain ⟨_, _, _, _, _, _, hLinClosed, hSplits⟩ := hClosed
  obtain ⟨hAplus, _, hARep, _⟩ := hSplits t ht
  obtain ⟨_, _, _, _, _, _, _, _, hPlanFlow, _, _, _, hSys, _, _, _, _, _⟩ := hCap.1
  have hκ₂ : kappaOf ϰ ≤ 2 := by linarith
  have hLinEq : Ucert t = u.U t :=
    linearLimit_conn_eq_internal hκ hκ₂ hLinCert hLinClosed ht
  have hLinHEq : Zcert t = u.Z t :=
    linearLimit_higgs_eq_internal hκ hκ₂ hLinCert hLinClosed ht
  have htCap : t ∈ Ioc 0 (cap : ℝ) := ⟨ht.1, ht.2.trans hTauCap⟩
  let Bslice : C(Torus2, OneFormVal 𝔤) := ⟨d.B t,
    continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hPlanFlow.1.2.1.1 htCap).continuous⟩
  let Cslice : C(Torus2, OneFormVal 𝔤) := ⟨d.C t,
    continuous_of_continuous_comp_torusProj
      (contDiff_torus_slice_of_contDiffOn_lift hSys.2.1.1 htCap).continuous⟩
  have hBslice : ∀ x, Bslice x = d.B t x := fun _ => rfl
  have hCslice : ∀ x, Cslice x = d.C t x := fun _ => rfl
  have hARep' : IsRepresentedBy (u.A t - (u.state t).Aminus) (⇑Bslice + ⇑Cslice) := by
    change IsRepresentedBy (u.A t - (u.state t).Aminus) (d.B t + d.C t)
    rw [← hAplus]
    exact hARep
  have hAeq : u.A t - (u.state t).Aminus =
      torusContinuousTestDual (Bslice + Cslice) :=
    hARep'.testDual_eq (isRepresentedBy_torusContinuousTestDual (Bslice + Cslice))
  have hDecomp : u.A t - torusContinuousTestDual Bslice =
      u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) := by
    calc
      _ = (u.A t - (u.state t).Aminus) + (u.state t).Aminus -
          torusContinuousTestDual Bslice := by abel
      _ = torusContinuousTestDual (Bslice + Cslice) + (u.state t).Aminus -
          torusContinuousTestDual Bslice := by rw [hAeq]
      _ = torusContinuousTestDual Cslice + (u.state t).Aminus := by
        rw [map_add]
        abel
      _ = u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) := by abel
  have hExtEq : Bext t = d.B t := hCap.2.1 htCap
  have hFullEq : u.U t = fullA t := hFullA ⟨ht.1.le, ht.2⟩
  have hBaseFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hCap.2.2.1.1.2.1
  have hFlowSubset : Icc (0 : ℝ) (cap : ℝ) ⊆
      (fun s => t + s) ⁻¹' Ioc 0 (2 * (cap : ℝ)) := by
    intro s hs
    simp only [mem_preimage, mem_Ioc]
    constructor
    · linarith [ht.1, hs.1]
    · linarith [ht.2.trans hTauCap, hs.2]
  have hShiftFlow : IsYMFlowOn S (Icc 0 (cap : ℝ)) (fun s => Bext (t + s)) :=
    (hBaseFlow.comp_const_add t).mono hFlowSubset
  have hTauSubset : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 (cap : ℝ) :=
    Icc_subset_Icc_right hTauCap
  have hShiftFlowTau : IsYMFlowOn S (Icc 0 (τ : ℝ)) (fun s => Bext (t + s)) :=
    hShiftFlow.mono hTauSubset
  have hU₀ : u.U t ∈ negHolderSpace (-kappaOf ϰ) := by
    rw [← hLinEq]
    exact hLinCert.1.1 t (Ioc_subset_Icc_self ht)
  have hLinearBound : linearConnTest S ϰ (cap : ℝ) (τ : ℝ) Bext Ucert ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) :=
    (le_max_left _ _).trans hCertBound
  have hHiggsBound : linearHiggsTest S ϰ (cap : ℝ) (τ : ℝ) Bext Zcert ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) :=
    (le_max_right _ _).trans hCertBound
  have hScalarBoundCap : covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      (cap : ℝ) (fun s => Bext (t + s)) (u.Z t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) := by
    rw [← hLinHEq]
    have hAt : covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
        (cap : ℝ) (fun s => Bext (t + s)) (Zcert t) ≤
        linearHiggsTest S ϰ (cap : ℝ) (τ : ℝ) Bext Zcert := by
      unfold linearHiggsTest
      exact le_iSup₂_of_le t ht le_rfl
    exact hAt.trans hHiggsBound
  have hScalarBound : covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (u.Z t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) :=
    (covHolderNorm_le_of_horizon_le (higgsAct S) hTauCap
      (fun s => Bext (t + s)) (u.Z t)).trans hScalarBoundCap
  have hTauPos : 0 < (τ : ℝ) := lt_of_lt_of_le ht.1 ht.2
  have hCurvLeCap : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      (cap : ℝ) (fun s => Bext (t + s)) (Ucert t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) := by
    unfold linearConnTest at hLinearBound
    exact (le_iSup₂_of_le t ht le_rfl).trans hLinearBound
  have hCurvLeTau : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (Ucert t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) :=
    (covHolderNormCurv_le_of_horizon_le S S.bracket hTauCap
      (fun s => Bext (t + s)) (Ucert t)).trans hCurvLeCap
  have hCurvRealTau : (covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (Ucert t)).toReal ≤
      (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCurvLeTau
    have hqNonneg : 0 ≤ ((τ : ℝ) ^ (-lambda1Of ϰ)) / 2 := by positivity
    simpa only [ENNReal.toReal_ofReal hqNonneg] using h
  have hJetBound := hJet S hκ hκ' hTauPos le_rfl
    (hTauCap.trans hCapOne) hShiftFlowTau hU₀ hC₀
  have hCoeff : 0 ≤ Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
      (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal := by
    positivity
  have hFinalFactor : Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
      (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
        (covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          (τ : ℝ) (fun s => Bext (t + s)) (Ucert t)).toReal ≤
      Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
          (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) :=
    mul_le_mul_of_nonneg_left hCurvRealTau hCoeff
  have hJetBoundU : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (u.U t) ≤
      ENNReal.ofReal (Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
        (covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          (τ : ℝ) (fun s => Bext (t + s)) (u.U t)).toReal) := by
    simpa only [hLinEq] using hJetBound
  have hFinalFactorU : Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
      (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
        (covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
          (τ : ℝ) (fun s => Bext (t + s)) (u.U t)).toReal ≤
      Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
          (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) := by
    simpa only [hLinEq] using hFinalFactor
  refine ⟨Bslice, Cslice, hBslice, hCslice, hDecomp, hExtEq, hFullEq, hScalarBound,
    ?_⟩
  exact hJetBoundU.trans (ENNReal.ofReal_le_ofReal hFinalFactorU)

theorem firstSlabPerturbation_and_linearJet_internal
    {S : YMHSetting n 𝔤 V} (C₀ ϰ : ℝ) (cap τ : ℝ≥0) (χ ρ : ℝ → ℝ) (d : Prepared S)
    (z : Split 𝔤 V) (Bext : ℝ → Torus2 → OneFormVal 𝔤)
    (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (u : StepPath S)
    (fullA : ℝ → TestDual (OneFormVal 𝔤))
    (hCert : certifiedAt S ϰ cap τ χ ρ d Bext w)
    (hClosed : IsClosedStep S ϰ (τ : ℝ) χ ρ d w u)
    (hCap : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hTauCap : (τ : ℝ) ≤ (cap : ℝ))
    (hFullA : EqOn u.U fullA (Icc 0 (τ : ℝ)))
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hCapOne : (cap : ℝ) ≤ 1)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {t : ℝ} (ht : t ∈ Ioc 0 (τ : ℝ)) :
    ∃ Bslice Cslice : C(Torus2, OneFormVal 𝔤),
      (∀ x, Bslice x = d.B t x) ∧ (∀ x, Cslice x = d.C t x) ∧
      u.A t - torusContinuousTestDual Bslice =
        u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) ∧
    Bext t = d.B t ∧
    u.U t = fullA t ∧
    covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
      (fun s => Bext (t + s)) (u.Z t) ≤
      ENNReal.ofReal (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2) ∧
    ∃ Cjet : ℝ, 0 < Cjet ∧
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
        (fun s => Bext (t + s)) (u.U t) ≤
        ENNReal.ofReal (Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
          (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
          (((τ : ℝ) ^ (-lambda1Of ϰ)) / 2)) := by
  obtain ⟨Cjet, hCjet, hUniform⟩ :=
    exists_firstSlabPerturbation_and_linearJet_uniform_internal (S := S)
  obtain ⟨Bslice, Cslice, hBslice, hCslice, hDecomp, hExtEq, hFullEq, hScalarBound, hJet⟩ :=
    hUniform C₀ ϰ cap τ χ ρ d z Bext w u fullA hCert hClosed hCap hTauCap hFullA
      hκ hκ' hCapOne hC₀ ht
  exact ⟨Bslice, Cslice, hBslice, hCslice, hDecomp, hExtEq, hFullEq, hScalarBound,
    Cjet, hCjet, hJet⟩

/-- TeX L15456–15463. A short selected slab makes the actual order-two jet
budget admissible under the paper's frozen parameter scales. The smooth
Higgs datum enters only through its inverse-horizon bound. -/
theorem eventually_exists_admissible_short_witness_cutoff {γ₀ : ℝ} (hγ : 2 < γ₀) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let lam := lambda1Of ϰ
      let δ := deltaLossOf ϰ
      ∀ {G K₀ c : ℝ}, 0 ≤ G → 0 ≤ K₀ → 0 < c →
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {T A P K : ℝ}, T ∈ Ioc 0 T₀ → 0 ≤ A → A ≤ T ^ (-(1 / γ₀)) →
          0 ≤ P → P ≤ G * T ^ (-δ) → 0 ≤ K →
          K ≤ K₀ * (T ^ (1 / 2 - 3 / r) * A ^ 2 + T ^ (-2 * lam)) →
          P * T ^ ((1 - κ) / 2) * K ≤ c := by
  let e (ϰ : ℝ) := 1 - ϰ ^ 64 / 2 - 3 * ϰ ^ 128 - ϰ ^ 256 - 2 / γ₀
  let f (ϰ : ℝ) := (1 - ϰ ^ 64) / 2 - 2 * ϰ ^ 2 - ϰ ^ 256
  have he : Continuous e := by
    dsimp only [e]
    fun_prop
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hγ₀ : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ
  have he₀ : 0 < e 0 := by
    have h := (div_lt_one hγ₀).2 hγ
    dsimp only [e]
    norm_num
    linarith
  have hf₀ : 0 < f 0 := by norm_num [f]
  filter_upwards
    [((he.continuousAt (x := 0)).tendsto.eventually_const_lt he₀).filter_mono nhdsWithin_le_nhds,
     ((hf.continuousAt (x := 0)).tendsto.eventually_const_lt hf₀).filter_mono nhdsWithin_le_nhds]
    with ϰ hePos hfPos
  intro κ r lam δ G K₀ c hG hK₀ hc
  have hr : 1 / r = ϰ ^ (128 : ℕ) := by
    change 1 / ϰ ^ (-(128 : ℤ)) = ϰ ^ (128 : ℕ)
    rw [one_div, zpow_neg, inv_inv]
    rfl
  have heEq : e ϰ = 1 - κ / 2 - 3 / r - δ - 2 / γ₀ := by
    rw [show 3 / r = 3 * (1 / r) by ring, hr]
    rfl
  have hfEq : f ϰ = (1 - κ) / 2 - 2 * lam - δ := rfl
  let b := min (e ϰ) (f ϰ)
  obtain ⟨T₀, hT₀, hSmall⟩ := Proofs.exists_iteration_cutoff_internal (m := 1)
    (fun _ => b) (fun _ => 2 * (G * K₀)) (fun _ => c)
    (fun _ => lt_min hePos hfPos) (fun _ => by positivity) (fun _ => hc)
  refine ⟨T₀, hT₀, ?_⟩
  intro T A P K hT hA hSize hP hLoss hK hJet
  have hT₁ : T ≤ 1 := hT.2.trans (hT₀.2.trans (by norm_num))
  have hSq : A ^ 2 ≤ T ^ (-(2 / γ₀)) := by
    refine (pow_le_pow_left₀ hA hSize 2).trans_eq ?_
    rw [pow_two, ← Real.rpow_add hT.1]
    congr 1
    ring
  have hJet' : K ≤ K₀ * (T ^ (1 / 2 - 3 / r) * T ^ (-(2 / γ₀)) + T ^ (-2 * lam)) :=
    hJet.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg hT.1.le _)) le_rfl) hK₀)
  have hE : T ^ (-δ) * T ^ ((1 - κ) / 2) * (T ^ (1 / 2 - 3 / r) * T ^ (-(2 / γ₀))) =
      T ^ (e ϰ) := by
    simp only [← Real.rpow_add hT.1, heEq]
    congr 1
    ring
  have hF : T ^ (-δ) * T ^ ((1 - κ) / 2) * T ^ (-2 * lam) = T ^ (f ϰ) := by
    simp only [← Real.rpow_add hT.1, hfEq]
    congr 1
    ring
  have heBound : T ^ (e ϰ) ≤ T ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ (min_le_left _ _)
  have hfBound : T ^ (f ϰ) ≤ T ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ (min_le_right _ _)
  calc
    _ ≤ (G * T ^ (-δ)) * T ^ ((1 - κ) / 2) *
          (K₀ * (T ^ (1 / 2 - 3 / r) * T ^ (-(2 / γ₀)) + T ^ (-2 * lam))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hLoss (Real.rpow_nonneg hT.1.le _)) hJet' hK
        (mul_nonneg (hP.trans hLoss) (Real.rpow_nonneg hT.1.le _))
    _ = (G * K₀) * (T ^ (e ϰ) + T ^ (f ϰ)) := by rw [← hE, ← hF]; ring
    _ ≤ (G * K₀) * (T ^ b + T ^ b) := mul_le_mul_of_nonneg_left
      (add_le_add heBound hfBound) (mul_nonneg hG hK₀)
    _ = 2 * (G * K₀) * T ^ b := by ring
    _ ≤ c := hSmall T hT 0

section DeterministicConnection

open MeasureTheory Proofs

/-- TeX L15443–15446. The continuous connection correction in the actual
prepared solution has the deterministic size estimate at the selected lifetime. -/
private theorem eventually_exists_preparedConnection_slice_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {γ₀ a : ℝ}, 2 < γ₀ → 0 < a →
      ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {τ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S},
          τ ∈ Ioc 0 ε → τ ≤ (cap : ℝ) →
          IsPrepared S ϰ cap z d → PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          let A := (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal
          ∀ t ∈ Ioc 0 τ, ∃ f : C(Torus2, OneFormVal 𝔤), ⇑f = d.C t ∧
            ‖f‖ ≤ K * (τ ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
              τ ^ (1 / 2 - 10 * a)) := by
  filter_upwards [exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hExist hC₀
  intro γ₀ a hγ₀ ha
  filter_upwards [hExist, eventually_deterministicSmallness_le_of_assumptions S hγ₀,
    Ioo_mem_nhdsGT (lt_min ha (by norm_num : (0 : ℝ) < 1 / 4))]
    with ϰ hExist hSmall hϰ
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let δ := deltaLossOf ϰ
  let σ := roughDataWeightOf ϰ
  have hϰa : ϰ < a := hϰ.2.trans_le (min_le_left _ _)
  have hϰfour : ϰ < 1 / 4 := hϰ.2.trans_le (min_le_right _ _)
  have hϰone : ϰ ≤ 1 := by linarith
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκϰ : κ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰone (by decide)
  have hδϰ : δ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰone (by decide)
  have hδ : 0 ≤ δ := pow_nonneg hϰ.1.le _
  have hκσ : κ ≤ σ := by change κ ≤ 2 * κ; linarith
  have hσ : σ < 1 / 2 := by change 2 * κ < 1 / 2; linarith
  obtain ⟨c, hc, K, hK, hSolve⟩ := hExist σ hκσ hσ
  obtain ⟨ε, hε, hSmall⟩ := hSmall c hc.1
  refine ⟨ε, hε, K, hK, ?_⟩
  intro τ cap z d hτε hτcap hPrep hSlab h₀ A t ht
  have hτ := hτε.1
  have hτone : τ ≤ 1 := hτε.2.trans (hε.2.trans (by norm_num))
  obtain ⟨_, hLossCap, hSplit, hDataCap, _, _, _, hRoughCap, _⟩ := hSlab
  let actA := oneFormAct S.bracket
  let actH := higgsAct S
  let A₀ := eLpNorm h₀ (ENNReal.ofReal r) volume
  let R₀ := covHolderNorm actH κ (-κ) τ d.B d.Hrough
  have hLoss : lossFactor S C₀ ϰ τ d.B ≤ ENNReal.ofReal (τ ^ (-δ)) :=
    ((lossFactor_mono_time S hC₀ (show σ ≤ 1 by linarith) _ hτcap).trans hLossCap).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτ hτcap hδ))
  have hRmono := covHolderNorm_le_of_horizon_le (κ := κ) (α := -κ) actH hτcap d.B d.Hrough
  have hData : max A₀ R₀ ≤ ENNReal.ofReal (τ ^ (-γ₀⁻¹)) :=
    ((max_le_max le_rfl hRmono).trans hDataCap).trans
      (ENNReal.ofReal_le_ofReal (AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτ hτcap
        (inv_nonneg.mpr (by linarith))))
  have hR : R₀ ≤ ENNReal.ofReal (τ ^ (-2 * a)) := by
    apply (hRmono.trans hRoughCap).trans
    apply ENNReal.ofReal_le_ofReal
    simpa only [neg_mul] using
      AdmissibleRestart.rpow_neg_le_rpow_neg_of_le hτ hτcap (show 0 ≤ 2 * a by positivity)
  have hAeq : ENNReal.ofReal A = A₀ :=
    ENNReal.ofReal_toReal ((le_max_left _ _).trans hData |>.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨_, _, _, _, _, _, _, _, hFlowCap, _, _, _, hSolCap, hNCCap, hNHCap, _, _, _⟩ := hPrep
  have hB := hFlowCap.mono_horizon hτ hτcap
  have hSol := isDeterministicSystemSol_mono_horizon hSolCap hτ hτcap
  have hNC := (deterministicContinuityNorm_mono_horizon actA d.B 0 d.C hτcap).trans_lt hNCCap
  have hNH := (deterministicContinuityNorm_mono_horizon actH d.B κ d.H hτcap).trans_lt hNHCap
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  have hSmall' := hSmall hτ hτε.2 hLoss hData
  obtain ⟨C, H, hSol', _, _, hBoundC, hBoundH, _⟩ := hSolve hτ hτone hBg hSplit hSmall'
  have hFin := deterministicSystem_estimate_rhs_lt_top (K := K) hC₀ hτ hSmall'
  have hEq := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hτ hτone hB.1 hLoss
    hSol hSol' hNC (hBoundC.trans_lt hFin.1) hNH (hBoundH.trans_lt hFin.2)
  obtain ⟨f, hf, hfNorm⟩ :=
    exists_continuousMap_connection_restart_le S hB.1.2.1 hSol' ht
  refine ⟨f, hf.trans (hEq t ht).1.symm, ?_⟩
  have hGauss := (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ τ d.B).trans hLoss
  have hBnd : ‖f‖ₑ ≤ ENNReal.ofReal K * ENNReal.ofReal (τ ^ (-δ)) *
      (ENNReal.ofReal (τ ^ (1 / 2 - 2 / r)) * (ENNReal.ofReal A) ^ 2 +
        ENNReal.ofReal (τ ^ (1 / 2 - κ)) * (ENNReal.ofReal (τ ^ (-2 * a))) ^ 2) := by
    rw [hAeq]
    exact (hfNorm.trans hBoundC).trans
      (mul_le_mul' (mul_le_mul' le_rfl hGauss)
        (add_le_add le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hR 2))))
  have hNonneg : 0 ≤ K * (τ ^ (1 / 2 - 2 / r - δ) * A ^ 2 + τ ^ (1 / 2 - 10 * a)) :=
    by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hNonneg).1
  rw [ofReal_norm]
  refine hBnd.trans ?_
  have hPower : τ ^ (1 / 2 - κ - 4 * a - δ) ≤ τ ^ (1 / 2 - 10 * a) :=
    Real.rpow_le_rpow_of_exponent_ge hτ hτone (by linarith)
  have hRegularPower : τ ^ (-δ) * τ ^ (1 / 2 - 2 / r) = τ ^ (1 / 2 - 2 / r - δ) := by
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  have hRoughPower : τ ^ (-δ) * (τ ^ (1 / 2 - κ) * (τ ^ (-2 * a)) ^ 2) =
      τ ^ (1 / 2 - κ - 4 * a - δ) := by
    rw [← Real.rpow_mul_natCast hτ.le, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1
    norm_num
    ring
  have hToReal : ENNReal.ofReal K * ENNReal.ofReal (τ ^ (-δ)) *
      (ENNReal.ofReal (τ ^ (1 / 2 - 2 / r)) * (ENNReal.ofReal A) ^ 2 +
        ENNReal.ofReal (τ ^ (1 / 2 - κ)) * (ENNReal.ofReal (τ ^ (-2 * a))) ^ 2) =
      ENNReal.ofReal (K * (τ ^ (1 / 2 - 2 / r - δ) * A ^ 2 +
        τ ^ (1 / 2 - κ - 4 * a - δ))) := by
    simp (disch := positivity) only [← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_add]
    rw [mul_assoc]
    exact congrArg (fun x : ℝ => ENNReal.ofReal (K * x))
      (by rw [mul_add, ← mul_assoc, hRegularPower, hRoughPower])
  rw [hToReal]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl hPower) hK.le)

/-- The deterministic connection correction for fixed iteration exponents. -/
theorem eventually_exists_preparedConnection_slice_le (S : YMHSetting n 𝔤 V)
    {γ₀ a : ℝ} (hγ₀ : 2 < γ₀) (ha : 0 < a) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {τ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S},
          τ ∈ Ioc 0 ε → τ ≤ (cap : ℝ) →
          IsPrepared S ϰ cap z d → PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          let A := (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal
          ∀ t ∈ Ioc 0 τ, ∃ f : C(Torus2, OneFormVal 𝔤), ⇑f = d.C t ∧
            ‖f‖ ≤ K * (τ ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
              τ ^ (1 / 2 - 10 * a)) := by
  filter_upwards [eventually_exists_preparedConnection_slice_uniform_internal S] with C₀ hC₀
  exact hC₀ hγ₀ ha

/-- TeX L15443–15450. The prepared deterministic connection correction has
an order-two curved heat-jet estimate on the actual shifted cap extension. -/
private theorem eventually_exists_preparedConnection_slice_jet_uniform_internal
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {γ₀ a : ℝ}, 2 < γ₀ → 0 < a →
      ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {τ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
          {Bext : ℝ → Torus2 → OneFormVal 𝔤},
          τ ∈ Ioc 0 ε → τ ≤ (cap : ℝ) →
          IsCapPreparation S C₀ ϰ cap z d Bext → PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          let A := (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal
          ∀ t ∈ Ioc 0 τ,
            ∃ f : C(Torus2, OneFormVal 𝔤), ⇑f = d.C t ∧
              covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) τ
                (fun s => Bext (t + s)) (torusContinuousTestDual f) ≤
                ENNReal.ofReal (K * (τ ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
                  τ ^ (1 / 2 - 10 * a))) *
                  gronwallPertLoss S C₀ τ (fun s => Bext (t + s)) 2 := by
  filter_upwards [eventually_exists_preparedConnection_slice_uniform_internal S,
    eventually_covariantHeatJetOrderTwoNormCurv_le_uniform_in_kappa S] with C₀ hAmp hJet
  intro γ₀ a hγ₀ ha
  filter_upwards [hAmp hγ₀ ha, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hAmp hϰ
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)).trans_lt hϰ.2
  obtain ⟨J, hJ, hJet⟩ := hJet κ hκ hκ'
  obtain ⟨ε, hε, K, hK, hAmp⟩ := hAmp
  refine ⟨ε, hε, J * K, mul_pos hJ hK, ?_⟩
  intro τ cap z d Bext hτε hτcap hPrep hSlab h₀ A t ht
  obtain ⟨f, hf, hfN⟩ := hAmp hτε hτcap hPrep.1 hSlab t ht
  have hFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hPrep.2.2.1.1.2.1
  have hShift : IsYMFlowOn S (Icc 0 τ) (fun s => Bext (t + s)) :=
    (hFlow.comp_const_add t).mono (fun s hs =>
      (show t + s ∈ Ioc 0 (2 * (cap : ℝ)) from
        ⟨add_pos_of_pos_of_nonneg ht.1 hs.1, by linarith [ht.2, hs.2]⟩))
  have hτone : τ ≤ 1 := hτε.2.trans (hε.2.trans (by norm_num))
  refine ⟨f, hf, (hJet hτε.1 hτone hShift f).trans ?_⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfN hJ.le

/-- The shifted deterministic order-two heat jet for fixed iteration exponents. -/
theorem eventually_exists_preparedConnection_slice_jet_le (S : YMHSetting n 𝔤 V)
    {γ₀ a : ℝ} (hγ₀ : 2 < γ₀) (ha : 0 < a) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K > (0 : ℝ),
        ∀ {τ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
          {Bext : ℝ → Torus2 → OneFormVal 𝔤},
          τ ∈ Ioc 0 ε → τ ≤ (cap : ℝ) →
          IsCapPreparation S C₀ ϰ cap z d Bext → PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
          let A := (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal
          ∀ t ∈ Ioc 0 τ,
            ∃ f : C(Torus2, OneFormVal 𝔤), ⇑f = d.C t ∧
              covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) τ
                (fun s => Bext (t + s)) (torusContinuousTestDual f) ≤
                ENNReal.ofReal (K * (τ ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
                  τ ^ (1 / 2 - 10 * a))) *
                  gronwallPertLoss S C₀ τ (fun s => Bext (t + s)) 2 := by
  filter_upwards [eventually_exists_preparedConnection_slice_jet_uniform_internal S] with C₀ hC₀
  exact hC₀ hγ₀ ha

end DeterministicConnection

section CurvedPropagationSum

open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem representedBy_add_internal {u v : TestDual E} {f g : Torus2 → E}
    (hu : IsRepresentedBy u f) (hv : IsRepresentedBy v g)
    (hf : Continuous f) (hg : Continuous g) : IsRepresentedBy (u + v) (f + g) := by
  intro φ
  simp only [LinearMap.add_apply, hu φ, hv φ, Pi.add_apply, smul_add]
  exact (integral_add (integrable_testFunction_smul φ (integrable_of_continuous_torus hf))
    (integrable_testFunction_smul φ (integrable_of_continuous_torus hg))).symm

private theorem negHolderSpace_add_internal {α : ℝ} (hα : α < 0)
    {u v : TestDual E} (hu : u ∈ negHolderSpace α) (hv : v ∈ negHolderSpace α) :
    u + v ∈ negHolderSpace α := by
  obtain ⟨hDu, f, a, hf, ha⟩ := hu
  obtain ⟨hDv, g, b, hg, hb⟩ := hv
  have hfc (j : ℕ) := continuous_of_continuous_comp_torusProj (hf j).1.continuous
  have hgc (j : ℕ) := continuous_of_continuous_comp_torusProj (hg j).1.continuous
  let F (j : ℕ) : C(Torus2, E) := ⟨f j, hfc j⟩
  let G (j : ℕ) : C(Torus2, E) := ⟨g j, hgc j⟩
  have hFa (j : ℕ) : a j = torusContinuousTestDual (F j) :=
    (hf j).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (F j))
  have hGb (j : ℕ) : b j = torusContinuousTestDual (G j) :=
    (hg j).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (G j))
  refine ⟨hDu.add hDv, fun j => f j + g j, fun j => a j + b j, ?_, ?_⟩
  · intro j
    refine ⟨(hf j).1.add (hg j).1, ?_⟩
    change IsRepresentedBy (a j + b j) (f j + g j)
    rw [hFa j, hGb j, ← map_add]
    exact isRepresentedBy_torusContinuousTestDual (F j + G j)
  · have hSum : Tendsto
        (fun j => negHolderNorm α (u - a j) + negHolderNorm α (v - b j)) atTop (𝓝 0) := by
      simpa only [zero_add] using ha.add hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun j => ?_
    have hDa : IsDistribution (a j) :=
      hFa j ▸ isDistribution_torusContinuousTestDual (F j)
    have hDb : IsDistribution (b j) :=
      hGb j ▸ isDistribution_torusContinuousTestDual (G j)
    have hrewrite : (u + v) - (a j + b j) = (u - a j) + (v - b j) := by abel
    rw [hrewrite]
    exact negHolderNorm_add_le_of_isDistribution hα (hDu.sub hDa) (hDv.sub hDb)

private theorem negHolderNorm_add_sub_le_internal {α : ℝ} (hα : α < 0)
    {u v u' v' : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v)
    (hu' : IsDistribution u') (hv' : IsDistribution v') :
    negHolderNorm α ((u + v) - (u' + v')) ≤
      negHolderNorm α (u - u') + negHolderNorm α (v - v') := by
  have heq : (u + v) - (u' + v') = (u - u') + (v - v') := by abel
  rw [heq]
  exact negHolderNorm_add_le_of_isDistribution hα (hu.sub hu') (hv.sub hv')

private theorem isContNegHolderOn_add_internal {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {u v : ℝ → TestDual E} (hu : IsContNegHolderOn α I u)
    (hv : IsContNegHolderOn α I v) : IsContNegHolderOn α I (fun t => u t + v t) := by
  refine ⟨fun t ht => negHolderSpace_add_internal hα (hu.1 t ht) (hv.1 t ht), ?_⟩
  intro t ht
  have hSum : Tendsto
      (fun s => negHolderNorm α (u s - u t) + negHolderNorm α (v s - v t))
      (𝓝[I] t) (𝓝 0) := by
    simpa only [zero_add] using (hu.2 t ht).add (hv.2 t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact negHolderNorm_add_sub_le_internal hα (hu.1 s hs).1 (hv.1 s hs).1
    (hu.1 t ht).1 (hv.1 t ht).1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Propagation certificates for the same smooth curved background add. This is an internal
closure rule used to assemble the actual slab connection decomposition. -/
theorem IsCovHeatPropagationCurv.add
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hκ : 0 < κ)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj))
    {u₀ v₀ : TestDual (OneFormVal 𝔤)} {u v : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ + v₀) (u + v) := by
  change IsPropagationFrom (fun t => covLapCurv S S.bracket (B t)) κ T (u₀ + v₀) (u + v)
  have hu' : IsPropagationFrom (fun t => covLapCurv S S.bracket (B t)) κ T u₀ u := hu
  have hv' : IsPropagationFrom (fun t => covLapCurv S S.bracket (B t)) κ T v₀ v := hv
  obtain ⟨⟨huSmooth, huEq⟩, ⟨U, hU, hU₀, hUrep⟩, C, hC⟩ := hu'
  obtain ⟨⟨hvSmooth, hvEq⟩, ⟨W, hW, hW₀, hWrep⟩, D, hD⟩ := hv'
  have hClass : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Ioc 0 T)
      (fun t x => u t x + v t x) := by
    refine ⟨huSmooth.add hvSmooth, ?_⟩
    intro t ht x
    have ht' : t ∈ Ioc 0 T := interior_subset ht
    have hA := hB t ht'
    have hUt : ContDiff ℝ 2 (u t ∘ torusProj) :=
      (contDiff_torusLift_slice huSmooth ht').of_le
        (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
    have hVt : ContDiff ℝ 2 (v t ∘ torusProj) :=
      (contDiff_torusLift_slice hvSmooth ht').of_le
        (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
    have hUVt : ContDiff ℝ 2 ((fun y => u t y + v t y) ∘ torusProj) :=
      show ContDiff ℝ 2 ((fun y => u t y + v t y) ∘ torusProj) from hUt.add hVt
    have hField : (fun y => (u t y + v t y) - u t y) = v t := by
      funext y
      abel
    have hLapSub := covLapCurv_sub_of_spatialContDiff S S.bracket
      (A := B t) (u := fun y => u t y + v t y) (v := fun y => u t y)
      hA hUVt hUt x
    rw [hField] at hLapSub
    have hSumFun : (fun y => u t y + v t y) = u t + v t := by
      funext y
      rfl
    have hUFun : (fun y => u t y) = u t := rfl
    rw [hSumFun, hUFun] at hLapSub
    have hLap : covLapCurv S S.bracket (B t) (u t + v t) x =
        covLapCurv S S.bracket (B t) (u t) x + covLapCurv S S.bracket (B t) (v t) x := by
      calc
        _ = (covLapCurv S S.bracket (B t) (u t + v t) x -
            covLapCurv S S.bracket (B t) (u t) x) + covLapCurv S S.bracket (B t) (u t) x := by abel
        _ = _ := by rw [← hLapSub]; abel
    change HasDerivAt (fun s => u s x + v s x)
      (covLapCurv S S.bracket (B t) (u t + v t) x) t
    rw [hLap]
    exact (huEq t ht x).add (hvEq t ht x)
  have hTrace : IsContNegHolderOn (-κ) (Icc 0 T) (fun t => U t + W t) :=
    isContNegHolderOn_add_internal (neg_lt_zero.mpr hκ) hU hW
  have hTrace0 : U 0 + W 0 = u₀ + v₀ := by rw [hU₀, hW₀]
  have hRep (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IsRepresentedBy ((U t + W t)) (fun x => u t x + v t x) := by
    have hUc := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice huSmooth ht).continuous
    have hVc := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hvSmooth ht).continuous
    exact representedBy_add_internal (hUrep t ht) (hWrep t ht) hUc hVc
  refine ⟨hClass, ⟨fun t => U t + W t, hTrace, hTrace0, hRep⟩,
    C + D, fun t ht x => ?_⟩
  calc
    t ^ (κ / 2) * ‖u t x + v t x‖ ≤
        t ^ (κ / 2) * (‖u t x‖ + ‖v t x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.1.le _)
    _ = t ^ (κ / 2) * ‖u t x‖ + t ^ (κ / 2) * ‖v t x‖ := by rw [mul_add]
    _ ≤ C + D := add_le_add (hC t ht x) (hD t ht x)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covariantGradientOneForm_add_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (x : Torus2) :
    covariantGradientOneForm act A (fun y => u y + v y) x =
      covariantGradientOneForm act A u x + covariantGradientOneForm act A v x := by
  have hField : (fun y => (u y + v y) - u y) = v := by
    funext y
    abel
  have hUV : ContDiff ℝ 1 ((fun y => u y + v y) ∘ torusProj) :=
    show ContDiff ℝ 1 ((fun y => u y + v y) ∘ torusProj) from hu.add hv
  have h := covariantGradientOneForm_sub_of_contDiff act A
    (u := fun y => u y + v y) (v := u) hUV hu x
  rw [hField] at h
  calc
    _ = (covariantGradientOneForm act A (fun y => u y + v y) x -
        covariantGradientOneForm act A u x) + covariantGradientOneForm act A u x := by abel
    _ = _ := by rw [← h]; abel

private theorem covariantHessianOneForm_add_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔤}
    {u v : Torus2 → OneFormVal E} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (x : Torus2) :
    covariantHessianOneForm act A (fun y => u y + v y) x =
      covariantHessianOneForm act A u x + covariantHessianOneForm act A v x := by
  have hField : (fun y => (u y + v y) - u y) = v := by
    funext y
    abel
  have hUV : ContDiff ℝ 2 ((fun y => u y + v y) ∘ torusProj) :=
    show ContDiff ℝ 2 ((fun y => u y + v y) ∘ torusProj) from hu.add hv
  have h := covariantHessianOneForm_sub_of_contDiff act hA
    (u := fun y => u y + v y) (v := u) hUV hu x
  rw [hField] at h
  calc
    _ = (covariantHessianOneForm act A (fun y => u y + v y) x -
        covariantHessianOneForm act A u x) + covariantHessianOneForm act A u x := by abel
    _ = _ := by rw [← h]; abel

private theorem weightedCovariantJet_add_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ T R Q : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → OneFormVal E}
    (hA : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj))
    (hU : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t ∘ torusProj))
    (hV : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (v t ∘ torusProj))
    (hJu : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖u t x‖ ≤ R ∧
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm act (B t) (u t) x‖ ≤ R ∧
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm act (B t) (u t) x‖ ≤ R)
    (hJv : ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖v t x‖ ≤ Q ∧
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm act (B t) (v t) x‖ ≤ Q ∧
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm act (B t) (v t) x‖ ≤ Q) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      t ^ (κ / 2) * ‖u t x + v t x‖ ≤ R + Q ∧
      t ^ ((1 + κ) / 2) *
        ‖covariantGradientOneForm act (B t) (fun y => u t y + v t y) x‖ ≤ R + Q ∧
      t ^ (1 + κ / 2) *
        ‖covariantHessianOneForm act (B t) (fun y => u t y + v t y) x‖ ≤ R + Q := by
  intro t ht x
  have hAt := hA t ht
  have hUt := hU t ht
  have hVt := hV t ht
  have hGrad := covariantGradientOneForm_add_internal act (B t)
    (hUt.of_le (show (1 : ℕ∞ω) ≤ 2 from by norm_num))
    (hVt.of_le (show (1 : ℕ∞ω) ≤ 2 from by norm_num)) x
  have hHess := covariantHessianOneForm_add_internal act hAt hUt hVt x
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ t ^ (κ / 2) * (‖u t x‖ + ‖v t x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by rw [mul_add]
      _ ≤ R + Q := add_le_add (hJu t ht x).1 (hJv t ht x).1
  · calc
      _ ≤ t ^ ((1 + κ) / 2) *
          (‖covariantGradientOneForm act (B t) (u t) x‖ +
            ‖covariantGradientOneForm act (B t) (v t) x‖) := by
        rw [hGrad]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by rw [mul_add]
      _ ≤ R + Q := add_le_add (hJu t ht x).2.1 (hJv t ht x).2.1
  · calc
      _ ≤ t ^ (1 + κ / 2) *
          (‖covariantHessianOneForm act (B t) (u t) x‖ +
            ‖covariantHessianOneForm act (B t) (v t) x‖) := by
        rw [hHess]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by rw [mul_add]
      _ ≤ R + Q := add_le_add (hJu t ht x).2.2 (hJv t ht x).2.2

/-- Internal component-cap helper: three actual propagated data have a summed curved propagation
and a finite order-two jet controlled by four times the sum of their already proved caps. This is
not the source estimate; callers must establish the component bounds. -/
theorem covariantHeatJetOrderTwoNormCurv_add_three_le_of_component_bounds
    (S : YMHSetting n 𝔤 V) {κ T K₁ K₂ K₃ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    {u₀ v₀ w₀ : TestDual (OneFormVal 𝔤)}
    {u v w : ℝ → Torus2 → OneFormVal 𝔤}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v)
    (hw : IsCovHeatPropagationCurv S S.bracket κ T B w₀ w)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hBoundU : covariantHeatJetOrderTwoNormCurv S κ (-κ) T B u₀ ≤ ENNReal.ofReal K₁)
    (hBoundV : covariantHeatJetOrderTwoNormCurv S κ (-κ) T B v₀ ≤ ENNReal.ofReal K₂)
    (hBoundW : covariantHeatJetOrderTwoNormCurv S κ (-κ) T B w₀ ≤ ENNReal.ofReal K₃) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ + v₀ + w₀)
        (fun t x => (u t x + v t x) + w t x) ∧
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T B (u₀ + v₀ + w₀) ≤
        ENNReal.ofReal (4 * (K₁ + K₂ + K₃)) ∧
      ∀ t ∈ Ioc 0 T, ∀ x,
        t ^ (κ / 2) * ‖(u t x + v t x) + w t x‖ ≤ K₁ + K₂ + K₃ ∧
        t ^ ((1 + κ) / 2) *
          ‖covariantGradientOneForm S.bracket (B t)
            (fun y => (u t y + v t y) + w t y) x‖ ≤ K₁ + K₂ + K₃ ∧
        t ^ (1 + κ / 2) *
          ‖covariantHessianOneForm S.bracket (B t)
            (fun y => (u t y + v t y) + w t y) x‖ ≤ K₁ + K₂ + K₃ := by
  have hBs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj) := by
    intro t ht
    exact (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le
      (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
  have huProp : IsPropagationFrom (fun s => covLapCurv S S.bracket (B s)) κ T u₀ u := hu
  have hvProp : IsPropagationFrom (fun s => covLapCurv S S.bracket (B s)) κ T v₀ v := hv
  have hwProp : IsPropagationFrom (fun s => covLapCurv S S.bracket (B s)) κ T w₀ w := hw
  have hZero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨traceU, hTraceU, hTraceU₀, _⟩ := huProp.2.1
  obtain ⟨traceV, hTraceV, hTraceV₀, _⟩ := hvProp.2.1
  obtain ⟨traceW, hTraceW, hTraceW₀, _⟩ := hwProp.2.1
  have huMem : u₀ ∈ negHolderSpace (-κ) := hTraceU₀ ▸ hTraceU.1 0 hZero
  have hvMem : v₀ ∈ negHolderSpace (-κ) := hTraceV₀ ▸ hTraceV.1 0 hZero
  have hwMem : w₀ ∈ negHolderSpace (-κ) := hTraceW₀ ▸ hTraceW.1 0 hZero
  have hEqU := covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv S
    (α := -κ) hκ hκ' hT hT₁ hB huMem hu
  have hEqV := covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv S
    (α := -κ) hκ hκ' hT hT₁ hB hvMem hv
  have hEqW := covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv S
    (α := -κ) hκ hκ' hT hT₁ hB hwMem hw
  have hOfU : covariantHeatJetOrderTwoNormOf S (-κ) T B u ≤ ENNReal.ofReal K₁ := hEqU ▸ hBoundU
  have hOfV : covariantHeatJetOrderTwoNormOf S (-κ) T B v ≤ ENNReal.ofReal K₂ := hEqV ▸ hBoundV
  have hOfW : covariantHeatJetOrderTwoNormOf S (-κ) T B w ≤ ENNReal.ofReal K₃ := hEqW ▸ hBoundW
  have hJetsU := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S
    hκ.le hT₁ hK₁ hOfU
  have hJetsV := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S
    hκ.le hT₁ hK₂ hOfV
  have hJetsW := weighted_linear_jets_le_of_covariantHeatJetOrderTwoNormOf_le S
    hκ.le hT₁ hK₃ hOfW
  have hUs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (u t ∘ torusProj) := by
    intro t ht
    exact (contDiff_torusLift_slice huProp.1.1 ht).of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
  have hVs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (v t ∘ torusProj) := by
    intro t ht
    exact (contDiff_torusLift_slice hvProp.1.1 ht).of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
  have hWs : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (w t ∘ torusProj) := by
    intro t ht
    exact (contDiff_torusLift_slice hwProp.1.1 ht).of_le
      (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by norm_num)
  have hJetsUV := weightedCovariantJet_add_internal S.bracket hBs hUs hVs hJetsU hJetsV
  have hUVs : ∀ t ∈ Ioc 0 T,
      ContDiff ℝ 2 ((fun x => u t x + v t x) ∘ torusProj) := by
    intro t ht
    exact show ContDiff ℝ 2 ((fun x => u t x + v t x) ∘ torusProj) from
      (hUs t ht).add (hVs t ht)
  have hJetsTotal := weightedCovariantJet_add_internal S.bracket hBs hUVs hWs hJetsUV hJetsW
  have hPropUV := IsCovHeatPropagationCurv.add S hκ hBs hu hv
  have hPropTotal := IsCovHeatPropagationCurv.add S hκ hBs hPropUV hw
  have hPropTotal' : IsPropagationFrom
      (fun s => covLapCurv S S.bracket (B s)) κ T (u₀ + v₀ + w₀)
      (fun t x => (u t x + v t x) + w t x) := hPropTotal
  obtain ⟨traceTotal, hTraceTotal, hTraceTotal₀, _⟩ := hPropTotal'.2.1
  have hTotalMem : u₀ + v₀ + w₀ ∈ negHolderSpace (-κ) :=
    hTraceTotal₀ ▸ hTraceTotal.1 0 hZero
  have hEqTotal := covariantHeatJetOrderTwoNormCurv_eq_of_isCovHeatPropagationCurv S
    (α := -κ) hκ hκ' hT hT₁ hB hTotalMem hPropTotal
  have hR : 0 ≤ K₁ + K₂ + K₃ := add_nonneg (add_nonneg hK₁ hK₂) hK₃
  have hOfTotal := covariantHeatJetOrderTwoNormOf_le_of_weighted_jets S hR hJetsTotal
  refine ⟨hPropTotal, hEqTotal ▸ hOfTotal, ?_⟩
  simpa only [add_assoc] using hJetsTotal

end CurvedPropagationSum

/-- TeX L15418–15430. An actual cap preparation bounds the unshifted order-zero
curvature factor and the order-two perturbation loss of every positive shift. -/
theorem exists_selectedSlab_shifted_connection_loss_le (S : YMHSetting n 𝔤 V) :
    ∃ D > (0 : ℝ), ∀ {C₀ ϰ τ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → OneFormVal 𝔤},
      0 ≤ C₀ → 0 ≤ ϰ → roughDataWeightOf ϰ ≤ 1 → 0 < τ → τ ≤ 1 → τ ≤ (cap : ℝ) →
      IsCapPreparation S C₀ ϰ cap z d Bext →
      (let F := fun t => curvature S (Bext t)
       gronwallFactor C₀ F 0 τ * (1 + curvNorm S Bext F 0 τ 0) ^ (100 : ℕ) ≤
         ENNReal.ofReal (τ ^ (-deltaLossOf ϰ))) ∧
      ∀ t ∈ Ioc 0 τ,
        IsYMFlowOn S (Icc 0 τ) (fun s => Bext (t + s)) ∧
        gronwallPertLoss S C₀ τ (fun s => Bext (t + s)) 2 ≤
          ENNReal.ofReal (D * τ ^ (-deltaLossOf ϰ)) := by
  obtain ⟨D, hD, hShift⟩ := exists_gronwallPertLoss_shift_le_of_isYMFlowOn S
  refine ⟨D, hD, ?_⟩
  intro C₀ ϰ τ cap z d Bext hC₀ hϰ hWeight hτ hτ₁ hτcap hPrep
  let δ := deltaLossOf ϰ
  let F := fun t => curvature S (Bext t)
  have hδ : 0 ≤ δ := pow_nonneg hϰ _
  have hAgree : EqOn Bext d.B (Ioc 0 τ) :=
    hPrep.2.1.mono (Ioc_subset_Ioc_right hτcap)
  have hLoss : lossFactor S C₀ ϰ τ Bext ≤ ENNReal.ofReal (τ ^ (-δ)) := by
    rw [lossFactor_congr_on_restart_horizon S hAgree]
    exact ((lossFactor_mono_time S hC₀ hWeight d.B hτcap).trans hPrep.2.2.2).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hτ hτcap (neg_nonpos.mpr hδ)))
  have hBase : gronwallFactor C₀ F 0 τ * (1 + curvNorm S Bext F 0 τ 0) ^ (100 : ℕ) ≤
      ENNReal.ofReal (τ ^ (-δ)) := by
    refine le_trans ?_ hLoss
    unfold lossFactor
    refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 100)
    exact (add_le_add le_rfl (curvNorm_mono_k S Bext F 0 τ (by decide : (0 : ℕ) ≤ 100))).trans
      le_self_add
  refine ⟨hBase, ?_⟩
  intro t ht
  have hB : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hPrep.2.2.1.1.2.1
  have hSub : Ioc (0 : ℝ) (t + τ) ⊆ Ioc 0 (2 * (cap : ℝ)) :=
    Ioc_subset_Ioc_right (by linarith [ht.2, hτcap])
  obtain ⟨hFlow, _, hJet⟩ := hShift hC₀ ht.1 hτ hτ₁ (hB.mono hSub)
  refine ⟨hFlow, hJet.trans ?_⟩
  rw [ENNReal.ofReal_mul hD.le]
  exact mul_le_mul' le_rfl hBase

/-- TeX L15436–15457. Pay the common restart loss for the linear, deterministic,
and local remainder terms, and absorb the resulting powers into the size budget. -/
theorem eventually_selectedSlab_connection_coefficients_le {γ₀ a : ℝ}
    (hγ₀ : 2 < γ₀) (ha : a < 1 / 20) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      let lam := lambda1Of ϰ
      let ν := (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
      ∀ {T A L D : ℝ}, 0 < T → T ≤ 1 → 0 ≤ D → L ≤ D * T ^ (-δ) →
        L * (T ^ (-lam) + (T ^ (1 / 2 - 2 / r - δ) * A ^ 2 + T ^ (1 / 2 - 10 * a)) +
          T ^ ν) ≤ 3 * D * (T ^ (1 / 2 - 3 / r) * A ^ 2 + T ^ (-2 * lam)) := by
  let p (ϰ : ℝ) := (1 - ϰ ^ (4 : ℕ)) / 2 - γ₀⁻¹ - ϰ - ϰ ^ (256 : ℕ)
  let q (ϰ : ℝ) := 1 / 2 - 10 * a - ϰ ^ (256 : ℕ)
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hp₀ : 0 < p 0 := by norm_num [p]; linarith
  have hq₀ : 0 < q 0 := by norm_num [q]; linarith
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    (hp.continuousAt.tendsto.eventually_const_lt hp₀).filter_mono nhdsWithin_le_nhds,
    (hq.continuousAt.tendsto.eventually_const_lt hq₀).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hpPos hqPos
  intro r δ lam ν T A L D hT hT₁ hD hL
  have hϰone : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hPower128 : ϰ ^ (128 : ℕ) ≤ 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le hϰone (by decide)).trans hϰ.2.le
  have hInvR : 1 / r = ϰ ^ (128 : ℕ) := by
    change 1 / ϰ ^ (-(128 : ℤ)) = _
    rw [one_div, zpow_neg, inv_inv]
    rfl
  have hδr : 2 * δ ≤ 1 / r := by
    rw [hInvR, show δ = (ϰ ^ (128 : ℕ)) ^ (2 : ℕ) by rw [← pow_mul]; rfl]
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hPower128])
      (pow_nonneg hϰ.1.le 128)).trans_eq (one_mul _)
  have hδLam : δ ≤ lam := pow_le_pow_of_le_one hϰ.1.le hϰone (by decide)
  have hLam : 0 ≤ lam := pow_nonneg hϰ.1.le _
  have hRoughExp : 0 ≤ 1 / 2 - 10 * a - δ := hqPos.le
  have hRemExp : 0 ≤ ν - δ := hpPos.le
  have hUnit : 1 ≤ T ^ (-2 * lam) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (show -2 * lam ≤ 0 by linarith)
  have hLin : T ^ (-δ) * T ^ (-lam) ≤ T ^ (-2 * lam) := by
    rw [← Real.rpow_add hT]
    exact Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)
  have hDet : T ^ (-δ) * (T ^ (1 / 2 - 2 / r - δ) * A ^ 2) ≤
      T ^ (1 / 2 - 3 / r) * A ^ 2 := by
    rw [← mul_assoc, ← Real.rpow_add hT]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_ge hT hT₁
    rw [show 2 / r = 2 * (1 / r) by ring, show 3 / r = 3 * (1 / r) by ring]
    linarith
  have hRough : T ^ (-δ) * T ^ (1 / 2 - 10 * a) ≤ T ^ (-2 * lam) := by
    rw [← Real.rpow_add hT]
    exact (Real.rpow_le_one hT.le hT₁ (by linarith)).trans hUnit
  have hRem : T ^ (-δ) * T ^ ν ≤ T ^ (-2 * lam) := by
    rw [← Real.rpow_add hT]
    exact (Real.rpow_le_one hT.le hT₁ (by linarith)).trans hUnit
  let terms := T ^ (-lam) + (T ^ (1 / 2 - 2 / r - δ) * A ^ 2 + T ^ (1 / 2 - 10 * a)) + T ^ ν
  change L * terms ≤ _
  calc
    _ ≤ (D * T ^ (-δ)) * terms := mul_le_mul_of_nonneg_right hL (by dsimp only [terms]; positivity)
    _ = D * (T ^ (-δ) * T ^ (-lam) +
        (T ^ (-δ) * (T ^ (1 / 2 - 2 / r - δ) * A ^ 2) + T ^ (-δ) * T ^ (1 / 2 - 10 * a)) +
          T ^ (-δ) * T ^ ν) := by dsimp only [terms]; ring
    _ ≤ D * (T ^ (-2 * lam) +
        (T ^ (1 / 2 - 3 / r) * A ^ 2 + T ^ (-2 * lam)) + T ^ (-2 * lam)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hLin (add_le_add hDet hRough)) hRem) hD
    _ ≤ _ := by
      have hRegular : 0 ≤ T ^ (1 / 2 - 3 / r) * A ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hT.le _) (sq_nonneg A)
      nlinarith only [mul_nonneg hD hRegular]

/-- Internal assembly for the three actual connection terms. The three inputs are the
certified linear cap, deterministic cap, and a continuous represented local
remainder with its spatial supremum bound. -/
private theorem firstSlab_threeTerm_curvedJet_of_remainder_internal
    (S : YMHSetting n 𝔤 V) (C₀ ϰ a : ℝ) (cap τ : ℝ≥0) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (z : Split 𝔤 V) (Bext : ℝ → Torus2 → OneFormVal 𝔤)
    (w : ℝ → TestDual (NoiseSpace 𝔤 V)) (u : StepPath S)
    (fullA : ℝ → TestDual (OneFormVal 𝔤))
    (hCert : certifiedAt S ϰ cap τ χ ρ d Bext w)
    (hClosed : IsClosedStep S ϰ (τ : ℝ) χ ρ d w u)
    (hCap : IsCapPreparation S C₀ ϰ cap z d Bext)
    (hTauCap : (τ : ℝ) ≤ (cap : ℝ))
    (hFullA : EqOn u.U fullA (Icc 0 (τ : ℝ)))
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hCapOne : (cap : ℝ) ≤ 1)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    {t : ℝ} (ht : t ∈ Ioc 0 (τ : ℝ))
    {Cjet : ℝ} (hCjet : 0 < Cjet)
    (hJetU : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (u.U t) ≤
      ENNReal.ofReal (Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal *
        ((τ : ℝ) ^ (-lambda1Of ϰ) / 2)))
    {A Kdet Kgauss Rmax : ℝ} (hKdet : 0 < Kdet) (hKgauss : 0 < Kgauss)
    (hRmax : 0 ≤ Rmax)
    (hDet : ∃ f : C(Torus2, OneFormVal 𝔤), (⇑f = d.C t) ∧
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
        (fun s => Bext (t + s)) (torusContinuousTestDual f) ≤
        ENNReal.ofReal (Kdet * ((τ : ℝ) ^
          (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
          (τ : ℝ) ^ (1 / 2 - 10 * a))) *
          gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2)
    (hGaussian : ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ f : C(Torus2, OneFormVal 𝔤),
        covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) T B
          (torusContinuousTestDual f) ≤
          ENNReal.ofReal (Kgauss * ‖f‖) * gronwallPertLoss S C₀ T B 2)
    (hRemainder : ∃ R : C(Torus2, OneFormVal 𝔤),
      IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧ ‖R‖ ≤ Rmax) :
    ∃ Bslice Cslice R : C(Torus2, OneFormVal 𝔤),
      (∀ x, Bslice x = d.B t x) ∧ (∀ x, Cslice x = d.C t x) ∧
      (∀ x, Bslice x = Bext t x) ∧
      u.U t = fullA t ∧
      IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧ ‖R‖ ≤ Rmax ∧
      u.A t - torusContinuousTestDual Bslice =
        u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) ∧
      u.A t - torusContinuousTestDual Bslice =
        u.U t + torusContinuousTestDual Cslice + torusContinuousTestDual R ∧
      ∃ v : ℝ → Torus2 → OneFormVal 𝔤,
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (τ : ℝ)
          (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) v ∧
        covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) (τ : ℝ)
          (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) ≤
          ENNReal.ofReal (4 * (gronwallPertLoss S C₀ (τ : ℝ)
            (fun s => Bext (t + s)) 2).toReal *
            (Cjet * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
                ((τ : ℝ) ^ (-lambda1Of ϰ) / 2) +
              Kdet * ((τ : ℝ) ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
                (τ : ℝ) ^ (1 / 2 - 10 * a)) +
              Kgauss * Rmax)) := by
  classical
  obtain ⟨Bslice, Cslice, hBslice, hCslice, hDecomp, hExtEq, hFullEq, _, _⟩ :=
    firstSlabPerturbation_and_linearJet_internal (S := S) C₀ ϰ cap τ χ ρ d z Bext w u fullA
      hCert hClosed hCap hTauCap hFullA hκ hκ' hCapOne hC₀ ht
  obtain ⟨R, hRrep, hRbound⟩ := hRemainder
  have hBextSlice : ∀ x, Bslice x = Bext t x := by
    intro x
    calc
      Bslice x = d.B t x := hBslice x
      _ = Bext t x := by rw [hExtEq]
  obtain ⟨f, hf, hJetC⟩ := hDet
  have hfEq : f = Cslice := by
    apply ContinuousMap.ext
    intro x
    exact (congrFun hf x).trans (hCslice x).symm
  have hJetC' : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (torusContinuousTestDual Cslice) ≤
      ENNReal.ofReal (Kdet * ((τ : ℝ) ^
        (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
        (τ : ℝ) ^ (1 / 2 - 10 * a))) *
        gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2 := by
    simpa only [hfEq] using hJetC
  have hBaseFlow : IsYMFlowOn S (Ioc 0 (2 * (cap : ℝ))) Bext := hCap.2.2.1.1.2.1
  have hFlowSubset : Icc (0 : ℝ) (cap : ℝ) ⊆
      (fun s => t + s) ⁻¹' Ioc 0 (2 * (cap : ℝ)) := by
    intro s hs
    simp only [mem_preimage, mem_Ioc]
    constructor
    · linarith [ht.1, hs.1]
    · linarith [ht.2.trans hTauCap, hs.2]
  have hShiftFlow : IsYMFlowOn S (Icc 0 (cap : ℝ)) (fun s => Bext (t + s)) :=
    (hBaseFlow.comp_const_add t).mono hFlowSubset
  have hTauSubset : Icc (0 : ℝ) (τ : ℝ) ⊆ Icc 0 (cap : ℝ) :=
    Icc_subset_Icc_right hTauCap
  have hShiftFlowTau : IsYMFlowOn S (Icc 0 (τ : ℝ)) (fun s => Bext (t + s)) :=
    hShiftFlow.mono hTauSubset
  have hτpos : 0 < (τ : ℝ) := lt_of_lt_of_le ht.1 ht.2
  have hτone : (τ : ℝ) ≤ 1 := hTauCap.trans hCapOne
  have hκn : -kappaOf ϰ < 0 := neg_lt_zero.mpr hκ
  have hU₀ : u.U t ∈ negHolderSpace (-kappaOf ϰ) := by
    obtain ⟨_, _, _, _, _, _, hLinClosed, _⟩ := hClosed
    exact hLinClosed.1.1 t (Ioc_subset_Icc_self ht)
  have hLossFin := gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) hτpos hShiftFlowTau
  let L : ℝ := (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal
  have hLossEq : gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2 = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hLossFin).symm
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let M : ℝ := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  let X : ℝ := (τ : ℝ) ^ (-lambda1Of ϰ) / 2
  let P : ℝ := (τ : ℝ) ^ (1 / 2 - 2 / rOf ϰ - deltaLossOf ϰ) * A ^ 2 +
    (τ : ℝ) ^ (1 / 2 - 10 * a)
  let K₁ : ℝ := Cjet * M ^ 2 * L * X
  let K₂ : ℝ := Kdet * P * L
  let K₃ : ℝ := Kgauss * Rmax * L
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁, M, X]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, P]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have hJetCcap : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (torusContinuousTestDual Cslice) ≤ ENNReal.ofReal K₂ := by
    calc
      _ ≤ ENNReal.ofReal (Kdet * P) *
          gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2 := by
        simpa only [P] using hJetC'
      _ = ENNReal.ofReal K₂ := by
        rw [hLossEq]
        rw [← ENNReal.ofReal_mul (mul_nonneg hKdet.le (by dsimp [P]; positivity))]
  have hJetRraw := hGaussian hτpos hτone hShiftFlowTau R
  have hJetRcap : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (torusContinuousTestDual R) ≤ ENNReal.ofReal K₃ := by
    calc
      _ ≤ ENNReal.ofReal (Kgauss * ‖R‖) *
          gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2 := hJetRraw
      _ ≤ ENNReal.ofReal (Kgauss * Rmax) *
          gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2 :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRbound hKgauss.le)) le_rfl
      _ = ENNReal.ofReal K₃ := by
        rw [hLossEq]
        rw [← ENNReal.ofReal_mul (mul_nonneg hKgauss.le hRmax)]
  obtain ⟨vU, hvU⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hτpos hτone hShiftFlowTau hU₀).1
  have hC₀mem : torusContinuousTestDual Cslice ∈ negHolderSpace (-kappaOf ϰ) :=
    torusContinuousTestDual_mem_negHolderSpace hκn Cslice
  obtain ⟨vC, hvC⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hτpos hτone hShiftFlowTau hC₀mem).1
  have hR₀mem : torusContinuousTestDual R ∈ negHolderSpace (-kappaOf ϰ) :=
    torusContinuousTestDual_mem_negHolderSpace hκn R
  obtain ⟨vR, hvR⟩ := (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
    S hκ hκ' hτpos hτone hShiftFlowTau hR₀mem).1
  have hRrepEq : (u.state t).Aminus - u.U t = torusContinuousTestDual R :=
    hRrep.testDual_eq (isRepresentedBy_torusContinuousTestDual R)
  have hInitialEq : u.A t - torusContinuousTestDual Bslice =
      u.U t + torusContinuousTestDual Cslice + torusContinuousTestDual R := by
    rw [hDecomp, hRrepEq]
  have hSum := covariantHeatJetOrderTwoNormCurv_add_three_le_of_component_bounds
    S hκ hκ' hτpos hτone hShiftFlowTau hvU hvC hvR hK₁ hK₂ hK₃ hJetU hJetCcap hJetRcap
  have hTotalProp : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (τ : ℝ)
      (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice)
      (fun s x => (vU s x + vC s x) + vR s x) := by
    rw [hInitialEq]
    exact hSum.1
  have hFactor : 4 * (K₁ + K₂ + K₃) = 4 * L *
      (Cjet * M ^ 2 * X + Kdet * P + Kgauss * Rmax) := by
    dsimp [K₁, K₂, K₃]
    ring
  have hTotalJet : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) ≤
      ENNReal.ofReal (4 * L * (Cjet * M ^ 2 * X + Kdet * P + Kgauss * Rmax)) := by
    calc
      _ ≤ ENNReal.ofReal (4 * (K₁ + K₂ + K₃)) := by
        simpa only [← hInitialEq] using hSum.2.1
      _ = ENNReal.ofReal (4 * L * (Cjet * M ^ 2 * X + Kdet * P + Kgauss * Rmax)) := by
        rw [hFactor]
  refine ⟨Bslice, Cslice, R, ?_, ?_, hBextSlice, hFullEq, hRrep, hRbound,
    hDecomp, hInitialEq, ?_⟩
  · exact hBslice
  · exact hCslice
  · exact ⟨(fun s x => (vU s x + vC s x) + vR s x), hTotalProp, hTotalJet⟩

open MeasureTheory Proofs in
/-- Assemble the selected-slab connection heat jet. The threshold for `C₀` is chosen before
the iteration exponents, and the event for `ϰ` is chosen before the local remainder constant. -/
theorem eventually_firstSlab_connection_budget_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {γ₀ a : ℝ}, 2 < γ₀ → 0 < a → a < 1 / 20 →
      ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ∀ Krem : ℝ, 0 ≤ Krem →
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K₀ > (0 : ℝ),
        ∀ {τ : ℝ≥0} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S}
          {z : Split 𝔤 V} {Bext : ℝ → Torus2 → OneFormVal 𝔤}
          {w : ℝ → TestDual (NoiseSpace 𝔤 V)} {u : StepPath S}
          {fullA : ℝ → TestDual (OneFormVal 𝔤)},
          (τ : ℝ) ∈ Ioc 0 ε → (τ : ℝ) ≤ (cap : ℝ) →
          IsCapPreparation S C₀ ϰ cap z d Bext →
          PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          certifiedAt S ϰ cap τ χ ρ d Bext w →
          IsClosedStep S ϰ (τ : ℝ) χ ρ d w u →
          EqOn u.U fullA (Icc 0 (τ : ℝ)) → (cap : ℝ) ≤ 1 →
          (∀ t ∈ Ioc 0 (τ : ℝ),
            ∃ R : C(Torus2, OneFormVal 𝔤),
              IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
                ‖R‖ ≤ Krem * (τ : ℝ) ^
                  ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)) →
          ∀ t ∈ Ioc 0 (τ : ℝ),
            ∃ Bslice Cslice R : C(Torus2, OneFormVal 𝔤),
              (∀ x, Bslice x = d.B t x) ∧ (∀ x, Cslice x = d.C t x) ∧
              (∀ x, Bslice x = Bext t x) ∧ u.U t = fullA t ∧
              IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
              ‖R‖ ≤ Krem * (τ : ℝ) ^
                ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) ∧
              u.A t - torusContinuousTestDual Bslice =
                u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) ∧
              u.A t - torusContinuousTestDual Bslice =
                u.U t + torusContinuousTestDual Cslice + torusContinuousTestDual R ∧
              ∃ v : ℝ → Torus2 → OneFormVal 𝔤,
                IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (τ : ℝ)
                  (fun s => Bext (t + s))
                  (u.A t - torusContinuousTestDual Bslice) v ∧
                covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
                  (τ : ℝ) (fun s => Bext (t + s))
                  (u.A t - torusContinuousTestDual Bslice) ≤
                  ENNReal.ofReal (K₀ * ((τ : ℝ) ^ (1 / 2 - 3 / rOf ϰ) *
                    ((eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
                      (ENNReal.ofReal (rOf ϰ)) volume).toReal) ^ 2 +
                    (τ : ℝ) ^ (-2 * lambda1Of ϰ))) := by
  obtain ⟨Cjet, hCjet, hLinearUniform⟩ :=
    exists_firstSlabPerturbation_and_linearJet_uniform_internal (S := S)
  obtain ⟨D, hD, hShiftLoss⟩ := exists_selectedSlab_shifted_connection_loss_le S
  filter_upwards [eventually_ge_atTop (108 * ‖S.bracket.toContinuousBilinearMap‖),
    eventually_exists_preparedConnection_slice_jet_uniform_internal S,
    eventually_covariantHeatJetOrderTwoNormCurv_le_uniform_in_kappa S]
    with C₀ hC₀ hDetEvent hGaussEvent
  intro γ₀ a hγ₀ ha ha20
  filter_upwards [hDetEvent hγ₀ ha, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_selectedSlab_connection_coefficients_le hγ₀ ha20]
    with ϰ hDetEvent hϰ hAbsorbEvent
  intro Krem hKrem
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)).trans_lt hϰ.2
  obtain ⟨ε, hε, Kdet, hKdet, hDet⟩ := hDetEvent
  obtain ⟨Kgauss, hKgauss, hGaussian⟩ := hGaussEvent (kappaOf ϰ) hκ hκ'
  let M : ℝ := max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)
  let Kbase : ℝ := max (Cjet * M ^ 2) (max Kdet (Kgauss * Krem))
  let K₀ : ℝ := 12 * D * Kbase
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hKbase : 0 < Kbase :=
    lt_of_lt_of_le (mul_pos hCjet (sq_pos_of_pos hMpos)) (le_max_left _ _)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨ε, hε, K₀, hK₀, ?_⟩
  intro τ cap χ ρ d z Bext w u fullA hτε hτcap hCap hSlab hCert hClosed hFullA
    hCapOne hRemainder t ht
  have hτpos : 0 < (τ : ℝ) := hτε.1
  have hτone : (τ : ℝ) ≤ 1 := hτε.2.trans (hε.2.trans (by norm_num))
  have hC₀nonneg : 0 ≤ C₀ :=
    (mul_nonneg (by norm_num) (norm_nonneg S.bracket.toContinuousBilinearMap)).trans hC₀
  have hκle : kappaOf ϰ ≤ (1 / 2 : ℝ) ^ (64 : ℕ) :=
    pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by
    have h := hκle.trans (by norm_num : (1 / 2 : ℝ) ^ (64 : ℕ) ≤ 1 / 2)
    rw [roughDataWeightOf]
    linarith only [h]
  let δ : ℝ := deltaLossOf ϰ
  let lam : ℝ := lambda1Of ϰ
  let r : ℝ := rOf ϰ
  let ν : ℝ := (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ
  let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
  let A := (eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume).toReal
  have hDetAt := hDet hτε hτcap hCap hSlab
  obtain ⟨_, _, _, _, _, _, _, _, hJetU⟩ :=
    hLinearUniform C₀ ϰ cap τ χ ρ d z Bext w u fullA hCert hClosed hCap
      hτcap hFullA hκ hκ' hCapOne hC₀ ht
  have hShiftAt := hShiftLoss (C₀ := C₀) (ϰ := ϰ) (τ := (τ : ℝ))
    (cap := cap) hC₀nonneg hϰ.1.le hWeight hτpos hτone hτcap hCap
  have hLoss := (hShiftAt.2 t ht).2
  let L : ℝ := (gronwallPertLoss S C₀ (τ : ℝ) (fun s => Bext (t + s)) 2).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLossReal : L ≤ D * (τ : ℝ) ^ (-δ) := by
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoss
    have hNonneg : 0 ≤ D * (τ : ℝ) ^ (-δ) := by positivity
    simpa only [L, ENNReal.toReal_ofReal hNonneg, δ] using hReal
  have hAbsorb := hAbsorbEvent (T := (τ : ℝ)) (A := A) (L := L) (D := D)
    hτpos hτone hD.le hLossReal
  obtain ⟨f, hf, hJetC⟩ := hDetAt t ht
  obtain ⟨R, hRrep, hRbound⟩ := hRemainder t ht
  have hRmax : 0 ≤ Krem * (τ : ℝ) ^ ν :=
    mul_nonneg hKrem (Real.rpow_nonneg hτpos.le _)
  have hAssembly := firstSlab_threeTerm_curvedJet_of_remainder_internal
    (S := S) C₀ ϰ a cap τ χ ρ d z Bext w u fullA hCert hClosed hCap hτcap hFullA
    hκ hκ' hCapOne hC₀ ht hCjet hJetU
    (A := A) (Kdet := Kdet) (Kgauss := Kgauss)
    (Rmax := Krem * (τ : ℝ) ^ ν) hKdet hKgauss hRmax
    ⟨f, hf, hJetC⟩ hGaussian ⟨R, hRrep, by simpa [ν] using hRbound⟩
  rcases hAssembly with ⟨Bslice, Cslice, R', hB, hC, hBext, hFullEq,
    hRrep', hRbound', hDecomp, hTotalEq, ⟨v, hProp, hJet⟩⟩
  let Q : ℝ := (τ : ℝ) ^ (-lam)
  let P : ℝ := (τ : ℝ) ^ (1 / 2 - 2 / r - δ) * A ^ 2 +
    (τ : ℝ) ^ (1 / 2 - 10 * a)
  let Vrem : ℝ := (τ : ℝ) ^ ν
  let budget : ℝ := (τ : ℝ) ^ (1 / 2 - 3 / r) * A ^ 2 +
    (τ : ℝ) ^ (-2 * lam)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hVrem : 0 ≤ Vrem := by dsimp [Vrem]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hLinCoeff : Cjet * M ^ 2 ≤ Kbase := le_max_left _ _
  have hDetCoeff : Kdet ≤ Kbase :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hRemCoeff : Kgauss * Krem ≤ Kbase :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hTerm1 : Cjet * M ^ 2 * (Q / 2) ≤ Kbase * Q := by
    calc
      _ ≤ Kbase * (Q / 2) := mul_le_mul_of_nonneg_right hLinCoeff (by positivity)
      _ ≤ Kbase * Q := by nlinarith [hKbase.le, hQ]
  have hTerm2 : Kdet * P ≤ Kbase * P := mul_le_mul_of_nonneg_right hDetCoeff hP
  have hTerm3 : Kgauss * (Krem * Vrem) ≤ Kbase * Vrem := by
    calc
      _ = (Kgauss * Krem) * Vrem := by ring
      _ ≤ Kbase * Vrem := mul_le_mul_of_nonneg_right hRemCoeff hVrem
  have hBracket : Cjet * M ^ 2 * (Q / 2) + Kdet * P + Kgauss * (Krem * Vrem) ≤
      Kbase * (Q + P + Vrem) := by
    calc
      _ ≤ (Kbase * Q + Kbase * P) + Kbase * Vrem :=
        add_le_add (add_le_add hTerm1 hTerm2) hTerm3
      _ = Kbase * (Q + P + Vrem) := by ring
  have hJetReal : 4 * L * (Cjet * M ^ 2 * (Q / 2) + Kdet * P +
      Kgauss * (Krem * Vrem)) ≤ K₀ * budget := by
    calc
      _ ≤ 4 * L * (Kbase * (Q + P + Vrem)) :=
        mul_le_mul_of_nonneg_left hBracket (by positivity)
      _ = 4 * Kbase * (L * (Q + P + Vrem)) := by ring
      _ ≤ 4 * Kbase * (3 * D * budget) :=
        mul_le_mul_of_nonneg_left (by simpa [Q, P, Vrem, δ, lam, r, ν, budget] using hAbsorb)
          (by positivity)
      _ = K₀ * budget := by dsimp [K₀]; ring
  have hJetFinal : covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
      (τ : ℝ) (fun s => Bext (t + s)) (u.A t - torusContinuousTestDual Bslice) ≤
      ENNReal.ofReal (K₀ * budget) := by
    calc
      _ ≤ ENNReal.ofReal (4 * L * (Cjet * M ^ 2 * (Q / 2) + Kdet * P +
        Kgauss * (Krem * Vrem))) := by
          simpa [L, M, Q, P, Vrem, δ, lam, r, ν] using hJet
      _ ≤ ENNReal.ofReal (K₀ * budget) := ENNReal.ofReal_le_ofReal hJetReal
  exact ⟨Bslice, Cslice, R', hB, hC, hBext, hFullEq, hRrep',
    by simpa [ν] using hRbound', hDecomp, hTotalEq, ⟨v, hProp, hJetFinal⟩⟩

open MeasureTheory in
/-- The selected-slab connection jet for fixed iteration exponents and remainder constant. -/
theorem eventually_firstSlab_connection_budget_of_represented_remainder_internal
    (S : YMHSetting n 𝔤 V) {γ₀ a : ℝ} (hγ₀ : 2 < γ₀)
    (ha : 0 < a) (ha20 : a < 1 / 20) (Krem : ℝ) (hKrem : 0 ≤ Krem) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ ε ∈ Ioc (0 : ℝ) (1 / 128), ∃ K₀ > (0 : ℝ),
        ∀ {τ : ℝ≥0} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} {d : Prepared S}
          {z : Split 𝔤 V} {Bext : ℝ → Torus2 → OneFormVal 𝔤}
          {w : ℝ → TestDual (NoiseSpace 𝔤 V)} {u : StepPath S}
          {fullA : ℝ → TestDual (OneFormVal 𝔤)},
          (τ : ℝ) ∈ Ioc 0 ε → (τ : ℝ) ≤ (cap : ℝ) →
          IsCapPreparation S C₀ ϰ cap z d Bext →
          PreparedSlabBounds S C₀ ϰ a γ₀ cap z d →
          certifiedAt S ϰ cap τ χ ρ d Bext w →
          IsClosedStep S ϰ (τ : ℝ) χ ρ d w u →
          EqOn u.U fullA (Icc 0 (τ : ℝ)) → (cap : ℝ) ≤ 1 →
          (∀ t ∈ Ioc 0 (τ : ℝ),
            ∃ R : C(Torus2, OneFormVal 𝔤),
              IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
                ‖R‖ ≤ Krem * (τ : ℝ) ^
                  ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ)) →
          ∀ t ∈ Ioc 0 (τ : ℝ),
            ∃ Bslice Cslice R : C(Torus2, OneFormVal 𝔤),
              (∀ x, Bslice x = d.B t x) ∧ (∀ x, Cslice x = d.C t x) ∧
              (∀ x, Bslice x = Bext t x) ∧ u.U t = fullA t ∧
              IsRepresentedBy ((u.state t).Aminus - u.U t) R ∧
              ‖R‖ ≤ Krem * (τ : ℝ) ^
                ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) ∧
              u.A t - torusContinuousTestDual Bslice =
                u.U t + torusContinuousTestDual Cslice + ((u.state t).Aminus - u.U t) ∧
              u.A t - torusContinuousTestDual Bslice =
                u.U t + torusContinuousTestDual Cslice + torusContinuousTestDual R ∧
              ∃ v : ℝ → Torus2 → OneFormVal 𝔤,
                IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (τ : ℝ)
                  (fun s => Bext (t + s))
                  (u.A t - torusContinuousTestDual Bslice) v ∧
                covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ)
                  (τ : ℝ) (fun s => Bext (t + s))
                  (u.A t - torusContinuousTestDual Bslice) ≤
                  ENNReal.ofReal (K₀ * ((τ : ℝ) ^ (1 / 2 - 3 / rOf ϰ) *
                    ((eLpNorm (fun x => S.ρ (d.g 0 x) (z.Hplus x))
                      (ENNReal.ofReal (rOf ϰ)) volume).toReal) ^ 2 +
                    (τ : ℝ) ^ (-2 * lambda1Of ϰ))) := by
  filter_upwards [eventually_firstSlab_connection_budget_uniform_internal S] with C₀ hC₀
  filter_upwards [hC₀ hγ₀ ha ha20] with ϰ hϰ
  exact hϰ Krem hKrem

end YangMillsGlobal

end
