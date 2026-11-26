module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section11.CertifiedAt
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.IsClosedStep
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section11.StepPath
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
public import YangMillsGlobal.Global.InitialClassHorizon
public import YangMillsGlobal.Heat.RoughPropagation

import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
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
  obtain ⟨Cjet, hCjet, hJet⟩ :=
    exists_covariantHeatJetOrderTwoNormCurv_le_gronwallPertLoss_of_horizon_le
      (n := n) (𝔤 := 𝔤) (V := V)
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
    Cjet, hCjet, ?_⟩
  exact hJetBoundU.trans (ENNReal.ofReal_le_ofReal hFinalFactorU)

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

end YangMillsGlobal

end
