/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRemainder

import Mathlib.Analysis.Normed.Group.Tannery
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Section8.LocalPropMain
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.LocalAssemblyRemainders
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.LocalCutoffRecovery
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Uniform remainder bounds and identification for ordinary closed steps -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C4 support). Identify two tested limits at a shared time. -/
private theorem closedRestart_uniformLimit_eq_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {κ t : ℝ} {I : Set ℝ}
    {F G : ℕ → ℝ → TestDual E} {u v : ℝ → TestDual E}
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (ht : t ∈ I)
    (hu : TendstoNegHolderUniformlyOn (-κ) I F u atTop)
    (hv : TendstoNegHolderUniformlyOn (-κ) I G v atTop)
    (hCut : ∀ m, F m t = G m t) : u t = v t := by
  apply LinearMap.ext
  intro φ
  exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht hu φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht hv φ).congr
      fun m => congrArg (fun f => f φ) (hCut m).symm)

/-- Internal (#100; C4 support). Closed steps on the same data agree at positive times. -/
@[expose] def closedRestart_eqOn_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ : ℝ} {χ ρ : ℝ → ℝ} {cap τ : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    {w : ℝ → TestDual Noise} {u v : StepPath S},
    0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → 0 < τ → τ ≤ cap →
    IsPrepared S ϰ cap z d →
    IsClosedStep S ϰ τ χ ρ d w u → IsClosedStep S ϰ τ χ ρ d w v →
    ∀ t ∈ Ioc (0 : ℝ) (τ : ℝ),
      u.A t = v.A t ∧ u.H t = v.H t ∧ u.U t = v.U t ∧ u.Z t = v.Z t ∧
        u.state t = v.state t

/-- Internal (#100; C4 support). Identify the solution, linear limit and restart split. -/
theorem closedRestart_eqOn_internal_thm (S : YMHSetting n 𝔤 V) :
    closedRestart_eqOn_internal S := by
  classical
  intro ϰ χ ρ cap τ z d w u v hκ hκHalf hτ hτcap hPrep hu hv t ht
  have hκ₂ : kappaOf ϰ ≤ 2 := hκHalf.le.trans (by norm_num)
  have hTcap : (τ : ℝ) ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  obtain ⟨_, _, _, _, _, _, _, _, hB, _, _, _, _, _, _, hq, _, hp⟩ := hPrep
  have hFlow := hB.mono_horizon (NNReal.coe_pos.mpr hτ) hTcap
  have hq := IsCovHeatKernelCurv.mono_horizon S S.bracket hTcap hq
  have hp := IsFundamentalSolOn.mono_horizon hTcap hp
  obtain ⟨_, _, _, _, _, huLimit, huLin, huState⟩ := hu
  obtain ⟨_, _, _, _, _, hvLimit, hvLin, hvState⟩ := hv
  obtain ⟨hNoise, huLimit⟩ := huLimit d.B hFlow d.q hq d.p hp
  choose ξ ζ hξζ using hNoise
  obtain ⟨hSol, huLimit⟩ := huLimit ξ ζ hξζ
  choose Aε Hε hSol using hSol
  let a (m : ℕ) := (hSol m).2.2.2.2.1.choose
  let b (m : ℕ) := (hSol m).2.2.2.2.2.1.choose
  have hRep (m : ℕ) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (τ : ℝ)) :
      IsRepresentedBy (a m s) (Aε m s) ∧ IsRepresentedBy (b m s) (Hε m s) :=
    ⟨(hSol m).2.2.2.2.1.choose_spec.2.2 s hs, (hSol m).2.2.2.2.2.1.choose_spec.2.2 s hs⟩
  obtain ⟨huA, huH⟩ := huLimit Aε Hε hSol a b hRep
  obtain ⟨hvA, hvH⟩ := (hvLimit d.B hFlow d.q hq d.p hp).2 ξ ζ hξζ |>.2 Aε Hε hSol a b hRep
  have hA := closedRestart_uniformLimit_eq_internal hκ hκ₂ ht huA hvA fun _ => rfl
  have hH := closedRestart_uniformLimit_eq_internal hκ hκ₂ ht huH hvH fun _ => rfl
  obtain ⟨_, _, _, _, F, G, hFG, huU, huZ⟩ := huLin
  obtain ⟨_, _, _, _, F', G', hFG', hvU, hvZ⟩ := hvLin
  have ht' : t ∈ Icc (0 : ℝ) (τ : ℝ) := Ioc_subset_Icc_self ht
  have hU := closedRestart_uniformLimit_eq_internal hκ hκ₂ ht' huU hvU fun m =>
    ((hFG m).2.2.2.2 t ht).1.testDual_eq ((hFG' m).2.2.2.2 t ht).1
  have hZ := closedRestart_uniformLimit_eq_internal hκ hκ₂ ht' huZ hvZ fun m =>
    ((hFG m).2.2.2.2 t ht).2.testDual_eq ((hFG' m).2.2.2.2 t ht).2
  obtain ⟨huAp, huHp, huAm, huHm⟩ := huState t ht
  obtain ⟨hvAp, hvHp, hvAm, hvHm⟩ := hvState t ht
  have hAp := huAp.trans hvAp.symm
  have hHp := huHp.trans hvHp.symm
  have hAm := huAm.testDual_eq (hAp.symm ▸ hvAm)
  have hHm := huHm.testDual_eq (hHp.symm ▸ hvHm)
  have hAminus : (u.state t).Aminus = (v.state t).Aminus := by
    simpa only [hA, sub_sub_cancel] using congrArg (v.A t - ·) hAm
  have hHminus : (u.state t).Hminus = (v.state t).Hminus := by
    simpa only [hH, sub_sub_cancel] using congrArg (v.H t - ·) hHm
  refine ⟨hA, hH, hU, hZ, ?_⟩
  revert hAp hHp hAminus hHminus
  cases u.state t
  cases v.state t
  simp only [Split.mk.injEq]
  exact fun hAp hHp hAminus hHminus => ⟨hAp, hHp, hAminus, hHminus⟩

/-- Internal (#100; C4 support). Bound both remainders with a common restart ceiling. -/
@[expose] def closedStepRemaindersAtThreshold_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₁ > (0 : ℝ), ∃ Krem : ℝ → ℝ, (∀ β, 0 < Krem β) ∧
    ∀ ε ∈ Ioc (0 : ℝ) ε₁, ∀ δ > (0 : ℝ), ∀ ρ ∈ mollifierClass,
    ∀ {z : Split 𝔤 V} {L : ℕ}, IsLAdmissible S ϰ a ε δ γ₀ L z →
      let cap := capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L
      ∀ {τ : ℝ≥0} {d : Prepared S} {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise},
        0 < τ → τ ≤ cap → IsPrepared S ϰ cap z d →
        InitialClass S (kappaOf ϰ) τ d.A₀ d.H₀ →
        lossFactor S C₀ ϰ τ d.B ≤ ENNReal.ofReal ((τ : ℝ) ^ (-deltaLossOf ϰ)) →
        let h := fun y => S.ρ (d.g 0 y) (z.Hplus y)
        IsHiggsDataSplit (rOf ϰ) d.H₀ h d.Hrough →
        max (eLpNorm h (ENNReal.ofReal (rOf ϰ)) volume)
          (covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) τ d.B d.Hrough) ≤
            ENNReal.ofReal ((τ : ℝ) ^ (-γ₀⁻¹)) →
        PathwiseLinearFacts S ϰ τ χ ρ d w →
        certifiedAt S ϰ cap τ χ ρ d Bext w →
        ∃ u : StepPath S, IsClosedStep S ϰ τ χ ρ d w u ∧
          ∀ β, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
            RemainderBounds S ϰ ε δ γ₀ (Krem β) τ β u

/-- Internal (#100; C4 support). Evaluate convergence of solution norms on one dyadic block. -/
private theorem uniformRemainder_solNorm_tendsto_at_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → Conn}
    {T α η : ℝ} {F : ℕ → ℕ → ℝ → Torus2 → E} {G : ℕ → ℝ → Torus2 → E}
    (h : Tendsto (fun m => solNorm act B T α η (F m - G)) atTop (𝓝 0))
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    Tendsto (fun m => F m j t x) atTop (𝓝 (G j t x)) := by
  let c := ENNReal.ofReal (t ^ (η / 2)) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α))
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun m => c * solNorm act B T α η (F m - G)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hc)
  have hPoint (m : ℕ) : ‖F m j t x - G j t x‖ₑ ≤ c * solNorm act B T α η (F m - G) := by
    have hWord := enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (α := α) (η := η)
      (f := (F m - G) j) (w := []) (M := (2 : ℝ) ^ j) (by positivity) (by decide) ht x
    simp only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl, Nat.cast_zero,
      add_zero, schauderWeightedField, enorm_smul, Pi.sub_apply,
      Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _)] at hWord
    have hMul : ENNReal.ofReal (t ^ (η / 2)) * ENNReal.ofReal (t ^ (-η / 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← Real.rpow_add ht.1,
        show η / 2 + -η / 2 = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    have hBound := hWord.trans (mul_le_mul_right ((solNorm_le_iff α η (F m - G)).1 le_rfl j hj) _)
    have hScaled := mul_le_mul_right hBound (ENNReal.ofReal (t ^ (η / 2)))
    rw [← mul_assoc, hMul, one_mul, ← mul_assoc] at hScaled
    exact hScaled
  have hENorm : Tendsto (fun m => ‖F m j t x - G j t x‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hPoint
  exact tendsto_iff_norm_sub_tendsto_zero.2 (by
    simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_enorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hENorm)

/-- Internal (#100; C4 support). Pass the dyadic series identity to the reconstructed limit. -/
private theorem uniformRemainder_hasSum_limit_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → Conn}
    {T ν Q : ℝ} {F : ℕ → ℕ → ℝ → Torus2 → E} {G : ℕ → ℝ → Torus2 → E}
    {R : ℕ → C(Icc (0 : ℝ) T × Torus2, E)} {U : C(Icc (0 : ℝ) T × Torus2, E)}
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hν : 0 < ν) (hQ : 0 ≤ Q)
    (hBound : ∀ m, solNorm act B T ν 0 (F m) ≤ ENNReal.ofReal Q)
    (hG : solNorm act B T ν 0 G < ⊤)
    (hConv : ∀ (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t, t ∈ Ioc 0 T → ∀ x,
      Tendsto (fun m => F m j t x) atTop (𝓝 (G j t x)))
    (hR : Tendsto R atTop (𝓝 U)) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hSum : ∀ m, HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => F m j t x)
      (R m (⟨t, Ioc_subset_Icc_self ht⟩, x))) :
    HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => G j t x)
      (U (⟨t, Ioc_subset_Icc_self ht⟩, x)) := by
  let J := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  obtain ⟨j₀, hj₀⟩ := exists_lowDyadicScale_eq_two_pow hT hShort
  let e : ℕ ≃ J :=
    { toFun := fun k => ⟨j₀ + k, by rw [hj₀]; exact pow_le_pow_right₀ (by norm_num) (by omega)⟩
      invFun := fun k => k - j₀
      left_inv := fun k => by simp
      right_inv := fun k => by
        have hk : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ k.val := hj₀.symm.le.trans k.property
        exact Subtype.ext (Nat.add_sub_of_le
          ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk)) }
  let b (j : J) := Q * ((2 : ℝ) ^ (j : ℕ)) ^ (-ν)
  have hb : Summable b := by
    apply e.summable_iff.1
    have he (k : ℕ) : b (e k) = Q * ((2 : ℝ) ^ j₀) ^ (-ν) * ((2 : ℝ) ^ (-ν)) ^ k := by
      change Q * ((2 : ℝ) ^ (j₀ + k)) ^ (-ν) = _
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity), mul_assoc Q]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (k : ℝ)]
    simp only [Function.comp_def, he]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν))).mul_left _
  have hDom (m : ℕ) (j : J) : ‖F m j t x‖ ≤ b j := by
    have h := enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (α := ν) (η := 0)
      (f := F m j) (M := (2 : ℝ) ^ (j : ℕ)) (w := []) (by positivity) (by decide) ht x
    simp only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl, Nat.cast_zero,
      add_zero, schauderWeightedField, neg_zero, zero_div, Real.rpow_zero, one_smul] at h
    apply (ENNReal.ofReal_le_ofReal_iff (by dsimp [b]; positivity)).mp
    dsimp only [b]
    rw [ofReal_norm, mul_comm Q, ENNReal.ofReal_mul (by positivity)]
    exact h.trans (mul_le_mul_right ((solNorm_le_iff ν 0 (F m)).mp (hBound m) j j.property) _)
  have hLim := tendsto_tsum_of_dominated_convergence hb (fun j => hConv j t ht x)
    (.of_forall hDom)
  have hEval := ((continuous_eval_const (⟨t, Ioc_subset_Icc_self ht⟩, x)).tendsto U)
    |>.comp hR
  have heq : (∑' j : J, G j t x) = U (⟨t, Ioc_subset_Icc_self ht⟩, x) :=
    tendsto_nhds_unique hLim (hEval.congr fun m => (hSum m).tsum_eq.symm)
  have hSat := summable_norm_reconstruction_of_solNorm_ne_top (act := act) (B := B)
    (lam := 1 - ν) hT hShort (sub_lt_self _ hν) G (by simpa only [sub_sub_cancel] using hG.ne) ht x
  rw [← heq]
  exact hSat.of_norm.hasSum

/-- Internal (#100; C4 support). Extract the cutoff equations and closed-slab first jet. -/
private theorem uniformRemainder_cutoff_linear_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#100; C4 support). The deterministic correction has a uniform parabolic size. -/
private theorem uniformRemainder_det_bound_internal (S : YMHSetting n 𝔤 V)
    {ϰ γ₀ T K : ℝ} {B C : ℝ → Torus2 → Conn} {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    {A R : ℝ≥0∞} (hT : 0 < T) (hT₁ : T ≤ 1) (hK : 0 < K)
    (hPar : 0 ≤ 1 - kappaOf ϰ - deltaLossOf ϰ - 2 * γ₀⁻¹)
    (hr : 2 / rOf ϰ ≤ kappaOf ϰ) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSize : max A R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)))
    (hNorm : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
      ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
        (ENNReal.ofReal (T ^ (1 / 2 - 2 / rOf ϰ)) * A ^ 2 +
          ENNReal.ofReal (T ^ (1 / 2 - kappaOf ϰ)) * R ^ 2)) :
    ∀ t ∈ Ioc 0 T, ∀ x, ‖C t x‖ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
  let g := T ^ (-γ₀⁻¹)
  have hPow : ENNReal.ofReal (T ^ (1 / 2 - 2 / rOf ϰ)) ≤
      ENNReal.ofReal (T ^ (1 / 2 - kappaOf ϰ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith))
  have hA : A ^ 2 ≤ ENNReal.ofReal g ^ 2 := pow_le_pow_left' ((le_max_left _ _).trans hSize) 2
  have hR : R ^ 2 ≤ ENNReal.ofReal g ^ 2 := pow_le_pow_left' ((le_max_right _ _).trans hSize) 2
  have hBound := hNorm.trans (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' hPow hA) (mul_le_mul' le_rfl hR)))
  have hFinal : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
      ENNReal.ofReal ((2 * K) * T ^ (-(1 / 2 : ℝ))) := by
    refine hBound.trans ?_
    have hg : 0 ≤ g := Real.rpow_nonneg hT.le _
    simp (disch := positivity) only [← ENNReal.ofReal_pow hg, ← ENNReal.ofReal_mul,
      ← ENNReal.ofReal_add]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [g]
    rw [← two_mul]
    have hProd : T ^ (-deltaLossOf ϰ) * T ^ (1 / 2 - kappaOf ϰ) * (T ^ (-γ₀⁻¹)) ^ 2 =
        T ^ (1 / 2 - kappaOf ϰ - deltaLossOf ϰ - 2 * γ₀⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_add hT, ← Real.rpow_add hT]
      congr 1
      push_cast
      ring
    calc
      _ = (2 * K) * (T ^ (-deltaLossOf ϰ) * T ^ (1 / 2 - kappaOf ϰ) * (T ^ (-γ₀⁻¹)) ^ 2) := by ring
      _ ≤ _ := by
        rw [hProd]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by linarith)) (by positivity)
  intro t ht x
  obtain ⟨f, hf, hNorm⟩ := exists_continuousMap_connection_restart_le S hB hSol ht
  rw [← hf]
  refine (f.norm_coe_le_norm x).trans ?_
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (by simpa only [ofReal_norm] using hNorm.trans hFinal)

/-- Internal (#100; C4 support). Choose the parameter range for the deterministic correction. -/
private theorem uniformRemainder_parameter_range_internal {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ ∈ Ioo 0 (1 / 64) ∧
      0 ≤ 1 - kappaOf ϰ - deltaLossOf ϰ - 2 * γ₀⁻¹ ∧ 2 / rOf ϰ ≤ kappaOf ϰ := by
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ϰ < (1 - 2 * γ₀⁻¹) / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64), hSmall] with ϰ hϰ hSmall
  have hϰ₁ := hϰ.2.le.trans (by norm_num : (1 : ℝ) / 64 ≤ 1)
  have hκ : kappaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
  have hd : deltaLossOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
  refine ⟨hϰ, by linarith only [hSmall, hκ, hd], ?_⟩
  have hr : (rOf ϰ)⁻¹ = (kappaOf ϰ) ^ 2 := by
    rw [rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  rw [div_eq_mul_inv, hr, pow_two, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hϰ.1.le _) (by linarith [hϰ.2])

/-- Internal (#100; C4 support). The jet multiplier for an action and correction bound. -/
private noncomputable def uniformRemainder_jetFactor_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (D : ℝ) : ℝ :=
  1 + 128 * ‖act.toContinuousBilinearMap‖ * D

/-- Internal (#100; C4 support). The jet multiplier is positive for a nonnegative correction. -/
private theorem uniformRemainder_jetFactor_pos_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {D : ℝ} (hD : 0 ≤ D) : 0 < uniformRemainder_jetFactor_internal act D := by
  unfold uniformRemainder_jetFactor_internal
  positivity

/-- Internal (#100; C4 support). Project a closed step's identified and controlled local series. -/
private theorem uniformRemainder_jetTail_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B C : ℝ → Torus2 → Conn}
    {t T ν Q D M : ℝ} {f : ℕ → ℝ → Torus2 → E} {J : ℕ} {u : TestDual E} {F : Torus2 → E}
    (ht : t ∈ Ioc 0 T) (hShort : T ≤ 1 / 128) (hν : 0 < ν) (hQ : 0 < Q) (hD : 0 ≤ D)
    (hM : uniformRemainder_jetFactor_internal act D ≤ M)
    (hJ : lowDyadicScale T = (2 : ℝ) ^ J) (hB : Continuous (B t)) (hBC : Continuous (B t + C t))
    (hC : ∀ x, ‖C t x‖ ≤ D * T ^ (-(1 / 2 : ℝ)))
    (hf : solNorm act B T ν 0 f ≤ ENNReal.ofReal Q)
    (hRep : IsRepresentedBy u F)
    (hSum : ∀ x, HasSum (fun j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j} => f j t x) (F x)) :
    ∃ g : ℕ → Torus2 → E, IsDyadicSum J g u ∧
      dyadicJetBound (covD act (B t + C t)) J ν g ≤ ENNReal.ofReal (6 * (M * Q)) := by
  let I := {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}
  have hIndex (k : ℕ) : lowDyadicScale T ≤ (2 : ℝ) ^ (J + k) := by
    rw [hJ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let e : ℕ ≃ I :=
    { toFun := fun k => ⟨J + k, hIndex k⟩
      invFun := fun k => k - J
      left_inv := fun k => by simp
      right_inv := fun k => by
        have hk : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ k.val := hJ.symm.le.trans k.property
        exact Subtype.ext (Nat.add_sub_of_le
          ((pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk)) }
  have hM₁ : 1 ≤ M := (le_add_of_nonneg_right (by positivity :
    0 ≤ 128 * ‖act.toContinuousBilinearMap‖ * D)).trans hM
  have hMQ : 0 < M * Q := mul_pos (zero_lt_one.trans_le hM₁) hQ
  have hJet (k : ℕ) := closedStep_remainder_switched_jet_internal act (f := f)
    ht hShort (hIndex k) hB hQ.le hD hC hf
  refine closedStep_remainder_smooth_dyadicSum_internal act hBC hν hMQ J
    (fun j => f (J + j) t) u F hRep (fun x => e.hasSum_iff.mpr (hSum x))
    (fun j => (hJet j).1) (fun j x => ((hJet j).2.1 x).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hQ.le hM₁)
      (Real.rpow_nonneg (by positivity) _)
  · intro j x i
    exact ((hJet j).2.2 x i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM hQ.le) (Real.rpow_nonneg (by positivity) _))

/-- Internal (#100; C4 support). Close one step with uniform bounds for every allowed exponent. -/
theorem closedStepRemaindersAtThreshold_internal_thm (S : YMHSetting n 𝔤 V) :
    closedStepRemaindersAtThreshold_internal S := by
  classical
  intro χ hχ
  filter_upwards [exists_closedOrdinaryStep_of_certificate_internal_thm S, localPropMain S,
    localFixedPoint_deterministic_witness S, isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S,
    exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hClosed hMain hDet hRecover hWeights hC₀
  filter_upwards [hClosed, hMain, hDet, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hClosed hMain hDet hγ₀
  apply Eventually.of_forall
  intro a
  filter_upwards [hClosed, hMain, hDet, hRecover, hWeights,
    uniformRemainder_parameter_range_internal hγ₀,
    eventually_deterministicSmallness_le_of_assumptions S hγ₀,
    closedStep_remainderBounds_of_dyadicSum_internal S] with
    ϰ hClosed hMain hDet hRecover hWeights hPar hSmall hProj
  obtain ⟨hϰ, he, hr⟩ := hPar
  let κ := kappaOf ϰ
  let ν := 1 - lambdaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκle : κ ≤ ϰ := pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
  have hκσ : κ ≤ roughDataWeightOf ϰ := by change κ ≤ 2 * κ; linarith
  have hσ : roughDataWeightOf ϰ < 1 / 2 := by change 2 * κ < 1 / 2; linarith [hϰ.2]
  have hκ₂ : κ < 1 / 2 := hκσ.trans_lt hσ
  have hν : 0 < ν := sub_pos.mpr (pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide))
  obtain ⟨c, hc, Kdet, hKdet, hSolve⟩ := hWeights (roughDataWeightOf ϰ) hκσ hσ
  obtain ⟨Ts, hTs, hSmall⟩ := hSmall c hc.1
  obtain ⟨εProj, hεProj, hProj⟩ := hProj
  obtain ⟨Tc, hTc, hClosed⟩ := hClosed χ hχ
  obtain ⟨Tm, hTm, Kloc, hKloc, hMain⟩ := hMain χ hχ
  obtain ⟨Td, hTd, _, _, hDet⟩ := hDet χ hχ
  let ε₁ := min (min (10 ^ (-10 : ℤ)) εProj) (min (min Tc Tm) (min Td Ts))
  have hε₁ : 0 < ε₁ := lt_min (lt_min (by positivity) hεProj)
    (lt_min (lt_min hTc.1 hTm.1) (lt_min hTd.1 hTs.1))
  have hεp : ε₁ ≤ εProj := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε₁ ≤ Tc := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεm : ε₁ ≤ Tm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεd : ε₁ ≤ Td := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε₁ ≤ Ts := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- The projection only specifies a constant for exponents in the allowed range.
  let Kproj (β : ℝ) : ℝ :=
    if hβ : 2 * deltaLossOf ϰ ≤ β ∧ β < ν then (hProj β hβ.1 hβ.2).choose else 1
  have hKproj (β : ℝ) : 0 < Kproj β := by
    dsimp only [Kproj]
    split
    · rename_i hβ
      exact (hProj β hβ.1 hβ.2).choose_spec.1
    · exact one_pos
  let actA := oneFormAct S.bracket
  let actH := higgsAct S
  let M := max (uniformRemainder_jetFactor_internal actA (2 * Kdet))
    (uniformRemainder_jetFactor_internal actH (2 * Kdet))
  have hM : 0 < M := (uniformRemainder_jetFactor_pos_internal actA (by positivity)).trans_le
    (le_max_left _ _)
  let Krem (β : ℝ) := Kproj β * (6 * (M * Kloc))
  refine ⟨ε₁, hε₁, Krem, fun β => mul_pos (hKproj β) (by positivity), ?_⟩
  intro ε hε δ hδ ρ hρ z L _hAd cap τ d Bext w hτ hτcap hPrep hInitial hLoss
    h hSplit hData hFacts hCert
  let T : ℝ := τ
  have hT : 0 < T := NNReal.coe_pos.mpr hτ
  have hTcap : T ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hCap : (cap : ℝ) ≤ ε := by
    dsimp only [cap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ L hε.1.le z.Aplus z.Hplus
  -- The cap applies each short-time estimate uniformly for all smaller ε.
  have hTε := (hTcap.trans hCap).trans hε.2
  have hShort := hTε.trans (hεm.trans hTm.2)
  have hT₁ := hShort.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
  have hStep :=
    hClosed hτ hτcap ((hCap.trans hε.2).trans hεc) hρ hPrep hInitial hLoss hSplit hData hFacts hCert
  have hBounds : ∀ β, 2 * deltaLossOf ϰ ≤ β → β < ν →
      ∃ uβ : StepPath S, IsClosedStep S ϰ τ χ ρ d w uβ ∧
        RemainderBounds S ϰ ε δ γ₀ (Krem β) τ β uβ := by
    intro β hβ hβν
    obtain ⟨uβ, huβ⟩ := hStep
    obtain ⟨_, _, _, _, _, _, _, _, hFlowCap, _, _, _, hSolCap, hNCCap, hNHCap, hqCap, hp'Cap,
      hpCap⟩ := hPrep
    have hB := hFlowCap.mono_horizon hT hTcap
    have hFlow := hB.1.2.1
    have hSol := isDeterministicSystemSol_mono_horizon hSolCap hT hTcap
    have hNC := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNCCap
    have hNH := (deterministicContinuityNorm_mono_horizon _ _ _ _ hTcap).trans_lt hNHCap
    have hq := IsCovHeatKernelCurv.mono_horizon S S.bracket hTcap hqCap
    have hp' : IsCovHeatKernel actA T d.B d.p' := IsFundamentalSolOn.mono_horizon hTcap hp'Cap
    have hp : IsCovHeatKernel actH T d.B d.p := IsFundamentalSolOn.mono_horizon hTcap hpCap
    have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1
      (hLoss.trans_lt ENNReal.ofReal_lt_top)
    have hSmall' := hSmall hT (hTε.trans hεs) hLoss hData
    obtain ⟨Cw, Hw, hSolw, _, hTracew, hBoundC, hBoundH, _⟩ := hSolve hT hT₁ hBg hSplit hSmall'
    have hFin := deterministicSystem_estimate_rhs_lt_top (K := Kdet) hC₀ hT hSmall'
    have hw := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hT hT₁ hB.1 hLoss
      hSol hSolw hNC (hBoundC.trans_lt hFin.1) hNH (hBoundH.trans_lt hFin.2)
    obtain ⟨Hdist, hHdist, hHdist₀, hHdistRep⟩ := hTracew
    have hTrace : ∃ b : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) b ∧
        b 0 = d.H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (b t) (d.H t) :=
      ⟨Hdist, hHdist, hHdist₀, fun t ht => (hw t ht).2.symm ▸ hHdistRep t ht⟩
    have hDetC : ∀ t ∈ Ioc 0 T, ∀ x, ‖d.C t x‖ ≤ (2 * Kdet) * T ^ (-(1 / 2 : ℝ)) := by
      have hNorm := hBoundC.trans (mul_le_mul' (mul_le_mul' le_rfl
        ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)) le_rfl)
      intro t ht x
      rw [(hw t ht).1]
      exact uniformRemainder_det_bound_internal S hT hT₁ hKdet he hr hFlow hSolw hData hNorm t ht x
    obtain ⟨base, hBase, _, hBaseRep⟩ := hB.1.2.2
    obtain ⟨v, hvκ⟩ := (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hFlow
      ⟨base, hBase, hBaseRep⟩ hB.2.1 hB.2.2 hInitial.2.1).1
    have hv := isCovHeatPropagation_mono_class hκ hκσ hvκ
    obtain ⟨⟨hSize, hCauchy, _⟩, _⟩ := hCert
    obtain ⟨_, _, hFixed⟩ :=
      hMain w hρ hT (hTε.trans hεm) hB.1 hLoss hq hp' hp hSplit hData hSize hCauchy
    obtain ⟨C', H', hSol', hNC', hNH', _, hDet⟩ :=
      hDet hT (hTε.trans hεd) hB.1 hLoss hq hp hSplit hData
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
    let Rc (m : ℕ) := (Data m).ansatz.quadraticConn + (Data m).ansatz.quadraticHiggsCurrent +
      (f m).xWhite + (f m).xBlack + (f m).yConn
    let Rh (m : ℕ) := (Data m).ansatz.quadraticMixed + (f m).xHiggs + (f m).yHiggs
    let RcLim := qc + qh + fLim.xWhite + fLim.xBlack + fLim.yConn
    let RhLim := qm + fLim.xHiggs + fLim.yHiggs
    let p := T ^ (-γ₀⁻¹ - lambda2Of ϰ)
    let Q := Kloc * p
    have hQ : 0 < Q := mul_pos hKloc (Real.rpow_pos_of_pos hT _)
    have hBoundEq : ENNReal.ofReal Kloc * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) =
        ENNReal.ofReal Q := by rw [one_div, ← ENNReal.ofReal_mul hKloc.le]
    have hCutBound (m : ℕ) : solNorm actA d.B T ν 0 (Rc m) + solNorm actH d.B T ν 0 (Rh m) ≤
        ENNReal.ofReal Q := (hRem m).2.trans_eq hBoundEq
    have hLimBound : solNorm actA d.B T ν 0 RcLim + solNorm actH d.B T ν 0 RhLim ≤
        ENNReal.ofReal Q := hRemLim.trans_eq hBoundEq
    have hQuad (m : ℕ) : VanishesEarly T (1 / 16) (Data m).ansatz.quadraticConn ∧
        VanishesEarly T (1 / 16) (Data m).ansatz.quadraticHiggsCurrent ∧
        VanishesEarly T (1 / 16) (Data m).ansatz.quadraticMixed :=
      (cutoffEnhancedAnsatz_vanishesEarly S d.B T hχ ρ d.q d.p w m).2.2
    obtain ⟨RA, RH, RALim, RHLim, hRZero, hRSum, hRA, hRH⟩ :=
      localAssembly_exists_closedRemainders S Data f fLim qc qh qm hT hShort hϰ
        (fun m => (hFixed m).1) hQuad (fun m => (hCutBound m).trans_lt ENNReal.ofReal_lt_top)
        (hLimBound.trans_lt ENNReal.ofReal_lt_top) hqc hqh hqm hx hh hy hz
    choose ξ ζ hξ hζ hLA hLH hEarly hJet using uniformRemainder_cutoff_linear_internal S hT hFacts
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
          have hrs (b : V) : (yInr b : Noise).snd = b := rfl
          simpa only [Data, dataAt, localRemY, WithLp.add_fst, WithLp.add_snd, hlf, hrf, hls, hrs,
            add_zero, zero_add, Pi.add_apply] using hRSum q hpos m)
    choose Aε Hε hSolCut hDecomp using hCut
    have hRep := closedStep_remainders_of_cutoffFamily_internal S hκ huβ hB hSol hq hp
      (by simpa only [zpow_neg, zpow_natCast] using hξ)
      (by simpa only [zpow_neg, zpow_natCast] using hζ)
      (by simpa only [zpow_neg, zpow_natCast] using hSolCut) hDecomp hRA hRH
    have hLimA : solNorm actA d.B T ν 0 RcLim ≤ ENNReal.ofReal Q := le_self_add.trans hLimBound
    have hLimH : solNorm actH d.B T ν 0 RhLim ≤ ENNReal.ofReal Q := le_add_self.trans hLimBound
    have hConvA (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
        Tendsto (fun m => Rc m j t x) atTop (𝓝 (RcLim j t x)) := by
      simpa only [Rc, RcLim, Data, dataAt, Pi.add_apply, add_assoc] using
        ((uniformRemainder_solNorm_tendsto_at_internal actA hqc j.property ht x).add
          (uniformRemainder_solNorm_tendsto_at_internal actA hqh j.property ht x)).add
          ((uniformRemainder_solNorm_tendsto_at_internal actA hx j.property ht x).add
            (uniformRemainder_solNorm_tendsto_at_internal actA hy j.property ht x))
    have hConvH (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
        Tendsto (fun m => Rh m j t x) atTop (𝓝 (RhLim j t x)) := by
      simpa only [Rh, RhLim, Data, dataAt, Pi.add_apply] using
        ((uniformRemainder_solNorm_tendsto_at_internal actH hqm j.property ht x).add
          (uniformRemainder_solNorm_tendsto_at_internal actH hh j.property ht x)).add
          (uniformRemainder_solNorm_tendsto_at_internal actH hz j.property ht x)
    have hK : Kproj β = (hProj β hβ hβν).choose := dite_eq_left ⟨hβ, hβν⟩
    refine ⟨uβ, huβ, ?_⟩
    dsimp only [Krem]
    rw [hK]
    refine (hProj β hβ hβν).choose_spec.2 (Q := 6 * (M * Kloc))
      hε.1 (hε.2.trans hεp) hδ hT hShort (by positivity) ?_
    intro t ht
    let tf : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
    have hSeriesA x := uniformRemainder_hasSum_limit_internal actA hT hShort hν hQ.le
      (fun m => le_self_add.trans (hCutBound m)) (hLimA.trans_lt ENNReal.ofReal_lt_top) hConvA hRA
      t ht x (fun m => by simpa only [Rc, Pi.add_apply] using (hRSum (tf, x) ht.1 m).1)
    have hSeriesH x := uniformRemainder_hasSum_limit_internal actH hT hShort hν hQ.le
      (fun m => le_add_self.trans (hCutBound m)) (hLimH.trans_lt ENNReal.ofReal_lt_top) hConvH hRH
      t ht x (fun m => by simpa only [Rh, Pi.add_apply] using (hRSum (tf, x) ht.1 m).2)
    obtain ⟨J, hJ⟩ := exists_lowDyadicScale_eq_two_pow hT hShort
    have hBsm := contDiff_torusLift_slice hFlow.1 ht
    have hBCsm : ContDiff ℝ (⊤ : ℕ∞) ((d.B t + d.C t) ∘ torusProj) :=
      hBsm.add (contDiff_torusLift_slice hSol.2.1.1 ht)
    have hBc := continuous_of_continuous_comp_torusProj hBsm.continuous
    have hBCc := continuous_of_continuous_comp_torusProj hBCsm.continuous
    obtain ⟨fa, hfa, hfaQ⟩ := uniformRemainder_jetTail_internal actA ht hShort hν hQ
      (by positivity) (le_max_left _ _) hJ hBc hBCc (hDetC t ht) hLimA (hRep t ht).1 hSeriesA
    obtain ⟨fh, hfh, hfhQ⟩ := uniformRemainder_jetTail_internal actH ht hShort hν hQ
      (by positivity) (le_max_right _ _) hJ hBc hBCc (hDetC t ht) hLimH (hRep t ht).2 hSeriesH
    have hAction (j : ℕ) (i : Fin 2) :
        covDOneForm S.bracket (d.B t + d.C t) i (fa j) = covD actA (d.B t + d.C t) i (fa j) := by
      funext x
      exact PiLp.ext fun k => (covariantDerivativeWord_oneFormAct_apply S.bracket
        hBCsm (hfa.1 j) [i] x k).symm
    have hJetsEq : dyadicJetBound (covDOneForm S.bracket (d.B t + d.C t)) J ν fa =
        dyadicJetBound (covD actA (d.B t + d.C t)) J ν fa := by
      simp only [dyadicJetBound, hAction]
    have hState := (huβ.2.2.2.2.2.2.2 t ht).1
    dsimp only
    rw [hState]
    refine ⟨hBCsm, J, fa, fh, hJ, hfa, hfh, ?_, ?_⟩
    · rw [hJetsEq]
      exact hfaQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))
    · exact hfhQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))
  obtain ⟨u, hu⟩ := hStep
  refine ⟨u, hu, fun β hβ hβν => ?_⟩
  obtain ⟨uβ, huβ, hBound⟩ := hBounds β hβ hβν
  -- Only the positive-time split and linear limits enter the remainder bounds.
  intro t ht
  obtain ⟨_, _, hU, hZ, hState⟩ :=
    closedRestart_eqOn_internal_thm S hκ hκ₂ hτ hτcap hPrep hu huβ t ht
  simpa only [hU, hZ, hState] using hBound t ht

end YangMillsGlobal

end
