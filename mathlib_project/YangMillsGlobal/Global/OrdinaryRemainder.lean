module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Global.OrdinaryClosedStep
public import YangMillsGlobal.Global.OrdinaryDyadicProjection
public import YangMillsGlobal.Global.MeasurableOrdinaryPreparation
public import YangMillsGlobal.Heat.RoughPropagation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.FrozenCutoffDuhamel
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.LocalAssemblyRemainders
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.LocalCutoffRecovery
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothForcedEvolution

/-! # Covariant remainder bounds for a closed ordinary step -/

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

/-- Internal (#100; C4 core). Positive-time covariant bounds after subtracting the linear part. -/
@[expose] def RemainderBounds (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ K T β : ℝ)
    (u : StepPath S) : Prop :=
  ∀ t ∈ Ioc 0 T,
    let z := u.state t
    let α := β - 2 * deltaLossOf ϰ
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let Tplus := (min (timeScale1 S ε δ r γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
    globalCovHolderNormCurv S S.bracket κ α ε δ r γ₀ z.Aplus (z.Aminus - u.U t) ≤
      ENNReal.ofReal (K * T ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) *
        (T ^ (-β / 2) + Tplus ^ (-β / 2))) ∧
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ z.Aplus (z.Hminus - u.Z t) ≤
      ENNReal.ofReal (K * T ^ ((1 - lambdaOf ϰ - β) / 2 - γ₀⁻¹ - lambda2Of ϰ))

/-- Internal (#100; C4 core). Close a certified step and bound the two covariant remainders. -/
@[expose] def closedStep_remainderBounds_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2, ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∀ χ ∈ dyadicCutoffClass,
    ∃ ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)), ∃ δ₀ > (0 : ℝ),
    ∀ β : ℝ, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ → ∃ K > (0 : ℝ),
    ∀ δ ∈ Ioc 0 δ₀, ∀ ρ ∈ mollifierClass,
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
          RemainderBounds S ϰ ε δ γ₀ K τ β u

/-- Internal (#100; C4 core). Negative powers of the lowest scale gain powers of the duration. -/
private theorem remainder_lowScale_rpow_internal {T σ : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    (lowDyadicScale T) ^ (-σ) ≤ 128 * T ^ (σ / 2) := by
  have h := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hShort)
    hσ le_rfl
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (show σ / 2 ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)) (Real.rpow_nonneg hT.le _))

/-- Internal (#100; C4 core). Project a pair of dyadic sums with a common first-jet bound. -/
theorem closedStep_remainderBounds_of_dyadicSum_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∃ ε₁ > (0 : ℝ),
      ∀ β : ℝ, 2 * deltaLossOf ϰ ≤ β → β < 1 - lambdaOf ϰ →
      ∃ C > (0 : ℝ), ∀ {ε δ γ₀ T Q : ℝ} {u : StepPath S},
        0 < ε → ε ≤ ε₁ → 0 < δ → 0 < T → T ≤ 1 / 128 → 0 ≤ Q →
        (∀ t ∈ Ioc 0 T,
          let z := u.state t
          let ν := 1 - lambdaOf ϰ
          let R := ENNReal.ofReal (Q * T ^ (-γ₀⁻¹ - lambda2Of ϰ))
          ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj) ∧
          ∃ (J : ℕ) (f : ℕ → Torus2 → Conn) (g : ℕ → Torus2 → V),
            lowDyadicScale T = (2 : ℝ) ^ J ∧
            IsDyadicSum J f (z.Aminus - u.U t) ∧ IsDyadicSum J g (z.Hminus - u.Z t) ∧
            dyadicJetBound (covDOneForm S.bracket z.Aplus) J ν f ≤ R ∧
            dyadicJetBound (covD (higgsAct S) z.Aplus) J ν g ≤ R) →
        RemainderBounds S ϰ ε δ γ₀ (C * Q) T β u := by
  have hProj := heat_flow_norm_sol_norm_internal S
  unfold heat_flow_norm_sol_norm_candidate at hProj
  filter_upwards [hProj, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hProj hϰ
  obtain ⟨ε₁, hε₁, hProj⟩ := hProj
  let ν := 1 - lambdaOf ϰ
  have hν₁ : ν ≤ 1 := sub_le_self _ (pow_nonneg hϰ.le _)
  refine ⟨ε₁, hε₁, ?_⟩
  intro β hβ hβν
  have hβ₀ : 0 ≤ β := (mul_nonneg (by norm_num) (pow_nonneg hϰ.le _)).trans hβ
  obtain ⟨C, hC, hProj⟩ := hProj β ν hβ hβν hν₁
  refine ⟨128 * C, by positivity, ?_⟩
  intro ε δ γ₀ T Q u hε hSmall hδ hT hShort hQ hJets t ht
  obtain ⟨hSmooth, J, f, g, hJ, hf, hg, hfQ, hgQ⟩ := hJets t ht
  let z := u.state t
  let M : ℝ := (2 : ℝ) ^ J
  let Tplus := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
  let s := -γ₀⁻¹ - lambda2Of ϰ
  have hM : 0 < M := by dsimp only [M]; positivity
  have hν₀ : 0 ≤ ν := hβ₀.trans hβν.le
  have hBase : M ^ (-ν) ≤ 128 * T ^ (ν / 2) := by
    dsimp only [M]
    rw [← hJ]
    exact remainder_lowScale_rpow_internal hT hShort hν₀ hν₁
  have hBeta : M ^ (β - ν) ≤ 128 * T ^ ((ν - β) / 2) := by
    dsimp only [M]
    rw [← hJ, ← neg_sub]
    exact remainder_lowScale_rpow_internal hT hShort (sub_nonneg.mpr hβν.le)
      ((sub_le_self _ hβ₀).trans hν₁)
  have hWeight : T ^ ((ν - β) / 2) = T ^ (ν / 2) * T ^ (-β / 2) := by
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hConn : M ^ (-ν) * (M ^ β + Tplus ^ (-β / 2)) ≤
      128 * T ^ (ν / 2) * (T ^ (-β / 2) + Tplus ^ (-β / 2)) := by
    rw [mul_add, mul_add, ← Real.rpow_add hM, neg_add_eq_sub]
    exact add_le_add (by simpa only [hWeight, mul_assoc] using hBeta)
      (mul_le_mul_of_nonneg_right hBase (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  obtain ⟨hConnProj, hHiggsProj⟩ := hProj hε hSmall hδ hSmooth
  constructor
  · refine (hConnProj J f _ hf).trans ((mul_le_mul' le_rfl hfQ).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change C * M ^ (-ν) * (M ^ β + Tplus ^ (-β / 2)) * (Q * T ^ s) ≤ _
    rw [show (1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ = ν / 2 + s by
      dsimp only [ν, s]; ring]
    rw [mul_assoc C]
    calc
      _ ≤ C * (128 * T ^ (ν / 2) * (T ^ (-β / 2) + Tplus ^ (-β / 2))) *
          (Q * T ^ s) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hConn hC.le) (by positivity)
      _ = (128 * C * Q) * T ^ (ν / 2 + s) * (T ^ (-β / 2) + Tplus ^ (-β / 2)) := by
        rw [Real.rpow_add hT]
        ring
  · refine (hHiggsProj J g _ hg).trans ((mul_le_mul' le_rfl hgQ).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change C * M ^ (β - ν) * (Q * T ^ s) ≤ _
    calc
      _ ≤ C * (128 * T ^ ((ν - β) / 2)) * (Q * T ^ s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBeta hC.le) (by positivity)
      _ = _ := by
        rw [show (1 - lambdaOf ϰ - β) / 2 - γ₀⁻¹ - lambda2Of ϰ = (ν - β) / 2 + s by
          dsimp only [ν, s]; ring, Real.rpow_add hT]
        ring

/-- Internal (#100; C4 core). Identify the reconstructed remainder with the difference of limits. -/
theorem closedStep_remainder_identification_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : ℝ} (hκ : 0 < κ)
    {A Aminus U : TestDual E} {B : C(Torus2, E)}
    {L : ℕ → TestDual E} {Rε : ℕ → C(Torus2, E)} {R : C(Torus2, E)}
    (hBase : IsRepresentedBy (A - Aminus) B) (hA : IsDistribution A) (hU : IsDistribution U)
    (hL : ∀ m, IsDistribution (L m))
    (hALim : Tendsto (fun m => negHolderNorm (-κ)
      (torusContinuousTestDual B + L m + torusContinuousTestDual (Rε m) - A)) atTop (𝓝 0))
    (hULim : Tendsto (fun m => negHolderNorm (-κ) (L m - U)) atTop (𝓝 0))
    (hR : Tendsto Rε atTop (𝓝 R)) : IsRepresentedBy (Aminus - U) R := by
  have hn := neg_lt_zero.mpr hκ
  let b := torusContinuousTestDual B
  let r := torusContinuousTestDual R
  let a (m : ℕ) := b + L m + torusContinuousTestDual (Rε m)
  have hr := tendsto_negHolderNorm_sub_of_isRepresentedBy hn hR
    (fun m => isRepresentedBy_torusContinuousTestDual (Rε m))
    (isRepresentedBy_torusContinuousTestDual R)
  have hSum : Tendsto (fun m => negHolderNorm (-κ) (a m - (b + U + r))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hULim.add hr) (fun _ => zero_le) fun m => ?_
    have hAlgebra : a m - (b + U + r) = (L m - U) + (torusContinuousTestDual (Rε m) - r) := by
      dsimp only [a]
      abel
    rw [hAlgebra]
    exact negHolderNorm_add_le_of_isDistribution hn ((hL m).sub hU)
      ((isDistribution_torusContinuousTestDual (Rε m)).sub
        (isDistribution_torusContinuousTestDual R))
  have hEq : A = b + U + r := eq_of_tendsto_negHolderNorm hn
    (fun m => ((isDistribution_torusContinuousTestDual B).add (hL m)).add
      (isDistribution_torusContinuousTestDual (Rε m))) hA
    (((isDistribution_torusContinuousTestDual B).add hU).add
      (isDistribution_torusContinuousTestDual R))
    hALim hSum
  have hBaseEq : A - Aminus = b := hBase.testDual_eq (isRepresentedBy_torusContinuousTestDual B)
  have hAminus : Aminus = A - b := by rw [← hBaseEq, sub_sub_cancel]
  have hRem : Aminus - U = r := by
    rw [hAminus, hEq]
    abel
  exact hRem ▸ isRepresentedBy_torusContinuousTestDual R

/-- Internal (#100; C4 core). Evaluate uniform negative Hölder convergence at one time. -/
private theorem remainder_tendsto_at_internal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t : ℝ} {I : Set ℝ} {f : ℕ → ℝ → TestDual E} {g : ℝ → TestDual E}
    (h : TendstoNegHolderUniformlyOn α I f g atTop) (ht : t ∈ I) :
    Tendsto (fun m => negHolderNorm α (f m t - g t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun _ => le_iSup₂_of_le t ht le_rfl

/-- Internal (#100; C4 core). Evaluate convergence of continuous remainders at one time. -/
private theorem remainder_curry_tendsto_internal {E : Type*} [TopologicalSpace E]
    {T : ℝ} (t : Icc (0 : ℝ) T)
    {f : ℕ → C(Icc (0 : ℝ) T × Torus2, E)} {g : C(Icc (0 : ℝ) T × Torus2, E)}
    (hg : Tendsto f atTop (𝓝 g)) : Tendsto (fun m => (f m).curry t) atTop (𝓝 (g.curry t)) :=
  ((ContinuousMap.continuous_precomp ⟨fun x => (t, x),
    continuous_const.prodMk continuous_id⟩).tendsto g).comp hg

/-- Internal (#100; C4 core). Match the recovered cutoff remainders to the closed step. -/
theorem closedStep_remainders_of_cutoffFamily_internal (S : YMHSetting n 𝔤 V)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise} {u : StepPath S}
    {ξ Aε : ℕ → ℝ → Torus2 → Conn} {ζ Hε : ℕ → ℝ → Torus2 → V}
    {RA : ℕ → C(Icc (0 : ℝ) T × Torus2, Conn)} {RALim : C(Icc (0 : ℝ) T × Torus2, Conn)}
    {RH : ℕ → C(Icc (0 : ℝ) T × Torus2, V)} {RHLim : C(Icc (0 : ℝ) T × Torus2, V)}
    (hκ : 0 < kappaOf ϰ) (hClosed : IsClosedStep S ϰ T χ ρ d w u)
    (hB : IsInitialClassFlow S (kappaOf ϰ) T d.A₀ d.B)
    (hSol : IsDeterministicSystemSol S T d.B d.C d.H d.H₀)
    (hq : IsCovHeatKernelCurv S S.bracket T d.B d.q) (hp : IsCovHeatKernel (higgsAct S) T d.B d.p)
    (hξ : ∀ m : ℕ,
      IsNoiseApprox ρ ((2 : ℝ) ^ (-(m : ℤ))) T d.q (fun t => noiseConn (w t)) (ξ m))
    (hζ : ∀ m : ℕ,
      IsNoiseApprox ρ ((2 : ℝ) ^ (-(m : ℤ))) T d.p (fun t => noiseHiggs (w t)) (ζ m))
    (hCut : ∀ m : ℕ, let e := (2 : ℝ) ^ (-(m : ℤ))
      IsSYMHEpsSol S (kappaOf ϰ) T d.A₀ d.H₀ d.B (renormA S ρ e) (renormPhi S ρ e)
        (ξ m) (ζ m) (Aε m) (Hε m))
    (hDecomp : ∀ m t (ht : t ∈ Ioc 0 T) x,
      let L := cutoffLinearSum T χ ρ d.q d.p w m
      let p := (⟨t, Ioc_subset_Icc_self ht⟩, x)
      Aε m t x = d.B t x + d.C t x + (L t x).fst + RA m p ∧
      Hε m t x = d.H t x + (L t x).snd + RH m p)
    (hRA : Tendsto RA atTop (𝓝 RALim)) (hRH : Tendsto RH atTop (𝓝 RHLim)) :
    ∀ t (ht : t ∈ Ioc 0 T),
      IsRepresentedBy ((u.state t).Aminus - u.U t) (RALim.curry ⟨t, Ioc_subset_Icc_self ht⟩) ∧
      IsRepresentedBy ((u.state t).Hminus - u.Z t) (RHLim.curry ⟨t, Ioc_subset_Icc_self ht⟩) := by
  obtain ⟨_, _, _, hA, hH, hSYMH, hLinear, hState⟩ := hClosed
  obtain ⟨hU, _, hZ, _, aLin, hLin, hLinRep, haLim, hhLim⟩ := hLinear
  let bc (t : ℝ) (ht : t ∈ Ioc 0 T) : C(Torus2, Conn) :=
    ⟨d.B t + d.C t, (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hB.1.2.1.1 ht).continuous).add
      (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hSol.2.1.1 ht).continuous)⟩
  let hdet (t : ℝ) (ht : t ∈ Ioc 0 T) : C(Torus2, V) :=
    ⟨d.H t, continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hSol.2.2.1.1 ht).continuous⟩
  let a (m : ℕ) (t : ℝ) := if ht : t ∈ Ioc 0 T then
    torusContinuousTestDual (bc t ht) + aLin m t +
      torusContinuousTestDual ((RA m).curry ⟨t, Ioc_subset_Icc_self ht⟩) else 0
  let b (m : ℕ) (t : ℝ) := if ht : t ∈ Ioc 0 T then
    torusContinuousTestDual (hdet t ht) + hLin m t +
      torusContinuousTestDual ((RH m).curry ⟨t, Ioc_subset_Icc_self ht⟩) else 0
  have hRep (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      IsRepresentedBy (a m t) (Aε m t) ∧ IsRepresentedBy (b m t) (Hε m t) := by
    let l := cutoffLinearSum T χ ρ d.q d.p w m t
    have hsA : ContDiff ℝ (⊤ : ℕ∞) (Aε m t ∘ torusProj) :=
      contDiff_torusLift_slice (hCut m).2.1 ht
    have hsH : ContDiff ℝ (⊤ : ℕ∞) (Hε m t ∘ torusProj) :=
      contDiff_torusLift_slice (hCut m).2.2.1 ht
    have hA' : (fun x => (l x).fst) =
        Aε m t - bc t ht - (RA m).curry ⟨t, Ioc_subset_Icc_self ht⟩ := by
      funext x
      change (l x).fst = Aε m t x - (d.B t x + d.C t x) - RA m (⟨t, Ioc_subset_Icc_self ht⟩, x)
      rw [(hDecomp m t ht x).1]
      abel
    have hH' : (fun x => (l x).snd) =
        Hε m t - hdet t ht - (RH m).curry ⟨t, Ioc_subset_Icc_self ht⟩ := by
      funext x
      change (l x).snd = Hε m t x - d.H t x - RH m (⟨t, Ioc_subset_Icc_self ht⟩, x)
      rw [(hDecomp m t ht x).2]
      abel
    let aCut : C(Torus2, Conn) := ⟨Aε m t, continuous_of_continuous_comp_torusProj hsA.continuous⟩
    let hCut' : C(Torus2, V) := ⟨Hε m t, continuous_of_continuous_comp_torusProj hsH.continuous⟩
    obtain ⟨hlA, hlH⟩ := (hLinRep m).2.2.2.2 t ht
    have hlA' : aLin m t = torusContinuousTestDual
        (aCut - bc t ht - (RA m).curry ⟨t, Ioc_subset_Icc_self ht⟩) :=
      (hA' ▸ hlA).testDual_eq (isRepresentedBy_torusContinuousTestDual _)
    have hlH' : hLin m t = torusContinuousTestDual
        (hCut' - hdet t ht - (RH m).curry ⟨t, Ioc_subset_Icc_self ht⟩) :=
      (hH' ▸ hlH).testDual_eq (isRepresentedBy_torusContinuousTestDual _)
    constructor
    · convert isRepresentedBy_torusContinuousTestDual aCut using 1
      simp only [a, dite_eq_left ht, hlA', map_sub]
      abel
    · convert isRepresentedBy_torusContinuousTestDual hCut' using 1
      simp only [b, dite_eq_left ht, hlH', map_sub]
      abel
  obtain ⟨hALimit, hHLimit⟩ :=
    ((hSYMH d.B hB d.q hq d.p hp).2 ξ ζ (fun m => ⟨hξ m, hζ m⟩)).2 Aε Hε hCut a b hRep
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨hBState, hHState, hBaseA, hBaseH⟩ := hState t ht
  rw [hBState] at hBaseA
  rw [hHState] at hBaseH
  exact ⟨closedStep_remainder_identification_internal hκ (B := bc t ht) hBaseA
    (hA.1 t ht').1 (hU.1 t ht').1 (fun m => ((hLinRep m).2.2.1.1 t ht').1)
    (by simpa only [a, dite_eq_left ht] using remainder_tendsto_at_internal hALimit ht)
    (remainder_tendsto_at_internal haLim ht') (remainder_curry_tendsto_internal ⟨t, ht'⟩ hRA),
    closedStep_remainder_identification_internal hκ (B := hdet t ht) hBaseH
      (hH.1 t ht').1 (hZ.1 t ht').1 (fun m => ((hLinRep m).2.2.2.1.1 t ht').1)
      (by simpa only [b, dite_eq_left ht] using remainder_tendsto_at_internal hHLimit ht)
      (remainder_tendsto_at_internal hhLim ht') (remainder_curry_tendsto_internal ⟨t, ht'⟩ hRH)⟩

/-- Internal (#100; C4 core). Switch the first-jet bounds to the prepared restart connection. -/
theorem closedStep_remainder_switched_jet_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B C : ℝ → Torus2 → Conn}
    {t T ν Q D : ℝ} {f : ℕ → ℝ → Torus2 → E} {j : ℕ}
    (ht : t ∈ Ioc 0 T) (hShort : T ≤ 1 / 128)
    (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (hB : Continuous (B t)) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hC : ∀ x, ‖C t x‖ ≤ D * T ^ (-(1 / 2 : ℝ)))
    (hf : solNorm act B T ν 0 f ≤ ENNReal.ofReal Q) :
    let N : ℝ := (2 : ℝ) ^ j
    ContDiff ℝ 1 (f j t ∘ torusProj) ∧
      (∀ x, ‖f j t x‖ ≤ Q * N ^ (-ν)) ∧
      ∀ x i, ‖covD act (B t + C t) i (f j t) x‖ ≤
        (1 + 128 * ‖act.toContinuousBilinearMap‖ * D) * Q * N ^ (1 - ν) := by
  intro N
  have hT : 0 < T := ht.1.trans_le ht.2
  have hN : 0 < N := by dsimp only [N]; positivity
  have hj' : solBlockNorm act B T ν 0 N (f j) ≤ ENNReal.ofReal Q :=
    (solNorm_le_iff ν 0 f).mp hf j hj
  have hPar := isParabolicC10On_of_solBlockNorm_ne_top (hj'.trans_lt ENNReal.ofReal_lt_top).ne
  have hWord (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) (x : Torus2) :
      ‖spaceTimeDerivativeWord act B T (f j) w t x‖ ≤ Q * N ^ (-ν + (parabolicOrder w : ℝ)) := by
    have h := enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (η := 0)
      (M := N) (α := ν) (f := f j) hN hw ht x
    simp only [schauderWeightedField, neg_zero, zero_div, Real.rpow_zero, one_smul] at h
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, mul_comm Q, ENNReal.ofReal_mul (by positivity)]
    exact h.trans (mul_le_mul_right hj' _)
  have hVal (x : Torus2) : ‖f j t x‖ ≤ Q * N ^ (-ν) := by
    simpa only [spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
      Nat.cast_zero, add_zero] using hWord [] (by decide) x
  refine ⟨parabolic_word_slice_contDiff_one act ht hB hPar (w := []) (by decide), hVal, ?_⟩
  have hScale := rpow_neg_le_of_isGreatest_lowScale_le hT
    (isGreatest_lowDyadicScale hT hShort) (show 0 ≤ (1 : ℝ) by norm_num) hj
  have hScale' : N ^ (-(1 : ℝ)) ≤ 128 * T ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (128 : ℝ)) hT.le] at hScale
    exact hScale.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq
        (Real.rpow_one _)) (by positivity))
  intro x i
  have hGrad : ‖covD act (B t) i (f j t) x‖ ≤ Q * N ^ (1 - ν) := by
    simpa only [spaceTimeDerivativeWord, show parabolicOrder [some i] = 1 from rfl,
      Nat.cast_one, sub_eq_neg_add] using hWord [some i] (by change 1 ≤ 10; decide) x
  have hAct : ‖act (C t x i) (f j t x)‖ ≤
      ‖act.toContinuousBilinearMap‖ * D * (T ^ (-(1 / 2 : ℝ)) * N ^ (-(1 : ℝ))) *
        Q * N ^ (1 - ν) := by
    have hcoord := (PiLp.norm_apply_le (C t x) i).trans (hC x)
    have hNorm : ‖act (C t x i) (f j t x)‖ ≤
        ‖act.toContinuousBilinearMap‖ * ‖C t x i‖ * ‖f j t x‖ :=
      act.toContinuousBilinearMap.le_opNorm₂ (C t x i) (f j t x)
    calc
      _ ≤ ‖act.toContinuousBilinearMap‖ * (D * T ^ (-(1 / 2 : ℝ))) * (Q * N ^ (-ν)) :=
        hNorm.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hcoord (norm_nonneg act.toContinuousBilinearMap))
          (hVal x) (norm_nonneg _) (by positivity))
      _ = _ := by
        rw [show -ν = -(1 : ℝ) + (1 - ν) by ring, Real.rpow_add hN]
        ring
  have hTime : T ^ (-(1 / 2 : ℝ)) * N ^ (-(1 : ℝ)) ≤ 128 := by
    refine (mul_le_mul_of_nonneg_left hScale' (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero, mul_one]
  have hSplit : covD act (B t + C t) i (f j t) x =
      covD act (B t) i (f j t) x + act (C t x i) (f j t x) := by
    simp only [covD, Pi.add_apply, PiLp.add_apply, map_add, LinearMap.add_apply, add_assoc]
  rw [hSplit]
  have hAct' : ‖act (C t x i) (f j t x)‖ ≤
      (‖act.toContinuousBilinearMap‖ * D * 128) * Q * N ^ (1 - ν) :=
    hAct.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTime (by positivity)) hQ)
      (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add hGrad hAct').trans_eq (by ring))

/-- Internal (#100; C4 core). Approximate a first jet in value and covariant derivative. -/
private theorem remainder_smoothApprox_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → Conn} (hA : Continuous A)
    {f : Torus2 → E} (hf : ContDiff ℝ 1 (f ∘ torusProj)) {e : ℝ} (he : 0 < e) :
    ∃ g : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj) ∧
      (∀ x, ‖g x - f x‖ ≤ e) ∧
      ∀ x i, ‖covD act A i g x - covD act A i f x‖ ≤ e := by
  let A' : C(Torus2, Conn) := ⟨A, hA⟩
  let c := 1 + ‖act.toContinuousBilinearMap‖ * ‖A'‖
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  let J := torusFirstJet f hf
  obtain ⟨G, hg, hClose⟩ := exists_jointSmooth_torusFirstJet_approx
    (ContinuousMap.const _ J) (div_pos he hc₀)
  let g := G 0
  have hG : ‖g - J‖ ≤ e / c := by
    simpa only [ContinuousMap.const_apply, g] using (hClose ⟨0, by simp⟩).le
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (⇑g.1.1 ∘ torusProj) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hVal (x : Torus2) : ‖g.1.1 x - f x‖ ≤ e / c := by
    refine (((g - J).1.1.norm_coe_le_norm x).trans (le_max_left _ _ :
      ‖(g - J).1.1‖ ≤ ‖g - J‖)).trans hG
  refine ⟨g.1.1, hSmooth, fun x => (hVal x).trans (div_le_self he.le hc), ?_⟩
  intro x i
  have hi : ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ ≤ 1 := by
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun j => by by_cases h : j = i <;> simp [h])
  have hDerivative : ‖(g.1.2 x - J.1.2 x) (Pi.single i 1)‖ ≤ e / c := by
    refine ((ContinuousLinearMap.le_opNorm ((g - J).1.2 x) _).trans ?_).trans hG
    exact (mul_le_of_le_one_right (norm_nonneg _) hi).trans
      (((g - J).1.2.norm_coe_le_norm x).trans (le_max_right _ _))
  have hAi : ‖A x i‖ ≤ ‖A'‖ := (PiLp.norm_apply_le _ i).trans (A'.norm_coe_le_norm x)
  change ‖covD act A i g.1.1 x - covD act A i J.1.1 x‖ ≤ e
  rw [covD, covD, torusPartial_eq_torusC1Submodule_snd g,
    torusPartial_eq_torusC1Submodule_snd J, add_sub_add_comm, ← map_sub, ← sub_apply]
  have hTerm : ‖act (A x i) (g.1.1 x - f x)‖ ≤ ‖act.toContinuousBilinearMap‖ * ‖A'‖ * (e / c) := by
    have hNorm : ‖act (A x i) (g.1.1 x - f x)‖ ≤
        ‖act.toContinuousBilinearMap‖ * ‖A x i‖ * ‖g.1.1 x - f x‖ :=
      act.toContinuousBilinearMap.le_opNorm₂ _ _
    exact hNorm.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hAi (norm_nonneg act.toContinuousBilinearMap))
      (hVal x) (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add hDerivative hTerm).trans_eq ?_)
  rw [← one_add_mul]
  change c * (e / c) = e
  field_simp [hc₀.ne']

/-- Internal (#100; C4 core). Smooth the partial sums and retain the dyadic first-jet weights. -/
theorem closedStep_remainder_smooth_dyadicSum_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → Conn} (hA : Continuous A)
    {ν Q : ℝ} (hν : 0 < ν) (hQ : 0 < Q)
    (J : ℕ) (f : ℕ → Torus2 → E) (u : TestDual E) (F : Torus2 → E)
    (hRep : IsRepresentedBy u F) (hSum : ∀ x, HasSum (fun j => f j x) (F x))
    (hf : ∀ j, ContDiff ℝ 1 (f j ∘ torusProj))
    (hVal : ∀ j x, ‖f j x‖ ≤ Q * ((2 : ℝ) ^ (J + j)) ^ (-ν))
    (hGrad : ∀ j x i, ‖covD act A i (f j) x‖ ≤ Q * ((2 : ℝ) ^ (J + j)) ^ (1 - ν)) :
    ∃ g : ℕ → Torus2 → E, IsDyadicSum J g u ∧
      dyadicJetBound (covD act A) J ν g ≤ ENNReal.ofReal (6 * Q) := by
  let N (j : ℕ) : ℝ := (2 : ℝ) ^ (J + j)
  let e (j : ℕ) : ℝ := Q * (N j) ^ (-ν)
  let s (n : ℕ) : Torus2 → E := ∑ j ∈ Finset.range n, f j
  have hs (n : ℕ) : ContDiff ℝ 1 (s n ∘ torusProj) := by
    simpa only [s, Function.comp_def, Finset.sum_apply] using
      (ContDiff.sum fun j (_ : j ∈ Finset.range n) => hf j)
  have hN (j : ℕ) : 1 ≤ N j := one_le_pow₀ (by norm_num)
  have he (n : ℕ) : 0 < e n := mul_pos hQ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hN n)) _)
  have hApprox (n : ℕ) : ∃ v : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (v ∘ torusProj) ∧
      (n = 0 → v = 0) ∧ (∀ x, ‖v x - s n x‖ ≤ e n) ∧
      ∀ x i, ‖covD act A i v x - covD act A i (s n) x‖ ≤ e n := by
    rcases n with _ | n
    · refine ⟨0, contDiff_const, fun _ => rfl, ?_, ?_⟩
      · intro x
        simpa [s] using (he 0).le
      · intro x i
        simpa [s] using (he 0).le
    · obtain ⟨v, hv, hV, hD⟩ := remainder_smoothApprox_internal act hA (hs (n + 1)) (he (n + 1))
      exact ⟨v, hv, by simp, hV, hD⟩
  choose v hvs hzero hVe hDe using hApprox
  let g (j : ℕ) := v (j + 1) - v j
  have hgs (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g j ∘ torusProj) := (hvs _).sub (hvs _)
  have hS (j : ℕ) : s (j + 1) - s j = f j := by
    simp only [s, Finset.sum_range_succ, add_sub_cancel_left]
  have hE (j : ℕ) : e (j + 1) ≤ e j := by
    apply mul_le_mul_of_nonneg_left _ hQ.le
    apply Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hN j)) _ (neg_nonpos.mpr hν.le)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hgVal (j : ℕ) (x : Torus2) : ‖g j x‖ ≤ 3 * Q * (N j) ^ (-ν) := by
    have heq : g j x = (v (j + 1) x - s (j + 1) x) + f j x - (v j x - s j x) := by
      rw [← hS j]
      simp only [g, Pi.sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ e (j + 1) + e j + e j := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hVe _ x) (hVal _ x))) (hVe _ x))
      _ ≤ 3 * Q * (N j) ^ (-ν) := by dsimp only [e] at *; linarith [hE j]
  have hgGrad (j : ℕ) (x : Torus2) (i : Fin 2) :
      ‖covD act A i (g j) x‖ ≤ 3 * Q * (N j) ^ (1 - ν) := by
    have heq : covD act A i (g j) x =
        (covD act A i (v (j + 1)) x - covD act A i (s (j + 1)) x) + covD act A i (f j) x -
          (covD act A i (v j) x - covD act A i (s j) x) := by
      rw [← hS j, covD_sub_of_contDiff act A (hs _) (hs _)]
      dsimp only [g]
      rw [covD_sub_of_contDiff act A ((hvs _).of_le (by simp)) ((hvs _).of_le (by simp))]
      simp only [Pi.sub_apply]
      abel
    rw [heq]
    have hj : e j ≤ Q * (N j) ^ (1 - ν) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hN j) (by linarith)) hQ.le
    calc
      _ ≤ e (j + 1) + Q * (N j) ^ (1 - ν) + e j := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hDe _ x i) (hGrad _ x i))) (hDe _ x i))
      _ ≤ _ := by linarith [hE j, hj]
  have hr (j : ℕ) : (N j) ^ (-ν) = ((2 : ℝ) ^ J) ^ (-ν) * ((2 : ℝ) ^ (-ν)) ^ j := by
    dsimp only [N]
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ)]
  have hrS : Summable fun j => (N j) ^ (-ν) := by
    simp only [hr]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hν))).mul_left _
  have hNew (x : Torus2) : HasSum (fun j => g j x) (F x) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm
      ((hrS.mul_left (3 * Q)).of_norm_bounded (fun j => by simpa using hgVal j x))).2
    have hT : Tendsto (fun j => ‖v j x - s j x‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun j => hVe j x) (hrS.mul_left Q).tendsto_atTop_zero
    have hDiff : Tendsto (fun j => v j x - s j x) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using hT)
    have hVS : Tendsto (fun j => s j x) atTop (𝓝 (F x)) := by
      simpa only [s, Finset.sum_apply] using (hSum x).tendsto_sum_nat
    have hV := hDiff.add hVS
    rw [zero_add] at hV
    refine hV.congr fun j => ?_
    rw [sub_add_cancel]
    change v j x = ∑ i ∈ Finset.range j, (v (i + 1) x - v i x)
    rw [Finset.sum_range_sub (fun i => v i x), hzero 0 rfl, Pi.zero_apply, sub_zero]
  let g' (j : ℕ) := g (j - J)
  have hShift (j : ℕ) : g' (J + j) = g j := by simp [g']
  refine ⟨g', ⟨fun j => hgs (j - J), ?_⟩, ?_⟩
  · convert hRep using 1
    funext x
    simp only [hShift, (hNew x).tsum_eq]
  unfold dyadicJetBound
  refine iSup_le fun j => max_le ?_ ?_
  · have hBound : (⨆ x, ‖g j x‖ₑ) ≤ ENNReal.ofReal (3 * Q * (N j) ^ (-ν)) :=
      iSup_le fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgVal j x)
    rw [hShift]
    refine (mul_le_mul_right hBound _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    change (N j) ^ ν * (3 * Q * (N j) ^ (-ν)) ≤ 6 * Q
    rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le (hN j)), add_neg_cancel,
      Real.rpow_zero, mul_one]
    linarith
  · have hBound (i : Fin 2) : (⨆ x, ‖covD act A i (g j) x‖ₑ) ≤
        ENNReal.ofReal (3 * Q * (N j) ^ (1 - ν)) :=
      iSup_le fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgGrad j x i)
    rw [hShift]
    refine (mul_le_mul_right (Finset.sum_le_sum fun i _ => hBound i) _).trans ?_
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    change (N j) ^ (ν - 1) * (_ + 3 * Q * (N j) ^ (1 - ν)) ≤ 6 * Q
    have hPow : (N j) ^ (ν - 1) * (N j) ^ (1 - ν) = 1 := by
      rw [← Real.rpow_add (zero_lt_one.trans_le (hN j)),
        show ν - 1 + (1 - ν) = 0 by ring, Real.rpow_zero]
    calc
      _ = 6 * Q * ((N j) ^ (ν - 1) * (N j) ^ (1 - ν)) := by ring
      _ ≤ 6 * Q := by rw [hPow, mul_one]

/-- Internal (#100; C4 core). Evaluate convergence of solution norms on one dyadic block. -/
private theorem remainder_solNorm_tendsto_at_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#100; C4 core). Pass the dyadic series identity to the reconstructed limit. -/
private theorem remainder_hasSum_limit_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#100; C4 core). Extract the equations and closed-slab first jet of the cutoff sum. -/
private theorem remainder_cutoff_linear_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#100; C4 core). The deterministic correction has a uniform parabolic size. -/
private theorem remainder_det_bound_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#100; C4 core). Choose the parameter range for the deterministic correction. -/
private theorem remainder_parameter_range_internal {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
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

/-- Internal (#100; C4 core). The jet multiplier for an action and correction bound. -/
private noncomputable def remainder_jetFactor_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (D : ℝ) : ℝ :=
  1 + 128 * ‖act.toContinuousBilinearMap‖ * D

/-- Internal (#100; C4 core). The jet multiplier is positive for a nonnegative correction bound. -/
private theorem remainder_jetFactor_pos_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {D : ℝ} (hD : 0 ≤ D) : 0 < remainder_jetFactor_internal act D := by
  unfold remainder_jetFactor_internal
  positivity

/-- Internal (#100; C4 core). Project a closed step's identified and controlled local series. -/
private theorem remainder_jetTail_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B C : ℝ → Torus2 → Conn}
    {t T ν Q D M : ℝ} {f : ℕ → ℝ → Torus2 → E} {J : ℕ} {u : TestDual E} {F : Torus2 → E}
    (ht : t ∈ Ioc 0 T) (hShort : T ≤ 1 / 128) (hν : 0 < ν) (hQ : 0 < Q) (hD : 0 ≤ D)
    (hM : remainder_jetFactor_internal act D ≤ M)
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

/-- Internal (#100; C4 core). Close the accepted step and project its two local remainders. -/
theorem closedStep_remainderBounds_internal_thm (S : YMHSetting n 𝔤 V) :
    closedStep_remainderBounds_internal S := by
  classical
  unfold closedStep_remainderBounds_internal
  filter_upwards [exists_closedOrdinaryStep_of_certificate_internal_thm S, localPropMain S,
    localFixedPoint_deterministic_witness S, isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S,
    exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hClosed hMain hDet hRecover hWeights hC₀
  filter_upwards [hClosed, hMain, hDet, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hClosed hMain hDet hγ₀
  apply Eventually.of_forall
  intro a
  filter_upwards [hClosed, hMain, hDet, hRecover, hWeights, remainder_parameter_range_internal hγ₀,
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
  obtain ⟨ε₁, hε₁, hProj⟩ := hProj
  intro χ hχ
  obtain ⟨Tc, hTc, hClosed⟩ := hClosed χ hχ
  obtain ⟨Tm, hTm, Kloc, hKloc, hMain⟩ := hMain χ hχ
  obtain ⟨Td, hTd, _, _, hDet⟩ := hDet χ hχ
  let ε := min (min (10 ^ (-10 : ℤ)) ε₁) (min (min Tc Tm) (min Td Ts))
  have hε : 0 < ε := lt_min (lt_min (by positivity) hε₁) (lt_min
    (lt_min hTc.1 hTm.1) (lt_min hTd.1 hTs.1))
  have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ Tc := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεm : ε ≤ Tm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεd : ε ≤ Td := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε ≤ Ts := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, ⟨hε, (min_le_left _ _).trans (min_le_left _ _)⟩, 1, one_pos, ?_⟩
  intro β hβ hβν
  obtain ⟨Kproj, hKproj, hProj⟩ := hProj β hβ hβν
  let actA := oneFormAct S.bracket
  let actH := higgsAct S
  let M := max (remainder_jetFactor_internal actA (2 * Kdet))
    (remainder_jetFactor_internal actH (2 * Kdet))
  have hM : 0 < M := (remainder_jetFactor_pos_internal actA (by positivity)).trans_le
    (le_max_left _ _)
  refine ⟨Kproj * (6 * (M * Kloc)), by positivity, ?_⟩
  intro δ hδ ρ hρ z L _hAd cap τ d Bext w hτ hτcap hPrep hInitial hLoss h hSplit hData hFacts hCert
  let T : ℝ := τ
  have hT : 0 < T := NNReal.coe_pos.mpr hτ
  have hTcap : T ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hCap : (cap : ℝ) ≤ ε := by
    dsimp only [cap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ L hε.le z.Aplus z.Hplus
  have hTε := hTcap.trans hCap
  have hShort := hTε.trans (hεm.trans hTm.2)
  have hT₁ := hShort.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
  obtain ⟨u, hu⟩ :=
    hClosed hτ hτcap (hCap.trans hεc) hρ hPrep hInitial hLoss hSplit hData hFacts hCert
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
    exact remainder_det_bound_internal S hT hT₁ hKdet he hr hFlow hSolw hData hNorm t ht x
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
  choose ξ ζ hξ hζ hLA hLH hEarly hJet using remainder_cutoff_linear_internal S hT hFacts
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
  have hRep := closedStep_remainders_of_cutoffFamily_internal S hκ hu hB hSol hq hp
    (by simpa only [zpow_neg, zpow_natCast] using hξ)
    (by simpa only [zpow_neg, zpow_natCast] using hζ)
    (by simpa only [zpow_neg, zpow_natCast] using hSolCut) hDecomp hRA hRH
  have hLimA : solNorm actA d.B T ν 0 RcLim ≤ ENNReal.ofReal Q := le_self_add.trans hLimBound
  have hLimH : solNorm actH d.B T ν 0 RhLim ≤ ENNReal.ofReal Q := le_add_self.trans hLimBound
  have hConvA (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
      Tendsto (fun m => Rc m j t x) atTop (𝓝 (RcLim j t x)) := by
    simpa only [Rc, RcLim, Data, dataAt, Pi.add_apply, add_assoc] using
      ((remainder_solNorm_tendsto_at_internal actA hqc j.property ht x).add
        (remainder_solNorm_tendsto_at_internal actA hqh j.property ht x)).add
        ((remainder_solNorm_tendsto_at_internal actA hx j.property ht x).add
          (remainder_solNorm_tendsto_at_internal actA hy j.property ht x))
  have hConvH (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
      Tendsto (fun m => Rh m j t x) atTop (𝓝 (RhLim j t x)) := by
    simpa only [Rh, RhLim, Data, dataAt, Pi.add_apply] using
      ((remainder_solNorm_tendsto_at_internal actH hqm j.property ht x).add
        (remainder_solNorm_tendsto_at_internal actH hh j.property ht x)).add
        (remainder_solNorm_tendsto_at_internal actH hz j.property ht x)
  refine ⟨u, hu, hProj (Q := 6 * (M * Kloc)) hε hε₁' hδ.1 hT hShort (by positivity) ?_⟩
  intro t ht
  let tf : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
  have hSeriesA x := remainder_hasSum_limit_internal actA hT hShort hν hQ.le
    (fun m => le_self_add.trans (hCutBound m)) (hLimA.trans_lt ENNReal.ofReal_lt_top) hConvA hRA
    t ht x (fun m => by simpa only [Rc, Pi.add_apply] using (hRSum (tf, x) ht.1 m).1)
  have hSeriesH x := remainder_hasSum_limit_internal actH hT hShort hν hQ.le
    (fun m => le_add_self.trans (hCutBound m)) (hLimH.trans_lt ENNReal.ofReal_lt_top) hConvH hRH
    t ht x (fun m => by simpa only [Rh, Pi.add_apply] using (hRSum (tf, x) ht.1 m).2)
  obtain ⟨J, hJ⟩ := exists_lowDyadicScale_eq_two_pow hT hShort
  have hBsm := contDiff_torusLift_slice hFlow.1 ht
  have hBCsm : ContDiff ℝ (⊤ : ℕ∞) ((d.B t + d.C t) ∘ torusProj) :=
    hBsm.add (contDiff_torusLift_slice hSol.2.1.1 ht)
  have hBc := continuous_of_continuous_comp_torusProj hBsm.continuous
  have hBCc := continuous_of_continuous_comp_torusProj hBCsm.continuous
  obtain ⟨fa, hfa, hfaQ⟩ := remainder_jetTail_internal actA ht hShort hν hQ
    (by positivity) (le_max_left _ _) hJ hBc hBCc (hDetC t ht) hLimA (hRep t ht).1 hSeriesA
  obtain ⟨fh, hfh, hfhQ⟩ := remainder_jetTail_internal actH ht hShort hν hQ
    (by positivity) (le_max_right _ _) hJ hBc hBCc (hDetC t ht) hLimH (hRep t ht).2 hSeriesH
  have hAction (j : ℕ) (i : Fin 2) :
      covDOneForm S.bracket (d.B t + d.C t) i (fa j) = covD actA (d.B t + d.C t) i (fa j) := by
    funext x
    exact PiLp.ext fun k => (covariantDerivativeWord_oneFormAct_apply S.bracket
      hBCsm (hfa.1 j) [i] x k).symm
  have hJetsEq : dyadicJetBound (covDOneForm S.bracket (d.B t + d.C t)) J ν fa =
      dyadicJetBound (covD actA (d.B t + d.C t)) J ν fa := by
    simp only [dyadicJetBound, hAction]
  have hState := (hu.2.2.2.2.2.2.2 t ht).1
  dsimp only
  rw [hState]
  refine ⟨hBCsm, J, fa, fh, hJ, hfa, hfh, ?_, ?_⟩
  · rw [hJetsEq]
    exact hfaQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))
  · exact hfhQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))

end YangMillsGlobal

end
