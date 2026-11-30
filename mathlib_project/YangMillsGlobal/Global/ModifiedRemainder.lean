/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Analysis.Normed.Group.Tannery
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagationCurv
import YangMillsGlobal.Frozen.Section8.LocalPropMain
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.ModifiedLinearWindows
import YangMillsGlobal.Global.OneStepEstimates
import YangMillsGlobal.Global.OrdinaryRemainderUniform
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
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
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Endpoint remainders for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V


/-- Internal (#98; dyadic remainder). Evaluate convergence of solution norms on one dyadic block. -/
private theorem modifiedRemainder_solNorm_tendsto_at_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#98; dyadic remainder). Pass the dyadic series identity to the reconstructed limit. -/
private theorem modifiedRemainder_hasSum_limit_internal {E : Type*} [NormedAddCommGroup E]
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

/-- Internal (#98; dyadic remainder). Extract the cutoff equations and closed-slab first jet. -/
private theorem modifiedRemainder_cutoff_linear_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#98; dyadic remainder). The deterministic correction has a uniform parabolic size. -/
private theorem modifiedRemainder_det_bound_internal (S : YMHSetting n 𝔤 V)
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

/-- Internal (#98; dyadic remainder). Choose the exponents for the deterministic correction. -/
private theorem modifiedRemainder_parameter_range_internal {γ₀ : ℝ} (hγ₀ : 2 < γ₀) :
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

/-- Internal (#98; dyadic remainder). Change the reference connection and smooth the series. -/
private theorem modifiedRemainder_jetTail_internal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B C : ℝ → Torus2 → Conn}
    {t T ν Q D M : ℝ} {f : ℕ → ℝ → Torus2 → E} {J : ℕ} {u : TestDual E} {F : Torus2 → E}
    (ht : t ∈ Ioc 0 T) (hShort : T ≤ 1 / 128) (hν : 0 < ν) (hQ : 0 < Q) (hD : 0 ≤ D)
    (hM : 1 + 128 * ‖act.toContinuousBilinearMap‖ * D ≤ M)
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

/-- Internal (#98; dyadic remainder). The multiplier for the change of reference. -/
private noncomputable def jetMultiplier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (D : ℝ) : ℝ :=
  1 + 128 * ‖act.toContinuousBilinearMap‖ * D

private theorem linearLimit_conn_eq (S : YMHSetting n 𝔤 V) {ϰ T : ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ ≤ 2)
    {χ ρ : ℝ → ℝ} {d : Prepared S} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ d.q d.p w U Z)
    (h' : IsLinearLimit ϰ T χ ρ d.q d.p w U' Z') {s : ℝ} (hs : s ∈ Ioc 0 T) :
    U s = U' s := by
  obtain ⟨_, _, _, _, A, _, hRep, hA, _⟩ := h
  obtain ⟨_, _, _, _, A', _, hRep', hA', _⟩ := h'
  apply LinearMap.ext
  intro φ
  have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  refine tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA φ)
    ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ hs' hA' φ).congr fun m => ?_)
  exact congrArg (fun a => a φ)
    ((hRep' m).2.2.2.2 s hs |>.1.testDual_eq ((hRep m).2.2.2.2 s hs).1)

private theorem halfDelay_eq_half_of_ne_zero {ε δ Cchange Dec : ℝ} {T : ℝ≥0}
    (h : halfDelay ε δ Cchange Dec T ≠ 0) :
    (halfDelay ε δ Cchange Dec T : ℝ) = (T : ℝ) / 2 := by
  unfold halfDelay at h ⊢
  split_ifs at h ⊢
  · simp
  · exact (h rfl).elim

private theorem midpointTransferSize (S : YMHSetting n 𝔤 V) {ϰ : ℝ} {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) (hT₁ : (T : ℝ) ≤ 1) (hκ : 0 < kappaOf ϰ)
    (hκ' : kappaOf ϰ < 1 / 2)
    {C₀ : ℝ} {z : Split 𝔤 V} {d : Prepared S} {Bext : ℝ → Torus2 → Conn}
    (hPrep : IsCapPreparation S C₀ ϰ T z d Bext)
    {χ ρ : ℝ → ℝ} {w : ℝ → TestDual Noise} {U Uhalf : ℝ → TestDual Conn}
    {Z : ℝ → TestDual V} {v : C(Torus2, Conn)}
    (hCert : certifiedAt S ϰ T T χ ρ d Bext w)
    (hWin : ModWindowData S ϰ T ((T : ℝ) / 2) χ ρ d w U Z Uhalf v) :
    ∀ x, ‖v x‖ ≤ (T : ℝ) ^ (-(kappaOf ϰ / 2 + lambda1Of ϰ)) := by
  let t : ℝ := T
  let s : ℝ := t / 2
  have hs : s ∈ Ioc 0 t := ⟨half_pos hT, half_le_self hT.le⟩
  have hts : t - s = s := by dsimp only [s]; ring
  obtain ⟨f, hf, hfv⟩ := (hWin.2.2 hs.1).2
  change IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) (t - s)
    (fun r => d.B (s + r)) (U s) f at hf
  change f (t - s) = ⇑v at hfv
  rw [hts] at hf hfv
  obtain ⟨_, Uc, Zc, hUc, hTest⟩ := hCert
  have hNoise := linearLimit_conn_eq S hκ (by linarith) hWin.1 hUc hs
  rw [hNoise] at hf
  obtain ⟨A, hA, hA₀, _⟩ := hf.2.1
  have hu : Uc s ∈ negHolderSpace (-kappaOf ϰ) := hA₀ ▸ hA.1 0 ⟨le_rfl, hs.1.le⟩
  have hExt : IsYMFlowOn S (Ioc 0 (2 * t)) Bext := hPrep.2.2.1.1.2.1
  have hFlow : IsYMFlowOn S (Icc 0 t) (fun r => Bext (s + r)) :=
    (hExt.comp_const_add s).mono fun r hr =>
      ⟨add_pos_of_pos_of_nonneg hs.1 hr.1, by dsimp only [s]; linarith [hr.2]⟩
  obtain ⟨B₀, _, hInitial⟩ := hFlow.exists_isInitialClassFlow_of_Icc hκ hT hT₁
  obtain ⟨Ab, hab, _, hAb⟩ := hInitial.1.2.2
  obtain ⟨g, hg⟩ := (existsUnique_isCovHeatPropagationCurv S hκ hκ' hT hInitial.1.2.1
    ⟨Ab, hab, hAb⟩ hInitial.2.1 hInitial.2.2 hu).1
  have hBaseEq (r : ℝ) (hr : r ∈ Icc 0 s) : Bext (s + r) = d.B (s + r) :=
    hPrep.2.1 ⟨add_pos_of_pos_of_nonneg hs.1 hr.1, by linarith [hr.2]⟩
  have hf' : IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) s
      (fun r => Bext (s + r)) (Uc s) f := by
    refine ⟨⟨hf.1.1, fun r hr x => ?_⟩, hf.2⟩
    change HasDerivAt (fun a => f a x) (covLapCurv S S.bracket (Bext (s + r)) (f r) x) r
    rw [hBaseEq r (Ioc_subset_Icc_self (interior_subset hr))]
    exact hf.1.2 r hr x
  have hShort := hInitial.mono_horizon hs.1 hs.2
  obtain ⟨As, has, _, hAs⟩ := hShort.1.2.2
  have hEq := (existsUnique_isCovHeatPropagationCurv S hκ hκ' hs.1 hShort.1.2.1
    ⟨As, has, hAs⟩ hShort.2.1 hShort.2.2 hu).2 f g hf'
    (isPropagationFrom_of_horizon_le hs.2 hg) s ⟨hs.1, le_rfl⟩
  have hScale (q : ℝ) (hq : -1 ≤ q) :
      s ^ q * (t ^ (-lambda1Of ϰ) / 2) ≤ t ^ (q - lambda1Of ϰ) := by
    have hhalf : (1 / 2 : ℝ) ^ q ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq).trans_eq
        (by rw [Real.rpow_neg_one]; norm_num)
    rw [show s = t * (1 / 2) by dsimp only [s]; ring,
      Real.mul_rpow hT.le (by norm_num), sub_eq_add_neg, Real.rpow_add hT]
    calc
      _ ≤ (t ^ q * 2) * (t ^ (-lambda1Of ϰ) / 2) := by gcongr
      _ = _ := by ring
  have hPoint (i : Fin 2) (x : Torus2) :=
    transferJet_internal S hT hT₁ hκ hκ' ⟨B₀, hInitial⟩
      ((le_max_left _ _).trans hTest) hg i x
  intro x
  rw [← hfv, hEq]
  have hPower : -kappaOf ϰ / 2 - lambda1Of ϰ = -(kappaOf ϰ / 2 + lambda1Of ϰ) := by ring
  simpa only [hPower] using (hPoint 0 x).1.trans (hScale _ (by linarith))

private theorem exists_modifiedRemainderJets (S : YMHSetting n 𝔤 V) :
    ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] 2,
    ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ e > (0 : ℝ), ∃ Q₀ > (0 : ℝ),
      ∀ {a : ℝ} {τ cap : ℝ≥0} {b : Split 𝔤 V} {d : Prepared S}
        {Bext : ℝ → Torus2 → Conn} {w : ℝ → TestDual Noise} {ρ : ℝ → ℝ}
        {u : StepPath S} {v : Torus2 → Conn},
        0 < τ → τ ≤ cap → (τ : ℝ) ≤ e → ρ ∈ mollifierClass →
        IsPrepared S ϰ cap b d → PreparedSlabBounds S C₀ ϰ a γ₀ cap b d →
        PathwiseLinearFacts S ϰ τ χ ρ d w →
        certifiedAt S ϰ cap τ χ ρ d Bext w → IsClosedStep S ϰ τ χ ρ d w u →
        (∀ x, ‖v x‖ ≤ (τ : ℝ) ^ (-(1 / 2 : ℝ))) →
        let t : ℝ := τ
        let A := d.B t + d.C t + v
        ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        ∃ (J : ℕ) (f : ℕ → Torus2 → Conn) (g : ℕ → Torus2 → V),
          lowDyadicScale t = (2 : ℝ) ^ J ∧
          IsDyadicSum J f ((u.state t).Aminus - u.U t) ∧
          IsDyadicSum J g ((u.state t).Hminus - u.Z t) ∧
          let Q := ENNReal.ofReal (Q₀ * t ^ (-γ₀⁻¹ - lambda2Of ϰ))
          dyadicJetBound (covDOneForm S.bracket A) J (1 - lambdaOf ϰ) f ≤ Q ∧
          dyadicJetBound (covD (higgsAct S) A) J (1 - lambdaOf ϰ) g ≤ Q := by
  classical
  intro χ hχ
  filter_upwards [localPropMain S, localFixedPoint_deterministic_witness S,
    isSYMHEpsSol_of_guardedCutoff_with_closedRemainder S,
    exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hMain hDet hRecover hWeights hC₀
  filter_upwards [hMain, hDet, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hMain hDet hγ₀
  filter_upwards [hMain, hDet, hRecover, hWeights, modifiedRemainder_parameter_range_internal hγ₀,
    eventually_deterministicSmallness_le_of_assumptions S hγ₀] with
    ϰ hMain hDet hRecover hWeights hPar hSmall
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
  obtain ⟨Tm, hTm, Kloc, hKloc, hMain⟩ := hMain χ hχ
  obtain ⟨Td, hTd, _, _, hDet⟩ := hDet χ hχ
  let e := min Tm (min Td Ts)
  let actA := oneFormAct S.bracket
  let actH := higgsAct S
  let D := 2 * Kdet + 1
  let M := max (jetMultiplier actA D) (jetMultiplier actH D)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hM : 0 < M := by
    dsimp only [M, jetMultiplier]
    exact lt_max_iff.mpr (Or.inl (by positivity))
  refine ⟨e, lt_min hTm.1 (lt_min hTd.1 hTs.1), 6 * (M * Kloc), by positivity, ?_⟩
  intro a τ cap b d Bext w ρ u v hτ hτcap hTe hρ hPrep hSlab hFacts hCert hClosed hvSize t₀ A hAsm
  let T : ℝ := τ
  have hT : 0 < T := NNReal.coe_pos.mpr hτ
  have hTcap : T ≤ (cap : ℝ) := NNReal.coe_le_coe.mpr hτcap
  have hεm : T ≤ Tm := hTe.trans (min_le_left _ _)
  have hεd : T ≤ Td := hTe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : T ≤ Ts := hTe.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hShort := hεm.trans hTm.2
  have hT₁ := hShort.trans (by norm_num : (1 : ℝ) / 128 ≤ 1)
  obtain ⟨hInitialCap, hLossCap, hSplit, hDataCap, _⟩ := hSlab
  have hInitial := hInitialCap.mono_horizon hT hTcap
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
  have hFlow := hB.1.2.1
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
  have hDetC : ∀ t ∈ Ioc 0 T, ∀ x, ‖d.C t x‖ ≤ (2 * Kdet) * T ^ (-(1 / 2 : ℝ)) := by
    have hNorm := hBoundC.trans (mul_le_mul' (mul_le_mul' le_rfl
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T d.B).trans hLoss)) le_rfl)
    intro t ht x
    rw [(hw t ht).1]
    exact modifiedRemainder_det_bound_internal S hT hT₁ hKdet he hr hFlow hSolw hData hNorm t ht x
  obtain ⟨base, hBase, _, hBaseRep⟩ := hB.1.2.2
  obtain ⟨propagated, hvκ⟩ := (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hFlow
    ⟨base, hBase, hBaseRep⟩ hB.2.1 hB.2.2 hInitial.2.1).1
  have hv := isCovHeatPropagation_mono_class hκ hκσ hvκ
  obtain ⟨⟨hSize, hCauchy, _⟩, _⟩ := hCert
  obtain ⟨_, _, hFixed⟩ :=
    hMain w hρ hT hεm hB.1 hLoss hq hp' hp hSplit hData hSize hCauchy
  obtain ⟨C', H', hSol', hNC', hNH', _, hDet⟩ :=
    hDet hT hεd hB.1 hLoss hq hp hSplit hData
  have hPair := deterministicSystemSol_eqOn_of_lossBound S hC₀ hκ hσ hT hT₁ hB.1 hLoss
    hSol hSol' hNC hNC' hNH hNH'
  have hDetFinite : detBlockSize S d.B T ϰ (deterministicConnBlocks S d.B d.q χ d.C d.H)
      (deterministicHiggsBlocks S d.B d.p χ d.C d.H propagated) < ⊤ := by
    rw [detBlockSize_congr_Ioc S d.q d.p χ propagated hPair]
    exact (hDet propagated hv).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.add_lt_top.mpr ⟨((le_max_left _ _).trans hData).trans_lt ENNReal.ofReal_lt_top,
        ((le_max_right _ _).trans hData).trans_lt ENNReal.ofReal_lt_top⟩))
  obtain ⟨f, fLim, hFixed, hx, hh, hy, hz, hRem, qc, qh, qm, hqc, hqh, hqm, _, hRemLim⟩ :=
    hFixed d.C d.H hSol hNC hNH propagated hv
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
  choose ξ ζ hξ hζ hLA hLH hEarly hJet using modifiedRemainder_cutoff_linear_internal S hT hFacts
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
  have hRep := closedStep_remainders_of_cutoffFamily_internal S hκ hClosed hB hSol hq hp
    (by simpa only [zpow_neg, zpow_natCast] using hξ)
    (by simpa only [zpow_neg, zpow_natCast] using hζ)
    (by simpa only [zpow_neg, zpow_natCast] using hSolCut) hDecomp hRA hRH
  have hLimA : solNorm actA d.B T ν 0 RcLim ≤ ENNReal.ofReal Q := le_self_add.trans hLimBound
  have hLimH : solNorm actH d.B T ν 0 RhLim ≤ ENNReal.ofReal Q := le_add_self.trans hLimBound
  have hConvA (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
      Tendsto (fun m => Rc m j t x) atTop (𝓝 (RcLim j t x)) := by
    simpa only [Rc, RcLim, Data, dataAt, Pi.add_apply, add_assoc] using
      ((modifiedRemainder_solNorm_tendsto_at_internal actA hqc j.property ht x).add
        (modifiedRemainder_solNorm_tendsto_at_internal actA hqh j.property ht x)).add
        ((modifiedRemainder_solNorm_tendsto_at_internal actA hx j.property ht x).add
          (modifiedRemainder_solNorm_tendsto_at_internal actA hy j.property ht x))
  have hConvH (j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}) t (ht : t ∈ Ioc 0 T) x :
      Tendsto (fun m => Rh m j t x) atTop (𝓝 (RhLim j t x)) := by
    simpa only [Rh, RhLim, Data, dataAt, Pi.add_apply] using
      ((modifiedRemainder_solNorm_tendsto_at_internal actH hqm j.property ht x).add
        (modifiedRemainder_solNorm_tendsto_at_internal actH hh j.property ht x)).add
        (modifiedRemainder_solNorm_tendsto_at_internal actH hz j.property ht x)
  let t : ℝ := T
  have ht : t ∈ Ioc 0 T := ⟨hT, le_rfl⟩
  have hSeriesA x := modifiedRemainder_hasSum_limit_internal actA hT hShort hν hQ.le
    (fun m => le_self_add.trans (hCutBound m)) (hLimA.trans_lt ENNReal.ofReal_lt_top) hConvA hRA
    t ht x (fun m => by simpa only [Rc, Pi.add_apply] using
      (hRSum (⟨t, Ioc_subset_Icc_self ht⟩, x) ht.1 m).1)
  have hSeriesH x := modifiedRemainder_hasSum_limit_internal actH hT hShort hν hQ.le
    (fun m => le_add_self.trans (hCutBound m)) (hLimH.trans_lt ENNReal.ofReal_lt_top) hConvH hRH
    t ht x (fun m => by simpa only [Rh, Pi.add_apply] using
      (hRSum (⟨t, Ioc_subset_Icc_self ht⟩, x) ht.1 m).2)
  obtain ⟨J, hJ⟩ := exists_lowDyadicScale_eq_two_pow hT hShort
  have hBsm := contDiff_torusLift_slice hFlow.1 ht
  have hBc := continuous_of_continuous_comp_torusProj hBsm.continuous
  have hAc := continuous_of_continuous_comp_torusProj hAsm.continuous
  let C' (s : ℝ) := d.C s + v
  have hAeq : d.B t + C' t = A := by dsimp only [C', A, t, T]; rw [add_assoc]
  have hCC (x : Torus2) : ‖C' t x‖ ≤ D * T ^ (-(1 / 2 : ℝ)) := by
    change ‖d.C t x + v x‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (hDetC t ht x) (hvSize x)).trans_eq
      (by dsimp only [D]; ring))
  have hBCc : Continuous (d.B t + C' t) := hAeq.symm ▸ hAc
  obtain ⟨fa, hfa, hfaQ⟩ := modifiedRemainder_jetTail_internal actA (M := M) ht hShort hν hQ
    hD (le_max_left _ _) hJ hBc hBCc hCC hLimA (hRep t ht).1 hSeriesA
  obtain ⟨fh, hfh, hfhQ⟩ := modifiedRemainder_jetTail_internal actH (M := M) ht hShort hν hQ
    hD (le_max_right _ _) hJ hBc hBCc hCC hLimH (hRep t ht).2 hSeriesH
  rw [hAeq] at hfaQ hfhQ
  have hAction (j : ℕ) (i : Fin 2) :
      covDOneForm S.bracket A i (fa j) = covD actA A i (fa j) := by
    funext x
    exact PiLp.ext fun k => (covariantDerivativeWord_oneFormAct_apply S.bracket
      hAsm (hfa.1 j) [i] x k).symm
  have hJetsEq : dyadicJetBound (covDOneForm S.bracket A) J ν fa =
      dyadicJetBound (covD actA A) J ν fa := by
    simp only [dyadicJetBound, hAction]
  refine ⟨J, fa, fh, hJ, hfa, hfh, ?_, ?_⟩
  · rw [hJetsEq]
    exact hfaQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))
  · exact hfhQ.trans_eq (congrArg ENNReal.ofReal (by dsimp only [Q, p]; ring))

/-- Internal (#98; TeX L14394–14444). The modified split preserves the ordinary residuals,
and the midpoint transfer changes their covariant first jets by a bounded factor. -/
theorem modifiedRemainderGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedRemainderGoal.{uLaw, _, _} S := by
  classical
  unfold modifiedRemainderGoal ForModifiedRuns
  intro χ hχ
  filter_upwards [exists_modifiedRemainderJets S χ hχ] with C₀ hJets
  filter_upwards [hJets] with γ₀ hJets
  apply Eventually.of_forall
  intro γ₁
  apply Eventually.of_forall
  intro a
  filter_upwards [hJets, closedStep_remainderBounds_of_dyadicSum_internal S,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 64 by norm_num)] with ϰ hJets hProject hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκle : kappaOf ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
  have hκ₂ : kappaOf ϰ < 1 / 2 := by linarith [hϰ.2]
  have hLambda : lambda1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.1.le hϰ₁ (by decide)
  have hExponent : kappaOf ϰ / 2 + lambda1Of ϰ ≤ 1 / 2 := by linarith [hϰ.2]
  obtain ⟨eJets, heJets, Q, hQ, hJets⟩ := hJets
  obtain ⟨eProject, heProject, hProject⟩ := hProject
  let e := min eJets (min eProject (10 ^ (-10 : ℤ)))
  have he : e ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)) :=
    ⟨lt_min heJets (lt_min heProject (by norm_num)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  let K (β : ℝ) :=
    if h : 2 * deltaLossOf ϰ ≤ β ∧ β < 1 - lambdaOf ϰ then
      (hProject β h.1 h.2).choose * Q
    else 1
  have hK (β : ℝ) : 0 < K β := by
    dsimp only [K]
    split
    · rename_i h
      exact mul_pos (hProject β h.1 h.2).choose_spec.1 hQ
    · exact one_pos
  refine ⟨1, 1, zero_lt_one, zero_lt_one, fun c₄ _ cᵣ _ Krough _ =>
    ⟨1, zero_lt_one, fun Kmid _ => ⟨e, he, fun ε hε =>
      ⟨1, zero_lt_one, fun Cchange _ => ?_⟩⟩⟩⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  refine ⟨1, zero_lt_one, K, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRC W hW _ L₀ _ z hz _ _ R hRun
  obtain ⟨_, _, _, hPrepare, _, _, hEm, hFull, hPath⟩ := hOrd
  refine ⟨hK, fun m => ?_⟩
  have hSection (b : RestartState S ϰ a ε δ γ₀) :
      ∀ᵐ y ∂(P.map (testedWienerPath W)), (b, y) ∈ E :=
    (ae_map_iff hW.measurable_testedWienerPath.aemeasurable
      (hEm.preimage measurable_prodMk_left)).2 (hFull P 𝓕 W hW b)
  have hHit : ∀ᵐ x ∂P, R.runInput W m x ∈ E :=
    hW.ae_ordinaryRestart_mem_of_ae_ae (R.stop m) (clock_ne_top hRun.1 m)
      (hRun.1.2.2.2.1 m).1 hEm (Eventually.of_forall hSection)
  filter_upwards [hRun.1.2.2.2.2 m, hHit] with x hx hmem
  dsimp only
  let i := R.runInput W m x
  let τ := D.base.duration i
  let cap := stateCap S ϰ a ε δ γ₀ i.1
  let u := D.base.path i
  let d := D.base.plan i.1
  let b := R.state (m + 1) x
  let z' := b.val.1
  let w := shiftNoise W (R.t m) x
  obtain ⟨hτ, hτcap, _, hCert, hClosed, hWindow, hU, _, hNext, hSplit, _, hTransfer⟩ := hx
  have hw : RegularNoisePath w :=
    ⟨hW.isDistribution_shiftNoise (R.t m) x, hW.continuous_shiftNoise (R.t m) x⟩
  obtain ⟨_, _, _, _, hFacts, _, _, _⟩ := hPath i.1 w hw hmem
  obtain ⟨hPrep, hSlab, _, _, _⟩ := hPrepare i.1
  have hτreal : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have ht : (τ : ℝ) ∈ Ioc (0 : ℝ) τ := ⟨hτreal, le_rfl⟩
  have hCap : (cap : ℝ) ≤ ε := by
    dsimp only [cap, stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hτeps : (τ : ℝ) ≤ ε := (NNReal.coe_le_coe.mpr hτcap).trans hCap
  have hεshort : ε ≤ 1 / 128 := hε.2.trans (he.2.trans (by norm_num))
  have h₁ : (cap : ℝ) ≤ 1 := hCap.trans (hεshort.trans (by norm_num))
  let active := plannedHalf D k i.1 ≠ 0 ∧ τ = cap
  let v : Torus2 → Conn := if active then ⇑(D.transfer i) else 0
  have hOut : z' = modifiedSplitAt D k i τ := by
    change (R.state (m + 1) x).val.1 = _
    rw [hNext]
    exact hSplit
  have hState := hClosed.2.2.2.2.2.2.2 (τ : ℝ) ht
  have hSmooth := b.property.2.1
  have hEndpoint : z'.Aplus = d.B τ + d.C τ + v ∧
      z'.Aminus - endpointLinear D k i = (u.state τ).Aminus - u.U τ ∧
      z'.Hminus = (u.state τ).Hminus := by
    by_cases h : active
    · have ha : plannedHalf D k i.1 ≠ 0 := h.1
      have hτeq : τ = cap := h.2
      have hA : z' = {u.state τ with
          Aplus := (u.state τ).Aplus + D.transfer i
          Aminus := (u.state τ).Aminus - torusContinuousTestDual (D.transfer i)} := by
        rw [hOut, modifiedSplitAt]
        exact ite_eq_left ⟨ha, hτeq, hτeq⟩
      have hLin : endpointLinear D k i = windowConn D k i ((cap : ℝ) - plannedHalf D k i.1) := by
        unfold endpointLinear
        exact ite_eq_left ⟨ha, hτeq⟩
      have hFullA : u.U τ = D.fullA i τ := hU (Ioc_subset_Icc_self ht)
      rw [hτeq] at hFullA
      have hMid : D.fullA i cap = torusContinuousTestDual (D.transfer i) +
          windowConn D k i ((cap : ℝ) - plannedHalf D k i.1) :=
        hTransfer (pos_iff_ne_zero.mpr ha) hτeq
      refine ⟨?_, ?_, ?_⟩
      · rw [hA]
        change (u.state τ).Aplus + ⇑(D.transfer i) = _
        rw [hState.1, show v = ⇑(D.transfer i) from ite_eq_left h]
      · rw [hA]
        change (u.state τ).Aminus - torusContinuousTestDual (D.transfer i) -
            endpointLinear D k i = _
        rw [hLin, hτeq, hFullA, hMid]
        abel
      · rw [hA]
    · have hOff : ¬ (plannedHalf D k i.1 ≠ 0 ∧ τ = cap ∧ D.base.duration i = cap) :=
        fun h' => h ⟨h'.1, h'.2.1⟩
      have hA : z' = u.state τ := by
        rw [hOut, modifiedSplitAt]
        exact ite_eq_right hOff
      have hLin : endpointLinear D k i = u.U τ := by
        unfold endpointLinear
        exact ite_eq_right h
      rw [hA, hLin, show v = 0 from ite_eq_right h, add_zero]
      exact ⟨hState.1, rfl, rfl⟩
  have hv : ∀ y, ‖v y‖ ≤ (τ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro y
    by_cases h : active
    · have hτeq : τ = cap := h.2
      have hHalf : (plannedHalf D k i.1 : ℝ) = (cap : ℝ) / 2 :=
        halfDelay_eq_half_of_ne_zero h.1
      have hCapPos : 0 < (cap : ℝ) := hτreal.trans_le (NNReal.coe_le_coe.mpr hτcap)
      have hWindow' := hWindow
      unfold WindowData at hWindow'
      rw [hHalf] at hWindow'
      have hCapCert : certifiedAt S ϰ cap cap χ ρ d (D.base.continuation i.1) w := by
        change certifiedAt S ϰ cap τ χ ρ d (D.base.continuation i.1) w at hCert
        rwa [hτeq] at hCert
      rw [show v = ⇑(D.transfer i) from ite_eq_left h, hτeq]
      exact (midpointTransferSize S hCapPos h₁ hκ hκ₂ hPrep
        hCapCert hWindow' y).trans
          (Real.rpow_le_rpow_of_exponent_ge hCapPos h₁ (by linarith))
    · rw [show v = 0 from ite_eq_right h, Pi.zero_apply, norm_zero]
      exact Real.rpow_nonneg hτreal.le _
  obtain ⟨hA, hRemA, hRemH⟩ := hEndpoint
  obtain ⟨J, f, g, hJ, hf, hg, hfQ, hgQ⟩ := hJets (τ := τ) (cap := cap) (d := d) (u := u)
    hτ hτcap (hτeps.trans (hε.2.trans (min_le_left _ _))) hρ hPrep.1 hSlab hFacts hCert hClosed hv
    (hA ▸ hSmooth)
  rw [← hA] at hfQ hgQ
  rw [← hRemA] at hf
  rw [← hRemH] at hg
  let H := min (timeScale1 S ε δ (rOf ϰ) γ₀ z'.Aplus z'.Hplus) (timeScale2 S ε z'.Aplus)
  let H₀ := min (timeScale1 S ε δ (rOf ϰ) γ₀ z'.Aplus 0) (timeScale2 S ε z'.Aplus)
  have hNextCap : 0 < (stateCap S ϰ a ε δ γ₀ b : ℝ) := (hPrepare b).2.2.2.2.1.1
  have hH : 0 < H.toReal := hNextCap.trans_le (by
    dsimp only [stateCap, capOf]
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.toReal_min_ofReal_inv_le_toReal _
      (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _))
  have hScale : H.toReal ≤ H₀.toReal :=
    ENNReal.toReal_mono (AdmissibleRestart.min_timeScale_ne_top S _ _ _ _ _ _)
      (min_le_min (timeScale1_le_timeScale1_zero S _ _ _ _ _ _) le_rfl)
  intro β hβ hβν
  have hEqK : K β = (hProject β hβ hβν).choose * Q := dite_eq_left ⟨hβ, hβν⟩
  let testPath : StepPath S := {u with
    state := fun _ => z'
    U := fun _ => endpointLinear D k i
    Z := fun _ => u.Z τ}
  have hBound := (hProject β hβ hβν).choose_spec.2 (Q := Q) (u := testPath)
    hε.1 (hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))) hδ.1 hτreal
    (hτeps.trans hεshort) hQ.le (fun _ _ => ⟨hSmooth, J, f, g, hJ, hf, hg, hfQ, hgQ⟩)
    τ ht
  have hRem : RemainderAtSplit S ϰ ε δ γ₀ (K β) τ β z' (endpointLinear D k i) (u.Z τ) :=
    hEqK.symm ▸ hBound
  refine ⟨hRem, hRem.1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hβ₀ : 0 ≤ β := (mul_nonneg (by norm_num) (pow_nonneg hϰ.1.le _)).trans hβ
  have hPower : H₀.toReal ^ (-β / 2) ≤ H.toReal ^ (-β / 2) :=
    Real.rpow_le_rpow_of_nonpos hH hScale (by linarith)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hPower)
    (mul_nonneg (hK β).le (Real.rpow_nonneg hτreal.le _))

end YangMillsGlobal.Modified

end
