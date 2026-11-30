/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.IterationBackground
public import YangMillsGlobal.Frozen.Section5.ConnectionEnergyNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.HiggsRemainderNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.IsRegularLinearHiggs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import YangMillsGlobal.Deterministic.DecreaseEnergy
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughComparison

/-! # Terminal curvature derivative in the deterministic iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem iterationDerivative_lpNorm_two {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

private theorem iterationDerivative_lpNorm_top {f : Torus2 → ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    lpNorm f ⊤ volume = ⨆ x, f x := by
  have hm : MemLp f ⊤ volume := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (x : Torus2) : ‖f x‖ = f x := Real.norm_of_nonneg (hn x)
  have hc : IsClosed {x | f x ≤ lpNorm f ⊤ volume} := isClosed_le hf continuous_const
  have hae : {x | f x ≤ lpNorm f ⊤ volume} =ᵐ[(volume : Measure Torus2)] univ := by
    filter_upwards [ae_le_lpNorm_exponent_top hm] with x hx
    exact propext (iff_true_intro (by simpa only [hnorm] using hx))
  have hb (x : Torus2) : f x ≤ ⨆ y, f y := le_ciSup (isCompact_range hf).bddAbove x
  refine le_antisymm ?_ (ciSup_le fun x => ?_)
  · rw [← toReal_eLpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (le_trans (hn 0) (hb 0)) ?_)
    refine eLpNormEssSup_le_of_ae_enorm_bound (.of_forall fun x => ?_)
    rw [← ofReal_norm, hnorm]
    exact ENNReal.ofReal_le_ofReal (hb x)
  · have hx : x ∈ {x | f x ≤ lpNorm f ⊤ volume} := by rw [hc.ae_eq_univ_iff_eq.mp hae]; trivial
    exact hx

private theorem iterationDerivative_smooth (S : YMHSetting n 𝔤 V)
    {T t : ℝ} (ht : t ∈ Ioc 0 T)
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} (hBs : IsYMFlowOn S (Icc 0 T) Bs) :
    let F := fun s x => twoFormNorm (curvature S (Bs s) x)
    let timeCurv := (eLpNorm (fun s => s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal)
      2 (volume.restrict (Ioc 0 T))).toReal
    let DF := fun s => covDivCurvature S (Bs s)
    let diss := Real.sqrt (∫ s in Ioc 0 T, ∫ x : Torus2, ‖DF s x‖ ^ 2)
    Real.sqrt (∫ x, ‖DF t x‖ ^ 2) ≤
      (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖) *
        (t ^ (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss) := by
  intro F timeCurv DF diss
  let M (s : ℝ) := ⨆ x : Torus2, ‖curvature S (Bs s) x 0 1‖
  let E (s : ℝ) := ∫ x, ‖DF s x‖ ^ 2
  let w (s : ℝ) := Real.sqrt s * M s
  have hT := ht.1.trans_le ht.2
  have hM := (continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hBs).1
  have hE : ContinuousOn E (Icc 0 T) :=
    continuousOn_torus_integral (hBs.continuous_energy_densities S hT).2
  have hw : ContinuousOn w (Icc 0 T) := Real.continuous_sqrt.continuousOn.mul hM
  have hwEq (s : ℝ) (hs : s ∈ Icc 0 T) :
      s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal = w s := by
    have hBs' := contDiff_torusLift_slice hBs.1 hs
    have hF : Continuous (F s) := by
      simpa only [F, twoFormNorm_curvature_eq_norm] using
        (continuous_curvature_zero_one S (hBs'.of_le (by simp))).norm
    rw [toReal_eLpNorm, iterationDerivative_lpNorm_top hF (fun _ => Real.sqrt_nonneg _)]
    simp only [F, w, M, Real.sqrt_eq_rpow, twoFormNorm_curvature_eq_norm]
  have htime : timeCurv = Real.sqrt (∫ s in 0..T, s * M s ^ 2) := by
    dsimp only [timeCurv]
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc
      fun s hs => hwEq s (Ioc_subset_Icc_self hs)), toReal_eLpNorm,
      iterationDerivative_lpNorm_two
        ((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc),
      intervalIntegral.integral_of_le hT.le]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      dsimp only [w]
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hs.1.le]
  have hcurvPrefix : Real.sqrt (∫ s in 0..t, s * M s ^ 2) ≤ timeCurv := by
    rw [htime]
    exact Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs => mul_nonneg hs.1.le (sq_nonneg _))
      ((continuousOn_id.mul (hM.pow 2)).intervalIntegrable_of_Icc hT.le))
  have hdissPrefix : Real.sqrt (∫ s in 0..t, E s) ≤ diss := by
    change _ ≤ Real.sqrt (∫ s in Ioc 0 T, E s)
    rw [← intervalIntegral.integral_of_le hT.le]
    exact Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval le_rfl ht.1.le ht.2
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
      (hE.intervalIntegrable_of_Icc hT.le))
  have hBsPrefix := hBs.mono (Icc_subset_Icc_right ht.2)
  have hGrad := sqrt_time_mul_curvatureGradient_energy_le S ht.1 hBsPrefix
  simp only [← norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at hGrad
  change Real.sqrt (t * E t) ≤ _ at hGrad
  let β := ‖S.bracket.toContinuousBilinearMap‖
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hβ₂ : 0 ≤ 2 * β := mul_nonneg (by norm_num) hβ
  have htime₀ : 0 ≤ timeCurv := ENNReal.toReal_nonneg
  have hbound : Real.sqrt t * Real.sqrt (E t) ≤ (1 + 2 * β * timeCurv) * diss := by
    rw [← Real.sqrt_mul ht.1.le]
    exact hGrad.trans (mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcurvPrefix hβ₂))
      hdissPrefix (Real.sqrt_nonneg _) (by positivity))
  have hinv : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  calc
    Real.sqrt (E t) ≤ (1 + 2 * β * timeCurv) * diss / Real.sqrt t :=
      (le_div_iff₀ (Real.sqrt_pos.2 ht.1)).mpr ((mul_comm _ _).le.trans hbound)
    _ = (1 + 2 * β * timeCurv) * (t ^ (-(1 / 2 : ℝ)) * diss) := by
      rw [div_eq_mul_inv, hinv]; ring
    _ ≤ (1 + 2 * β) * (t ^ (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss) := by
      rw [show (1 + 2 * β) * (t ^ (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss) =
        ((1 + 2 * β) * (1 + timeCurv)) * (t ^ (-(1 / 2 : ℝ)) * diss) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hβ, htime₀])
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.sqrt_nonneg _))

private theorem iterationDerivative_directions (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj)) :
    let F := fun x => curvature S A x 0 1
    let D := fun i => covD S.bracket A i F
    let J := Real.sqrt (∫ x, ‖covDivCurvature S A x‖ ^ 2)
    eLpNorm (covDivCurvature S A) 2 volume < ⊤ ∧
    (eLpNorm (covDivCurvature S A) 2 volume).toReal = J ∧
    (∀ i, (eLpNorm (D i) 2 volume).toReal =
      Real.sqrt (∫ x, twoFormNorm (covDTwoForm S.bracket A i (curvature S A) x) ^ 2)) ∧
    J ≤ (∑ i : Fin 2, (eLpNorm (D i) 2 volume).toReal) ∧
    (∑ i : Fin 2, (eLpNorm (D i) 2 volume).toReal) ≤ 2 * J := by
  intro F D J
  have hc (i : Fin 2) : Continuous (D i) :=
    continuous_covD_bracket S (hA.of_le (by simp)) (contDiff_curvature S (m := 1) hA 0 1) i
  have hD : Continuous (covDivCurvature S A) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
      (f := fun x => (covDivCurvature S A x).ofLp) ?_
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun x => covDivCurvature S A x (0 : Fin 2))
      simpa only [covDivCurvature_apply_zero] using hc 1
    · change Continuous (fun x => covDivCurvature S A x (1 : Fin 2))
      simp only [covDivCurvature_apply_one]
      exact continuous_neg.comp (hc 0)
  have hJ : (∫ x, ‖covDivCurvature S A x‖ ^ 2) =
      (∫ x, ‖D 0 x‖ ^ 2) + ∫ x, ‖D 1 x‖ ^ 2 := by
    simp_rw [norm_covDivCurvature_sq]
    exact integral_add (integrable_torus_of_continuous ((hc 0).norm.pow 2))
      (integrable_torus_of_continuous ((hc 1).norm.pow 2))
  have hEq (i : Fin 2) : (eLpNorm (D i) 2 volume).toReal = Real.sqrt (∫ x, ‖D i x‖ ^ 2) := by
    rw [toReal_eLpNorm, iterationDerivative_lpNorm_two (hc i).aestronglyMeasurable]
  refine ⟨(hD.memLp_of_hasCompactSupport (.of_compactSpace _)).eLpNorm_lt_top, ?_, ?_, ?_, ?_⟩
  · exact iterationDerivative_lpNorm_two hD.aestronglyMeasurable
  · intro i
    simpa only [twoFormNorm_covDTwoForm_curvature_eq_norm] using hEq i
  · have hn (i : Fin 2) : 0 ≤ ∫ x, ‖D i x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    dsimp only [J]
    rw [hJ, Fin.sum_univ_two, hEq, hEq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt (hn 0), Real.sq_sqrt (hn 1),
      mul_nonneg (Real.sqrt_nonneg (∫ x, ‖D 0 x‖ ^ 2)) (Real.sqrt_nonneg (∫ x, ‖D 1 x‖ ^ 2))]
  · have hn (i : Fin 2) : 0 ≤ ∫ x, ‖D i x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    calc
      _ ≤ J + J := by
        dsimp only [J]
        rw [hJ, Fin.sum_univ_two, hEq, hEq]
        exact add_le_add (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hn 1)))
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (hn 0)))
      _ = _ := (two_mul J).symm

/-- Internal (#103, TeX L7611–7645). The terminal curvature derivative estimate
holds on the supplied admissible background and deterministic system path. -/
theorem iterationCurvatureDerivativeBound_of_path_internal (S : YMHSetting n 𝔤 V)
    {C₀ γ₀ γ₁ a ϰ Krough K₂ : ℝ} (hC₀ : 0 ≤ C₀)
    (hp : IterationParameterBounds γ₀ γ₁ a ϰ) (hKrough : 0 < Krough) (hK₂ : 0 < K₂) :
    let κ := kappaOf ϰ
    let r := rOf ϰ
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, T ∈ Ioc 0 (1 / 128) →
      ∀ {Bs B U L : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
        {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      IsSmoothYMFlowFrom S (Bs 0) Bs → u₀ ∈ negHolderSpace (-κ) →
      gronwallPertLoss S C₀ T Bs 100 ≤ ENNReal.ofReal (T ^ (-a)) →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
      (RoughAdmissibleWitness S κ C₀ T (T ^ (-2 * a)) Krough Bs u₀ B U L g g₀ ∧
        RoughSameGaugeHeatBounds S κ C₀ T (T ^ (-2 * a)) Krough Bs B g g₀) →
      ∀ {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsHiggsDataSplit r H₀ h₀ Hrough₀ →
      ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H h Rlin Plin : ℝ → Torus2 → V},
      (IsDeterministicSystemSol S T B C H H₀ ∧ IsLargeHiggs S r T B C h₀ h ∧ h 0 = h₀ ∧
        deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
        deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
        IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ Rlin ∧
        IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Plin ∧
        IsRegularLinearHiggs S r T B h₀ Plin ∧
        weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
          (fun s => s ^ (κ / 2 + 2 * a)) Rlin 0 ≤ 1 ∧
        weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤
          (fun s => s ^ (-(γ₁ - 4))) (H - Rlin - h) 0 ≤ ENNReal.ofReal K₂ ∧
        ∀ t ∈ Ioc 0 T,
          let N := fun (p : ℝ≥0∞) (b : ℝ) (u : ℝ → Torus2 → V) =>
            weightedDerivativeMixedNorm (oneFormAct S.bracket) B t p 2 (fun s => s ^ b)
              (fun s => deterministicHiggsCurrent S ((B + C) s) (u s)) 0
          deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
            ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) ∧
          connectionEnergyNorm S t B C ≤
            ENNReal.ofReal (K₂ * t ^ (-(11 / 10 : ℝ) * a)) * higgsCurrentForceNorm S t B C H ∧
          (∀ w : List (Fin 2), w.length ≤ 2 → ∀ x : Torus2,
            ‖covariantDerivativeWord (oneFormAct S.bracket) (B t) (C t) w x‖ ≤
              K₂ * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r - (w.length : ℝ) / 2)) ∧
          higgsRemainderNorm S t B (H - Rlin - h) ≤ ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) ∧
          (∀ (p : ℝ≥0∞) (b : ℝ), (p = 1 ∧ b = 0) ∨ (p = 2 ∧ b = 1 / 2) →
            N p b H ≤ N p b h + ENNReal.ofReal (K₂ * t ^ ((γ₁ - 4) / 2))) ∧
          weightedDerivativeMixedNorm (higgsAct S) B t ⊤ 4 (fun _ => 1) (h - Plin) 0 ≤
            ENNReal.ofReal (K₂ * t ^ (γ₁ - 4)) * eLpNorm h₀ 4 volume) →
      ∀ t ∈ Ioc 0 T,
        let F := fun s x => twoFormNorm (curvature S (Bs s) x)
        let timeCurv := (eLpNorm (fun s => s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal)
          2 (volume.restrict (Ioc 0 T))).toReal
        let DF := fun s => covDivCurvature S (Bs s)
        let diss := Real.sqrt (∫ s in Ioc 0 T, ∫ x : Torus2, ‖DF s x‖ ^ 2)
        let drop := ((eLpNorm h₀ 4 volume).toReal) ^ γ₁ - ((eLpNorm (h t) 4 volume).toReal) ^ γ₁
        let d := (γ₀ - 2) / 50 - 2 * a - 2 / r
        eLpNorm (covDivCurvature S ((B + C) t)) 2 volume < ⊤ ∧
        (eLpNorm (covDivCurvature S ((B + C) t)) 2 volume).toReal ≤
          K * t ^ (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss + K * t ^ (-(3 / 2 : ℝ) + d) +
          K * t ^ (-(1 / 2 : ℝ) + d) * ((eLpNorm (F t) 2 volume).toReal + K * Real.sqrt drop) := by
  intro κ r
  obtain ⟨KB, hKB, hBackground⟩ :=
    exists_iterationBackgroundBounds_of_admissible_witness_internal S hC₀ hp hKrough
  obtain ⟨D, hD, hDerivative⟩ := exists_sum_sqrt_integral_covDTwoForm_curvature_add_le S
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let v := Real.sqrt (volume (univ : Set Torus2)).toReal
  let q := 2 * Krough + v * (2 * K₂ + β * K₂ ^ 2)
  let P := D * K₂
  let E := Krough * (1 + v * KB) + D * ((K₂ + K₂ ^ 2) * v + K₂ * q)
  let G := 2 * (1 + 2 * β)
  let K := 1 + P + E + G
  have hβ : 0 ≤ β := norm_nonneg S.bracket.toContinuousBilinearMap
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hK : 0 < K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro T hT Bs B U L u₀ g g₀ hSmooth hu₀ hLoss hDatum hWitness H₀ Hrough₀ h₀ _
    C H h Rlin Plin hPath t ht F timeCurv DF diss drop d
  have hBg := hBackground hT hSmooth hu₀ hLoss hDatum hWitness
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCompare, _⟩ := hWitness.1
  obtain ⟨hSol, _, _, _, _, _, _, _, _, _, hPrefix⟩ := hPath
  obtain ⟨_, hB⟩ := hBg.background
  have hBs : IsYMFlowOn S (Icc 0 T) Bs := hSmooth.1.mono fun _ hs => hs.1
  have hBs' := contDiff_torusLift_slice hBs.1 (Ioc_subset_Icc_self ht)
  have hB' := contDiff_torusLift_slice hB.1.2.1.1 ht
  have hC' := contDiff_torusLift_slice hSol.2.1.1 ht
  have hA' : ContDiff ℝ ∞ (((B + C) t) ∘ torusProj) := hB'.add hC'
  have hjet := (hPrefix t ht).2.2.1
  have ht₁ : t ≤ 1 := ht.2.trans (hT.2.trans (by norm_num))
  have ha := hp.a_pos.le
  have hκ := hp.kappa_pos.le
  have hd : 0 ≤ d := hp.jet_gain_nonneg
  have hgain : κ / 2 + (31 / 10 : ℝ) * a + d ≤ 1 / 2 := hp.derivative_rough_error
  let p (b : ℝ) := t ^ b
  have hn (b : ℝ) : 0 ≤ p b := Real.rpow_nonneg ht.1.le _
  have hp_le {b c : ℝ} (h : b ≤ c) : p c ≤ p b :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ h
  have hp_mul (b c : ℝ) : p b * p c = p (b + c) := (Real.rpow_add ht.1 _ _).symm
  let M₀ := K₂ * p (-(1 / 2 : ℝ) + d)
  let M₁ := K₂ * p (-1 + d)
  let M₂ := K₂ * p (-(3 / 2 : ℝ) + d)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hK₂.le (hn _)
  have hM₁ : 0 ≤ M₁ := mul_nonneg hK₂.le (hn _)
  have hM₂ : 0 ≤ M₂ := mul_nonneg hK₂.le (hn _)
  have hjet₀ (x : Torus2) : ‖C t x‖ ≤ M₀ := by
    simpa only [M₀, p, d, covariantDerivativeWord, List.length_nil, Nat.cast_zero,
      zero_div, sub_zero, ← sub_add_eq_add_sub, ← add_sub_assoc] using hjet [] (by simp) x
  have hcomponent (w : List (Fin 2)) (hw : w.length ≤ 2) (x : Torus2) (i : Fin 2) :
      ‖covariantDerivativeWord S.bracket (B t) (fun y => C t y i) w x‖ ≤
        K₂ * t ^ (-(1 / 2 : ℝ) + (γ₀ - 2) / 50 - 2 * a - 2 / r - (w.length : ℝ) / 2) := by
    rw [← covariantDerivativeWord_oneFormAct_apply S.bracket hB' hC']
    exact (PiLp.norm_apply_le _ i).trans (hjet w hw x)
  have hjet₁ (x : Torus2) (i j : Fin 2) : ‖covD S.bracket (B t) i (fun y => C t y j) x‖ ≤ M₁ := by
    have h := hcomponent [i] (by simp) x j
    simp only [covariantDerivativeWord, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.cast_one] at h
    exact h.trans_eq (by dsimp only [M₁, p, d]; congr 2; ring)
  have hjet₂ (x : Torus2) (l i j : Fin 2) :
      ‖covD S.bracket (B t) l (covD S.bracket (B t) i (fun y => C t y j)) x‖ ≤ M₂ := by
    have h := hcomponent [l, i] (by simp) x j
    simp only [covariantDerivativeWord, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.cast_ofNat] at h
    exact h.trans_eq (by dsimp only [M₂, p, d]; congr 2; ring)
  let Fs (x : Torus2) := curvature S (Bs t) x 0 1
  let Fb (x : Torus2) := curvature S (B t) x 0 1
  let Fa (x : Torus2) := twoFormNorm (curvature S ((B + C) t) x)
  let Bdir (i : Fin 2) := eLpNorm (covD S.bracket (B t) i Fb) 2 volume
  let Sdir (i : Fin 2) := eLpNorm (covD S.bracket (Bs t) i Fs) 2 volume
  let Adir (i : Fin 2) := eLpNorm
    (covD S.bracket ((B + C) t) i (fun x => curvature S ((B + C) t) x 0 1)) 2 volume
  have hFsc : Continuous Fs := continuous_curvature_zero_one S (hBs'.of_le (by simp))
  have hFbc : Continuous Fb := continuous_curvature_zero_one S (hB'.of_le (by simp))
  have hFac : Continuous Fa := by
    simpa only [Fa, twoFormNorm_curvature_eq_norm] using
      (continuous_curvature_zero_one S (hA'.of_le (by simp))).norm
  have hF_eq : (eLpNorm (F t) 2 volume).toReal = lpNorm Fs 2 volume := by
    simpa only [F, twoFormNorm_curvature_eq_norm, toReal_eLpNorm, Fs] using
      lpNorm_norm (μ := volume) hFsc.aestronglyMeasurable 2
  have hSdir (i : Fin 2) : Sdir i ≠ ⊤ :=
    ((continuous_covD_bracket S (hBs'.of_le (by simp))
      (contDiff_curvature S (m := 1) (hBs'.of_le (by simp)) 0 1) i).memLp_of_hasCompactSupport
        (.of_compactSpace _)).eLpNorm_ne_top
  have hFsLp : MemLp Fs 2 volume := hFsc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hFsfin := hFsLp.eLpNorm_ne_top
  have hFsbound : lpNorm Fs 2 volume ≤ v * (KB * p (-1 - a / 10)) := by
    have hpoint (x : Torus2) : ‖Fs x‖ ≤ KB * p (-1 - a / 10) :=
      (le_add_of_nonneg_right (norm_nonneg (Fb x))).trans (hBg.curvature_sup t ht x)
    refine (lpNorm_mono_real (memLp_const _) hpoint).trans_eq ?_
    rw [lpNorm_const' (by norm_num) (by simp), measureReal_def,
      Real.norm_of_nonneg (mul_nonneg hKB.le (hn _)), ENNReal.toReal_ofNat,
      ← one_div, ← Real.sqrt_eq_rpow]
    dsimp only [v]
    ring
  have hrough := hCompare t ht 2 (Or.inl rfl)
  have hTpow : T ^ (-2 * a) ≤ p (-2 * a) :=
    Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by linarith)
  have hweight : Krough * T ^ (-2 * a) * p (-(κ / 2)) ≤ Krough * p (-2 * a - κ / 2) := by
    calc
      _ ≤ Krough * p (-2 * a) * p (-(κ / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTpow hKrough.le) (hn _)
      _ = _ := by rw [mul_assoc, hp_mul, sub_eq_add_neg]
  have hweight₀ : 0 ≤ Krough * T ^ (-2 * a) * p (-(κ / 2)) :=
    mul_nonneg (mul_nonneg hKrough.le (Real.rpow_nonneg hT.1.le _)) (hn _)
  have hCcurv : lpNorm Fa 2 volume ≤ lpNorm Fb 2 volume + v * (2 * M₁ + β * M₀ ^ 2) := by
    let c := 2 * M₁ + β * M₀ ^ 2
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    let f (x : Torus2) := ‖Fb x‖
    let g (_ : Torus2) := c
    have hf : MemLp f 2 volume := hFbc.norm.memLp_of_hasCompactSupport (.of_compactSpace _)
    have hg : MemLp g 2 volume := memLp_const _
    have hpoint (x : Torus2) : ‖Fa x‖ ≤ (f + g) x := by
      have diff {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ ∞ (A ∘ torusProj)) (j : Fin 2) :
          Differentiable ℝ (fun y => A (torusProj y) j) :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
          (hA.differentiable (by simp)))
      rw [Real.norm_of_nonneg (show 0 ≤ Fa x from Real.sqrt_nonneg _)]
      simpa only [Fa, f, g, c, Fb, Pi.add_apply, twoFormNorm_curvature_eq_norm, add_assoc] using
        twoFormNorm_curvature_add_le S (diff hB') (diff hC') (hjet₀ x) (hjet₁ x)
    refine ((lpNorm_mono_real (hf.add hg) hpoint).trans
      (lpNorm_add_le (g := g) hf (by norm_num))).trans_eq ?_
    rw [lpNorm_norm hFbc.aestronglyMeasurable, show g = fun _ => c from rfl,
      lpNorm_const' (by norm_num) (by simp), measureReal_def, Real.norm_of_nonneg hc,
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]
    dsimp only [v, c]
    ring
  have hrough₀ : lpNorm Fb 2 volume ≤ lpNorm Fs 2 volume + 2 * Krough * p (-1) := by
    have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hFsfin, ENNReal.ofReal_ne_top⟩) hrough.1
    rw [ENNReal.toReal_add hFsfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hweight₀ (add_nonneg (hn _) zero_le_one)),
      toReal_eLpNorm, toReal_eLpNorm] at hb
    refine hb.trans (add_le_add le_rfl ?_)
    change (Krough * T ^ (-2 * a) * p (-(κ / 2))) * (p (-(1 / 2 : ℝ)) + 1) ≤ _
    calc
      _ ≤ (Krough * p (-2 * a - κ / 2)) * (p (-(1 / 2 : ℝ)) + p (-(1 / 2 : ℝ))) :=
        mul_le_mul hweight (add_le_add le_rfl ((Real.rpow_zero t).symm.le.trans
          (hp_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)))) (add_nonneg (hn _) zero_le_one)
          (mul_nonneg hKrough.le (hn _))
      _ = 2 * Krough * p (-2 * a - κ / 2 + -(1 / 2 : ℝ)) := by
        calc
          _ = 2 * Krough * (p (-2 * a - κ / 2) * p (-(1 / 2 : ℝ))) := by ring
          _ = _ := by rw [hp_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp_le (by linarith)) (by positivity)
  have hrough₁ : (∑ i : Fin 2, (Bdir i).toReal) ≤
      (∑ i : Fin 2, (Sdir i).toReal) + Krough * (1 + v * KB) * p (-(3 / 2 : ℝ) + d) := by
    have hSb : (∑ i : Fin 2, Sdir i) ≠ ⊤ := by
      rw [Fin.sum_univ_two]; exact ENNReal.add_ne_top.2 ⟨hSdir 0, hSdir 1⟩
    have hFb : ((ENNReal.ofReal (t ^ (-1 : ℝ))) + eLpNorm Fs 2 volume) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hFsfin⟩
    have hupper : (∑ i : Fin 2, Sdir i) + ENNReal.ofReal
        (Krough * T ^ (-2 * a) * p (-(κ / 2))) *
        (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm Fs 2 volume) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hSb, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFb⟩
    have hrough' : (∑ i : Fin 2, Bdir i) ≤ _ := hrough.2
    have hBfin := ne_top_of_le_ne_top hupper hrough'
    have hb := ENNReal.toReal_mono hupper hrough'
    have hBi (i : Fin 2) : Bdir i ≠ ⊤ :=
      ne_top_of_le_ne_top hBfin (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [ENNReal.toReal_add hSb (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFb),
      ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top hFsfin,
      ENNReal.toReal_ofReal hweight₀, ENNReal.toReal_ofReal (hn (-1)),
      toReal_eLpNorm, ENNReal.toReal_sum (fun i _ => hBi i),
      ENNReal.toReal_sum (fun i _ => hSdir i)] at hb
    refine hb.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ (Krough * p (-2 * a - κ / 2)) * ((1 + v * KB) * p (-1 - a / 10)) := by
        apply mul_le_mul hweight _ (add_nonneg (hn _) lpNorm_nonneg) (mul_nonneg hKrough.le (hn _))
        rw [add_mul, one_mul]
        exact add_le_add (hp_le (by linarith)) (hFsbound.trans_eq (by ring))
      _ = (Krough * (1 + v * KB)) * p (-1 - κ / 2 - (21 / 10 : ℝ) * a) := by
        have hpow : p (-2 * a - κ / 2) * p (-1 - a / 10) =
            p (-1 - κ / 2 - (21 / 10 : ℝ) * a) := (hp_mul _ _).trans (congrArg p (by ring))
        rw [← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp_le (by linarith)) (by positivity)
  have hsq : M₀ ^ 2 ≤ K₂ ^ 2 * p (-1) := by
    dsimp only [M₀]
    rw [mul_pow, pow_two (p _), hp_mul]
    exact mul_le_mul_of_nonneg_left (hp_le (by linarith)) (sq_nonneg _)
  have hcross : M₀ * M₁ ≤ K₂ ^ 2 * p (-(3 / 2 : ℝ) + d) := by
    dsimp only [M₀, M₁]
    rw [mul_mul_mul_comm, ← pow_two, hp_mul]
    exact mul_le_mul_of_nonneg_left (hp_le (by linarith)) (sq_nonneg _)
  -- The order-zero comparison and first correction jet control the curvature
  -- factor directly. Its error gains the final exponent when multiplied by M₀.
  have hcurv : lpNorm Fa 2 volume ≤ lpNorm Fs 2 volume + q * p (-1) := by
    refine hCcurv.trans ?_
    calc
      _ ≤ lpNorm Fs 2 volume + 2 * Krough * p (-1) +
          v * (2 * (K₂ * p (-1)) + β * (K₂ ^ 2 * p (-1))) :=
        add_le_add hrough₀ (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hp_le (by linarith)) hK₂.le) (by norm_num))
            (mul_le_mul_of_nonneg_left hsq hβ)) hv)
      _ = _ := by dsimp only [q]; ring
  obtain ⟨hAfin, hAjoint, hAeq, hAlo, _⟩ :=
    iterationDerivative_directions S (hA'.of_le (by simp))
  obtain ⟨_, _, hBeq, _, _⟩ := iterationDerivative_directions S (hB'.of_le (by simp))
  obtain ⟨_, _, _, _, hShi⟩ := iterationDerivative_directions S (hBs'.of_le (by simp))
  have hadd := hDerivative (hB'.of_le (by simp)) (hC'.of_le (by simp)) hjet₀ hjet₁ hjet₂
  have hadd' : (∑ i : Fin 2, (Adir i).toReal) ≤ (∑ i : Fin 2, (Bdir i).toReal) +
      D * ((M₂ + M₀ * M₁) * v + M₀ * lpNorm Fa 2 volume) := by
    have hAeq' (i : Fin 2) : (Adir i).toReal =
        Real.sqrt (∫ x, twoFormNorm (covDTwoForm S.bracket ((B + C) t) i
          (curvature S ((B + C) t)) x) ^ 2) := hAeq i
    have hBeq' (i : Fin 2) : (Bdir i).toReal =
        Real.sqrt (∫ x, twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x) ^ 2) :=
      hBeq i
    simp only [hAeq', hBeq']
    rw [iterationDerivative_lpNorm_two hFac.aestronglyMeasurable]
    simp only [fun x => Real.norm_of_nonneg (show 0 ≤ Fa x from Real.sqrt_nonneg _)]
    exact hadd
  have hsmooth := iterationDerivative_smooth S ht hBs
  have hfactor : M₀ * lpNorm Fa 2 volume ≤
      M₀ * lpNorm Fs 2 volume + K₂ * q * p (-(3 / 2 : ℝ) + d) := calc
    _ ≤ M₀ * (lpNorm Fs 2 volume + q * p (-1)) := mul_le_mul_of_nonneg_left hcurv hM₀
    _ = _ := by
      dsimp only [M₀]
      have hpow : p (-(1 / 2 : ℝ) + d) * p (-1) = p (-(3 / 2 : ℝ) + d) :=
        (hp_mul _ _).trans (congrArg p (by ring))
      rw [← hpow]
      ring
  refine ⟨hAfin, ?_⟩
  calc
    _ ≤ (∑ i : Fin 2, (Adir i).toReal) := hAjoint.le.trans hAlo
    _ ≤ _ := hadd'
    _ ≤ (2 * ((1 + 2 * β) * (p (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss)) +
          Krough * (1 + v * KB) * p (-(3 / 2 : ℝ) + d)) +
        D * (((K₂ + K₂ ^ 2) * p (-(3 / 2 : ℝ) + d)) * v +
          (M₀ * lpNorm Fs 2 volume + K₂ * q * p (-(3 / 2 : ℝ) + d))) := by
      apply add_le_add
      · exact hrough₁.trans (add_le_add
          (hShi.trans (mul_le_mul_of_nonneg_left hsmooth (by norm_num))) le_rfl)
      · have hsum : M₂ + M₀ * M₁ ≤ (K₂ + K₂ ^ 2) * p (-(3 / 2 : ℝ) + d) :=
          (add_le_add (le_refl M₂) hcross).trans_eq (by dsimp only [M₂]; ring)
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hsum hv) hfactor) hD.le
    _ = G * (p (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss) + E * p (-(3 / 2 : ℝ) + d) +
        P * (p (-(1 / 2 : ℝ) + d) * lpNorm Fs 2 volume) := by dsimp only [G, E, P, M₀]; ring
    _ ≤ _ := by
      rw [hF_eq]
      have htcurv : 0 ≤ timeCurv := ENNReal.toReal_nonneg
      have hds : 0 ≤ diss := Real.sqrt_nonneg _
      have hKG : G ≤ K := by dsimp only [K]; linarith
      have hKE : E ≤ K := by dsimp only [K]; linarith
      have hKP : P ≤ K := by dsimp only [K]; linarith
      have hmain := mul_le_mul_of_nonneg_right hKG
        (mul_nonneg (mul_nonneg (hn (-(1 / 2 : ℝ))) (add_nonneg zero_le_one htcurv)) hds)
      have herror := mul_le_mul_of_nonneg_right hKE (hn (-(3 / 2 : ℝ) + d))
      have hterm : 0 ≤ lpNorm Fs 2 volume := lpNorm_nonneg
      have hcurv := mul_le_mul_of_nonneg_right hKP (mul_nonneg (hn (-(1 / 2 : ℝ) + d)) hterm)
      have hdrop : 0 ≤ K * p (-(1 / 2 : ℝ) + d) * (K * Real.sqrt drop) :=
        mul_nonneg (mul_nonneg hK.le (hn _)) (mul_nonneg hK.le (Real.sqrt_nonneg _))
      change _ ≤ K * p (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss + K * p (-(3 / 2 : ℝ) + d) +
        K * p (-(1 / 2 : ℝ) + d) * (lpNorm Fs 2 volume + K * Real.sqrt drop)
      calc
        _ ≤ K * (p (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss) + K * p (-(3 / 2 : ℝ) + d) +
            K * (p (-(1 / 2 : ℝ) + d) * lpNorm Fs 2 volume) :=
          add_le_add (add_le_add hmain herror) hcurv
        _ ≤ _ := by
          rw [mul_add]
          convert le_add_of_nonneg_right hdrop using 1
          ring

end YangMillsGlobal.Proofs
