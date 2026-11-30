/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffParaCovariantRows
public import YangMillsGlobal.Stochastic.CutoffEnhancementRealizations
public import YangMillsGlobal.Stochastic.FlatExplicitCovariance
public import YangMillsGlobal.LocalTheory.ParacontrolledTensors
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Frozen.Section9.ExplicitIntegrals
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.SchauderKernelRows
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.FlatVarianceRenormalization
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The realized paracontrolled mean and its flat contribution -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

/-- Internal (#106). The middle flat leg reassembles to the mollified value kernel on
each admissible lag. Its cap and low scale are the ones used by `makeEnhancedData`. -/
theorem sum_rhoEps_dyadicCutoffN_eq {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1 / 128)
    (m : ℕ) {u : ℝ} (hu : u ∈ Ioc 0 T) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    let J := (Finset.range (m + 2)).filter (fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j)
    (∑ j ∈ J, rhoEps ρ ε u * dyadicCutoffN χ ((2 : ℝ) ^ j) u) = rhoEps ρ ε u := by
  classical
  intro ε J
  let D := {j : ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  have hD : (∑' j, D.indicator (fun j => dyadicCutoffN χ ((2 : ℝ) ^ j) u) j) = 1 :=
    (hasSum_indicator_chi_sq_ge_lowScale hχ.2.2.1 hχ.2.2.2 hT hT₁
      (isGreatest_lowDyadicScale hT hT₁) hu).tsum_eq
  let w (j : ℕ) := rhoEps ρ ε u * D.indicator (fun j => dyadicCutoffN χ ((2 : ℝ) ^ j) u) j
  have hw : (∑' j, w j) = rhoEps ρ ε u := by
    rw [show (∑' j, w j) = rhoEps ρ ε u *
      ∑' j, D.indicator (fun j => dyadicCutoffN χ ((2 : ℝ) ^ j) u) j from tsum_mul_left]
    rw [hD, mul_one]
  calc
    _ = ∑ j ∈ J, w j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjD : j ∈ D := (Finset.mem_filter.mp hj).2
      simp only [w, indicator_of_mem hjD]
    _ = ∑' j, w j := (tsum_eq_sum (s := J) ?_).symm
    _ = rhoEps ρ ε u := hw
  intro j hj
  by_cases hlo : j ∈ D
  · have hcap : m + 2 ≤ j := by
      by_contra! h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hlo⟩)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hscale : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ one_le_two hcap
    have hfour : 4 ≤ ε * (2 : ℝ) ^ j := by
      rw [show (4 : ℝ) = ε * (2 : ℝ) ^ (m + 2) by
        dsimp only [ε]
        rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]
        norm_num]
      exact mul_le_mul_of_nonneg_left hscale hε.le
    simp only [w, indicator_of_mem hlo]
    exact rhoEps_mul_chi_sq_eq_zero_of_sixteen_le_sq hρ hχ.2.2.1 hε
      ((show (16 : ℝ) = 4 ^ 2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) hfour 2)) u
  · simp only [w, indicator_of_notMem hlo, mul_zero]

private theorem flatExplicitBandCovariance_eq_zero_below_lowScale {ρ χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {ε t T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1 / 128)
    (ht : t ∈ Icc 0 T) {K L : ℕ} (hKL : (2 : ℝ) ^ K < lowDyadicScale T ∨
      (2 : ℝ) ^ L < lowDyadicScale T) (x : Torus2) (i l : Fin 2) :
    flatExplicitBandCovariance ρ χ ε ((2 : ℝ) ^ K) ((2 : ℝ) ^ L) t x i l = 0 := by
  rw [flatExplicitBandCovariance_eq_lag ρ χ ε _ _ ht.1]
  split
  · rw [intervalIntegral.integral_of_le ht.1]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    rcases hKL with hK | hL
    · have hConv : rhoEpsDyadicCutoffConv ρ ε χ ((2 : ℝ) ^ K) r = 0 := by
        rw [rhoEpsDyadicCutoffConv, intervalIntegral.integral_of_le hr.1.le]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro s hs
        rw [dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT₁
          (hs.2.trans (hr.2.trans ht.2)) hK, mul_zero]
      rw [hConv, zero_mul, zero_mul]
    · rw [dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT₁ (hr.2.trans ht.2) hL,
        mul_zero, mul_zero, zero_mul]
  · rfl

/-- Internal (#106). On a shorter slab, the extra bands allowed by the reference horizon
vanish, so the two flat covariance sums coincide pointwise. -/
theorem flatExplicitResonantCovariance_eq_of_horizon_le {ρ χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {θ ε t T U : ℝ} (hT : 0 < T) (hTU : T ≤ U)
    (hU : U ≤ 1 / 128) (ht : t ∈ Icc 0 T) {nT nU : ℕ}
    (hnT : lowDyadicScale T = (2 : ℝ) ^ nT) (hnU : lowDyadicScale U = (2 : ℝ) ^ nU)
    (x : Torus2) (i l : Fin 2) :
    flatExplicitResonantCovariance ρ χ θ ε nT t x i l =
      flatExplicitResonantCovariance ρ χ θ ε nU t x i l := by
  have hn : nU ≤ nT := by
    have h := lowDyadicScale_le_of_le hT hTU hU
    rw [hnT, hnU] at h
    exact (pow_le_pow_iff_right₀ one_lt_two).mp h
  unfold flatExplicitResonantCovariance
  refine tsum_congr fun p => ?_
  by_cases hU' : p ∈ resonantBandIndex θ nU
  · rw [indicator_of_mem hU']
    by_cases hT' : p ∈ resonantBandIndex θ nT
    · exact indicator_of_mem hT' _
    · rw [indicator_of_notMem hT']
      rcases mem_resonantBandIndex_iff.mp hU' with ⟨_, _, h₁, h₂⟩
      have hlow : p.1 < nT ∨ p.2 < nT := by
        by_contra! h
        exact hT' (mem_resonantBandIndex_iff.mpr ⟨h.1, h.2, h₁, h₂⟩)
      symm
      apply flatExplicitBandCovariance_eq_zero_below_lowScale hχ hT (hTU.trans hU) ht _ x i l
      rw [hnT]
      exact hlow.imp (pow_lt_pow_right₀ one_lt_two) (pow_lt_pow_right₀ one_lt_two)
  · have hT' : p ∉ resonantBandIndex θ nT := by
      intro hp
      rcases mem_resonantBandIndex_iff.mp hp with ⟨h₁, h₂, h₃, h₄⟩
      exact hU' (mem_resonantBandIndex_iff.mpr ⟨hn.trans h₁, hn.trans h₂, h₃, h₄⟩)
    rw [indicator_of_notMem hU', indicator_of_notMem hT']

private theorem aestronglyMeasurable_flatExplicitResonantCovariance {χ ρ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass) (θ ε : ℝ) (n₀ : ℕ)
    {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1 / 2) (x : Torus2) (i l : Fin 2) :
    AEStronglyMeasurable (fun t => flatExplicitResonantCovariance ρ χ θ ε n₀ t x i l)
      (volume.restrict (Icc 0 T)) := by
  unfold flatExplicitResonantCovariance
  apply AEMeasurable.aestronglyMeasurable
  refine AEMeasurable.tsum fun p => ?_
  by_cases hp : p ∈ resonantBandIndex θ n₀
  · simp only [indicator_of_mem hp]
    refine ContinuousOn.aemeasurable ?_ measurableSet_Icc
    by_cases hil : i = l
    · let K := (2 : ℝ) ^ p.1
      let L := (2 : ℝ) ^ p.2
      let A := fun s => rhoEpsDyadicCutoffConv ρ ε χ K s * rhoEps ρ ε s
      have hA : Continuous A :=
        (continuous_rhoEpsDyadicCutoffConv hρ hχ ε K).mul (continuous_rhoEps_of_mem hρ ε)
      have hP : ContinuousOn (rhoEpsBandPairIntegral ρ χ ε K L) (Icc 0 T) := by
        unfold rhoEpsBandPairIntegral
        rw [← uIcc_of_le hT]
        refine intervalIntegral.continuousOn_primitive_interval' ?_ left_mem_uIcc
        simpa only [A, mul_assoc] using
          intervalIntegrable_mul_dyadicCutoffN_inv_sq hχ hA (show 0 < L by positivity) 0 T
      obtain ⟨C, _, hC⟩ := exists_abs_flatHeatGradientVarianceDefect_le
      have hR : ContinuousOn (rhoEpsBandGradientRemainder ρ χ ε K L 0 0) (Icc 0 T) := by
        change ContinuousOn (fun t => ∫ s in (0 : ℝ)..t,
          rhoEpsDyadicCutoffConv ρ ε χ K s * (rhoEps ρ ε s * dyadicCutoffN χ L s) *
            flatHeatGradientVarianceDefect 0 0 s) (Icc 0 T)
        simpa only [A, mul_assoc] using
          continuousOn_weightedDyadicCutoffPrimitive hχ (L := L) hA
            (continuousOn_flatHeatGradientVarianceDefect 0 0) (fun r hr hr' => hC r hr hr' 0 0)
            hT hT₁
      refine (hP.const_mul (32 * Real.pi)⁻¹ |>.add hR).congr fun t ht => ?_
      rw [flatExplicitBandCovariance_eq_lag ρ χ ε K L ht.1 x, ite_eq_left hil]
      exact intervalIntegral_rhoEpsBand_flatRow_eq (L := L) hρ hχ ε K (by positivity) ht.1
        (ht.2.trans hT₁) 0 0
    · exact continuousOn_const.congr fun t ht => by
        rw [flatExplicitBandCovariance_eq_lag ρ χ ε _ _ ht.1 x, ite_eq_right hil]
  · simpa only [indicator_of_notMem hp] using
      (aemeasurable_const : AEMeasurable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Icc 0 T)))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Internal (#106). The flat mean rate with one constant and one scalar correction for
all admissible horizons. Tensorization multiplies the bound by the norm of the fixed tensor. -/
theorem exists_uniform_flatParaMeanDefect_rate {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {θ q ν : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (hq : 1 < q) (hν : 0 < ν)
    (hνq : ν < 1 / q) (hνθ : ν < θ) :
    ∃ C > (0 : ℝ), ∃ c : ℝ → ℝ, MemLp c ⊤ (volume.restrict (Ici 0)) ∧
      ∀ {T : ℝ}, 0 < T → T ≤ 1 / 128 →
      ∀ {n₀ : ℕ}, lowDyadicScale T = (2 : ℝ) ^ n₀ →
      ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass → ∀ (m : ℕ) (i l : Fin 2) (v : F),
        let ε := ((2 : ℝ) ^ m)⁻¹
        let H := fun t x => (flatExplicitResonantCovariance ρ χ θ ε n₀ t x i l -
          (if i = l then 4⁻¹ else 0) *
            (sigmaSq ρ ε + cRho ρ ε + c t + (8 * Real.pi)⁻¹ * Real.log t)) • v
        let μ := volume.restrict (Icc (0 : ℝ) T)
        AEStronglyMeasurable (Function.uncurry H) (μ.prod (volume : Measure Torus2)) ∧
        eLpNorm (fun t => eLpNorm (H t) ⊤ volume) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (C * ε ^ (2 * ν) * ‖v‖) := by
  let U : ℝ := 1 / 128
  have hU : 0 < U := by norm_num [U]
  obtain ⟨nU, hnU⟩ := exists_lowDyadicScale_eq_two_pow hU (le_rfl (a := U))
  obtain ⟨c, hc, hRate⟩ := explicit_integrals hχ hθ hθ₁ hU (le_rfl (a := U))
  obtain ⟨C, hC, hBound⟩ := hRate hq hν (lt_min hνq hνθ)
  refine ⟨C, hC, c, hc, ?_⟩
  intro T hT hTU n₀ hn₀ ρ hρ m i l v ε H μ
  let f (t : ℝ) :=
    flatExplicitResonantCovariance ρ χ θ ε nU t 0 i l -
      (if i = l then 4⁻¹ else 0) *
        (sigmaSq ρ ε + cRho ρ ε + c t + (8 * Real.pi)⁻¹ * Real.log t)
  let μU := volume.restrict (Icc (0 : ℝ) U)
  have hμ : μ ≤ μU :=
    Measure.restrict_mono (Icc_subset_Icc_right hTU) le_rfl
  have hConst {t : ℝ} (ht : t ∈ Icc 0 U) (x : Torus2) :
      flatExplicitResonantCovariance ρ χ θ ε nU t x i l =
        flatExplicitResonantCovariance ρ χ θ ε nU t 0 i l := by
    rw [flatExplicitResonantCovariance_eq_lag ρ χ θ ε nU ht.1 x,
      flatExplicitResonantCovariance_eq_lag ρ χ θ ε nU ht.1 0]
  let G (t : ℝ) (x : Torus2) :=
    flatExplicitResonantCovariance ρ χ θ ε nU t x i l -
      (if i = l then 4⁻¹ else 0) *
        (sigmaSq ρ ε + cRho ρ ε + c t + (8 * Real.pi)⁻¹ * Real.log t)
  have hG : (fun t => eLpNorm (G t) ⊤ volume) =ᵐ[μU] fun t => ‖f t‖ₑ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) U)
      measurableSet_Icc] with t ht
    have he : G t = fun _ => f t := funext fun x => by simp only [G, f, hConst ht x]
    rw [he, eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne (volume : Measure Torus2))]
    simp
  have hIndex : resonantBandIndex θ nU =
      {p : ℕ × ℕ | lowDyadicScale U ≤ (2 : ℝ) ^ p.1 ∧ lowDyadicScale U ≤ (2 : ℝ) ^ p.2 ∧
        ¬ (2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∧
        ¬ (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ)} := by
    ext p
    rw [mem_resonantBandIndex_iff, Set.mem_ofPred_eq, hnU]
    simp only [pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  have hGE : eLpNorm (fun t => ‖f t‖ₑ) (ENNReal.ofReal q) μU ≤
      ENNReal.ofReal (C * ε ^ (2 * ν)) := by
    rw [← eLpNorm_congr_ae hG]
    simpa only [G, flatExplicitResonantCovariance, flatExplicitBandCovariance, hIndex] using
      hBound ρ hρ ε ⟨m, rfl⟩ i l
  have hcU : AEStronglyMeasurable c μU :=
    hc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hf : AEStronglyMeasurable f μU :=
    (aestronglyMeasurable_flatExplicitResonantCovariance hχ hρ θ ε nU hU.le
      (by norm_num [U]) 0 i l).sub
      (aestronglyMeasurable_const.mul ((aestronglyMeasurable_const.add hcU).add
        (aestronglyMeasurable_const.mul Real.measurable_log.aestronglyMeasurable)))
  have hF : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * ε ^ (2 * ν)) :=
    (eLpNorm_mono_measure f hμ).trans <| by rwa [eLpNorm_enorm f hf] at hGE
  have hH {t : ℝ} (ht : t ∈ Icc 0 T) (x : Torus2) : H t x = f t • v := by
    dsimp only [H]
    rw [flatExplicitResonantCovariance_eq_of_horizon_le hχ hT hTU le_rfl ht hn₀ hnU,
      hConst ⟨ht.1, ht.2.trans hTU⟩ x]
  have hfv : AEStronglyMeasurable (fun t => f t • v) μ :=
    (hf.mono_measure hμ).smul aestronglyMeasurable_const
  refine ⟨hfv.comp_fst.congr ?_, ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc)] with z hz
    exact (hH hz z.2).symm
  have he : ∀ᵐ t ∂μ, eLpNorm (H t) ⊤ volume = ‖‖v‖ * f t‖ₑ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T)
      measurableSet_Icc] with t ht
    rw [show H t = (fun _ => f t • v) from funext (hH ht), eLpNorm_const _
      ENNReal.top_ne_zero (NeZero.ne (volume : Measure Torus2))]
    simp only [ENNReal.toReal_top, one_div, inv_zero, ENNReal.rpow_zero, one_mul,
      ← ofReal_norm, norm_smul,
      Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]
  have hm : AEStronglyMeasurable (fun t => ‖v‖ * f t) μ :=
    aestronglyMeasurable_const.mul (hf.mono_measure hμ)
  rw [eLpNorm_congr_ae he, eLpNorm_enorm _ hm]
  change eLpNorm (‖v‖ • f) (ENNReal.ofReal q) μ ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg v),
    ENNReal.ofReal_mul' (norm_nonneg v), mul_comm (ENNReal.ofReal (C * ε ^ (2 * ν)))]
  exact mul_le_mul_of_nonneg_left hF zero_le

section ActualTensors

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

/-- Internal (#106). The input to the frozen paracontrolled Duhamel field
is the finite sum of the realized capped bands above the low scale. -/
@[expose] noncomputable def paraCutoffDuhamelInput
    (I : Inputs S χ Ω) (ϰ : ℝ) (m : ℕ) (ω : Ω) (t : ℝ) (x : Torus2) : Y :=
  ∑ j ∈ (Finset.range (m + 2)).filter (fun j => lowDyadicScale I.T ≤ (2 : ℝ) ^ j),
    (I.D ϰ ω m).ansatz.linear j t x

/-- Internal (#106). The frozen tensor is a finite sum of tested Duhamel
and linear bands followed by its deterministic subtraction. -/
theorem paraCutoffTensor_eq_finset (I : Inputs S χ Ω) {ϰ : ℝ}
    (hθ : thetaOf ϰ ≤ 1 / 2) (m : ℕ) (ω : Ω) (i l : Fin 2) (t : ℝ) (x : Torus2) :
    let ε := ((2 : ℝ) ^ m)⁻¹
    (I.D ϰ ω m).paracontrolled i l t x =
      (∑ v ∈ paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1),
        covD (yAct S) (I.B t) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ v.1.1)
          (paraCutoffDuhamelInput I ϰ m ω) t) x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x) -
      (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • noiseCovarianceTensor 𝔤 V := by
  intro ε
  let U (j : ℕ) (s : ℝ) (y : Torus2) :=
    covD (yAct S) (I.B s) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
      (paraCutoffDuhamelInput I ϰ m ω) s) y
  let G (j : ℕ) (s : ℝ) := covD (yAct S) (I.B s) l ((I.D ϰ ω m).ansatz.linear j s)
  have hcap (j : ℕ) (hj : m + 1 < j) : G j = 0 := by
    have hJ : ¬ j ≤ m + 1 := not_le_of_gt hj
    have hzero : (I.D ϰ ω m).ansatz.linear j = 0 := by
      funext s y
      simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, hJ]
    funext s y
    simp [G, hzero, covD, torusPartial]
  change paracontrolledResonantTensor I.T (thetaOf ϰ) U G t x - _ = _
  rw [paracontrolledResonantTensor_eq_sum I.T _ hθ U G hcap]

/-- Internal (#106). Pointwise integrability in the Wiener probability measure. -/
theorem integrable_paraCutoffDuhamelInput (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 I.T) (x : Torus2) :
    Integrable (fun ω => paraCutoffDuhamelInput I ϰ m ω t x) I.P := by
  unfold paraCutoffDuhamelInput
  exact integrable_finsetSum _ fun j _ => integrable_cutoffLinear I hχ hT₀ hκ₁ hI m j ht x

/-- Internal (#106). The Duhamel input is jointly a.e. strongly measurable. -/
theorem aestronglyMeasurable_paraCutoffDuhamelInput (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    AEStronglyMeasurable (fun z : Ω × (ℝ × Torus2) =>
      paraCutoffDuhamelInput I ϰ m z.1 z.2.1 z.2.2)
      (I.P.prod (schauderCylinder I.T)) := by
  let : IsProbabilityMeasure I.P := hI.1
  classical
  obtain ⟨X, hX, he⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let J := (Finset.range (m + 2)).filter (fun j => lowDyadicScale I.T ≤ (2 : ℝ) ^ j)
  have hSum : StronglyMeasurable (fun z => ∑ j ∈ J, X m j z) := by
    simpa only [← Finset.sum_apply] using Finset.stronglyMeasurable_sum J (fun j _ => hX m j)
  refine hSum.aestronglyMeasurable.congr ?_
  have ht : ∀ᵐ z ∂schauderCylinder I.T, z.1 ∈ Ioc 0 I.T := by
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae ht] with z hω hz
  exact Finset.sum_congr rfl fun j _ => (hω m j).2 _ ⟨hz.1.le, hz.2⟩ _

private theorem paraCutoffLinear_eq_zero_early (I : Inputs S χ Ω)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (ϰ : ℝ) (m j : ℕ) (ω : Ω) {t : ℝ} (ht : t ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2) (x : Torus2) :
    (I.D ϰ ω m).ansatz.linear j t x = 0 := by
  rw [cutoffLinear_eq_raw I hχ hρ]
  simp only [cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_of_early _ _ hρ m j ht, map_zero, add_zero]

/-- Internal (#106). Samplewise integrability of the Duhamel input over
the source cylinder, including when the cutoff makes the entire slab zero. -/
theorem ae_integrable_paraCutoffDuhamelInput (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    ∀ᵐ ω ∂I.P, Integrable (Function.uncurry (paraCutoffDuhamelInput I ϰ m ω))
      (schauderCylinder I.T) := by
  obtain ⟨_, _, he⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  filter_upwards [he] with ω hω
  let δ := (((2 : ℝ) ^ m)⁻¹) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D := Icc δ I.T ×ˢ (univ : Set Torus2)
  have hC (j : ℕ) : ContinuousOn (fun z : ℝ × Torus2 =>
      (I.D ϰ ω m).ansatz.linear j z.1 z.2) D := by
    have h := continuous_torusLift_slab ((hω m j).1.continuousOn.mono
      (prod_mono (show Icc δ I.T ⊆ Ioc 0 I.T from fun _ hz => ⟨hδ.trans_le hz.1, hz.2⟩)
        Subset.rfl))
    rw [continuousOn_iff_continuous_domRestrict]
    exact h.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun z : D => z.property.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hInt : IntegrableOn (Function.uncurry (paraCutoffDuhamelInput I ϰ m ω)) D := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    change ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ j ∈ (Finset.range (m + 2)).filter (fun j => lowDyadicScale I.T ≤ (2 : ℝ) ^ j),
        (I.D ϰ ω m).ansatz.linear j z.1 z.2) D
    exact continuousOn_finsetSum _ fun j _ => hC j
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
  refine hInt.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun z hz => ?_
  have hzδ : z.1 < δ := lt_of_not_ge fun h => hz.2 ⟨⟨h, hz.1.1.2⟩, mem_univ _⟩
  unfold Function.uncurry paraCutoffDuhamelInput
  exact Finset.sum_eq_zero fun j _ =>
    paraCutoffLinear_eq_zero_early I hχ hI.2.2.2.1 ϰ m j ω hzδ.le z.2

private theorem para_uniformTerminalRows (I : Inputs S χ Ω)
    {C₀ ϰ D c : ℝ} {j : ℕ} (hD : 0 < D) (hc : 0 < c)
    (hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤)
    (hrows : localizedRowBounds (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
      (lossFactor S C₀ ϰ I.T I.B) 0 D c) :
    ∀ w : List (Option (Fin 2)), parabolicOrder w ≤ 10 →
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) I.T, ∀ x s y, 0 < s → s < t →
        ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
          w t x s y‖ ≤ M := by
  let Λ := lossFactor S C₀ ϰ I.T I.B
  let N := (2 : ℝ) ^ j
  intro w hw
  refine ⟨D * Λ.toReal * N ^ (parabolicOrder w + 2), ?_⟩
  intro t ht x s y hs hst
  have h := hrows w hw [] (by simp) hs hst ht.2 y x
  change ‖schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T N
    w t x s y‖ₑ ≤ _ at h
  simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, neg_zero, zero_div,
    Real.rpow_zero, one_mul] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hΛ, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  simp only [← mul_assoc] at hreal
  exact hreal.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))

/-- Internal (#106). The actual differentiated Duhamel band is the integral
of the terminal gradient row applied to the actual capped linear input. -/
theorem eventually_ae_paraCutoffDuhamel_covD_eq_integral (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ m : ℕ, ∀ᵐ ω ∂I.P, ∀ j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          ∀ i : Fin 2, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
            covD (yAct S) (I.B t) i (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
              (paraCutoffDuhamelInput I ϰ m ω) t) x =
            ∫ z in Ioo 0 t ×ˢ (univ : Set Torus2),
              schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
                [some i] t x z.1 z.2 (paraCutoffDuhamelInput I ϰ m ω z.1 z.2) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hRows
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m
  obtain ⟨D, c, hD, hc, hR⟩ := hRows χ hχ
  have hdata := hI
  obtain ⟨_, _, ⟨hT, hTT₀⟩, _, hB, hLoss, _, hp', hp⟩ := hdata
  have hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤ := (hLoss.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_integrable_paraCutoffDuhamelInput I hχ hT₀ hκ hκ₁ hI m] with ω hω
  intro j hj i t ht x
  obtain ⟨hSmooth, hrows⟩ := (hR hT (hTT₀.trans hT₀) hB.1 hp hj).2 I.p' hp'
  have hBound := para_uniformTerminalRows I hD hc hΛ hrows
  have h := schauderDuhamel_words_of_uniform_rows (yAct S) I.B (yKernel I.p' I.p)
    hT (by positivity) hχ hB.1.2.1.1 hSmooth hBound (paraCutoffDuhamelInput I ϰ m ω) hω
  exact h.2.2 [some i] (by simp [parabolicOrder]) t ht x

local notation "Cell" => (Fin 2 → ℝ)
local notation "LiftPair" => ((ℝ × Cell) × (ℝ × Cell))

private theorem para_dyadicLift_contDiffOn (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : LiftPair =>
      dyadicKernel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
        z.2.1 (torusProj z.2.2) z.1.1 (torusProj z.1.2))
      ((Ioc 0 I.T ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)) := by
  let U : Set LiftPair := (Ioc 0 I.T ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)
  let K := yKernel I.p' I.p
  let N := (2 : ℝ) ^ j
  let a := dyadicCutoffN χ N
  let δ := (N ^ 2)⁻¹ / 32
  have hN : 0 < N := by dsimp [N]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB := hI.2.2.2.2.1.1.2.1
  have hK := isCovHeatKernel_yKernel S (differentiable_slice_of_isYMFlowOn S hB)
    hI.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := hχ.1.comp (contDiff_const.mul contDiff_id)
  have hsmall {u : ℝ} (hu : N ^ 2 * u < 1 / 16) : a u = 0 := by
    by_contra h
    exact (not_le_of_gt hu) (hχ.2.2.1 (Function.mem_support.mpr h)).1
  have ha₀ (u : ℝ) (hu : u ∈ Icc 0 δ) : a u = 0 := by
    apply hsmall
    calc
      _ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg N)
      _ = 1 / 32 := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN.ne')]
      _ < _ := by norm_num
  have hEq (s t : ℝ) (y x : Torus2) :
      dyadicKernel K χ N t x s y = zeroExtendedLagKernel K a t x s y := by
    by_cases h : s < t
    · rw [zeroExtendedLagKernel, ite_eq_left h]
      rfl
    · rw [zeroExtendedLagKernel, ite_eq_right h]
      change a (t - s) • K s y t x = 0
      rw [hsmall ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N)
          (sub_nonpos.mpr (le_of_not_gt h))).trans_lt (by norm_num))]
      exact zero_smul ℝ (K s y t x)
  have hmap : ContDiff ℝ (⊤ : ℕ∞) (fun z : LiftPair => ((z.1.1, z.2), z.1.2)) :=
    (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  refine ((contDiffOn_zeroExtendedLagKernel hK ha hδ ha₀).comp
    (hmap.contDiffOn (s := U)) ?_).congr (fun z _ => hEq z.1.1 z.2.1 _ _)
  exact fun z hz => ⟨⟨hz.1.1.1, ⟨hz.2.1.2, hz.2.2⟩⟩, mem_univ _⟩

private theorem para_terminalPartial_continuousOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (i : Fin 2)
    (L : ℝ → Torus2 → ℝ → Torus2 → F)
    (hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : LiftPair =>
      L z.2.1 (torusProj z.2.2) z.1.1 (torusProj z.1.2))
      ((Ioc 0 T ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ))) :
    ContinuousOn (fun z : LiftPair => torusPartial i
      (fun x => L z.2.1 x z.1.1 (torusProj z.1.2)) (torusProj z.2.2))
      ((Ioc 0 T ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)) := by
  let U : Set LiftPair := (Ioc 0 T ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ)
  let R (z : LiftPair) := L z.2.1 (torusProj z.2.2) z.1.1 (torusProj z.1.2)
  have hU : UniqueDiffOn ℝ U := ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ).prod
    ((uniqueDiffOn_Ioc _ _).prod uniqueDiffOn_univ)
  let v : LiftPair := (0, 0, Pi.single i 1)
  refine ((hR.fderivWithin (m := (1 : ℕ∞)) hU (by simp)).continuousOn.clm_apply
    (continuousOn_const (c := v))).congr ?_
  rintro ⟨p, t, ξ⟩ hz
  have hline := (hR.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp_hasFDerivAt ξ
    ((hasFDerivAt_const p ξ).prodMk (hasFDerivAt_prodMk_right (𝕜 := ℝ) t ξ))
    (Eventually.of_forall fun η => show (p, t, η) ∈ U from ⟨hz.1, hz.2.1, mem_univ _⟩)
  change HasFDerivAt ((fun x => L t x p.1 (torusProj p.2)) ∘ torusProj) _ ξ at hline
  change torusPartial i (fun x => L t x p.1 (torusProj p.2)) (torusProj ξ) =
    fderivWithin ℝ R U (p, t, ξ) v
  rw [torusPartial_torusProj hline.differentiableAt, hline.fderiv]
  rfl

private theorem para_pair_continuous_of_lift {F : Type*} [TopologicalSpace F]
    {T : ℝ} (L : ℝ → Torus2 → ℝ → Torus2 → F)
    (h : ContinuousOn (fun z : LiftPair =>
      L z.2.1 (torusProj z.2.2) z.1.1 (torusProj z.1.2))
      ((Ioc 0 T ×ˢ univ) ×ˢ (Ioc 0 T ×ˢ univ))) :
    Continuous (fun z : (Ioc (0 : ℝ) T × Torus2) × (Ioc (0 : ℝ) T × Torus2) =>
      L z.2.1 z.2.2 z.1.1 z.1.2) := by
  let A := Ioc (0 : ℝ) T × Cell
  let D := Ioc (0 : ℝ) T × Torus2
  let π : A → D := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  apply (hπ.prodMap hπ).continuous_comp_iff.mp
  let e : A × A → LiftPair := Prod.map (Prod.map Subtype.val id) (Prod.map Subtype.val id)
  have he : Continuous e :=
    (continuous_subtype_val.prodMap continuous_id).prodMap
      (continuous_subtype_val.prodMap continuous_id)
  exact h.comp_continuous he
    (fun z => ⟨⟨z.1.1.property, mem_univ _⟩, ⟨z.2.1.property, mem_univ _⟩⟩)

/-- Internal (#106). The differentiated Duhamel kernel row is jointly
continuous over positive source and target times. -/
theorem continuous_paraCutoffDuhamelRow (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (j : ℕ) (i : Fin 2) :
    let D := Ioc (0 : ℝ) I.T × Torus2
    Continuous (fun z : D × D =>
      schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
        [some i] z.2.1 z.2.2 z.1.1 z.1.2) := by
  intro D
  let U : Set LiftPair := (Ioc 0 I.T ×ˢ univ) ×ˢ (Ioc 0 I.T ×ˢ univ)
  let K := yKernel I.p' I.p
  let N := (2 : ℝ) ^ j
  have hB := hI.2.2.2.2.1.1.2.1
  have hR := para_dyadicLift_contDiffOn I hχ hI j
  have hP := para_terminalPartial_continuousOn i (dyadicKernel K χ N) hR
  have hSnd : MapsTo (Prod.snd : LiftPair → ℝ × Cell) U (Ioc 0 I.T ×ˢ univ) :=
    fun _ hz => hz.2
  have hA := (kernelTerminalAction (yAct S)).toContinuousBilinearMap.continuous.comp_continuousOn
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp_continuousOn
      (hB.1.continuousOn.comp continuous_snd.continuousOn hSnd))
  have hRow : ContinuousOn (fun z : LiftPair =>
      schauderTerminalRow (yAct S) I.B K χ I.T N [some i]
        z.2.1 (torusProj z.2.2) z.1.1 (torusProj z.1.2)) U := by
    exact (hP.add (hA.clm_apply hR.continuousOn)).congr fun _ _ => rfl
  exact para_pair_continuous_of_lift
    (schauderTerminalRow (yAct S) I.B K χ I.T N [some i]) hRow

private theorem para_integral_abs_mul_le {P : Measure Ω} (a b : Lp ℝ 2 P) :
    (∫ ω, ‖a ω * b ω‖ ∂P) ≤ ‖a‖ * ‖b‖ := by
  let A := (Lp.memLp a).norm.toLp (fun ω => ‖a ω‖)
  let B := (Lp.memLp b).norm.toLp (fun ω => ‖b ω‖)
  have hA : ‖A‖ = ‖a‖ := by
    exact (Lp.norm_toLp _ _).trans (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable a), Lp.norm_def])
  have hB : ‖B‖ = ‖b‖ := by
    exact (Lp.norm_toLp _ _).trans (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable b), Lp.norm_def])
  rw [← hA, ← hB]
  calc
    _ = inner ℝ A B := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp]
        with ω ha hb
      change ‖a ω * b ω‖ = inner ℝ (A ω) (B ω)
      rw [ha, hb, norm_mul, real_inner_comm]
      rfl
    _ ≤ _ := real_inner_le_norm _ _

private theorem para_valueRow_norm_le (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Ioc 0 I.T, ∀ y u, ∃ a : cylindricalIntervalClosure Y,
        ‖a‖ ≤ M * ‖u‖ ∧
        letI : IsProbabilityMeasure I.P := hI.1
        (fun ω => inner ℝ u ((I.D ϰ ω m).ansatz.linear k s y)) =ᵐ[I.P]
          hI.2.1.cylindricalIntegration a := by
  let : IsProbabilityMeasure I.P := hI.1
  let ν := (volume : Measure (ℝ × Torus2))
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) I.T
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hDfin : ν D ≠ ∞ := by
    have he : D = Ioc (0 : ℝ) I.T ×ˢ (univ : Set Torus2) := by ext z; simp [D]
    dsimp only [ν]
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let g : Lp ℝ 2 ν := indicatorConstLp 2 hD hDfin 1
  have hT : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedYKernel_le hI.2.2.2.2.1
    hκ₁ hT hI.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2 hI.2.2.2.1 hχ.2.1 hχ.2.2.1
    (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ k)
  refine ⟨(M : ℝ) * ‖g‖, by positivity, fun s hs y u => ?_⟩
  obtain ⟨a, ha, h⟩ := exists_ae_paraCutoffLinearValue_test I hχ hT₀ hκ₁ hI m k hs y u
  refine ⟨a, ?_, h⟩
  change ‖(a : Lp Y 2 ν)‖ ≤ _
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := g)
  have hg : (g : ℝ × Torus2 → ℝ) =ᵐ[ν] D.indicator (fun _ => 1) := indicatorConstLp_coeFn
  filter_upwards [ha, hg]
    with z hz hg
  rw [hz, hg]
  by_cases hzs : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) s
  · have hzT : z ∈ D := ⟨hzs.1, hzs.2.trans hs.2⟩
    rw [indicator_of_mem hzs, indicator_of_mem hzT, norm_one, mul_one]
    let K := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ m)⁻¹) ((2 : ℝ) ^ k) s y z.1 z.2
    change ‖K.adjoint u‖ ≤ _
    refine (K.adjoint.le_opNorm u).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1.le, hs.2⟩ z.1 hzs y z.2) (norm_nonneg u)
  · rw [indicator_of_notMem hzs, norm_zero]
    positivity

private theorem para_integrable_tested_product (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ₁ : kappaOf ϰ < 1)
    (hI : I.Admissible C₀ ϰ T₀) (m k : ℕ) {t : ℝ} (ht : t ≤ I.T)
    (O : ℝ × Torus2 → Y →L[ℝ] Y) {M : ℝ} (u : Y)
    (hO : ∀ a ∈ Ioo 0 t ×ˢ (univ : Set Torus2), ‖O a‖ ≤ M)
    {b : Lp ℝ 2 I.P}
    {H : (ℝ × Torus2) × Ω → ℝ}
    (hH : AEStronglyMeasurable H
      ((volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))).prod I.P))
    (hHe : ∀ a ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
      (fun ω => H (a, ω)) =ᵐ[I.P] fun ω =>
        inner ℝ ((O a).adjoint u) ((I.D ϰ ω m).ansatz.linear k a.1 a.2) * b ω) :
    Integrable H ((volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))).prod I.P) := by
  let : IsProbabilityMeasure I.P := hI.1
  let D := Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2)
  let η := (volume : Measure (ℝ × Torus2)).restrict D
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have : IsFiniteMeasure η := by
    have he : η = (volume.restrict (Ioo 0 t)).prod (volume : Measure Torus2) := by
      dsimp [η, D]
      rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    rw [he]
    infer_instance
  obtain ⟨C, hC, hrows⟩ := para_valueRow_norm_le I hχ hT₀ hκ₁ hI m k
  apply (integrable_prod_iff hH).2
  have hb := Lp.memLp b
  have hR : ∀ a ∈ D, ∃ f : Lp ℝ 2 I.P,
      (fun ω => H (a, ω)) =ᵐ[I.P] (fun ω => f ω * b ω) ∧ ‖f‖ ≤ C * M * ‖u‖ := by
    intro a ha
    obtain ⟨f, hf, hfa⟩ :=
      hrows a.1 ⟨ha.1.1, ha.1.2.le.trans ht⟩ a.2 ((O a).adjoint u)
    have hnorm : ‖(O a).adjoint u‖ ≤ M * ‖u‖ := by
      refine ((O a).adjoint.le_opNorm u).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_right (hO a ha) (norm_nonneg _)
    refine ⟨hI.2.1.cylindricalIntegration f, ?_, ?_⟩
    · exact (hHe a ha).trans (hfa.mul EventuallyEq.rfl)
    · rw [hI.2.1.cylindricalIntegration.norm_map, mul_assoc]
      exact hf.trans (mul_le_mul_of_nonneg_left hnorm hC)
  constructor
  · filter_upwards [ae_restrict_mem hD] with a ha
    obtain ⟨f, hf, _⟩ := hR a ha
    exact ((Lp.memLp f).integrable_mul hb).congr hf.symm
  · refine (integrable_const (C * M * ‖u‖ * ‖b‖)).mono'
      hH.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem hD] with a ha
    obtain ⟨f, hf, hn⟩ := hR a ha
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => norm_nonneg (H (a, ω)))),
      integral_congr_ae (hf.mono fun _ h => congrArg norm h)]
    exact (para_integral_abs_mul_le f b).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg b))

private theorem para_section_continuousOn {F : Type*} [TopologicalSpace F] {T : ℝ}
    (L : ℝ → Torus2 → ℝ → Torus2 → F)
    (hL : Continuous (fun z : (Ioc (0 : ℝ) T × Torus2) × (Ioc (0 : ℝ) T × Torus2) =>
      L z.2.1 z.2.2 z.1.1 z.1.2))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ContinuousOn (fun a : ℝ × Torus2 => L t x a.1 a.2) (Ioo 0 t ×ˢ (univ : Set Torus2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let A := ↥(Ioo 0 t ×ˢ (univ : Set Torus2))
  let B := Ioc (0 : ℝ) T × Torus2
  let f (a : A) : B := (⟨a.1.1, ⟨a.2.1.1, a.2.1.2.le.trans ht.2⟩⟩, a.1.2)
  have hf : Continuous f := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  exact hL.comp (hf.prodMk (continuous_const (y := ((⟨t, ht⟩, x) : B))))

private theorem para_terminalRow_aesm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {O : ℝ × Torus2 → E} {t : ℝ}
    (hO : ContinuousOn O (Ioo 0 t ×ˢ (univ : Set Torus2))) :
    AEStronglyMeasurable O (volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))) := by
  let D := Ioo 0 t ×ˢ (univ : Set Torus2)
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  exact (hO.measurable_piecewise (continuousOn_const (c := (0 : E))) hD)
    |>.aestronglyMeasurable.congr ((ae_restrict_mem hD).mono fun _ h =>
      piecewise_eq_of_mem D _ _ h)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem para_integrable_applyRow {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {O : Z → Y →L[ℝ] Y} {U : Z → Y} (hO : AEStronglyMeasurable O μ)
    (hU : Integrable U μ) {M : ℝ} (hM : ∀ᵐ z ∂μ, ‖O z‖ ≤ M) :
    Integrable (fun z => O z (U z)) μ := by
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hU.norm.const_mul M).mono'
    (hEval.comp_aestronglyMeasurable (hO.prodMk hU.aestronglyMeasurable)) ?_
  filter_upwards [hM] with z hz
  exact ((O z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Internal (#106). The differentiated Duhamel Bochner integrand is integrable
and a.e. strongly measurable at every positive terminal point on one Wiener event. -/
theorem eventually_ae_integrable_paraCutoffDuhamelRow (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ m : ℕ, ∀ᵐ ω ∂I.P, ∀ j : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          ∀ i : Fin 2, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
            let D := Ioo 0 t ×ˢ (univ : Set Torus2)
            let F := fun a : ℝ × Torus2 =>
              schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
                [some i] t x a.1 a.2 (paraCutoffDuhamelInput I ϰ m ω a.1 a.2)
            IntegrableOn F D ∧ AEStronglyMeasurable F (volume.restrict D) := by
  filter_upwards [schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hC₀
  filter_upwards [hC₀.2] with ϰ hRows
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m
  obtain ⟨D₀, c, hD₀, hc, hRows⟩ := hRows χ hχ
  have hdata := hI
  obtain ⟨_, _, ⟨hT, hTT₀⟩, _, hB, hLoss, _, hp', hp⟩ := hdata
  have hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤ := (hLoss.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_integrable_paraCutoffDuhamelInput I hχ hT₀ hκ hκ₁ hI m] with ω hω
  intro j hj i t ht x D F
  obtain ⟨_, hR⟩ := (hRows hT (hTT₀.trans hT₀) hB.1 hp hj).2 I.p' hp'
  obtain ⟨M, hM⟩ := para_uniformTerminalRows I hD₀ hc hΛ hR [some i]
    (by simp [parabolicOrder])
  let O := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j) [some i]
  have hOC : ContinuousOn (Function.uncurry (O t x)) D :=
    para_section_continuousOn O (continuous_paraCutoffDuhamelRow I hχ hI j i) ht x
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hη : (volume : Measure (ℝ × Torus2)).restrict D ≤ schauderCylinder I.T := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    have hs : Ioo 0 t ⊆ Ioc 0 I.T := fun _ h => ⟨h.1, h.2.le.trans ht.2⟩
    exact Measure.restrict_mono (prod_mono hs Subset.rfl) le_rfl
  have hF : IntegrableOn F D := para_integrable_applyRow (para_terminalRow_aesm hOC)
    (hω.mono_measure hη) ((ae_restrict_mem hD).mono fun a ha => hM t ht x a.1 a.2 ha.1.1 ha.1.2)
  exact ⟨hF, hF.aestronglyMeasurable⟩

/-- Internal (#106). The three tested kernel legs at a pair of integration points. -/
@[expose] noncomputable def paraCutoffMeanCovarianceIntegrand (I : Inputs S χ Ω)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (u v : Y) (a p : ℝ × Torus2) : ℝ :=
  let O := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i] z.1 (torusProj z.2)
  inner ℝ
    ((lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ (((2 : ℝ) ^ m)⁻¹)
      ((2 : ℝ) ^ k) a.1 a.2 p.1 p.2).adjoint ((O a.1 a.2).adjoint u))
    ((paraCutoffLinearCovDRow I m r l z p.1 p.2).adjoint v)

/-- Internal (#106). A tested three-leg covariance at an intermediate point. -/
@[expose] noncomputable def paraCutoffMeanCovarianceEntry (I : Inputs S χ Ω)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (u v : Y) (a : ℝ × Torus2) : ℝ :=
  ∫ p in Prod.fst ⁻¹' Ioc (0 : ℝ) a.1, paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a p

private theorem para_inner_covarianceRow (A B C : Y →L[ℝ] Y) (u v : Y) :
    inner ℝ (u ⊗ₜ[ℝ] v) (paraCovarianceRow A B C) =
      inner ℝ (B.adjoint (A.adjoint u)) (C.adjoint v) := by
  let e := stdOrthonormalBasis ℝ Y
  rw [paraCovarianceRow_eq_sum e, inner_sum, ← e.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [TensorProduct.inner_tmul, ← A.adjoint_inner_left, ← B.adjoint_inner_left,
    ← C.adjoint_inner_left, real_inner_comm (e a) (C.adjoint v)]

/-- Internal (#106). The tested integrand is the corresponding coefficient of the
three-leg parametrix row. -/
theorem paraCutoffMeanCovarianceIntegrand_eq_inner (I : Inputs S χ Ω)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (u v : Y) (a p : ℝ × Torus2) :
    let O := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
      ((2 : ℝ) ^ j) [some i] z.1 (torusProj z.2) a.1 a.2
    let K := lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ (((2 : ℝ) ^ m)⁻¹)
      ((2 : ℝ) ^ k) a.1 a.2 p.1 p.2
    paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a p =
      inner ℝ (u ⊗ₜ[ℝ] v) (paraCovarianceRow O K (paraCutoffLinearCovDRow I m r l z p.1 p.2)) :=
  (para_inner_covarianceRow _ _ _ _ _).symm

/-- Internal (#106). The tested three-leg covariance has an integrable noise-source row. -/
theorem integrableOn_paraCutoffMeanCovarianceIntegrand (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T)
    (u v : Y) (a : ℝ × Torus2) (ha : a.1 ∈ Ioc 0 z.1) :
    IntegrableOn (paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a)
      (Prod.fst ⁻¹' Ioc (0 : ℝ) a.1) := by
  let ν := (volume : Measure (ℝ × Torus2))
  let R : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) a.1
  let O := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i] z.1 (torusProj z.2)
  obtain ⟨A, hA, _⟩ := exists_ae_paraCutoffLinearValue_test I hχ hT₀ hκ₁ hI m k
    ⟨ha.1, ha.2.trans hz.2⟩ a.2 ((O a.1 a.2).adjoint u)
  obtain ⟨B, hB, _⟩ :=
    exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m r l z hz v
  refine ((L2.integrable_inner (𝕜 := ℝ) (A : Lp Y 2 ν) (B : Lp Y 2 ν)).integrableOn
    (s := R)).congr ?_
  filter_upwards [hA.filter_mono ae_restrict_le, hB.filter_mono ae_restrict_le,
    ae_restrict_mem (μ := ν) (s := R) (measurableSet_Ioc.preimage measurable_fst)] with p hpA hpB hp
  change p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) a.1 at hp
  have hp' : p ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) z.1 := ⟨hp.1, hp.2.trans ha.2⟩
  simp only [paraCutoffMeanCovarianceIntegrand, hpA, hpB, indicator_of_mem hp, indicator_of_mem hp']
  rfl

/-- Internal (#106). The noise-source integrand is a.e. strongly measurable. -/
theorem aestronglyMeasurable_paraCutoffMeanCovarianceIntegrand (I : Inputs S χ Ω)
    {C₀ ϰ T₀ : ℝ} (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × Cell) (hz : z.1 ∈ Ioc 0 I.T)
    (u v : Y) (a : ℝ × Torus2) (ha : a.1 ∈ Ioc 0 z.1) :
    AEStronglyMeasurable (paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a)
      ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc (0 : ℝ) a.1)) :=
  (integrableOn_paraCutoffMeanCovarianceIntegrand
    I hχ hT₀ hκ hκ₁ hI m j k r i l z hz u v a ha).aestronglyMeasurable

/-- Internal (#106). Tested Wiener covariance of the actual differentiated
Duhamel band with the actual differentiated linear band. -/
theorem eventually_integral_mul_paraCutoffDuhamel_covD (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ m j r : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          ∀ i l : Fin 2, ∀ z : ℝ × Cell, z.1 ∈ Ioc 0 I.T → ∀ u v : Y,
            let x := torusProj z.2
            let H := fun ω =>
              inner ℝ u (covD (yAct S) (I.B z.1) i
                (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
                  (paraCutoffDuhamelInput I ϰ m ω) z.1) x) *
              inner ℝ v (covD (yAct S) (I.B z.1) l ((I.D ϰ ω m).ansatz.linear r z.1) x)
            let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
            let G := fun k => paraCutoffMeanCovarianceEntry I m j k r i l z u v
            (∀ k, IntegrableOn (G k) (Ioo 0 z.1 ×ˢ (univ : Set Torus2))) ∧
              Integrable H I.P ∧
              (∫ ω, H ω ∂I.P) = ∑ k ∈ J, ∫ a in Ioo 0 z.1 ×ˢ (univ : Set Torus2), G k a := by
  filter_upwards [eventually_ae_paraCutoffDuhamel_covD_eq_integral S hχ,
    schauderBothKernels_localizedRows S 0 (by decide)] with C₀ hDuh hRows
  filter_upwards [hDuh, hRows.2] with ϰ hDuh hRows
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m j r hj i l z hz u v x H J G
  let : IsProbabilityMeasure I.P := hI.1
  let O := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i] z.1 x
  let D := Ioo 0 z.1 ×ˢ (univ : Set Torus2)
  let η := (volume : Measure (ℝ × Torus2)).restrict D
  let A := fun k ω a => (I.D ϰ ω m).ansatz.linear k (a : ℝ × Torus2).1 a.2
  let Q := fun ω => inner ℝ v (covD (yAct S) (I.B z.1) l
    ((I.D ϰ ω m).ansatz.linear r z.1) x)
  let F (k : ℕ) (w : (ℝ × Torus2) × Ω) :=
    inner ℝ u (O w.1.1 w.1.2 (A k w.2 w.1)) * Q w.2
  have hD : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
  have hη : η ≤ schauderCylinder I.T := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    have hsub : Ioo 0 z.1 ⊆ Ioc 0 I.T := fun _ h => ⟨h.1, h.2.le.trans hz.2⟩
    exact Measure.restrict_mono (prod_mono hsub Subset.rfl) le_rfl
  obtain ⟨D₀, c, hD₀, hc, hRows⟩ := hRows χ hχ
  have hΛ : lossFactor S C₀ ϰ I.T I.B ≠ ⊤ := (hI.2.2.2.2.2.1.trans_lt
    ENNReal.ofReal_lt_top).ne
  obtain ⟨_, hR⟩ := (hRows hI.2.2.1.1 (hI.2.2.1.2.trans hT₀)
    hI.2.2.2.2.1.1 hI.2.2.2.2.2.2.2.2 hj).2 I.p' hI.2.2.2.2.2.2.2.1
  obtain ⟨M, hM⟩ := para_uniformTerminalRows I hD₀ hc hΛ hR [some i]
    (by simp [parabolicOrder])
  have hOB (a : ℝ × Torus2) (ha : a ∈ D) : ‖O a.1 a.2‖ ≤ M :=
    hM z.1 hz x a.1 a.2 ha.1.1 ha.1.2
  have hOC : ContinuousOn (Function.uncurry O) D :=
    para_section_continuousOn _ (continuous_paraCutoffDuhamelRow I hχ hI j i) hz x
  have hO : AEStronglyMeasurable (Function.uncurry O) η := para_terminalRow_aesm hOC
  obtain ⟨X, hX, he⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  have hA (k : ℕ) : AEStronglyMeasurable (fun w : (ℝ × Torus2) × Ω => A k w.2 w.1)
      (η.prod I.P) := by
    have h : AEStronglyMeasurable (fun w : Ω × (ℝ × Torus2) => A k w.1 w.2)
        (I.P.prod η) := by
      apply (hX m k).aestronglyMeasurable.congr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hD)] with w hω hw
      exact (hω m k).2 _ ⟨hw.1.1.le, hw.1.2.le.trans hz.2⟩ _
    exact h.prod_swap
  obtain ⟨b, _, hb⟩ := exists_ae_paraCutoffLinearCovD_test I hχ hT₀ hκ hκ₁ hI m r l z hz v
  have hQ : AEStronglyMeasurable Q I.P :=
    (Lp.aestronglyMeasurable (hI.2.1.cylindricalIntegration b)).congr hb.symm
  have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hF (k : ℕ) : Integrable (F k) (η.prod I.P) := by
    apply para_integrable_tested_product I hχ hT₀ hκ₁ hI m k hz.2
      (Function.uncurry O) u hOB (b := hI.2.1.cylindricalIntegration b)
    · exact (aestronglyMeasurable_const.inner
        (hEval.comp_aestronglyMeasurable (hO.comp_fst.prodMk (hA k)))).mul hQ.comp_snd
    · intro a _
      filter_upwards [hb] with ω hω
      change inner ℝ u (O a.1 a.2 (A k ω a)) * Q ω = _
      rw [← (O a.1 a.2).adjoint_inner_left, show Q ω = _ from hω]
      rfl
  have hFG (k : ℕ) : (fun a => ∫ ω, F k (a, ω) ∂I.P) =ᵐ[η] G k := by
    filter_upwards [ae_restrict_mem hD] with a ha
    have h := (integrable_and_integral_mul_paraCutoffValue_covD I hχ hT₀ hκ hκ₁ hI
      m k r l z hz (s := a.1) ⟨ha.1.1, ha.1.2.le⟩ a.2 ((O a.1 a.2).adjoint u) v).2
    simpa only [F, A, Q, G, paraCutoffMeanCovarianceEntry, paraCutoffMeanCovarianceIntegrand,
      ContinuousLinearMap.adjoint_inner_left] using h
  have hHe : H =ᵐ[I.P] (fun ω => ∑ k ∈ J, ∫ a, F k (a, ω) ∂η) := by
    have hEach : ∀ᵐ ω ∂I.P, ∀ k, Integrable (fun a => F k (a, ω)) η :=
      ae_all_iff.2 fun k => (hF k).prod_left_ae
    filter_upwards [hDuh I hT₀ hκ hκ₁ hI m,
      ae_integrable_paraCutoffDuhamelInput I hχ hT₀ hκ hκ₁ hI m, hEach] with ω hω hInt hEach
    have hInput := hInt.mono_measure hη
    have hOI : Integrable (fun a : ℝ × Torus2 =>
        O a.1 a.2 (paraCutoffDuhamelInput I ϰ m ω a.1 a.2)) η :=
      para_integrable_applyRow hO hInput ((ae_restrict_mem hD).mono fun a => hOB a)
    dsimp only [H]
    rw [hω j hj i z.1 hz x, ← integral_inner hOI, ← integral_mul_const,
      ← integral_finsetSum J (fun k _ => hEach k)]
    apply integral_congr_ae
    filter_upwards with a
    simp only [paraCutoffDuhamelInput, map_sum, inner_sum, Finset.sum_mul, F, A, Q, J]
  refine ⟨fun k => (hF k).integral_prod_left.congr (hFG k),
    (integrable_finsetSum J fun k _ => (hF k).integral_prod_right).congr hHe.symm, ?_⟩
  rw [integral_congr_ae hHe, integral_finsetSum J (fun k _ => (hF k).integral_prod_right)]
  exact Finset.sum_congr rfl fun k _ =>
    (integral_integral_swap (f := fun ω a => F k (a, ω)) (hF k).swap).trans
      (integral_congr_ae (hFG k))

/-- Internal (#106). The intermediate-time covariance row is integrable and a.e.
strongly measurable at each positive terminal point. -/
theorem eventually_integrableOn_paraCutoffMeanCovarianceEntry (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ m j k r : ℕ, lowDyadicScale I.T ≤ (2 : ℝ) ^ j →
          ∀ i l : Fin 2, ∀ z : ℝ × Cell, z.1 ∈ Ioc 0 I.T → ∀ u v : Y,
            let G := paraCutoffMeanCovarianceEntry I m j k r i l z u v
            let D := Ioo 0 z.1 ×ˢ (univ : Set Torus2)
            IntegrableOn G D ∧ AEStronglyMeasurable G (volume.restrict D) := by
  filter_upwards [eventually_integral_mul_paraCutoffDuhamel_covD S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hI m j k r hj i l z hz u v G D
  have h := (hϰ I hT₀ hκ hκ₁ hI m j r hj i l z hz u v).1 k
  exact ⟨h, h.aestronglyMeasurable⟩

private theorem para_integrable_of_inner_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {μ : Measure Ω} (b : OrthonormalBasis ι ℝ E)
    {X : Ω → E} (h : ∀ j, Integrable (fun ω => inner ℝ (b j) (X ω)) μ) :
    Integrable X μ := by
  have he : X = fun ω => ∑ j, inner ℝ (b j) (X ω) • b j :=
    funext fun ω => (b.sum_repr' (X ω)).symm
  rw [he]
  exact integrable_finsetSum _ fun j _ => (h j).smul_const _

private theorem para_integral_tensor_eq_sum {P : Measure Ω} {U W : Ω → Y}
    (h : ∀ u v : Y, Integrable (fun ω => inner ℝ u (U ω) * inner ℝ v (W ω)) P) :
    let e := stdOrthonormalBasis ℝ Y
    Integrable (fun ω => U ω ⊗ₜ[ℝ] W ω) P ∧
      (∫ ω, U ω ⊗ₜ[ℝ] W ω ∂P) =
        ∑ a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
          (∫ ω, inner ℝ (e a.1) (U ω) * inner ℝ (e a.2) (W ω) ∂P) •
          (e a.1 ⊗ₜ[ℝ] e a.2) := by
  intro e
  let b := e.tensorProduct e
  have hB (a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ (b a) (U ω ⊗ₜ[ℝ] W ω)) =
        fun ω => inner ℝ (e a.1) (U ω) * inner ℝ (e a.2) (W ω) := by
    funext ω
    rw [OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul]
  have hI := para_integrable_of_inner_basis b
    (fun a => by rw [hB a]; exact h (e a.1) (e a.2))
  refine ⟨hI, ?_⟩
  rw [← b.sum_repr' (∫ ω, U ω ⊗ₜ[ℝ] W ω ∂P)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_inner hI, hB a, OrthonormalBasis.tensorProduct_apply']

/-- Internal (#106). The actual subtracted Wiener mean is the finite sum of
the realized three-leg covariances, assembled in an orthonormal tensor basis. -/
theorem eventually_integrable_and_paraMeanDefect_eq_covariance (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ m : ℕ, ∀ i l : Fin 2, ∀ z : ℝ × Cell,
        z.1 ∈ Ioc 0 I.T →
          let e := stdOrthonormalBasis ℝ Y
          let ε := ((2 : ℝ) ^ m)⁻¹
          let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1)
          let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
          Integrable (fun ω => (I.D ϰ ω m).paracontrolled i l z.1 (torusProj z.2)) I.P ∧
          paraMeanDefect I ϰ i l m z.1 (torusProj z.2) =
            (∑ w ∈ R, ∑ a : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y),
              (∑ k ∈ J, ∫ b in Ioo 0 z.1 ×ˢ (univ : Set Torus2),
                paraCutoffMeanCovarianceEntry I m w.1.1 k w.1.2 i l z (e a.1) (e a.2) b) •
                (e a.1 ⊗ₜ[ℝ] e a.2)) -
            (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) •
              noiseCovarianceTensor 𝔤 V := by
  filter_upwards [eventually_integral_mul_paraCutoffDuhamel_covD S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI m i l z hz e ε R J
  let x := torusProj z.2
  let U j ω := covD (yAct S) (I.B z.1) i
    (dyadicDuhamel (yKernel I.p' I.p) χ ((2 : ℝ) ^ j)
      (paraCutoffDuhamelInput I ϰ m ω) z.1) x
  let W j ω := covD (yAct S) (I.B z.1) l ((I.D ϰ ω m).ansatz.linear j z.1) x
  let F (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) ω :=
    U w.1.1 ω ⊗ₜ[ℝ] W w.1.2 ω
  let C := (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • noiseCovarianceTensor 𝔤 V
  have hF (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) :=
    hϰ I hT₀ hκ hκ₁ hI m w.1.1 w.1.2 w.2.1 i l z hz
  have hTensor (w : ParacontrolledResonantPairs I.T (thetaOf ϰ)) :=
    para_integral_tensor_eq_sum (U := U w.1.1) (W := W w.1.2) (fun u v => (hF w u v).2.1)
  have hEq : (fun ω => (I.D ϰ ω m).paracontrolled i l z.1 x) =
      (fun ω => (∑ w ∈ R, F w ω) - C) :=
    funext fun ω => paraCutoffTensor_eq_finset I hθ m ω i l z.1 x
  have hSum : Integrable (fun ω => ∑ w ∈ R, F w ω) I.P :=
    integrable_finsetSum R fun w _ => (hTensor w).1
  let : IsProbabilityMeasure I.P := hI.1
  refine ⟨by rw [hEq]; exact hSum.sub (integrable_const C), ?_⟩
  unfold paraMeanDefect
  rw [show torusProj z.2 = x from rfl, hEq, integral_sub hSum (integrable_const C),
    integral_const, integral_finsetSum R (fun w _ => (hTensor w).1)]
  simp only [probReal_univ, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [(hTensor w).2]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (fun b : ℝ => b • (e a.1 ⊗ₜ[ℝ] e a.2)) (hF w (e a.1) (e a.2)).2.2

/-- Internal (#106). Pointwise Wiener integrability of the integrand in
`paraMeanDefect`, including the deterministic value at time zero. -/
theorem eventually_integrable_paraMeanDefect (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ m : ℕ, ∀ i l : Fin 2, ∀ t ∈ Icc 0 I.T, ∀ x : Torus2,
          Integrable (fun ω => (I.D ϰ ω m).paracontrolled i l t x) I.P := by
  filter_upwards [eventually_integrable_and_paraMeanDefect_eq_covariance S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI m i l t ht x
  by_cases hpos : 0 < t
  · obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact (hϰ I hT₀ hκ hκ₁ hθ hI m i l (t, ξ) ⟨hpos, ht.2⟩).1
  have ht₀ : t = 0 := ht.1.antisymm' (le_of_not_gt hpos)
  subst t
  let : IsProbabilityMeasure I.P := hI.1
  let ε := ((2 : ℝ) ^ m)⁻¹
  let C := (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • noiseCovarianceTensor 𝔤 V
  convert (integrable_const (-C) : Integrable (fun _ : Ω => -C) I.P) using 1
  funext ω
  rw [paraCutoffTensor_eq_finset I hθ]
  have hzero (j : ℕ) : (I.D ϰ ω m).ansatz.linear j 0 = 0 :=
    funext (paraCutoffLinear_eq_zero_early I hχ hI.2.2.2.1 ϰ m j ω
      (show 0 ≤ ε ^ 2 by positivity))
  have hd (j : ℕ) : covD (yAct S) (I.B 0) l ((I.D ϰ ω m).ansatz.linear j 0) x = 0 := by
    rw [hzero j]
    simp [covD, torusPartial]
  simp only [hd, TensorProduct.tmul_zero, Finset.sum_const_zero, zero_sub, C, ε]

private theorem para_measurable_positive_triangle {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {T : ℝ}
    (L : ℝ → Torus2 → ℝ → Torus2 → E)
    (hL : Continuous (fun a : (Ioc (0 : ℝ) T × Torus2) × (Ioc (0 : ℝ) T × Torus2) =>
      L a.2.1 a.2.2 a.1.1 a.1.2)) :
    let D := Ioc (0 : ℝ) T × Torus2
    let U : Set ((ℝ × Torus2) × D) := {a | a.1.1 ∈ Ioo 0 (a.2.1 : ℝ)}
    Measurable (U.indicator (fun a => L a.2.1 a.2.2 a.1.1 a.1.2)) := by
  intro D U
  classical
  have hs : Continuous (fun a : (ℝ × Torus2) × D => a.1.1) := continuous_fst.fst
  have ht : Continuous (fun a : (ℝ × Torus2) × D => (a.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hU : MeasurableSet U := (isOpen_lt continuous_const hs).measurableSet.inter
    (isOpen_lt hs ht).measurableSet
  rw [← piecewise_eq_indicator]
  apply ContinuousOn.measurable_piecewise _ (continuousOn_const (c := (0 : E))) hU
  rw [continuousOn_iff_continuous_domRestrict]
  let f (a : U) : D × D :=
    ((⟨a.1.1.1, ⟨a.2.1, a.2.2.le.trans a.1.2.1.2.2⟩⟩, a.1.1.2), a.1.2)
  have hf : Continuous f := ((hs.comp continuous_subtype_val).subtype_mk _
    |>.prodMk (continuous_fst.snd.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)
  exact hL.comp hf

/-- Internal (#106). The differentiated Duhamel integrals have a jointly strongly
measurable version agreeing at every positive terminal point on one Wiener event. -/
theorem exists_joint_paraCutoffDuhamelRowIntegral (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀) (m : ℕ) :
    let D := Ioc (0 : ℝ) I.T × Torus2
    ∃ U : ℕ → Fin 2 → Ω × D → Y, (∀ j i, StronglyMeasurable (U j i)) ∧
      ∀ᵐ ω ∂I.P, ∀ j i (z : D), U j i (ω, z) =
        ∫ a in Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2),
          schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
            [some i] z.1 z.2 a.1 a.2 (paraCutoffDuhamelInput I ϰ m ω a.1 a.2) := by
  intro D
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  classical
  obtain ⟨X, hX, he⟩ := ae_cutoffLinearRealizations I hχ hT₀ hκ hκ₁ hI
  let J := (Finset.range (m + 2)).filter (fun k => lowDyadicScale I.T ≤ (2 : ℝ) ^ k)
  let F (w : Ω × (ℝ × Torus2)) := ∑ k ∈ J, X m k w
  have hF : StronglyMeasurable F := by
    change StronglyMeasurable (fun w => ∑ k ∈ J, X m k w)
    simpa only [← Finset.sum_apply] using Finset.stronglyMeasurable_sum J (fun k _ => hX m k)
  let O (j : ℕ) (i : Fin 2) := schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T
    ((2 : ℝ) ^ j) [some i]
  let A : Set ((ℝ × Torus2) × D) := {a | a.1.1 ∈ Ioo 0 (a.2.1 : ℝ)}
  let G (j : ℕ) (i : Fin 2) := A.indicator (fun a => O j i a.2.1 a.2.2 a.1.1 a.1.2)
  let U (j : ℕ) (i : Fin 2) (w : Ω × D) := ∫ a : ℝ × Torus2, G j i (a, w.2) (F (w.1, a))
  refine ⟨U, ?_, ?_⟩
  · intro j i
    have hG := para_measurable_positive_triangle (O j i)
      (continuous_paraCutoffDuhamelRow I hχ hI j i)
    have hpair : Measurable (fun w : (Ω × D) × (ℝ × Torus2) => (w.2, w.1.2)) :=
      measurable_snd.prodMk measurable_fst.snd
    have hpair' : Measurable (fun w : (Ω × D) × (ℝ × Torus2) => (w.1.1, w.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hEval : Continuous (fun w : (Y →L[ℝ] Y) × Y => w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (hEval.comp_stronglyMeasurable
      ((hG.comp hpair).stronglyMeasurable.prodMk (hF.comp_measurable hpair'))).integral_prod_right'
  · filter_upwards [he] with ω hω
    intro j i z
    rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
    apply integral_congr_ae
    filter_upwards with a
    by_cases ha : a.1 ∈ Ioo 0 (z.1 : ℝ)
    · have ha' : a ∈ Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2) := ⟨ha, mem_univ _⟩
      rw [indicator_of_mem ha', show G j i (a, z) = _ from
        indicator_of_mem (show (a, z) ∈ A from ha) _]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => (hω m k).2 _
        ⟨ha.1.le, ha.2.le.trans z.1.2.2⟩ _)
    · have ha' : a ∉ Ioo 0 (z.1 : ℝ) ×ˢ (univ : Set Torus2) := fun h => ha h.1
      rw [indicator_of_notMem ha', show G j i (a, z) = 0 from
        indicator_of_notMem (show (a, z) ∉ A from ha) _, zero_apply]

private theorem para_measurable_mean_of_joint (I : Inputs S χ Ω) (ϰ : ℝ) (m : ℕ)
    (i l : Fin 2) [SFinite I.P] {X : Ω × (Ioc (0 : ℝ) I.T × Torus2) → Y₂}
    (hX : StronglyMeasurable X)
    (he : ∀ᵐ ω ∂I.P, ∀ z : Ioc (0 : ℝ) I.T × Torus2, X (ω, z) =
      (I.D ϰ ω m).paracontrolled i l z.1 z.2) :
    AEStronglyMeasurable (Function.uncurry (paraMeanDefect I ϰ i l m))
      ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) := by
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let D := Ioc (0 : ℝ) I.T × Torus2
  let π : D → ℝ × Torus2 := Prod.map Subtype.val id
  have hπ : MeasurableEmbedding π :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap MeasurableEmbedding.id
  let H (z : D) := ∫ ω, X (ω, z) ∂I.P
  have hH : StronglyMeasurable H := hX.integral_prod_left'
  let H' := Function.extend π H (fun _ => 0)
  have hH' : Measurable H' := hπ.measurable_extend hH.measurable measurable_const
  have hEq := (Measure.restrict_congr_set
    (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := I.T)))
  rw [← hEq]
  refine hH'.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) I.T) measurableSet_Ioc)] with z hz
  let a : D := (⟨z.1, hz⟩, z.2)
  change Function.extend π H (fun _ => 0) (π a) =
    ∫ ω, (I.D ϰ ω m).paracontrolled i l z.1 z.2 ∂I.P
  rw [hπ.injective.extend_apply]
  exact integral_congr_ae (he.mono fun _ hω => hω a)

/-- Internal (#106). The actual subtracted Wiener mean is jointly a.e.
strongly measurable on the closed terminal cylinder. -/
theorem eventually_aestronglyMeasurable_paraMeanDefect (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → thetaOf ϰ ≤ 1 / 2 →
        I.Admissible C₀ ϰ T₀ → ∀ m : ℕ, ∀ i l : Fin 2,
          AEStronglyMeasurable (Function.uncurry (paraMeanDefect I ϰ i l m))
            ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2)) := by
  filter_upwards [eventually_ae_paraCutoffDuhamel_covD_eq_integral S hχ] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  intro Ω _ I T₀ hT₀ hκ hκ₁ hθ hI m i l
  let : IsProbabilityMeasure I.P := hI.1
  classical
  let D := Ioc (0 : ℝ) I.T × Torus2
  let ε := ((2 : ℝ) ^ m)⁻¹
  let R := paracontrolledResonantFinset I.T (thetaOf ϰ) (m + 1)
  let C := (if i = l then (sigmaSq I.ρ ε + cRho I.ρ ε) / 4 else 0) • noiseCovarianceTensor 𝔤 V
  obtain ⟨U, hU, hu⟩ := exists_joint_paraCutoffDuhamelRowIntegral I hχ hT₀ hκ hκ₁ hI m
  choose V' hV' hv using fun j : ℕ =>
    exists_joint_paraCutoffLinearCovD I hχ hT₀ hκ hκ₁ hI m j l
  let F (r : ParacontrolledResonantPairs I.T (thetaOf ϰ)) (w : Ω × D) :=
    U r.1.1 i w ⊗ₜ[ℝ] V' r.1.2 w
  have hF (r : ParacontrolledResonantPairs I.T (thetaOf ϰ)) : StronglyMeasurable (F r) :=
    TensorProduct.continuous_tmul.comp_stronglyMeasurable ((hU r.1.1 i).prodMk (hV' r.1.2))
  let H (w : Ω × D) := (∑ r ∈ R, F r w) - C
  have hH : StronglyMeasurable H := by
    have he : H = (∑ r ∈ R, F r) - fun _ => C := by
      funext w
      simp only [H, Pi.sub_apply, Finset.sum_apply]
    rw [he]
    exact (Finset.stronglyMeasurable_sum R (fun r _ => hF r)).sub stronglyMeasurable_const
  apply para_measurable_mean_of_joint I ϰ m i l hH
  filter_upwards [hu, ae_all_iff.2 hv, hϰ I hT₀ hκ hκ₁ hI m] with ω hU hV hω
  intro z
  rw [paraCutoffTensor_eq_finset I hθ]
  dsimp only [H]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  change U r.1.1 i (ω, z) ⊗ₜ[ℝ] V' r.1.2 (ω, z) = _
  rw [hV r.1.2 z, hU r.1.1 i z, hω r.1.1 r.2.1 i z.1 z.1.2 z.2]

end ActualTensors

section BareCovariance

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Point" => (ℝ × Torus2)

/-- Internal (#106). The three physical covariance legs before the temporal cutoffs. -/
@[expose] noncomputable def paraBareCovarianceRow (I : Inputs S χ Ω)
    (i l : Fin 2) (t a p : Point) : Y₂ :=
  paraCovarianceRow
    (covDTerminalKernel (kernelConnection (yAct S) (I.B t.1) i) i
      (yKernel I.p' I.p a.1 a.2 t.1) t.2)
    (yKernel I.q I.p p.1 p.2 a.1 a.2)
    (yEndSum
      (covDTerminalKernel (kernelConnection (oneFormAct S.bracket) (I.B t.1) l) l
        (I.q p.1 p.2 t.1) t.2)
      (covDTerminalKernel (kernelConnection (higgsAct S) (I.B t.1) l) l
        (I.p p.1 p.2 t.1) t.2))

/-- Internal (#106). The flat value and gradient amplitudes with the same ordering of the legs. -/
@[expose] noncomputable def paraBareFlatCovariance (i l : Fin 2) (t a p : Point) : ℝ :=
  torusPartial i (torusHeatKernel (t.1 - a.1)) (t.2 - a.2) *
    torusHeatKernel (a.1 - p.1) (a.2 - p.2) *
    torusPartial l (torusHeatKernel (t.1 - p.1)) (t.2 - p.2)

/-- Internal (#106). The covariance error before the common temporal weight. -/
@[expose] noncomputable def paraBareCovarianceDefect (I : Inputs S χ Ω)
    (i l : Fin 2) (t a p : Point) : Y₂ :=
  paraBareCovarianceRow I i l t a p - paraBareFlatCovariance i l t a p • noiseCovarianceTensor 𝔤 V

/-- Internal (#106). The common temporal weight of the true and flat band integrands. -/
@[expose] noncomputable def paraBandCovarianceWeight (ρ χ : ℝ → ℝ)
    (ε K N L t r s : ℝ) : ℝ :=
  (dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) * dyadicCutoffN χ L (t - s)) *
    (rhoEps ρ ε (r - s) * rhoEps ρ ε (t - s))

private theorem para_schauderTerminalRow_smul (I : Inputs S χ Ω) (j : ℕ) (i : Fin 2)
    (t a : Point) :
    schauderTerminalRow (yAct S) I.B (yKernel I.p' I.p) χ I.T ((2 : ℝ) ^ j)
        [some i] t.1 t.2 a.1 a.2 =
      dyadicCutoffN χ ((2 : ℝ) ^ j) (t.1 - a.1) •
        covDTerminalKernel (kernelConnection (yAct S) (I.B t.1) i) i
          (yKernel I.p' I.p a.1 a.2 t.1) t.2 := by
  change covDTerminalKernel (kernelConnection (yAct S) (I.B t.1) i) i
    (fun x => dyadicCutoffN χ ((2 : ℝ) ^ j) (t.1 - a.1) • yKernel I.p' I.p a.1 a.2 t.1 x)
    t.2 = _
  exact paraCovDTerminalKernel_smul _ _ _ _ _

/-- Internal (#106). On the open time triangle all cutoff dependence of the
actual tested three-leg covariance is carried by its common scalar lag weight. -/
theorem paraCutoffMeanCovarianceIntegrand_eq_weight_mul (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (m j k r : ℕ) (i l : Fin 2) (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T)
    (a p : Point) (hp : 0 < p.1) (hpa : p.1 < a.1) (hat : a.1 < z.1) (u v : Y) :
    let t : Point := (z.1, torusProj z.2)
    paraCutoffMeanCovarianceIntegrand I m j k r i l z u v a p =
      paraBandCovarianceWeight I.ρ χ (((2 : ℝ) ^ m)⁻¹)
        ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) ((2 : ℝ) ^ r) t.1 a.1 p.1 *
        inner ℝ (u ⊗ₜ[ℝ] v) (paraBareCovarianceRow I i l t a p) := by
  intro t
  have hA := para_schauderTerminalRow_smul I j i t a
  have hC := paraCutoffLinearCovDRow_eq_smul I hI hχ m r l z hz p.1 ⟨hp, (hpa.trans hat).le⟩ p.2
  dsimp only [t] at hA
  rw [paraCutoffMeanCovarianceIntegrand_eq_inner]
  rw [hA, hC, lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel]
  simp only [dyadicKernel, smul_smul, paraCovarianceRow_smul]
  let W := dyadicCutoffN χ ((2 : ℝ) ^ j) (z.1 - a.1) *
    (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (a.1 - p.1) * dyadicCutoffN χ ((2 : ℝ) ^ k) (a.1 - p.1)) *
    (rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (z.1 - p.1) * dyadicCutoffN χ ((2 : ℝ) ^ r) (z.1 - p.1))
  change inner ℝ (u ⊗ₜ[ℝ] v) (W • paraBareCovarianceRow I i l t a p) = _
  rw [real_inner_smul_right (u ⊗ₜ[ℝ] v) (paraBareCovarianceRow I i l t a p) W]
  congr 1
  dsimp only [W, paraBandCovarianceWeight, t]
  ring

/-- Internal (#106). The cutoff difference of the tested true-minus-flat error
has one common regulator difference multiplying the bare covariance defect. -/
theorem paraCutoffMeanCovarianceDefect_sub_eq_mul (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (m m' j k r : ℕ) (i l : Fin 2) (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T)
    (a p : Point) (hp : 0 < p.1) (hpa : p.1 < a.1) (hat : a.1 < z.1) (u v : Y) :
    let t : Point := (z.1, torusProj z.2)
    let w := fun j₀ : ℕ => paraBandCovarianceWeight I.ρ χ (((2 : ℝ) ^ j₀)⁻¹)
      ((2 : ℝ) ^ j) ((2 : ℝ) ^ k) ((2 : ℝ) ^ r) t.1 a.1 p.1
    let D := fun j₀ : ℕ => paraCutoffMeanCovarianceIntegrand I j₀ j k r i l z u v a p -
      w j₀ * inner ℝ (u ⊗ₜ[ℝ] v)
        (paraBareFlatCovariance i l t a p • noiseCovarianceTensor 𝔤 V)
    D m - D m' =
      (w m - w m') * inner ℝ (u ⊗ₜ[ℝ] v) (paraBareCovarianceDefect I i l t a p) := by
  intro t w D
  have hD (j₀ : ℕ) : D j₀ = w j₀ * inner ℝ (u ⊗ₜ[ℝ] v)
      (paraBareCovarianceDefect I i l t a p) := by
    dsimp only [D, paraBareCovarianceDefect]
    rw [paraCutoffMeanCovarianceIntegrand_eq_weight_mul I hI hχ j₀ j k r i l z hz a p hp hpa hat,
      inner_sub_right, mul_sub]
  rw [hD m, hD m', sub_mul]

/-- Internal (#106). In a pair of cutoffs the common weight can change only at a middle
scale of order the inverse of the larger regulator, including on the cap boundary. -/
theorem paraBandCovarianceWeight_sub_eq_zero {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε δ K N L s r t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 0 < N) (hrt : r ≤ t) (hsmall : 6 * max ε δ * N < 1) :
    paraBandCovarianceWeight ρ χ ε K N L t r s -
      paraBandCovarianceWeight ρ χ δ K N L t r s = 0 := by
  by_contra h
  have hDiff := paraBand_rhoDifference_scale hρ hχ hε hδ hN (sub_nonneg.mpr hrt)
    (b := r - s) (fun he => h (by
      have hw (ε' : ℝ) : paraBandCovarianceWeight ρ χ ε' K N L t r s =
          (dyadicCutoffN χ K (t - r) * dyadicCutoffN χ L (t - s)) *
            (dyadicCutoffN χ N (r - s) * (rhoEps ρ ε' (r - s) *
              rhoEps ρ ε' ((t - r) + (r - s)))) := by
        rw [show (t - r) + (r - s) = t - s by ring, paraBandCovarianceWeight]
        ring
      rw [hw ε, hw δ, ← mul_sub, ← mul_sub, he, mul_zero]))
  exact (not_le_of_gt hsmall) hDiff

/-- Internal (#106). An arbitrary nonnegative rate exponent can be extracted
from the support of the difference of the two common temporal weights. -/
theorem abs_paraBandCovarianceWeight_sub_le {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : χ ∈ dyadicCutoffClass) {ε δ K N L s r t b : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 0 < N) (hsr : s ≤ r) (hrt : r ≤ t) (hb : 0 ≤ b) :
    |paraBandCovarianceWeight ρ χ ε K N L t r s -
      paraBandCovarianceWeight ρ χ δ K N L t r s| ≤
      (dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) *
        dyadicCutoffN χ L (t - s)) * (6 * max ε δ * N) ^ b := by
  let A := dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) * dyadicCutoffN χ L (t - s)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (dyadicCutoffN_mem_Icc hχ _ _).1
    (dyadicCutoffN_mem_Icc hχ _ _).1) (dyadicCutoffN_mem_Icc hχ _ _).1
  by_cases hz : paraBandCovarianceWeight ρ χ ε K N L t r s -
    paraBandCovarianceWeight ρ χ δ K N L t r s = 0
  · rw [hz, abs_zero]
    exact mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hscale : 1 ≤ 6 * max ε δ * N := le_of_not_gt fun h =>
    hz (paraBandCovarianceWeight_sub_eq_zero hρ hχ hε hδ hN hrt h)
  have hrange (e : ℝ) : rhoEps ρ e (r - s) * rhoEps ρ e (t - s) ∈ Icc (0 : ℝ) 1 := by
    have hr := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := e) (sub_nonneg.mpr hsr)
    have ht := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := e) (sub_nonneg.mpr (hsr.trans hrt))
    exact ⟨mul_nonneg hr.1 ht.1, (mul_le_of_le_one_right hr.1 ht.2).trans hr.2⟩
  change |A * _ - A * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hA]
  have hAbs : |rhoEps ρ ε (r - s) * rhoEps ρ ε (t - s) -
      rhoEps ρ δ (r - s) * rhoEps ρ δ (t - s)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(hrange ε).1, (hrange δ).2]
    · linarith [(hrange ε).2, (hrange δ).1]
  refine mul_le_mul_of_nonneg_left (hAbs.trans ?_) hA
  simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hscale hb

end BareCovariance

end YangMillsGlobal.Proofs.CutoffEnhancement

end
