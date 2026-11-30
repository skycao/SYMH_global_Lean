/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryPreparation
public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Global.RestartMomentTail
import YangMillsGlobal.Global.RoughRestartMomentsBox
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Stochastic.CutoffEnhancedDataTailTwo
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # The exponential tail for a fixed ordinary restart preparation -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs.CutoffEnhancement (Inputs)

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

/-- Internal (#100; C3 core; TeX `le:tau_tail_bound`, L13468–13492). The exponential lower
tail of the ordinary lifetime. -/
@[expose] def ordinaryLifetimeFixedInputTail_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ χ ∈ dyadicCutoffClass, ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
    ∀ ρ ∈ mollifierClass, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
      (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      ∀ (T : ℝ≥0) (z : Split 𝔤 V) (d : Prepared S) (Bext : ℝ → Torus2 → Conn),
        (T : ℝ) ∈ Ioc 0 T₀ →
        IsPrepared S ϰ T z d → EqOn Bext d.B (Ioc 0 (T : ℝ)) →
        IsInitialClassFlow S (kappaOf ϰ) (2 * (T : ℝ)) d.A₀ Bext →
        lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal ((T : ℝ) ^ (-deltaLossOf ϰ)) →
        ∀ K : ℝ, (T : ℝ)⁻¹ ≤ K →
          P {x | ordinaryLifetime S ϰ T χ ρ d Bext (W x) < Real.toNNReal K⁻¹} ≤
            ENNReal.ofReal (c⁻¹ * Real.exp (-c * K ^ lambda1Of ϰ))

/-- Internal (#100; C3 core). The local size tail and Cauchy estimates at fixed parameters. -/
@[expose] def ordinaryLifetimeCutoffTail_internal (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ)
    (C₀ ϰ : ℝ) : Prop :=
  ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω),
      I.Admissible C₀ ϰ T₀ →
      let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
      AEMeasurable U I.P ∧
      (∀ R ≥ (1 : ℝ),
        I.P {ω | ENNReal.ofReal (I.T ^ (-lambda1Of ϰ / 2) * R) ≤ U ω} ≤
          ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2))) ∧
      (∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
        enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) atTop (𝓝 0))

/-- Internal (#100; C3 core). The prepared background and kernels are admissible on a prefix. -/
private theorem ordinaryLifetime_enhancement_admissible_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {χ ρ : ℝ → ℝ} {C₀ ϰ t T₀ : ℝ} {cap : ℝ≥0} {z : Split 𝔤 V} {d : Prepared S}
    (hC₀ : 0 ≤ C₀) (hweight : roughDataWeightOf ϰ ≤ 1) (hρ : ρ ∈ mollifierClass)
    (ht : t ∈ Ioc 0 T₀) (htCap : t ≤ (cap : ℝ)) (hPrep : IsPrepared S ϰ cap z d)
    (hLoss : lossFactor S C₀ ϰ cap d.B ≤ ENNReal.ofReal ((cap : ℝ) ^ (-deltaLossOf ϰ))) :
    (⟨P, 𝓕, W, t, d.A₀, d.B, d.q, d.p', d.p, ρ⟩ : Inputs S χ Ω).Admissible
      C₀ ϰ T₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, _, _, _, hq, hp', hp⟩ := hPrep
  have hδ : 0 ≤ deltaLossOf ϰ := (by decide : Even (256 : ℕ)).pow_nonneg _
  refine ⟨inferInstance, hW, ht, hρ, hFlow.mono_horizon ht.1 htCap, ?_,
    IsCovHeatKernelCurv.mono_horizon S S.bracket htCap hq,
    IsFundamentalSolOn.mono_horizon htCap hp', IsFundamentalSolOn.mono_horizon htCap hp⟩
  exact ((lossFactor_mono_time S hC₀ hweight d.B htCap).trans hLoss).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht.1 htCap (neg_nonpos.mpr hδ)))

/-- Internal (#100; C3 core). At an inverse horizon the Gaussian tail uses the same power
as the certificate threshold. -/
private theorem ordinaryLifetime_radius_internal {K lambda₁ : ℝ} (hK : 0 < K) :
    (K⁻¹ ^ (-lambda₁ / 2)) ^ (2 : ℕ) = K ^ lambda₁ := by
  rw [sq, ← Real.rpow_add (inv_pos.mpr hK), Real.inv_rpow hK.le,
    show -lambda₁ / 2 + -lambda₁ / 2 = -lambda₁ by ring, Real.rpow_neg hK.le, inv_inv]

/-- Internal (#100; C3 core). The normalized running tests have a common weaker exponential
rate with constants independent of the probability space. -/
private theorem ordinaryLifetime_linearTail_internal {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℝ≥0∞}
    {M cap K κ lambda₁ c : ℝ} (hM : 0 < M) (hcap : 0 < cap) (hcap₁ : cap ≤ 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hLambda : 0 ≤ lambda₁) (hc : c ≤ ((2 * Real.exp 1 * M) ^ 2)⁻¹)
    (hMom : ∀ p : ℝ, 2 ≤ p →
      eLpNorm (fun ω => ENNReal.ofReal (cap ^ (-(κ / 5))) * N ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (M * Real.sqrt p)) :
    P {ω | ENNReal.ofReal (K ^ lambda₁ / 2) ≤ N ω} ≤
      ENNReal.ofReal (Real.exp 2 * Real.exp (-c * K ^ lambda₁)) := by
  have hKpos := zero_lt_one.trans_le hK
  have hCapPow : 1 ≤ cap ^ (-(2 * κ / 5)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hcap hcap₁ (by linarith)
  have hPow : K ^ lambda₁ ≤ K ^ (2 * lambda₁) * cap ^ (-(2 * κ / 5)) :=
    (Real.rpow_le_rpow_of_exponent_le hK (by linarith : lambda₁ ≤ 2 * lambda₁)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hKpos.le _) hCapPow)
  have hRate : c * K ^ lambda₁ ≤ ((2 * Real.exp 1 * M) ^ 2)⁻¹ *
      (K ^ (2 * lambda₁) * cap ^ (-(2 * κ / 5))) :=
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hKpos.le _)).trans
      (mul_le_mul_of_nonneg_left hPow (by positivity))
  refine (measure_restartLinear_ge_le_exp P hM hcap hKpos
    (by simpa only [neg_div] using hMom)).trans ?_
  rw [← Real.exp_add, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hRate]))

/-- Internal (#100; C3 core). The fixed-parameter conclusion, with constants chosen before
the mollifier, the probability space, and the preparation. -/
@[expose] def ordinaryLifetimeTailAt_internal (S : YMHSetting n 𝔤 V) (C₀ ϰ : ℝ)
    (χ : ℝ → ℝ) : Prop :=
  ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
    ∀ ρ ∈ mollifierClass, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
      (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      ∀ (T : ℝ≥0) (z : Split 𝔤 V) (d : Prepared S) (Bext : ℝ → Torus2 → Conn),
        (T : ℝ) ∈ Ioc 0 T₀ →
        IsPrepared S ϰ T z d → EqOn Bext d.B (Ioc 0 (T : ℝ)) →
        IsInitialClassFlow S (kappaOf ϰ) (2 * (T : ℝ)) d.A₀ Bext →
        lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal ((T : ℝ) ^ (-deltaLossOf ϰ)) →
        ∀ K : ℝ, (T : ℝ)⁻¹ ≤ K →
          P {x | ordinaryLifetime S ϰ T χ ρ d Bext (W x) < Real.toNNReal K⁻¹} ≤
            ENNReal.ofReal (c⁻¹ * Real.exp (-c * K ^ lambda1Of ϰ))

/-- Internal (#100; C3 core). Assemble the local size and Cauchy estimates with the H6 moments. -/
private theorem ordinaryLifetime_eventually_assembly_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0, ∀ χ ∈ dyadicCutoffClass,
      ordinaryLifetimeCutoffTail_internal.{_, _, u} S χ C₀ ϰ →
      ordinaryLifetimeTailAt_internal.{_, _, u} S C₀ ϰ χ := by
  filter_upwards [normalized_rough_restart_moments_internal_thm S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hMom hC₀
  filter_upwards [hMom, eventually_rough_restart_continuation_loss_internal S,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hMom hCont hϰ
  intro χ hχ hCutoff
  obtain ⟨Tₘ, hTₘ, M, hM, hMom⟩ := hMom
  obtain ⟨Tₑ, hTₑ, b, hb, hLocal⟩ := hCutoff
  obtain ⟨Tᵦ, hTᵦ, hCont⟩ := hCont
  let a : ℝ := ((2 * Real.exp 1 * M) ^ 2)⁻¹
  let D : ℝ := b⁻¹ + 2 * Real.exp 2
  let c : ℝ := min b (min a D⁻¹)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hc : 0 < c := lt_min hb (lt_min (by dsimp only [a]; positivity) (inv_pos.mpr hD))
  have hcb : c ≤ b := min_le_left _ _
  have hca : c ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hDc : D ≤ c⁻¹ := (le_inv_comm₀ hD hc).mpr
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min Tₘ (min Tₑ Tᵦ), ⟨lt_min hTₘ.1 (lt_min hTₑ.1 hTᵦ.1),
    (min_le_left _ _).trans hTₘ.2⟩, c, hc, ?_⟩
  intro ρ hρ Ω mΩ P hP 𝓕 W hW cap z d Bext hcap hPrep hAgree hExt hLoss
  obtain ⟨hCapM, hCapRest⟩ := le_min_iff.mp hcap.2
  obtain ⟨hCapE, hCapB⟩ := le_min_iff.mp hCapRest
  have hShort := hCapM.trans hTₘ.2
  have hCap₁ : (cap : ℝ) ≤ 1 := hShort.trans (by norm_num)
  have hExtend := hCont hC₀ ⟨hcap.1, hCapB⟩ hExt.1.2.1 hAgree hLoss
  obtain ⟨U, Z, hLimit, hTests⟩ := hMom hW ⟨hcap.1, hCapM⟩ hχ hρ hPrep hAgree hExt hExtend
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκlt : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)).trans_lt hϰ.2
  have hWeight : roughDataWeightOf ϰ ≤ 1 := by unfold roughDataWeightOf; linarith
  have hLambda : 0 < lambda1Of ϰ := pow_pos hϰ.1 _
  intro K hK
  have hK₁ : 1 ≤ K := ((one_le_inv₀ hcap.1).2 hCap₁).trans hK
  have hKpos := zero_lt_one.trans_le hK₁
  let t := K⁻¹
  have ht : 0 < t := inv_pos.mpr hKpos
  have htCap : t ≤ (cap : ℝ) := (inv_le_comm₀ hKpos hcap.1).mpr hK
  have ht₁ : t ≤ 1 := htCap.trans hCap₁
  have htNN : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hInvPow : t ^ (-lambda1Of ϰ) = K ^ lambda1Of ϰ := by
    rw [show t = K⁻¹ from rfl, Real.inv_rpow hKpos.le, Real.rpow_neg hKpos.le, inv_inv]
  let I : Inputs S χ Ω := ⟨P, 𝓕, W, t, d.A₀, d.B, d.q, d.p', d.p, ρ⟩
  have hI : I.Admissible C₀ ϰ Tₑ :=
    ordinaryLifetime_enhancement_admissible_internal S P hW hC₀ hWeight hρ
      ⟨ht, htCap.trans hCapE⟩ htCap hPrep hLoss
  obtain ⟨_, hSizeTail, hCauchy⟩ := hLocal I hI
  let R := t ^ (-lambda1Of ϰ / 2)
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (by linarith)
  have hR₂ : R ^ (2 : ℕ) = K ^ lambda1Of ϰ := ordinaryLifetime_radius_internal hKpos
  have hSize : P {ω | ENNReal.ofReal (K ^ lambda1Of ϰ) ≤ sizeAt S ϰ t χ ρ d (W ω)} ≤
      ENNReal.ofReal (b⁻¹ * Real.exp (-b * K ^ lambda1Of ϰ)) := by
    have h := hSizeTail R hR
    change P {ω | ENNReal.ofReal (R * R) ≤ sizeAt S ϰ t χ ρ d (W ω)} ≤
      ENNReal.ofReal (b⁻¹ * Real.exp (-b * R ^ 2)) at h
    rwa [← sq R, hR₂] at h
  have hLimitShort : ∀ᵐ ω ∂P, IsLinearLimit ϰ t χ ρ d.q d.p (W ω) (U ω) (Z ω) :=
    hLimit.mono fun _ hw => isLinearLimit_restrict_internal S ht htCap hShort hχ d.q d.p hw
  let E : Set Ω := {ω | sizeAt S ϰ t χ ρ d (W ω) ≤ ENNReal.ofReal (K ^ lambda1Of ϰ) ∧
    Tendsto (distanceAt S ϰ t χ ρ d (W ω)) atTop (𝓝 0) ∧
    IsLinearLimit ϰ t χ ρ d.q d.p (W ω) (U ω) (Z ω)}
  have hBad : P Eᶜ ≤ ENNReal.ofReal (b⁻¹ * Real.exp (-b * K ^ lambda1Of ϰ)) := by
    refine (measure_mono_ae ?_).trans hSize
    filter_upwards [hCauchy, hLimitShort] with ω hDist hLin hω
    exact le_of_not_ge fun hS => hω (show ω ∈ E from ⟨hS, hDist, hLin⟩)
  have hLocalBound : P Eᶜ ≤ ENNReal.ofReal (b⁻¹ * Real.exp (-c * K ^ lambda1Of ϰ)) :=
    hBad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcb)
        (Real.rpow_nonneg hKpos.le _)))
      (inv_nonneg.mpr hb.le)))
  let X := fun ω => linearConnTest S ϰ cap t Bext (U ω)
  let Y := fun ω => linearHiggsTest S ϰ cap t Bext (Z ω)
  let r := ENNReal.ofReal (K ^ lambda1Of ϰ / 2)
  let good := fun s : ℝ≥0 => {ω | certifiedAt S ϰ cap s χ ρ d Bext (W ω)}
  have hCert : E ∩ {ω | max (X ω) (Y ω) ≤ r} ⊆ good (Real.toNNReal t) := by
    rintro ω ⟨⟨hS, hC, hL⟩, hXY⟩
    change certifiedAt S ϰ cap (Real.toNNReal t) χ ρ d Bext (W ω)
    unfold certifiedAt explicitLocalEvent
    rw [htNN, hInvPow]
    exact ⟨⟨hS, hC, U ω, Z ω, hL⟩, U ω, Z ω, hL, hXY⟩
  have hTestMom := (hTests t ⟨ht, htCap⟩).2.2
  have hLinX := ordinaryLifetime_linearTail_internal P (N := X) hM hcap.1 hCap₁
    hK₁ hκ.le hLambda.le hca (fun p hp => (max_le_iff.mp (hTestMom p hp)).1)
  have hLinY := ordinaryLifetime_linearTail_internal P (N := Y) hM hcap.1 hCap₁
    hK₁ hκ.le hLambda.le hca (fun p hp => (max_le_iff.mp (hTestMom p hp)).2)
  have hSub : {ω | r < max (X ω) (Y ω)} ⊆ {ω | r ≤ X ω} ∪ {ω | r ≤ Y ω} := by
    intro ω hω
    change r < max (X ω) (Y ω) at hω
    rcases lt_max_iff.mp hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  let e := Real.exp (-c * K ^ lambda1Of ϰ)
  have he : 0 ≤ e := Real.exp_nonneg _
  change P {ω | certifiedLifetime cap good ω < Real.toNNReal t} ≤ ENNReal.ofReal (c⁻¹ * e)
  calc
    _ ≤ P Eᶜ + P {ω | r < max (X ω) (Y ω)} :=
      measure_certifiedLifetime_lt_le P (Real.toNNReal_pos.mpr ht)
        (Real.toNNReal_le_iff_le_coe.mpr htCap) hCert
    _ ≤ ENNReal.ofReal (b⁻¹ * e) +
        (ENNReal.ofReal (Real.exp 2 * e) + ENNReal.ofReal (Real.exp 2 * e)) :=
      add_le_add hLocalBound ((measure_mono hSub).trans
        ((measure_union_le _ _).trans (add_le_add hLinX hLinY)))
    _ = ENNReal.ofReal (D * e) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hb.le) he) (by positivity)]
      congr 1
      dsimp only [D]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hDc he)

/-- Internal (#100; C3 core). Fixing the dyadic cutoff before the parameters permits the
direct use of the #106 size tail and Cauchy theorem. -/
theorem ordinaryLifetimeFixedCutoffTail_internal (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ordinaryLifetimeTailAt_internal.{_, _, u} S C₀ ϰ χ := by
  have hTail : ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
      ordinaryLifetimeCutoffTail_internal.{_, _, u} S χ C₀ ϰ :=
    Proofs.CutoffEnhancement.cutoffEnhancedData_size_tail_and_cauchy S hχ
  filter_upwards [hTail, ordinaryLifetime_eventually_assembly_internal S] with C₀ hTail hAssemble
  filter_upwards [hTail, hAssemble] with ϰ hTail hAssemble
  exact hAssemble χ hχ hTail

/-- Internal (#100; C3 core). The exponential lower tail for a fixed ordinary preparation. -/
theorem ordinaryLifetimeFixedInputTail_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryLifetimeFixedInputTail_internal.{_, _, u} S :=
  fun χ hχ => ordinaryLifetimeFixedCutoffTail_internal S (χ := χ) hχ

end YangMillsGlobal

end
