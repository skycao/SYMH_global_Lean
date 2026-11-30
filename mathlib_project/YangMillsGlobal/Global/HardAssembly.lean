/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Main.IsGlobalSYMHSol
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Global.HardMoments
import YangMillsGlobal.Global.ModifiedRestart
import YangMillsGlobal.Global.StoppedRepresentative
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-! # Assembly of the hard global solution and its stopped moments -/

public section

open scoped Topology NNReal ENNReal
open Filter MeasureTheory

namespace YangMillsGlobal

open Modified

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem hardEnergyEnvelope_ten_internal {C L₀ p : ℝ}
    (hC : 0 ≤ C) (hL₀ : 1 ≤ L₀) (hp : 1 ≤ p) :
    ENNReal.ofReal C * ((10 : ℝ≥0∞) ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p)) =
      ENNReal.ofReal (C * ((10 : ℝ) ^ (4 * p) + L₀ ^ (4 * p))) := by
  have hTen : (0 : ℝ) ≤ 10 := by norm_num
  have hLevel := zero_le_one.trans hL₀
  have hPower : 0 ≤ 4 * p := mul_nonneg (by norm_num) (zero_le_one.trans hp)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (Real.rpow_nonneg hTen _)
    (Real.rpow_nonneg hLevel _), ← ENNReal.ofReal_rpow_of_nonneg hTen hPower,
    ← ENNReal.ofReal_rpow_of_nonneg hLevel hPower, ENNReal.ofReal_ofNat]

theorem global_hard_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ γ₁ in 𝓝[>] (4 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (C : ℝ → ℝ) (C' : TestDual (OneFormVal 𝔤) → TestDual V → ℝ → ℝ),
      ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous]
        (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)), IsCylindricalWiener 𝓕 P W →
        (∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s) →
      ∀ (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V),
        A₀ ∈ negHolderSpace (-kappaOf ϰ) → Φ₀ ∈ negHolderSpace (-kappaOf ϰ) →
      ∀ ρ ∈ mollifierClass,
      ∃ (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
        (τ : ℕ → Ω → WithTop ℝ≥0)
        (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
        (Φsmooth Φrough : Ω → ℝ → TestDual V)
        (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
        IsGlobalSYMHSol S (kappaOf ϰ) ρ 𝓕 P W A₀ Φ₀ A Φ τ ∧
        IsSmoothRoughSplit (kappaOf ϰ) 𝓕 P A Φ τ Asmooth Arough Φsmooth Φrough fA fΦ ∧
        ∀ p : ℝ, 1 ≤ p →
          (∀ m : ℕ, 1 ≤ m →
            AEMeasurable (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m)) P ∧
            AEMeasurable (fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
              (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ))) P ∧
            AEMeasurable (fun ω => globalCovHolderNorm S
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Φrough ω ((τ m ω).untopA : ℝ))) P) ∧
          (⨆ m ≥ 1, ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) ≤
              ENNReal.ofReal (C' A₀ Φ₀ p) ∧
          limsup (fun m : ℕ => ∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P)
              atTop ≤ ENNReal.ofReal (C p) ∧
          (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ
              (rOf ϰ) γ₀ (fA ω m) (Arough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) +
            (⨆ m ≥ 1, ∫⁻ ω, globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
              (kappaOf ϰ) (-kappaOf ϰ) ε₀ δ (rOf ϰ) γ₀ (fA ω m)
              (Φrough ω ((τ m ω).untopA : ℝ)) ^ p ∂P) ≤
            ENNReal.ofReal (C p) := by
  obtain ⟨χ, hχ⟩ := dyadicCutoffClass_nonempty
  have hPacket := modifiedHardIndexedMoments_internal.{u} S
  unfold modifiedIterationStatement at hPacket
  obtain ⟨C₀, hParameters, hC₀⟩ :=
    ((hPacket χ hχ).and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [hParameters] with γ₀ hγ₀
  filter_upwards [hγ₀, eventually_mem_nhdsWithin (a := (4 : ℝ)) (s := Set.Ioi 4)]
    with γ₁ hγ₁Params hγ₁
  obtain ⟨a, hSmallness, ha⟩ :=
    (hγ₁Params.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have hκCont : Continuous (fun ϰ : ℝ => 2 * kappaOf ϰ) :=
    continuous_const.mul (continuous_id.pow 64)
  have hκNear : ∀ᶠ ϰ : ℝ in 𝓝 0, 2 * kappaOf ϰ < 1 / 2 :=
    hκCont.continuousAt.eventually
      (Iio_mem_nhds (show 2 * kappaOf 0 < 1 / 2 by norm_num [kappaOf]))
  filter_upwards [hSmallness, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    hκNear.filter_mono nhdsWithin_le_nhds] with ϰ hεParams hϰ hκsmall
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ 64
  have hκ' : kappaOf ϰ < 1 / 2 := by linarith
  obtain ⟨ε₀, hε₀, hεParams⟩ := hεParams
  have hε : ε₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  obtain ⟨k, hγ, _, _, _, _, Krough, _, δ₀, hδ₀, hBounds⟩ :=
    hεParams ε₀ ⟨hε₀.1, le_rfl⟩
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
  obtain ⟨B, hMollifiers⟩ := hBounds δ hδ
  let roughBound (p : ℝ) := 2 * (2 : ℝ) ^ p * (B.linear p + B.basic ^ p)
  let initialLevel := hardInitialLevel_internal S ϰ a ε₀ δ γ₀
  refine ⟨fun p => max (B.uniform p) (roughBound p),
    fun A₀ Φ₀ p => B.uniform p * ((10 : ℝ) ^ (4 * p) + initialLevel A₀ Φ₀ ^ (4 * p)), ?_⟩
  intro Ω mΩ P hP 𝓕 h𝓕 W hW hcomplete A₀ Φ₀ hA₀ hΦ₀ ρ hρ
  obtain ⟨D, hLaw⟩ := hMollifiers ρ hρ
  obtain ⟨hTen, hLevel, hInitialA, hInitialΦ⟩ :=
    hardZeroInitialSplit_internal (γ₀ := γ₀) S hγ₁ ha hκ hκ' hε.1 hε.2 hδ.1 A₀ Φ₀ hA₀ hΦ₀
  let L₀ := initialLevel A₀ Φ₀
  let z : Split 𝔤 V := ⟨0, 0, A₀, Φ₀⟩
  have hz : IsModifiedInitialSplit S ϰ a ε₀ δ γ₀ L₀ z :=
    ⟨hLevel, contDiff_const, contDiff_const, hInitialA, hInitialΦ⟩
  obtain ⟨b₀, hb₀, ⟨R, hRun⟩, hAll⟩ := hLaw P 𝓕 W hW hcomplete L₀ z hz hA₀ hΦ₀
  obtain ⟨hUniform, hMoments⟩ := hAll R hRun
  have hstart : ∀ᵐ _ : Ω ∂P, IsRepresentedBy (A₀ - b₀.val.1.Aminus) b₀.val.1.Aplus ∧
      IsRepresentedBy (Φ₀ - b₀.val.1.Hminus) b₀.val.1.Hplus := by
    rw [hb₀]
    exact Eventually.of_forall fun _ => by simp [z, IsRepresentedBy]
  obtain ⟨A, Φ, hGlobal, hRead⟩ := exists_globalSolution_of_modifiedTimeSteps_internal
    S hκ χ ρ P W hW hcomplete A₀ Φ₀ hA₀ hΦ₀ (fun _ => b₀) hstart D k R hRun hUniform.1
  obtain ⟨Asmooth, Arough, Φsmooth, Φrough, fA, fΦ, hSplit, hPlus, _, hEndpoint⟩ :=
    exists_smoothRoughSplit_of_modifiedTimeSteps_internal S hC₀ ha hκ hκsmall hε χ ρ P W
      hcomplete A₀ Φ₀ hA₀ hΦ₀ (fun _ => b₀) D k R hRun hUniform.1 A Φ hRead
  have hRoughParts : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      Arough ω ((R.t m ω).untopA : ℝ) = (R.state m ω).val.1.Aminus ∧
      Φrough ω ((R.t m ω).untopA : ℝ) = (R.state m ω).val.1.Hminus :=
    hEndpoint.mono fun _ h m hm => ⟨(h m hm).2.1, (h m hm).2.2.2⟩
  obtain ⟨hEnergy, hRough⟩ :=
    hardStoppedObservables_eq_indexed_internal S P k hγ R Arough Φrough fA fΦ hPlus hRoughParts
  refine ⟨A, Φ, R.t, Asmooth, Arough, Φsmooth, Φrough, fA, fΦ, hGlobal, hSplit, ?_⟩
  intro p hp
  obtain ⟨hSup, hLim, hRoughBound⟩ := hMoments.2 p hp
  have hEnergyIntegral (m : ℕ) :
      (∫⁻ ω, covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m) ^ p ∂P) =
      ∫⁻ ω, R.XENN k m ω ^ p ∂P :=
    lintegral_congr_ae (Eventually.of_forall fun ω => congrArg (· ^ p) (congrFun (hEnergy m) ω))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨_, _, _, hMeasA, hMeasΦ⟩ :=
      measurable_restartState_observables_internal (γ₁ := γ₁) (mX := R.G m) S ha hκ hκ' hε hδ.1
        (R.state m) (hRun.1.2.2.2.1 m).1
    refine ⟨?_,
      ((hMeasA.mono (R.G.le m) le_rfl).aemeasurable).congr (hRough m hm).1.symm,
      ((hMeasΦ.mono (R.G.le m) le_rfl).aemeasurable).congr (hRough m hm).2.symm⟩
    rw [hEnergy m]
    exact hMoments.1 m
  · simp_rw [hEnergyIntegral]
    refine le_trans (iSup_le fun m => iSup_le fun _ =>
      le_iSup (fun j => ∫⁻ ω, R.XENN k j ω ^ p ∂P) m) ?_
    have hEnergyZero : covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus = 10 := by
      rw [hγ]
      exact hTen
    rw [hEnergyZero, hardEnergyEnvelope_ten_internal (hUniform.2.2 p hp).1.le hLevel hp] at hSup
    exact hSup
  · simp_rw [hEnergyIntegral]
    exact hLim.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · refine le_trans ?_ (hRoughBound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    apply le_of_eq
    exact congrArg₂ (· + ·)
      (iSup_congr fun m => iSup_congr fun hm =>
        lintegral_congr_ae ((hRough m hm).1.mono fun _ h => congrArg (· ^ p) h))
      (iSup_congr fun m => iSup_congr fun hm =>
        lintegral_congr_ae ((hRough m hm).2.mono fun _ h => congrArg (· ^ p) h))

end YangMillsGlobal

end
