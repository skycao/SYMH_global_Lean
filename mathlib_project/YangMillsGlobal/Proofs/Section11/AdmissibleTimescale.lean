/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGaugeActionConn
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Proof of the Section 11 admissible time scale -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs.Section11

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem admissibleTimescale_parameter_bounds :
    ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), 0 < γ₀ ∧
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ 2 * a < γ₀⁻¹ ∧
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ kappaOf ϰ < roughDataWeightOf ϰ ∧
      roughDataWeightOf ϰ < 1 ∧ 0 < deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - 3 * a ∧
      0 < 1 / 2 - (rOf ϰ)⁻¹ - γ₀⁻¹ - deltaLossOf ϰ ∧
      0 < (1 - kappaOf ϰ) / 2 - γ₀⁻¹ - deltaLossOf ϰ := by
  have hγ : ∀ᶠ γ in 𝓝[>] (2 : ℝ), 2 < γ := self_mem_nhdsWithin
  filter_upwards [hγ] with γ₀ hγ₀
  have hγpos : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
  have hInv : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  have hInvpos := inv_pos.mpr hγpos
  refine ⟨hγpos, ?_⟩
  have ha : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have haCap : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min (1 / 12) (γ₀⁻¹ / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (half_pos hInvpos)))
  filter_upwards [ha, haCap] with a ha haCap
  obtain ⟨ha₁, ha₂⟩ := lt_min_iff.mp haCap
  refine ⟨ha, by linarith, ?_⟩
  have hϰ : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hϰCap : ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ϰ < min (1 / 2) ((1 / 2 - γ₀⁻¹) / 3) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by norm_num) (by linarith)))
  filter_upwards [hϰ, hϰCap] with ϰ hϰ hϰCap
  obtain ⟨hϰ₁, hϰ₂⟩ := lt_min_iff.mp hϰCap
  have hpow (m : ℕ) (hm : m ≠ 0) : ϰ ^ m ≤ ϰ :=
    pow_le_of_le_one hϰ.le (by linarith) hm
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ : kappaOf ϰ ≤ ϰ := hpow 64 (by decide)
  have hw : roughDataWeightOf ϰ = 2 * kappaOf ϰ := rfl
  have hδ₀ : 0 < deltaLossOf ϰ := pow_pos hϰ _
  have hδ : deltaLossOf ϰ ≤ ϰ := hpow 256 (by decide)
  have hInvR : (rOf ϰ)⁻¹ = ϰ ^ (128 : ℕ) := by
    unfold rOf
    rw [zpow_neg, inv_inv]
    rfl
  have hr : (rOf ϰ)⁻¹ ≤ ϰ := hInvR.le.trans (hpow 128 (by decide))
  refine ⟨hκ₀, hκ.trans_lt hϰ₁, by rw [hw]; linarith, by rw [hw]; linarith,
    hδ₀, by linarith, by linarith, by linarith⟩

omit [FiniteDimensional ℝ V] in
private theorem admissibleTimescale_smoothHiggs_add
    {κ : ℝ} {U U₀ : TestDual V} {f : C(Torus2, V)}
    (hU : U ∈ negHolderSpace (-κ)) (hU₀ : IsRepresentedBy U₀ f)
    (hfs : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : U₀ + U ∈ negHolderSpace (-κ) := by
  obtain ⟨hD, fSeq, vSeq, hfv, hLim⟩ := hU
  have hInt := integrable_of_continuous_torus f.continuous
  refine ⟨(hU₀.isDistribution hInt).add hD, fun n => ⇑f + fSeq n, fun n => U₀ + vSeq n,
    fun n => ⟨hfs.add (hfv n).1, ?_⟩, ?_⟩
  · let F : C(Torus2, V) := ⟨fSeq n,
      continuous_of_continuous_comp_torusProj (hfv n).1.continuous⟩
    have h₁ := hU₀.testDual_eq (isRepresentedBy_torusContinuousTestDual f)
    have h₂ := (hfv n).2.testDual_eq (isRepresentedBy_torusContinuousTestDual F)
    change IsRepresentedBy (U₀ + vSeq n) (⇑f + fSeq n)
    rw [h₁, h₂, ← map_add]
    exact isRepresentedBy_torusContinuousTestDual (f + F)
  · exact hLim.congr fun n => by rw [add_sub_add_left_eq_sub]

theorem admissible_timescale (S : YMHSetting n 𝔤 V) :
  ∀ C₀ : ℝ, 0 ≤ C₀ →
  ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
  ∀ (T₀ c₁ : ℝ), 0 < T₀ → 0 < c₁ →
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧
    ∀ δ ∈ Ioc (0 : ℝ) T₀,
    ∀ (L : ℝ) (Asmooth Arough : TestDual (OneFormVal 𝔤)) (Φsmooth Φrough : TestDual V)
      (fA : Torus2 → OneFormVal 𝔤) (fΦ : Torus2 → V),
      1 ≤ L →
      ContDiff ℝ (⊤ : ℕ∞) (fA ∘ torusProj) → ContDiff ℝ (⊤ : ℕ∞) (fΦ ∘ torusProj) →
      IsRepresentedBy Asmooth fA → IsRepresentedBy Φsmooth fΦ →
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ fA Arough ≤ ENNReal.ofReal (L ^ a) →
      globalCovHolderNorm S act κ (-κ) ε₀ δ r γ₀ fA Φrough ≤ ENNReal.ofReal (L ^ a) →
      let T := (min (min (timeScale1 S ε₀ δ r γ₀ fA fΦ) (timeScale2 S ε₀ fA))
        (ENNReal.ofReal L⁻¹)).toReal
      0 < T ∧ T ≤ T₀ ∧
      ∃ (B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
        (A' : TestDual (OneFormVal 𝔤)) (H Ψ : TestDual V),
        IsGaugeActionConn S κ (g 0) (Asmooth + Arough) A' ∧ IsYMFlowFrom S κ T A' B ∧
        (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
        (∀ t ∈ Icc 0 T, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        (∀ t ∈ Ioc 0 T, IsSmoothGauge S (g t)) ∧
        (∃ Y : ℝ → TestDual (OneFormVal 𝔤),
          (∀ t ∈ Ioc 0 T, ∃ b, IsSmoothGaugeActionConn S (g t)⁻¹ (B t) b ∧
            IsRepresentedBy (Y t) b) ∧
          Tendsto (fun t => negHolderNorm (-κ) (Y t - (Asmooth + Arough)))
            (𝓝[Ioc 0 T] 0) (𝓝 0)) ∧
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ∧
        IsGaugeActionHiggs S κ (g 0) Φrough H ∧
        let P := eLpNorm (fun x => S.ρ (g 0 x) (fΦ x)) (ENNReal.ofReal r) volume
        let Q := covHolderNorm act κ (-κ) T B H
        P ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧ Q ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        gronwallPertLoss S C₀ T B 10 *
            (ENNReal.ofReal (T ^ (1 / 2 - r⁻¹)) * P +
              ENNReal.ofReal (T ^ ((1 - κ) / 2)) * Q) ≤ ENNReal.ofReal c₁ ∧
        IsGaugeActionHiggs S κ (g 0) (Φsmooth + Φrough) Ψ ∧ InitialClass S κ T A' Ψ := by
  intro C₀ hC₀
  filter_upwards [admissibleTimescale_parameter_bounds] with γ₀ hγ₀
  obtain ⟨hγ₀, ha⟩ := hγ₀
  filter_upwards [ha] with a ha
  obtain ⟨ha, haγ, hϰ⟩ := ha
  filter_upwards [hϰ] with ϰ hϰ
  obtain ⟨hκ, hκ', hκw, hw, hα, he, hs, hr⟩ := hϰ
  intro T₀ c₁ _hT₀ hc₁
  obtain ⟨ε₁, hε₁, hSolve⟩ :=
    S.exists_rough_yangMills_loss_and_higgs_on_admissible_horizon hκ hκ' hκw hw ha he hC₀ hα hγ₀ haγ
  obtain ⟨ε₂, hε₂, hSmall⟩ := AdmissibleRestart.exists_higgs_smallness_threshold hc₁ hs hr
  let ε₀ := min ε₁ (min ε₂ ((10 : ℝ) ^ (-10 : ℤ)))
  have hε₀ : 0 < ε₀ := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hε₀₁ : ε₀ ≤ ε₁ := min_le_left _ _
  have hε₀₂ : ε₀ ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ε₀, ⟨hε₀, (min_le_right _ _).trans (min_le_right _ _)⟩, ?_⟩
  intro δ hδ L Asmooth Arough Φsmooth Φrough fA fΦ hL hAs hΦs hRepA hRepΦ κ r act hAr hΦr T
  let Φ : C(Torus2, V) := ⟨fΦ, continuous_of_continuous_comp_torusProj hΦs.continuous⟩
  have hΦ_mem : MemLp fΦ (ENNReal.ofReal r) volume :=
    Φ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hT : 0 < T :=
    AdmissibleRestart.restartHorizon_pos S r γ₀ hε₀ hδ.1 (zero_lt_one.trans_le hL) hAs
      hΦ_mem.eLpNorm_lt_top.ne
  have hTδ : T ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ _).trans ((min_le_left _ _).trans
        (AdmissibleRestart.timeScale1_le_ofReal_delta S ε₀ δ r γ₀ fA fΦ)))).trans_eq
      (ENNReal.toReal_ofReal hδ.1.le)
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hAs).1
  have hAmem := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAr)
  have hΦmem := mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΦr)
  obtain ⟨u, g, B₀, A', H, _, hgHolder, hgSmooth, hgCont, hB₀, hGauge, hInitial, hTrace,
    hLoss, hH, hSmooth, hRough, hInitialH⟩ :=
    hSolve (T := T) (Φ := Φ) hB hAmem hΦmem hε₀ hε₀₁ hL hT le_rfl hAr hΦr
  let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
  have hB₀rep : IsRepresentedBy (torusContinuousTestDual B₀) fA :=
    (hB₀.trans hB.2) ▸ isRepresentedBy_torusContinuousTestDual B₀
  have hAe : Asmooth = torusContinuousTestDual B₀ := hRepA.testDual_eq hB₀rep
  obtain ⟨Ψ, hΨ, hI⟩ :=
    hInitialH (admissibleTimescale_smoothHiggs_add (f := Φ) hΦmem hRepΦ hΦs)
  have hTε : T ≤ ε₀ :=
    AdmissibleRestart.restartHorizon_le_eps S δ r γ₀ L hε₀.le fA fΦ
  have hSig :=
    hSmall hT (hTε.trans hε₀₂)
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B_g).trans hLoss)
      hSmooth hRough
  refine ⟨hT, hTδ.trans hδ.2, B_g, g, A', H, Ψ, ?_, hInitial.1, hgHolder, hgCont, ?_, ?_,
    hLoss, hH, hSmooth, hRough, hSig, hΨ, hI⟩
  · simpa only [hAe] using hGauge
  · intro t ht
    exact contDiff_torusLift_slice (f := fun s => gaugeMatrix S (g s)) hgSmooth ht
  · obtain ⟨Y, hY, hY₀, hYrep⟩ := hTrace
    refine ⟨Y, hYrep, ?_⟩
    rw [hAe, ← hY₀]
    exact (hY.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)

end YangMillsGlobal.Proofs.Section11

end
