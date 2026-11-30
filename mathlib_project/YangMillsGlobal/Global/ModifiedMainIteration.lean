/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Analysis.MeanInequalitiesPow
import YangMillsGlobal.Deterministic.IterationParameters
import YangMillsGlobal.Global.ModifiedEnergyExpansion
import YangMillsGlobal.Global.ModifiedFirstFluctuations
import YangMillsGlobal.Global.ModifiedFirstMeanTwo
import YangMillsGlobal.Global.ModifiedNearYMExpectationFour
import YangMillsGlobal.Global.ModifiedRareErrors
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedSecondFluctuationsTwo
import YangMillsGlobal.Global.ModifiedTransferExpansion
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryLifetimeAt
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.SmoothData.TimeScaleEstimates

/-! # Energy recursion for the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

private theorem main_absorb {κ A B : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, A * t ^ (-1 + κ) ≤ B * t⁻¹ + K := by
  let u := min 1 ((B / (A + 1)) ^ κ⁻¹)
  have hratio : 0 < B / (A + 1) := div_pos hB (by positivity)
  have hu : 0 < u := lt_min zero_lt_one (Real.rpow_pos_of_pos hratio _)
  refine ⟨A * u ^ (-1 + κ), by positivity, fun t ht => ?_⟩
  rcases le_total t u with h | h
  · have hp := Real.rpow_le_rpow ht.1.le (h.trans (min_le_right _ _)) hκ.le
    rw [← Real.rpow_mul hratio.le, inv_mul_cancel₀ hκ.ne', Real.rpow_one] at hp
    have hAb : A * t ^ κ ≤ B := by
      have hAc := mul_le_mul_of_nonneg_left hp hA
      rw [le_div_iff₀ (show 0 < A + 1 by positivity)] at hp
      linarith [Real.rpow_nonneg ht.1.le κ]
    have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
    have he := mul_le_mul_of_nonneg_right hAb htinv
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht.1] at he
    rw [add_comm κ (-1)] at he
    rw [Real.rpow_neg_one] at he
    exact he.trans (le_add_of_nonneg_right (by positivity : 0 ≤ A * u ^ (-1 + κ)))
  · have he := Real.rpow_le_rpow_of_nonpos hu h (show -1 + κ ≤ 0 by linarith)
    linarith [mul_le_mul_of_nonneg_left he hA, mul_nonneg hB.le (inv_nonneg.mpr ht.1.le)]

private theorem main_drift {κ A Cchange b η C fixed : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hA : 0 ≤ A) (hchange : 0 < Cchange)
    (hb : 0 < b) (hη : 0 ≤ η) (hC : 0 ≤ C) (hfixed : 0 < fixed) :
    ∃ K ≥ (0 : ℝ), ∀ {t cap dec mean : ℝ} {active : Prop} [Decidable active],
      t ∈ Ioc (0 : ℝ) 1 → t ≤ cap → 0 ≤ dec →
      (dec ≤ (16 * Cchange + 1) * t⁻¹ → t < fixed → active) →
      mean ≤ (if active ∧ t < cap then -b * |Real.log t| ^ (1 + η) / t + C else 0) →
      -dec / 4 + A * t ^ (-1 + κ) - 4 * Cchange * (if t = cap then t⁻¹ else 0) + mean ≤
        -3 * Cchange * t⁻¹ + K := by
  obtain ⟨B, hB, hpower⟩ := main_absorb hκ hκ₁ hA hchange
  let L := max 1 (4 * Cchange / b)
  let u := min fixed (Real.exp (-L))
  have hu : 0 < u := lt_min hfixed (Real.exp_pos _)
  have hExtra : 0 ≤ 4 * Cchange * u⁻¹ := by positivity
  refine ⟨B + C + 4 * Cchange * u⁻¹, by linarith, ?_⟩
  intro t cap dec mean active _ ht htcap hdec hactive hmean
  have hpow := hpower t ht
  have hnonpos : -b * |Real.log t| ^ (1 + η) / t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (Real.rpow_nonneg (abs_nonneg _) _)) ht.1.le
  have hmeanC : mean ≤ C := hmean.trans (by split <;> linarith)
  -- The integer cap supplies the compensator. At strict subcap, use the
  -- deterministic decrease, the active logarithmic decay, or the time floor.
  rcases htcap.eq_or_lt with heq | hlt
  · rw [ite_eq_left heq]
    linarith
  rw [ite_eq_right hlt.ne, mul_zero, sub_zero]
  by_cases hlarge : (16 * Cchange + 1) * t⁻¹ < dec
  · have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.1.le
    nlinarith
  rcases lt_or_ge t u with hsmall | hlargeT
  · have ha := hactive (le_of_not_gt hlarge) (hsmall.trans_le (min_le_left _ _))
    rw [ite_eq_left ⟨ha, hlt⟩] at hmean
    have hlog := Real.log_le_log ht.1 (hsmall.le.trans (min_le_right _ _))
    rw [Real.log_exp] at hlog
    have hLabs : L ≤ |Real.log t| := by linarith [neg_abs_le (Real.log t)]
    have hLone : 1 ≤ |Real.log t| := (le_max_left _ _).trans hLabs
    have hLpow : 4 * Cchange / b ≤ |Real.log t| ^ (1 + η) := calc
      _ ≤ |Real.log t| := (le_max_right _ _).trans hLabs
      _ ≤ _ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hLone (show (1 : ℝ) ≤ 1 + η by linarith)
    have hl' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hLpow)
      (inv_nonneg.mpr ht.1.le)
    rw [div_eq_mul_inv] at hmean
    linarith only [hpow, hmean, hl', hdec, hExtra]
  · have hinv := inv_anti₀ hu hlargeT
    have hextra := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 4 * Cchange by positivity)
    linarith

private theorem main_decrease_nonneg {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
    (b : RestartState S ϰ a ε δ γ₀) {t : ℝ} (ht : 0 ≤ t)
    (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ) : 0 ≤ decrease D k b t := by
  unfold decrease deterministicDecrease
  refine add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)) ?_) ?_
  · split <;> positivity
  · split
    · exact le_max_of_le_right (by positivity)
    · exact le_rfl

private theorem main_energy_formula {k : Coefficients} (hγ : 0 ≤ k.γ₁)
    {A : Torus2 → OneFormVal 𝔤} {H : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hH : Continuous H) :
    (covEnergy S (rOf ϰ) k.γ₁ 3 A H).toReal = curvatureL2 S A ^ 2 +
      (eLpNorm H 4 volume).toReal ^ k.γ₁ +
      (eLpNorm H (ENNReal.ofReal (rOf ϰ)) volume).toReal ^ (3 : ℝ) + 10 := by
  have hF := ENNReal.pow_lt_top (eLpNorm_twoFormNorm_curvature_lt_top S hA)
    (n := 2)
  have hHfin (p : ℝ≥0∞) := (hH.memLp_of_hasCompactSupport (μ := volume) (p := p)
    (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
  have h₄ := ENNReal.rpow_ne_top_of_nonneg hγ (hHfin 4)
  have hr := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (hHfin (ENNReal.ofReal (rOf ϰ)))
  have hF₄ := ENNReal.add_ne_top.mpr ⟨hF.ne, h₄⟩
  unfold covEnergy curvatureL2
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hF₄, hr⟩) (by simp),
    ENNReal.toReal_add hF₄ hr, ENNReal.toReal_add hF.ne h₄, ENNReal.toReal_pow,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat]

section Run

variable {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {χ ρ : ℝ → ℝ} {E : Set (Input S ϰ a ε δ γ₀)} {C₀ Krough : ℝ}
  {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem main_cap_le_one (m : ℕ) (x : Ω) : R.T (m + 1) x ≤ 1 := by
  have hL : 1 ≤ R.L m x := by
    change (1 : ℝ) ≤ ((R.state m x).val.2 : ℝ)
    exact_mod_cast (R.state m x).property.1
  exact (forecast_stateCap_le_inv_index_internal S (R.state m x)).trans (inv_le_one_of_one_le₀ hL)

open Classical in
private theorem main_endpoint (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hγ : 0 ≤ k.γ₁) (m : ℕ) (x : Ω) (hStep : RunStepData D k χ ρ W R m x) :
    let τ := R.τ D W (m + 1) x
    let z := (D.base.path (R.runInput W m x)).state τ
    let A := z.Aplus
    let A' := (R.state (m + 1) x).val.1.Aplus
    let X := (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus).toReal
    if x ∈ R.active D k (m + 1) ∩ R.whole D W (m + 1) then
      A' = R.plannedPlus D W (m + 1) x ∧
      A = (D.base.plan (R.state m x)).B (R.T (m + 1) x) +
        (D.base.plan (R.state m x)).C (R.T (m + 1) x) ∧
      R.X k (m + 1) x = X + (curvatureL2 S A' ^ 2 - curvatureL2 S A ^ 2)
    else R.X k (m + 1) x = X := by
  classical
  let i := R.runInput W m x
  let T := R.TNN (m + 1) x
  let τ := R.τNN D W (m + 1) x
  let d := D.base.plan (R.state m x)
  let z := (D.base.path i).state τ
  let z' := (R.state (m + 1) x).val.1
  have hEnd := hStep.2.2.2.2.1.2.2.2.2.2.2.2 τ ⟨NNReal.coe_pos.mpr hStep.1, le_rfl⟩
  have hState : z' = modifiedSplitAt D k i τ :=
    (congrArg (fun b : RestartState S ϰ a ε δ γ₀ => b.val.1) hStep.2.2.2.2.2.2.2.2.1).trans
      hStep.2.2.2.2.2.2.2.2.2.1
  by_cases hx : x ∈ R.active D k (m + 1) ∩ R.whole D W (m + 1)
  · dsimp only
    rw [ite_eq_left hx]
    have hτT : τ = T := hx.2
    have hSplit : z' = { z with
        Aplus := z.Aplus + D.transfer i
        Aminus := z.Aminus - torusContinuousTestDual (D.transfer i) } := by
      rw [hState, modifiedSplitAt, ite_eq_left ⟨hx.1, hτT, hτT⟩]
    have hAz : z.Aplus = d.B T + d.C T := by rw [← hτT]; exact hEnd.1
    have hHz : z'.Hplus = z.Hplus := by rw [hSplit]
    have hPlan : z'.Aplus = R.plannedPlus D W (m + 1) x := by
      rw [hSplit]
      rw [hAz]
      rfl
    refine ⟨hPlan, hAz, ?_⟩
    obtain ⟨hBC, hH⟩ := ordinaryPrepared_smoothSlice_internal
      (hOrd.2.2.2.1 (R.state m x)).1.1
      ⟨NNReal.coe_pos.mpr hStep.1, NNReal.coe_le_coe.mpr hStep.2.1⟩
    have hA : ContDiff ℝ 1 (z.Aplus ∘ torusProj) := hEnd.1.symm ▸ hBC.of_le (by simp)
    have hHc : Continuous z.Hplus := hEnd.2.1.symm ▸
      continuous_of_continuous_comp_torusProj hH.continuous
    have hA' : ContDiff ℝ 1 (z'.Aplus ∘ torusProj) :=
      (R.state (m + 1) x).property.2.1.of_le (by simp)
    change (covEnergy S (rOf ϰ) k.γ₁ 3 z'.Aplus z'.Hplus).toReal =
      (covEnergy S (rOf ϰ) k.γ₁ 3 z.Aplus z.Hplus).toReal +
        (curvatureL2 S z'.Aplus ^ 2 - curvatureL2 S z.Aplus ^ 2)
    rw [hHz, main_energy_formula hγ hA' hHc, main_energy_formula hγ hA hHc]
    ring
  · dsimp only
    rw [ite_eq_right hx]
    have hOff : ¬ (plannedHalf D k i.1 ≠ 0 ∧ τ = stateCap S ϰ a ε δ γ₀ i.1 ∧
        D.base.duration i = stateCap S ϰ a ε δ γ₀ i.1) := fun h => hx ⟨h.1, h.2.1⟩
    have hz : z' = z := by rw [hState, modifiedSplitAt, ite_eq_right hOff]
    change (covEnergy S (rOf ϰ) k.γ₁ 3 z'.Aplus z'.Hplus).toReal = _
    rw [hz]
    rfl

private theorem main_second_inactive (m : ℕ) (x : Ω)
    (hx : x ∉ R.active D k (m + 1)) : R.second D k W (m + 1) x = 0 := by
  simp only [ModifiedRun.second, ite_eq_right hx]

omit [IsProbabilityMeasure P] in
private theorem main_endpoint_step
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    {Ct Ce : ℝ} (hCt : 0 ≤ Ct)
    (hexp : -1 + kappaOf ϰ ≤ -1 / 2 - 3 * kappaOf ϰ / 2 - 3 * lambda1Of ϰ)
    (hTransfer : TransferExpansionAt D k R P W Ct) (hExpand : ModifiedExpansionAt D k R P W Ce)
    (m : ℕ) : ∀ᵐ x ∂P,
    let j := m + 1
    R.X k (j + 1) x ≤ R.X k j x - R.decActual D k W (j + 1) x / 4 +
      (Ce + Ct) * R.τ D W (j + 1) x ^ (-1 + kappaOf ϰ) + R.first (j + 1) x +
      (R.whole D W (j + 1)).indicator (R.second D k W (j + 1)) x := by
  filter_upwards [hRun.2.2.2.2 (m + 1), hTransfer (m + 1), hExpand.2 m] with x hs ht he
  dsimp only at ht he ⊢
  let j := m + 1
  let τ := R.τ D W (j + 1) x
  let T := R.T (j + 1) x
  have hτ : 0 < τ := NNReal.coe_pos.mpr hs.1
  have hExtra : 0 ≤ Ct * τ ^ (-1 + kappaOf ϰ) := by positivity
  have hEnd := main_endpoint hOrd hγ j x hs
  dsimp only at hEnd
  by_cases hx : x ∈ R.active D k (j + 1) ∩ R.whole D W (j + 1)
  · rw [ite_eq_left hx] at hEnd
    rw [indicator_of_mem hx.2]
    obtain ⟨hA', hA, hX⟩ := hEnd
    rw [hA', hA] at hX
    rw [hA] at he
    have hτT : τ = T := congrArg NNReal.toReal hx.2
    have hT : 0 < T := hτT ▸ hτ
    have hPow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      hT (show T ≤ 1 from main_cap_le_one (R := R) j x) hexp) hCt
    have hTransfer := (ht hx.1 hx.2).1
    change Ct * T ^ _ ≤ Ct * T ^ _ at hPow
    nth_rw 2 [← hτT] at hPow
    dsimp only [T, τ, j] at hPow hX he hTransfer
    linarith only [hX, he, hTransfer, hPow]
  · rw [ite_eq_right hx] at hEnd
    have hZero : (R.whole D W (j + 1)).indicator (R.second D k W (j + 1)) x = 0 := by
      by_cases hw : x ∈ R.whole D W (j + 1)
      · exact (indicator_of_mem hw _).trans (main_second_inactive j x fun ha => hx ⟨ha, hw⟩)
      · exact indicator_of_notMem hw _
    rw [hZero, hEnd]
    dsimp only [τ, j] at hExtra he
    linarith only [he, hExtra]

omit [IsProbabilityMeasure P] in
private theorem main_endpoint_initial
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁)
    (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ) {Ct Ce : ℝ} (hCt : 0 ≤ Ct) (hCe : 0 ≤ Ce)
    (hTransfer : TransferExpansionAt D k R P W Ct) (hExpand : ModifiedExpansionAt D k R P W Ce) :
    ∀ᵐ x ∂P, R.X k 1 x ≤ R.X k 0 x + (Ce + Ct) * R.τ D W 1 x ^ (-4 : ℝ) := by
  filter_upwards [hRun.2.2.2.2 0, hTransfer 0, hExpand.1] with x hs ht he
  dsimp only at ht he
  let τ := R.τ D W 1 x
  let T := R.T 1 x
  have hτ : 0 < τ := NNReal.coe_pos.mpr hs.1
  have hτ₁ : τ ≤ 1 := (NNReal.coe_le_coe.mpr hs.2.1).trans (main_cap_le_one (R := R) 0 x)
  have hPow := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ (show (-4 : ℝ) ≤ -7 / 4 by norm_num)) hCe
  have hExtra : 0 ≤ Ct * τ ^ (-4 : ℝ) := by positivity
  have hdec := main_decrease_nonneg (D := D) (R.state 0 x) hτ.le hc₄ hcᵣ
  change 0 ≤ R.decActual D k W 1 x at hdec
  have hEnd := main_endpoint hOrd hγ 0 x hs
  simp only [Nat.zero_add] at hEnd ht
  by_cases hx : x ∈ R.active D k 1 ∩ R.whole D W 1
  · rw [ite_eq_left hx] at hEnd
    obtain ⟨hA', _, hX⟩ := hEnd
    rw [hA'] at hX
    have hτT : τ = T := congrArg NNReal.toReal hx.2
    have hCrude := (ht hx.1 hx.2).2
    change _ ≤ Ct * T ^ (-4 : ℝ) at hCrude
    rw [← hτT] at hCrude
    dsimp only [τ] at hPow hCrude
    linarith only [hX, he, hCrude, hPow, hdec, sq_nonneg (curvatureL2 S
      ((D.base.path (R.runInput W 0 x)).state (R.τ D W 1 x)).Aplus)]
  · rw [ite_eq_right hx] at hEnd
    dsimp only [τ] at hPow hExtra
    linarith only [hEnd, he, hPow, hdec, hExtra]

end Run

section ConditionalMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : MeasurableSpace Ω}

omit [IsProbabilityMeasure P] in
private theorem main_cond_scale {p : ℝ} (hp : 0 ≤ p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {f B : Ω → ℝ≥0∞}
    (h : condLExp G P (fun x => f x ^ p) ≤ᵐ[P] B) :
    condLExp G P (fun x => (c * f x) ^ p) ≤ᵐ[P] fun x => c ^ p * B x := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine (condLExp_smul' (mΩ := G) (fun x => f x ^ p)
    (ENNReal.rpow_ne_top_of_nonneg hp hc)).le.trans ?_
  exact h.mono fun _ hx => mul_le_mul_right hx _

omit [IsProbabilityMeasure P] in
private theorem main_cond_add {p : ℝ} (hp : 1 ≤ p) {f g B C : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P)
    (hB : condLExp G P (fun x => f x ^ p) ≤ᵐ[P] B)
    (hC : condLExp G P (fun x => g x ^ p) ≤ᵐ[P] C) :
    condLExp G P (fun x => (f x + g x) ^ p) ≤ᵐ[P]
      fun x => (2 : ℝ≥0∞) ^ (p - 1) * (B x + C x) := by
  have hp₀ : 0 ≤ p - 1 := sub_nonneg.mpr hp
  refine (condLExp_mono (mΩ := G) (ae_of_all P fun x =>
    ENNReal.rpow_add_le_mul_rpow_add_rpow (f x) (g x) hp)).trans ?_
  refine (condLExp_smul' (mΩ := G) ((fun x => f x ^ p) + (fun x => g x ^ p))
    (ENNReal.rpow_ne_top_of_nonneg hp₀ ENNReal.ofNat_ne_top)).le.trans ?_
  filter_upwards [condLExp_add_left (mΩ := G) (fun x => g x ^ p) (hf.pow_const p), hB, hC]
    with x hx hBx hCx
  simpa only [Pi.smul_apply, smul_eq_mul, hx, Pi.add_apply] using
    mul_le_mul_right (add_le_add hBx hCx) ((2 : ℝ≥0∞) ^ (p - 1))

omit [IsProbabilityMeasure P] in
private theorem main_cond_sum {q : ℝ} (hq : 1 ≤ q) {N : ℕ} (hN : 0 < N)
    (f : Fin N → Ω → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) P) {B : ℝ≥0∞}
    (hb : ∀ i, condLExp G P (fun x => f i x ^ q) ≤ᵐ[P] fun _ => B) :
    condLExp G P (fun x => (∑ i, f i x) ^ q) ≤ᵐ[P] fun _ => (N : ℝ≥0∞) ^ q * B := by
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hN'' : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hdev : ∀ x, (∑ i, f i x) ^ q ≤
      (N : ℝ≥0∞) ^ (q - 1) * ∑ i, f i x ^ q := by
    intro x
    have hh := ENNReal.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin N))
      (fun _ => (N : ℝ≥0∞)⁻¹) (fun i => f i x) (by
        simp [nsmul_eq_mul, ENNReal.mul_inv_cancel hN' hN'']) hq
    simp only [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hq₀] at hh
    have hc := mul_le_mul_right hh ((N : ℝ≥0∞) ^ q)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq₀,
      ENNReal.mul_inv_cancel hN' hN'', ENNReal.one_rpow, one_mul,
      ← ENNReal.rpow_neg_one (N : ℝ≥0∞), ← ENNReal.rpow_add _ _ hN' hN''] at hc
    simpa only [sub_eq_add_neg] using hc
  refine (condLExp_mono (mΩ := G) (ae_of_all P hdev)).trans ?_
  have hEq : (fun x => (N : ℝ≥0∞) ^ (q - 1) * ∑ i, f i x ^ q) =
      (N : ℝ≥0∞) ^ (q - 1) • ∑ i, fun x => f i x ^ q := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hEq]
  refine (condLExp_smul' (mΩ := G) (∑ i, fun x => f i x ^ q)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) hN'')).le.trans ?_
  filter_upwards [condLExp_finsetSum G Finset.univ (fun i => (hf i).pow_const q), ae_all_iff.2 hb]
    with x he hx
  simp only [Pi.smul_apply, smul_eq_mul, he, Finset.sum_apply]
  calc
    _ ≤ (N : ℝ≥0∞) ^ (q - 1) * ∑ _ : Fin N, B :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ => hx i) _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      congr 1
      calc
        _ = (N : ℝ≥0∞) ^ (q - 1) * (N : ℝ≥0∞) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = _ := by rw [← ENNReal.rpow_add _ _ hN' hN'', sub_add_cancel]

end ConditionalMoments

section RunMoments

variable {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
  {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {χ ρ : ℝ → ℝ} {L₀ : ℝ} {z : Split 𝔤 V} {hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z}

private theorem main_initial_moment (hε : 0 < ε) (hδ : 0 < δ) (hL₀ : 1 ≤ L₀)
    (hγ : 0 ≤ k.γ₁) (hRun : IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R)
    {p A K : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hCap : ∀ b : RestartState S ϰ a ε δ γ₀,
      (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤
        2 / ε * (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal +
          δ⁻¹ + ε⁻¹ + (b.val.2 : ℝ))
    (hEnergy : ∀ᵐ x ∂P, R.X k 1 x ≤ R.X k 0 x + A * R.τ D W 1 x ^ (-4 : ℝ))
    (hInv : condLExp (R.G 0) P (fun x => ENNReal.ofReal (R.τ D W 1 x ^ (-(4 * p)))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (R.T 1 x ^ (-(4 * p)) + K)) :
    condLExp (𝓕 0) P (fun x => R.XENN k 1 x ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (2 ^ (p - 1) *
        (1 + A ^ p * ((2 / ε + δ⁻¹ + ε⁻¹ + 2) ^ (4 * p) + K))) *
        (R.XENN k 0 x ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p)) := by
  let q := 4 * p
  let M := 2 / ε + δ⁻¹ + ε⁻¹ + 2
  let B (x : Ω) := R.XENN k 0 x ^ q + ENNReal.ofReal L₀ ^ q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h0 : R.G 0 = 𝓕 0 := by
    apply le_antisymm
    · exact (R.stop 0).measurableSpace_le_of_le_const (fun x => by
        change R.t 0 x ≤ _
        rw [hRun.1.1]
        exact le_rfl)
    · exact (R.stop 0).le_measurableSpace_of_const_le (fun _ => zero_le)
  rw [← h0]
  have hX0 := (hRun.2.2.1 0).2
  have hXmin (x : Ω) : 1 ≤ R.XENN k 0 x := by
    change 1 ≤ covEnergy S (rOf ϰ) k.γ₁ 3 _ _
    unfold covEnergy
    exact (show (1 : ℝ≥0∞) ≤ 10 by norm_num).trans le_add_self
  have hReal0 : ∀ᵐ x ∂P, ENNReal.ofReal (R.X k 0 x) = R.XENN k 0 x :=
    (actualEnergy_lt_top R P k hγ 0).mono fun _ hx => ENNReal.ofReal_toReal hx.ne
  have hX : condLExp (R.G 0) P (fun x => R.XENN k 0 x ^ p) ≤ᵐ[P] B := by
    rw [condLExp_eq_self (R.G.le 0) P (hX0.pow_const p)]
    exact ae_of_all P fun x => (ENNReal.rpow_le_rpow_of_exponent_le (hXmin x)
      (show p ≤ q by dsimp [q]; linarith)).trans le_self_add
  have hInvB : condLExp (R.G 0) P (fun x => ENNReal.ofReal (R.τ D W 1 x ^ (-q))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M ^ q + K) * B x := by
    refine hInv.trans ?_
    filter_upwards [hReal0] with x hXR
    let U := max (R.X k 0 x) L₀
    have hU : 1 ≤ U := hL₀.trans (le_max_right _ _)
    -- At order q = 4p, the coefficient of two absorbs the R-058 rounding.
    have hLevel : R.L 0 x ≤ 2 * L₀ := by
      change ((R.state 0 x).val.2 : ℝ) ≤ _
      rw [hRun.1.2.1]
      change (⌈L₀⌉₊ : ℝ) ≤ _
      have hceil := (rareErrors_natCeil_bound L₀ (zero_le_one.trans hL₀)).2
      have hh : (⌈L₀⌉₊ : ℝ) ≤ ((max 1 ⌈L₀⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 ⌈L₀⌉₊
      linarith
    have hCap' := hCap (R.state 0 x)
    change (R.T 1 x)⁻¹ ≤ 2 / ε * R.X k 0 x + δ⁻¹ + ε⁻¹ + R.L 0 x at hCap'
    have hTU : (R.T 1 x)⁻¹ ≤ M * U := by
      dsimp only [M]
      nlinarith only [hCap', hLevel, mul_le_mul_of_nonneg_left (le_max_left (R.X k 0 x) L₀)
        (show 0 ≤ 2 / ε by positivity), mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hδ.le),
        mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hε.le), le_max_right (R.X k 0 x) L₀]
    have hT₀ : 0 ≤ R.T 1 x := NNReal.coe_nonneg _
    have hPow := Real.rpow_le_rpow (inv_nonneg.mpr hT₀) hTU hq
    rw [Real.inv_rpow hT₀, ← Real.rpow_neg hT₀,
      Real.mul_rpow hM (zero_le_one.trans hU)] at hPow
    have hUB : ENNReal.ofReal (U ^ q) ≤ B x := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hU) hq]
      dsimp only [U, B]
      rcases le_total (R.X k 0 x) L₀ with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h, hXR]; exact le_self_add
    have hB : 1 ≤ B x := by
      exact ((ENNReal.one_rpow q).symm.le.trans
        (ENNReal.rpow_le_rpow (hXmin x) hq)).trans le_self_add
    change ENNReal.ofReal (R.T 1 x ^ (-q) + K) ≤ _
    rw [ENNReal.ofReal_add (Real.rpow_nonneg hT₀ _) hK,
      ENNReal.ofReal_add (Real.rpow_nonneg hM _) hK, add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right' hB)
    exact (ENNReal.ofReal_le_ofReal hPow).trans (by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM q)]
      exact mul_le_mul_right hUB _)
  let f (x : Ω) := ENNReal.ofReal (R.τ D W 1 x ^ (-4 : ℝ))
  have hF : condLExp (R.G 0) P (fun x => f x ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M ^ q + K) * B x := by
    refine (condLExp_congr_ae (mΩ := R.G 0) (ae_of_all P fun x => ?_)).le.trans hInvB
    have hτ₀ : 0 ≤ R.τ D W 1 x := NNReal.coe_nonneg _
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hτ₀ _) hp₀,
      ← Real.rpow_mul hτ₀, neg_mul]
  have hScale := main_cond_scale (c := ENNReal.ofReal A) hp₀ ENNReal.ofReal_ne_top hF
  have hSum := main_cond_add hp (hX0.mono (R.G.le 0) le_rfl).aemeasurable hX hScale
  refine (condLExp_mono (mΩ := R.G 0) ?_).trans (hSum.trans ?_)
  · filter_upwards [hEnergy, hReal0, actualEnergy_lt_top R P k hγ 1] with x hx h0x h1x
    refine ENNReal.rpow_le_rpow ?_ hp₀
    have h := ENNReal.ofReal_le_ofReal hx
    have h1x' : ENNReal.ofReal (R.X k 1 x) = R.XENN k 1 x := ENNReal.ofReal_toReal h1x.ne
    have h0n : 0 ≤ R.X k 0 x := ENNReal.toReal_nonneg
    have hτn : 0 ≤ R.τ D W 1 x := NNReal.coe_nonneg _
    rwa [h1x', ENNReal.ofReal_add h0n
      (mul_nonneg hA (Real.rpow_nonneg hτn _)), h0x, ENNReal.ofReal_mul hA] at h
  · filter_upwards with x
    change (2 : ℝ≥0∞) ^ (p - 1) *
      (B x + ENNReal.ofReal A ^ p * (ENNReal.ofReal (M ^ q + K) * B x)) ≤
      ENNReal.ofReal (2 ^ (p - 1) * (1 + A ^ p * (M ^ q + K))) * B x
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1)),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Real.rpow_nonneg hA _), ← ENNReal.ofReal_rpow_of_nonneg hA hp₀,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hp),
      ENNReal.ofReal_ofNat, mul_assoc, add_mul, one_mul, mul_assoc]

omit [IsProbabilityMeasure P] in
private theorem main_signedMean_measurable {G : MeasurableSpace Ω} {f : Ω → ℝ} :
    Measurable[G, borel ℝ] (@signedMean Ω mΩ P G f) :=
  ((measurable_condLExp G P _).ennreal_toReal).sub
    ((measurable_condLExp G P _).ennreal_toReal)

private theorem main_measurable_level (m : ℕ) (h : Measurable[R.G m] (R.state m)) :
    Measurable[R.G m, borel ℝ] (R.L m) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  have hh : Measurable coords := Measurable.of_comap_le le_rfl
  exact (measurable_of_countable (fun t : ℕ => (t : ℝ))).comp (measurable_fst.comp (hh.comp h))

open Classical in
private theorem main_excess_moment
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R)
    (hc₄ : 0 ≤ k.c₄) (hcᵣ : 0 ≤ k.cᵣ) (hchange : 0 < k.Cchange) (hκ : kappaOf ϰ < 1)
    {A b η C K K₁ K₂ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K + K₁ + K₂)
    (hDrift : ∀ {t cap dec mean : ℝ} {active : Prop} [Decidable active],
      t ∈ Ioc (0 : ℝ) 1 → t ≤ cap → 0 ≤ dec →
      (dec ≤ (16 * k.Cchange + 1) * t⁻¹ → t < min δ ε → active) →
      mean ≤ (if active ∧ t < cap then -b * |Real.log t| ^ (1 + η) / t + C else 0) →
      -dec / 4 + A * t ^ (-1 + kappaOf ϰ) - 4 * k.Cchange * (if t = cap then t⁻¹ else 0) + mean ≤
        -3 * k.Cchange * t⁻¹ + K)
    (hAbsorb₁ : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (-1 + kappaOf ϰ) ≤ k.Cchange / 2 * t⁻¹ + K₁)
    (hAbsorb₂ : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (-1 + kappaOf ϰ) ≤ k.Cchange / 2 * t⁻¹ + K₂)
    (hStep : ∀ m : ℕ, ∀ᵐ x ∂P,
      let j := m + 1
      R.X k (j + 1) x ≤ R.X k j x - R.decActual D k W (j + 1) x / 4 +
        A * R.τ D W (j + 1) x ^ (-1 + kappaOf ϰ) + R.first (j + 1) x +
        (R.whole D W (j + 1)).indicator (R.second D k W (j + 1)) x)
    {Cr : ℝ → ℝ → ℝ} {Ch Cj : ℕ → ℝ}
    (hRare : RareErrorsAt D k R P W Cr) (hFirst : FirstMeanAt D k R P W)
    (hH : FirstFluctuationAt D k R P W Ch) (hI : NearYMExpectationAt D k R P W b η C)
    (hJ : SecondFluctuationAt D k R P W Cj) (m : ℕ) (p : ℝ) (hp : 1 ≤ p) :
    let q := ⌈p⌉₊
    let w := 1 + A + 5 * k.Cchange
    let B := max 0 (Cr (1 - kappaOf ϰ) q) + max 0 (Cr 1 q) + max 0 (Ch q) +
      max 0 (Cj q) + (K + K₁ + K₂) ^ (q : ℝ)
    let j := m + 1
    condMoment P (R.G m) p (fun x => R.X k (j + 1) x - R.X k j x + k.Cchange * (R.T (j + 1) x)⁻¹)
      ≤ᵐ[P] fun _ => ENNReal.ofReal (1 + w ^ (q : ℝ) * 9 ^ (q : ℝ) * B) := by
  dsimp only
  let j := m + 1
  let step := j + 1
  let T := R.T step
  let τ := R.τ D W step
  let T₂ := R.T₂ D k W j
  let e := -1 + kappaOf ϰ
  let q := ⌈p⌉₊
  have hpq : p ≤ (q : ℝ) := Nat.le_ceil _
  have hq : 1 ≤ (q : ℝ) := hp.trans hpq
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have hqn : 0 < q := Nat.cast_pos.mp hq₀
  have he : 0 < 1 - kappaOf ϰ := sub_pos.mpr hκ
  let w := 1 + A + 5 * k.Cchange
  let B := max 0 (Cr (1 - kappaOf ϰ) q) + max 0 (Cr 1 q) + max 0 (Ch q) +
    max 0 (Cj q) + (K + K₁ + K₂) ^ (q : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let agree := R.agree D k W j
  let integer : Set Ω := {x | T x = (R.L j x)⁻¹}
  let strict : Set Ω := {x | T x < (R.L j x)⁻¹}
  let F := agree.indicator (R.first step)
  let M₁ := signedMean P (R.H D k W j) F
  let F₂ := (R.whole D W step).indicator (R.second D k W step)
  let Fstrict := (R.whole D W step ∩ strict).indicator (R.second D k W step)
  let M₂ := signedMean P (R.G j) Fstrict
  let u (x : Ω) : ℝ := R.X k step x - R.X k j x + k.Cchange * (T x)⁻¹
  let f : Fin 9 → Ω → ℝ := ![
    fun x => |R.decPlanned D k step x - R.decActual D k W step x|,
    fun x => |τ x ^ e - T x ^ e|,
    fun x => |T x ^ e - T₂ x ^ e|,
    fun x => |T x ^ (-1 : ℝ) - T₂ x ^ (-1 : ℝ)|,
    integer.indicator (fun x => (T x)⁻¹),
    fun x => |R.first step x - F x|,
    fun x => max 0 (F x - M₁ x - T₂ x ^ e),
    fun x => max 0 (F₂ x - M₂ x - T x ^ e),
    fun _ => K + K₁ + K₂]
  let g (i : Fin 9) (x : Ω) := ENNReal.ofReal (f i x)
  have hnonneg (i : Fin 9) (x : Ω) : 0 ≤ f i x := by
    fin_cases i <;> simp [f, hK, indicator_nonneg, show ∀ y, 0 ≤ (T y)⁻¹ from
      fun _ => inv_nonneg.mpr (NNReal.coe_nonneg _)]
  have hG : R.G m ≤ mΩ := R.G.le m
  have hT : Measurable[mΩ, borel ℝ] T :=
    ((hRun.1.2.2.2.1 j).2.1.mono (R.G.le j) le_rfl).coe_nnreal_real
  have hτ : Measurable[mΩ, borel ℝ] τ :=
    ((hRun.1.2.2.2.1 j).2.2.2.1.mono (R.G.le step) le_rfl).coe_nnreal_real
  have hT₂ : Measurable[mΩ, borel ℝ] T₂ :=
    ((hRun.2.1 m).2.2.2.2.2.1.mono (hRun.2.1 m).2.1 le_rfl).coe_nnreal_real
  have hInt : MeasurableSet[mΩ] integer := measurableSet_eq_fun hT
    ((main_measurable_level j (hRun.1.2.2.2.1 j).1).mono (R.G.le j) le_rfl).inv
  obtain ⟨hF, hHE⟩ := (hH q hqn).2 m
  obtain ⟨hF₂, hFS, _, hJE⟩ := (hJ q hqn).2 m
  have hM₁ := (main_signedMean_measurable (P := P) (G := R.H D k W j) (f := F)).mono
    (hRun.2.1 m).2.1 le_rfl
  have hM₂ := (main_signedMean_measurable (P := P) (G := R.G j) (f := Fstrict)).mono
    (R.G.le j) le_rfl
  have hDecP := ((hRun.1.2.2.2.1 j).2.2.2.2.2.1).mono (R.G.le j) le_rfl
  have hDecA := ((hRun.1.2.2.2.1 j).2.2.2.2.2.2).mono (R.G.le step) le_rfl
  have hActFirst := ((hRun.2.2.1 step).1).mono (R.G.le step) le_rfl
  have hg (i : Fin 9) : AEMeasurable (g i) P := by
    apply AEMeasurable.ennreal_ofReal
    fin_cases i
    · exact (continuous_abs.measurable.comp (hDecP.sub hDecA)).aemeasurable
    · exact (continuous_abs.measurable.comp ((hτ.pow_const e).sub (hT.pow_const e))).aemeasurable
    · exact (continuous_abs.measurable.comp ((hT.pow_const e).sub (hT₂.pow_const e))).aemeasurable
    · exact (continuous_abs.measurable.comp
        ((hT.pow_const (-1 : ℝ)).sub (hT₂.pow_const (-1 : ℝ)))).aemeasurable
    · exact (hT.inv.indicator hInt).aemeasurable
    · exact continuous_abs.measurable.comp_aemeasurable (hActFirst.aemeasurable.sub hF.1)
    · exact aemeasurable_const.max
        ((hF.1.sub hM₁.aemeasurable).sub (hT₂.pow_const e).aemeasurable)
    · exact aemeasurable_const.max
        ((hF₂.1.sub hM₂.aemeasurable).sub (hT.pow_const e).aemeasurable)
    · exact aemeasurable_const
  have hFirstMean : ∀ᵐ x ∂P, M₁ x ≤ k.Cchange / T₂ x := ((hFirst m).2.2.1).mono fun _ hx => hx.2.2
  have hStrictEq : (R.active D k step ∩ strict ∩ R.whole D W step).indicator (R.second D k W step) =
      Fstrict := by
    ext x
    by_cases ha : x ∈ R.active D k step
    · simp only [Fstrict, indicator_apply, mem_inter_iff, ha, true_and, and_comm]
    · have hzero : R.second D k W step x = 0 := main_second_inactive j x ha
      simp only [Fstrict, indicator_apply, hzero, ite_self]
  have hSecondMean : ∀ᵐ x ∂P,
      M₂ x ≤ (R.active D k step ∩ strict).indicator
        (fun y => -b * |Real.log (T y)| ^ (1 + η) / T y + C) x := by
    have h := (hI.2.2.2 j).2.1
    change ∀ᵐ x ∂P, _ < ⊤ ∧ _ < ⊤ ∧
      signedMean P (R.G j) ((R.active D k step ∩ strict ∩ R.whole D W step).indicator
        (R.second D k W step)) x ≤ _ at h
    rw [hStrictEq] at h
    exact h.mono fun _ hx => hx.2.2
  have hpoint : ∀ᵐ x ∂P, ENNReal.ofReal (u x) ≤ ENNReal.ofReal w * ∑ i, g i x := by
    filter_upwards [hRun.1.2.2.2.2 j, hStep m, hFirstMean, hSecondMean] with x hs hstep hm₁ hm₂
    have hT₀ : 0 < T x := NNReal.coe_pos.mpr (hs.1.trans_le hs.2.1)
    have ht : T x ∈ Ioc (0 : ℝ) 1 := ⟨hT₀, main_cap_le_one (R := R) j x⟩
    have hCap : T x ≤ (R.L j x)⁻¹ := forecast_stateCap_le_inv_index_internal S (R.state j x)
    have hdec : 0 ≤ R.decPlanned D k step x :=
      main_decrease_nonneg (R.state j x) hT₀.le hc₄ hcᵣ
    have hTrig (hd : R.decPlanned D k step x ≤ (16 * k.Cchange + 1) * (T x)⁻¹)
        (ht' : T x < min δ ε) : x ∈ R.active D k step := by
      change plannedHalf D k (R.state j x) ≠ 0
      rw [plannedHalf, halfDelay, ite_eq_left ⟨hd, ht'⟩]
      exact (div_pos (NNReal.coe_pos.mp hT₀) (by norm_num)).ne'
    have hmean : M₂ x ≤ (if x ∈ R.active D k step ∧ T x < (R.L j x)⁻¹ then
        -b * |Real.log (T x)| ^ (1 + η) / T x + C else 0) := by
      simpa only [indicator_apply, mem_inter_iff, strict, mem_ofPred_eq] using hm₂
    have hd := hDrift ht hCap hdec hTrig hmean
    have hIntEq : (if T x = (R.L j x)⁻¹ then (T x)⁻¹ else 0) = f 4 x := rfl
    rw [hIntEq] at hd
    have hFirstCost : M₁ x ≤ k.Cchange * (T x)⁻¹ + k.Cchange * f 3 x := by
      rw [div_eq_mul_inv] at hm₁
      have h := neg_abs_le ((T x)⁻¹ - (T₂ x)⁻¹)
      have hh := mul_le_mul_of_nonneg_left h hchange.le
      have h₃ : f 3 x = |(T x) ^ (-1 : ℝ) - (T₂ x) ^ (-1 : ℝ)| := rfl
      rw [h₃, Real.rpow_neg_one, Real.rpow_neg_one]
      linarith only [hm₁, hh]
    have hReal : u x ≤ f 0 x / 4 + A * f 1 x + f 2 x + k.Cchange * f 3 x +
        4 * k.Cchange * f 4 x + f 5 x + f 6 x + f 7 x + f 8 x := by
      change _ ≤ _ - _ / 4 + A * τ x ^ e + R.first step x + F₂ x at hstep
      dsimp only [u]
      have hd₀ := le_abs_self (R.decPlanned D k step x - R.decActual D k W step x)
      have hτ₀ := mul_le_mul_of_nonneg_left (le_abs_self (τ x ^ e - T x ^ e)) hA
      have h₂₀ := neg_abs_le (T x ^ e - T₂ x ^ e)
      have hf₀ := le_abs_self (R.first step x - F x)
      have hf₁ := le_max_right 0 (F x - M₁ x - T₂ x ^ e)
      have hf₂ := le_max_right 0 (F₂ x - M₂ x - T x ^ e)
      change _ ≤ f 0 x at hd₀
      change _ ≤ A * f 1 x at hτ₀
      change -f 2 x ≤ _ at h₂₀
      change _ ≤ f 5 x at hf₀
      change _ ≤ f 6 x at hf₁
      change _ ≤ f 7 x at hf₂
      have h₈ : f 8 x = K + K₁ + K₂ := rfl
      linarith only [hstep, hd, hFirstCost, hd₀, hτ₀, h₂₀, hf₀, hf₁, hf₂,
        hAbsorb₁ (T x) ht, hAbsorb₂ (T x) ht, h₈]
    have hsum : u x ≤ w * ∑ i, f i x := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one]
      change u x ≤ w * (f 0 x + (f 1 x + (f 2 x + (f 3 x + (f 4 x +
        (f 5 x + (f 6 x + (f 7 x + f 8 x))))))))
      have hs₀ := mul_le_mul_of_nonneg_right
        (show (1 / 4 : ℝ) ≤ w by dsimp [w]; linarith) (hnonneg 0 x)
      have hs₁ := mul_le_mul_of_nonneg_right (show A ≤ w by dsimp [w]; linarith) (hnonneg 1 x)
      have hs₃ := mul_le_mul_of_nonneg_right
        (show k.Cchange ≤ w by dsimp [w]; linarith) (hnonneg 3 x)
      have hs₄ := mul_le_mul_of_nonneg_right
        (show 4 * k.Cchange ≤ w by dsimp [w]; linarith) (hnonneg 4 x)
      have hs₁' (i : Fin 9) := mul_le_mul_of_nonneg_right
        (show 1 ≤ w by dsimp [w]; linarith) (hnonneg i x)
      simp only [one_mul] at hs₁'
      rw [div_eq_mul_inv, mul_comm (f 0 x)] at hReal
      norm_num at hReal
      linarith only [hReal, hs₀, hs₁, hs₃, hs₄, hs₁' 2, hs₁' 5, hs₁' 6, hs₁' 7, hs₁' 8]
    exact (ENNReal.ofReal_le_ofReal hsum).trans_eq (by
      rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i x)])
  obtain ⟨_, hrₑ⟩ := hRare (1 - kappaOf ϰ) (q : ℝ) he hq₀
  obtain ⟨_, hr₁⟩ := hRare 1 (q : ℝ) zero_lt_one hq₀
  have heq : -(1 - kappaOf ϰ) = e := by dsimp [e]; ring
  have hdis : (fun x => g 5 x ^ (q : ℝ)) =
      agreeᶜ.indicator (absMomentIntegrand (q : ℝ) (R.first step)) := by
    funext x
    by_cases hx : x ∈ agree <;>
      simp [g, f, F, hx, absMomentIntegrand, ENNReal.zero_rpow_of_pos hq₀]
  have hinteger : (fun x => g 4 x ^ (q : ℝ)) =
      integer.indicator (fun x => ENNReal.ofReal (T x ^ (-(q : ℝ)))) := by
    funext x
    change ENNReal.ofReal (integer.indicator (fun x => (T x)⁻¹) x) ^ (q : ℝ) = _
    by_cases hx : x ∈ integer
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hT₀ : 0 ≤ T x := NNReal.coe_nonneg _
      rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hT₀) hq₀.le,
        Real.inv_rpow hT₀, ← Real.rpow_neg hT₀]
    · simp only [indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq₀]
  have hb (i : Fin 9) : condLExp (R.G m) P (fun x => g i x ^ (q : ℝ)) ≤ᵐ[P]
      fun _ => ENNReal.ofReal B := by
    have hB₁ : Cr (1 - kappaOf ϰ) q ≤ B := by
      dsimp [B]
      linarith [le_max_right 0 (Cr (1 - kappaOf ϰ) q), Real.rpow_nonneg hK (q : ℝ),
        le_max_left 0 (Cr 1 q), le_max_left 0 (Ch q), le_max_left 0 (Cj q)]
    have hB₂ : Cr 1 q ≤ B := by
      dsimp [B]
      linarith [le_max_right 0 (Cr 1 q), Real.rpow_nonneg hK (q : ℝ),
        le_max_left 0 (Cr (1 - kappaOf ϰ) q), le_max_left 0 (Ch q), le_max_left 0 (Cj q)]
    have hB₃ : Ch q ≤ B := by
      dsimp [B]
      linarith [le_max_right 0 (Ch q), Real.rpow_nonneg hK (q : ℝ),
        le_max_left 0 (Cr (1 - kappaOf ϰ) q), le_max_left 0 (Cr 1 q), le_max_left 0 (Cj q)]
    have hB₄ : Cj q ≤ B := by
      dsimp [B]
      linarith [le_max_right 0 (Cj q), Real.rpow_nonneg hK (q : ℝ),
        le_max_left 0 (Cr (1 - kappaOf ϰ) q), le_max_left 0 (Cr 1 q), le_max_left 0 (Ch q)]
    fin_cases i
    · exact (hrₑ m).mono fun _ hx => hx.1.trans (ENNReal.ofReal_le_ofReal hB₁)
    · refine (hrₑ m).mono fun x hx => ?_
      change condLExp (R.G m) P (absMomentIntegrand (q : ℝ) (fun y => τ y ^ e - T y ^ e)) x ≤ _
      exact le_self_add.trans ((by simpa only [heq] using hx.2.1 : _ ≤ _).trans
        (ENNReal.ofReal_le_ofReal hB₁))
    · refine (hrₑ m).mono fun x hx => ?_
      change condLExp (R.G m) P (absMomentIntegrand (q : ℝ) (fun y => T y ^ e - T₂ y ^ e)) x ≤ _
      exact le_add_self.trans ((by simpa only [heq] using hx.2.1 : _ ≤ _).trans
        (ENNReal.ofReal_le_ofReal hB₁))
    · exact (hr₁ m).mono fun _ hx => le_add_self.trans (hx.2.1.trans (ENNReal.ofReal_le_ofReal hB₂))
    · change condLExp (R.G m) P (fun x => g 4 x ^ (q : ℝ)) ≤ᵐ[P] _
      rw [hinteger]
      exact (hrₑ m).mono fun _ hx => hx.2.2.1.trans (ENNReal.ofReal_le_ofReal hB₁)
    · change condLExp (R.G m) P (fun x => g 5 x ^ (q : ℝ)) ≤ᵐ[P] _
      rw [hdis]
      exact (hrₑ m).mono fun _ hx => hx.2.2.2.2.1.trans (ENNReal.ofReal_le_ofReal hB₁)
    · change condMoment P (R.G m) (q : ℝ) (fun x => max 0 (F x - M₁ x - T₂ x ^ e)) ≤ᵐ[P] _
      simp only [condMoment, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
      exact hHE.mono fun _ hx => hx.2.trans (ENNReal.ofReal_le_ofReal hB₃)
    · change condMoment P (R.G m) (q : ℝ) (fun x => max 0 (F₂ x - M₂ x - T x ^ e)) ≤ᵐ[P] _
      simp only [condMoment, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
      exact hJE.mono fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hB₄)
    · change condLExp (R.G m) P (fun _ => ENNReal.ofReal (K + K₁ + K₂) ^ (q : ℝ)) ≤ᵐ[P] _
      rw [condLExp_const hG P, ENNReal.ofReal_rpow_of_nonneg hK hq₀.le]
      have hBK : (K + K₁ + K₂) ^ (q : ℝ) ≤ B := by
        dsimp only [B]
        exact le_add_of_nonneg_left (by positivity)
      exact ae_of_all P fun _ => ENNReal.ofReal_le_ofReal hBK
  have hpower : ∀ᵐ x ∂P, ENNReal.ofReal (u x) ^ p ≤
      1 + (ENNReal.ofReal w * ∑ i, g i x) ^ (q : ℝ) := by
    filter_upwards [hpoint] with x hx
    rcases le_total (ENNReal.ofReal (u x)) 1 with h | h
    · exact ((ENNReal.rpow_le_rpow h (zero_le_one.trans hp)).trans_eq
        (ENNReal.one_rpow p)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpq).trans
        ((ENNReal.rpow_le_rpow hx hq₀.le).trans le_add_self)
  refine (condLExp_mono (mΩ := R.G m) hpower).trans
    ((condLExp_add_left (mΩ := R.G m) _ aemeasurable_const).le.trans ?_)
  rw [condLExp_const hG P 1]
  filter_upwards [main_cond_scale (c := ENNReal.ofReal w) hq₀.le ENNReal.ofReal_ne_top
    (main_cond_sum hq (by decide) g hg hb)]
    with x hx
  change _ ≤ ENNReal.ofReal (1 + w ^ (q : ℝ) * 9 ^ (q : ℝ) * B)
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity : 0 ≤ w ^ (q : ℝ) * 9 ^ (q : ℝ)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hw _), ← ENNReal.ofReal_rpow_of_nonneg hw hq₀.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 9) hq₀.le,
    ENNReal.ofReal_ofNat, mul_assoc]
  exact add_le_add_right hx _

omit [IsProbabilityMeasure P] in
private theorem main_at_of_moments
    (hr : RunData D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R) (ht : TermData D k P 𝓕 W R)
    {Cp : ℝ → ℝ} (hCp : ∀ p ≥ 1, 0 < Cp p)
    (hEx : ∀ (m : ℕ) (p : ℝ), 1 ≤ p →
      let j := m + 1
      condMoment P (R.G m) p (fun x => R.X k (j + 1) x - R.X k j x + k.Cchange * (R.T (j + 1) x)⁻¹)
        ≤ᵐ[P] fun _ => ENNReal.ofReal (Cp p))
    (hInit : ∀ p ≥ 1, condLExp (𝓕 0) P (fun x => R.XENN k 1 x ^ p) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Cp p) * (R.XENN k 0 x ^ (4 * p) + ENNReal.ofReal L₀ ^ (4 * p))) :
    MainAt k R P L₀ 0 Cp := by
  -- The energy increment gives a stopped-measurable witness. The drift and
  -- centered estimates bound its one-sided excess before conditioning.
  let Y (l : ℕ) (x : Ω) := R.X k l x - R.X k (l - 1) x + 3 * k.Cchange * (R.T l x)⁻¹
  refine ⟨le_rfl, hCp, Y, ?_, ?_, ?_, hInit⟩
  · intro j _
    simp only [Y, Nat.add_sub_cancel]
    have hX₁ := (ht.1 (j + 1)).2.ennreal_toReal
    have hX₀ := (ht.1 j).2.ennreal_toReal.mono (R.G.mono (Nat.le_succ j)) le_rfl
    have hT := (hr.2.2.2.1 j).2.1.coe_nnreal_real.mono (R.G.mono (Nat.le_succ j)) le_rfl
    exact (hX₁.sub hX₀).add (measurable_const.mul hT.inv)
  · intro m
    exact ae_of_all P fun x => by
      change R.X k (m + 1 + 1) x ≤ R.X k (m + 1) x -
        3 * k.Cchange * (R.T (m + 1 + 1) x)⁻¹ + Y (m + 1 + 1) x + 0
      simp only [Y, Nat.add_sub_cancel]
      ring_nf
      exact le_rfl
  · intro m p hp
    have he (x : Ω) : Y (m + 1 + 1) x - 2 * k.Cchange * (R.T (m + 1 + 1) x)⁻¹ =
        R.X k (m + 1 + 1) x - R.X k (m + 1) x + k.Cchange * (R.T (m + 1 + 1) x)⁻¹ := by
      simp only [Y, Nat.add_sub_cancel]
      ring
    simpa only [condMoment, he] using hEx m p hp

end RunMoments

private theorem main_stopped_preparation
    {Ω : Type uLaw} {G : MeasurableSpace Ω}
    {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {χ ρ : ℝ → ℝ} {C₀ Krough : ℝ}
    {E : Set (Input S ϰ a ε δ γ₀)} (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    {b : Ω → RestartState S ϰ a ε δ γ₀} (hb : Measurable[G] b) :
    @MeasurablePreparation _ _ _ _ _ _ _ _ _ Ω G S (D.base.plan ∘ b) (D.base.continuation ∘ b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hOrd.1
  exact ⟨fun φ => ⟨(h₁ φ).1.comp hb, (h₁ φ).2.comp hb⟩,
    fun F h => (h₂ F h).comp (hb.prodMap measurable_id),
    h₃.comp (hb.prodMap measurable_id), h₄.comp (hb.prodMap measurable_id),
    h₅.comp (hb.prodMap measurable_id),
    fun L h => (h₆ L h).comp (hb.prodMap measurable_id),
    h₇.comp (hb.prodMap measurable_id)⟩

private theorem main_initial_inverse_uniform (S : YMHSetting n 𝔤 V) {ϰ c : ℝ} {χ : ℝ → ℝ}
    (hc : 0 < c) (hℓ : 0 < lambda1Of ϰ) :
    ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ p ≥ 1, ∀ {a ε δ γ₀ : ℝ} {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
        {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
        {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀},
        RunData D k χ ρ P 𝓕 W b₀ R →
        LifetimeAtConclusion χ ρ c P W (R.t 0) (R.stop 0) (R.state 0)
          (D.base.plan ∘ R.state 0) (D.base.continuation ∘ R.state 0) →
        condLExp (R.G 0) P (fun x => ENNReal.ofReal (R.τ D W 1 x ^ (-(4 * p)))) ≤ᵐ[P]
          fun x => ENNReal.ofReal (R.T 1 x ^ (-(4 * p)) + K p) := by
  let ℓ := lambda1Of ϰ
  let q (p : ℝ) := 4 * max 1 p
  let K (p : ℝ) := q p / (ℓ * c ^ (1 + q p / ℓ)) * Real.Gamma (q p / ℓ)
  have hq (p : ℝ) : 0 < q p := by dsimp [q]; positivity
  refine ⟨K, fun p => ?_, ?_⟩
  · dsimp only [K]
    exact mul_nonneg (div_nonneg (hq p).le (by positivity))
      (Real.Gamma_pos_of_pos (div_pos (hq p) hℓ)).le
  intro p hp a ε δ γ₀ ρ Ω mΩ P hProb 𝓕 D k R W b₀ hRun hLife
  let T := R.TNN 1
  let τ := R.τNN D W 1
  have hT : Measurable[R.G 0] T := (hRun.2.2.2.1 0).2.1
  have hτ : Measurable[mΩ] τ := ((hRun.2.2.2.1 0).2.2.2.1).mono (R.G.le 1) le_rfl
  have hPos : ∀ᵐ x ∂P, 0 < τ x ∧ τ x ≤ T x :=
    (hRun.2.2.2.2 0).mono fun _ hx => ⟨hx.1, hx.2.1⟩
  have hTail (v : Ω → ℝ) (hv : Measurable[R.G 0, borel ℝ] v)
      (hTv : ∀ᵐ x ∂P, (T x : ℝ)⁻¹ ≤ v x) :
      condLExp (R.G 0) P ({x | τ x < Real.toNNReal (v x)⁻¹}.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (v x) ^ ℓ)) := by
    refine (condLExp_congr_ae (mΩ := R.G 0) ?_).le.trans (hLife.2.2.2.2 v hv hTv)
    filter_upwards [hRun.2.2.2.2 0] with x hx
    simp only [τ, indicator_apply, mem_ofPred_eq, hx.2.2.1, Function.comp_apply, Pi.one_apply]
    rfl
  have h := inverseMoment_layerCake_internal P (R.G 0) T τ c ℓ (R.G.le 0) hT hτ hc hℓ
    hPos hTail (4 * p) (by linarith : 1 ≤ 4 * p)
  simpa only [K, q, max_eq_right hp, ModifiedRun.τ, ModifiedRun.T, τ, T] using h

/-- Internal (#98; TeX L14315–14331, L14886–14953). Assemble the energy recursion on the
common parameter range given the near-Yang–Mills mean and the second-group fluctuation. -/
theorem mainIterationGoal_of_nearYM_second (S : YMHSetting n 𝔤 V)
    (hI : nearYMExpectationGoal.{uLaw, _, _} S) (hJ : secondFluctuationGoal.{uLaw, _, _} S) :
    mainIterationGoal.{uLaw, _, _} S := by
  classical
  have hTransfer := transferExpansionGoal_internal_thm.{uLaw, _, _} S
  have hExpansion := modifiedExpansionGoal_internal_thm.{uLaw, _, _} S
  have hRare := rareErrorsGoal_internal_thm.{uLaw, _, _} S
  have hMean := firstMeanGoal_internal_thm.{uLaw, _, _} S
  have hH := firstFluctuationGoal_internal_thm.{uLaw, _, _} S
  unfold transferExpansionGoal at hTransfer
  unfold modifiedExpansionGoal at hExpansion
  unfold rareErrorsGoal at hRare
  unfold firstMeanGoal at hMean
  unfold firstFluctuationGoal at hH
  unfold nearYMExpectationGoal at hI
  unfold secondFluctuationGoal at hJ
  have hRows := rareErrors_forModifiedRuns_prod hTransfer
    (rareErrors_forModifiedRuns_prod hExpansion
      (rareErrors_forModifiedRuns_prod hRare (rareErrors_forModifiedRuns_prod hMean
        (rareErrors_forModifiedRuns_prod hH (rareErrors_forModifiedRuns_prod hI hJ)))))
  intro χ hχ
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  filter_upwards [hRows χ hχ, hTail] with C₀ hRows hTail
  filter_upwards [hRows, inverseCap_internal S, Proofs.eventually_iterationParameterBounds_internal]
    with γ₀ hRows hInverse hParams
  filter_upwards [hRows, hInverse, hParams] with γ₁ hRows hInverse hParams
  filter_upwards [hRows, hInverse, hParams] with a hRows hInverse hParams
  have hSmallBase := Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)
  filter_upwards [hRows, hInverse, hParams, hTail, hSmallBase]
    with ϰ hRows hInverse hParams hTail hϰ
  have hκ := hParams.kappa_pos
  have hκ₁ : kappaOf ϰ < 1 := hParams.kappa_lt_half.trans (by norm_num)
  have hγ : 0 ≤ γ₁ := by linarith [hParams.gammaOne_gt]
  have hℓ : 0 < lambda1Of ϰ := pow_pos hϰ.1 _
  have hexp : -1 + kappaOf ϰ ≤ -1 / 2 - 3 * kappaOf ϰ / 2 - 3 * lambda1Of ϰ := by
    have hκϰ : kappaOf ϰ ≤ ϰ := by
      unfold kappaOf
      exact pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide)
    have hℓϰ : lambda1Of ϰ ≤ 1 / 100 := by
      unfold lambda1Of
      exact (pow_le_pow_left₀ hϰ.1.le hϰ.2.le 2).trans (by norm_num)
    linarith [hϰ.2]
  obtain ⟨T₀, hT₀, c, hc, hTail⟩ := hTail
  obtain ⟨Kinv, hKinv, hInvMoment⟩ := main_initial_inverse_uniform.{uLaw, _, _} S (χ := χ) hc hℓ
  obtain ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, hRows⟩ := hRows
  refine ⟨c₄max, cᵣmax, hc₄max, hcᵣmax, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨Kmin, hKmin, hRows⟩ := hRows c₄ hc₄ cᵣ hcᵣ Krough hKrough
  refine ⟨Kmin, hKmin, fun Kmid hKmid => ?_⟩
  obtain ⟨e, he, hRows⟩ := hRows Kmid hKmid
  refine ⟨min e T₀, ⟨lt_min he.1 hT₀.1, (min_le_left _ _).trans he.2⟩, ?_⟩
  intro ε hε
  have hεe : ε ∈ Ioc 0 e := Ioc_subset_Ioc_right (min_le_left _ _) hε
  have hεT : ε ∈ Ioc 0 T₀ := Ioc_subset_Ioc_right (min_le_right _ _) hε
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hεe
  obtain ⟨dInv, hdInv, hCap⟩ := hInverse ε ⟨hε.1, hεe.2.trans he.2⟩
  refine ⟨Cmin, hCmin, fun Cchange hChange => ?_⟩
  have hCchange := hCmin.trans_le hChange
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  obtain ⟨dRows, hdRows, ⟨Ct, Ce, Cr, _, Ch, ⟨b, η, C⟩, Cj⟩, hRows⟩ := hRows Cchange hChange
  let d := min dInv dRows
  let A := max 0 Ce + max 0 Ct
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨Ksmall, hKsmall, hSmall⟩ := main_absorb hκ hκ₁.le (A := 1) zero_le_one
    (show 0 < Cchange / 2 by positivity)
  simp only [one_mul] at hSmall
  have hDrift (δ : ℝ) (hv : 0 < δ ∧ 0 < b ∧ 0 ≤ η ∧ 0 ≤ C δ) :=
    main_drift hκ hκ₁.le hA hCchange hv.2.1 hv.2.2.1 hv.2.2.2 (lt_min hv.1 hε.1)
  let K (δ : ℝ) := if hv : 0 < δ ∧ 0 < b ∧ 0 ≤ η ∧ 0 ≤ C δ then (hDrift δ hv).choose else 0
  let Cex (δ p : ℝ) : ℝ :=
    let q := ⌈p⌉₊
    let w := 1 + A + 5 * Cchange
    let B := max 0 (Cr δ (1 - kappaOf ϰ) q) + max 0 (Cr δ 1 q) + max 0 (Ch δ q) +
      max 0 (Cj δ q) + (K δ + Ksmall + Ksmall) ^ (q : ℝ)
    1 + w ^ (q : ℝ) * 9 ^ (q : ℝ) * B
  let Cinit (δ p : ℝ) : ℝ := 2 ^ (p - 1) *
    (1 + A ^ p * ((2 / ε + δ⁻¹ + ε⁻¹ + 2) ^ (4 * p) + Kinv p))
  refine ⟨d, lt_min hdInv hdRows, ⟨fun _ => 0, fun δ p => max (Cex δ p) (Cinit δ p)⟩, ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  obtain ⟨⟨hCt, hTransfer⟩, ⟨hCe, hExpansion⟩, hRare, hMean, hH, hI, hJ⟩ :=
    hRows ρ hρ δ (Ioc_subset_Ioc_right (min_le_right _ _) hδ) D E hOrd P 𝓕 W hW hNull
      L₀ hL₀ z hz hAz hHz R hRun
  have hv : 0 < δ ∧ 0 < b ∧ 0 ≤ η ∧ 0 ≤ C δ := ⟨hδ.1, hI.1, hI.2.1.le, hI.2.2.1⟩
  have hK : 0 ≤ K δ := by simpa only [K, dite_eq_left hv] using (hDrift δ hv).choose_spec.1
  obtain ⟨_, hKd⟩ := (hDrift δ hv).choose_spec
  have hAeq : Ce + Ct = A := by simp [A, max_eq_right hCe.le, max_eq_right hCt.le]
  have hInitial := main_endpoint_initial hOrd hRun.1 hγ hc₄.1.le hcᵣ.1.le hCt.le hCe.le
    hTransfer hExpansion
  have hEndpoint := main_endpoint_step hOrd hRun.1 hγ hCt.le hexp hTransfer hExpansion
  simp only [hAeq] at hInitial hEndpoint
  refine main_at_of_moments hRun.1 hRun.2.2 ?_ ?_ ?_
  · intro p _
    apply lt_of_lt_of_le _ (le_max_left (Cex δ p) (Cinit δ p))
    dsimp only [Cex]
    positivity
  · intro m p hp
    have hEx := main_excess_moment hRun hc₄.1.le hcᵣ.1.le hCchange hκ₁ hA
      (add_nonneg (add_nonneg hK hKsmall) hKsmall)
      (by simpa only [K, dite_eq_left hv] using @hKd) hSmall hSmall hEndpoint hRare hMean hH hI
      hJ m p hp
    exact hEx.trans (ae_of_all P fun _ =>
      ENNReal.ofReal_le_ofReal (le_max_left (Cex δ p) (Cinit δ p)))
  · intro p hp
    have hMeas := (hRun.1.2.2.2.1 0).1
    have hPrepared x := (hOrd.2.2.2.1 (R.state 0 x)).1
    have hLife : LifetimeAtConclusion χ ρ c P W (R.t 0) (R.stop 0) (R.state 0)
        (D.base.plan ∘ R.state 0) (D.base.continuation ∘ R.state 0) :=
      hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t 0) (R.stop 0)
      (clock_ne_top hRun.1 0) (R.state 0) hMeas
      (fun x => ordinaryRestart_preparedCap_range_internal hεT (R.state 0 x) (hPrepared x).1)
      (D.base.plan ∘ R.state 0) (D.base.continuation ∘ R.state 0) hPrepared
      (main_stopped_preparation hOrd hMeas)
    have hInv := hInvMoment p hp hRun.1 hLife
    have hInit := main_initial_moment hε.1 hδ.1 hL₀ hγ hRun hp hA (hKinv p)
      (hCap δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ)) hInitial hInv
    exact hInit.trans (ae_of_all P fun _ => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_max_right (Cex δ p) (Cinit δ p))) _)

/-- Internal (#98; K). The main recursion and first-step estimate follow from the
near-Yang–Mills expectation and second-group fluctuation bounds. -/
theorem mainIterationGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    mainIterationGoal.{uLaw, _, _} S :=
  mainIterationGoal_of_nearYM_second S (nearYMExpectationGoal_internal_thm S)
    (secondFluctuationGoal_internal_thm S)

end YangMillsGlobal.Modified
