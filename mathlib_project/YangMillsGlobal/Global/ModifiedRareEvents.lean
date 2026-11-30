/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.MeasureTheory.Function.Floor
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.ModifiedAdjacentBasic
import YangMillsGlobal.Global.ModifiedCompletedMoments
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Global.OrdinaryRestartContinuation
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Rare events of the modified iteration -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified

open Proofs

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
  {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

local notation "Conn" => OneFormVal 𝔤

/-! ## Shortening and agreement -/

private theorem rare_stateLevel_measurable :
    Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)

omit [IsProbabilityMeasure P] in
private theorem rare_whole_measurable
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    MeasurableSet[R.G (m + 1)] (R.whole D W (m + 1)) :=
  measurableSet_eq_fun (hRun.2.2.2.1 m).2.2.2.1
    ((hRun.2.2.2.1 m).2.1.mono (R.G.mono (Nat.le_succ m)) le_rfl)

omit [IsProbabilityMeasure P] in
private theorem rare_agree_measurable
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    MeasurableSet[mΩ] (R.agree D k W (m + 1)) := by
  obtain ⟨_, hH, _, _, hL, hT, _, _, _, _⟩ := hRun.2.1 m
  exact ((R.G.le _ _ (rare_whole_measurable hRun.1 m)).inter
    (measurableSet_eq_fun ((rare_stateLevel_measurable.comp (hRun.1.2.2.2.1 (m + 1)).1).mono
      (R.G.le _) le_rfl) (hL.mono hH le_rfl))).inter
    (measurableSet_eq_fun ((hRun.1.2.2.2.1 (m + 1)).2.2.2.1.mono (R.G.le _) le_rfl)
      (hT.mono hH le_rfl))

private theorem rare_energyLevel_spec (E : ℝ≥0∞) (hE : E ≠ ⊤) (L : ℕ) :
    (1 ≤ L ∧ E ^ (1 / 10 : ℝ) ≤ (L : ℝ≥0∞)) ↔
      max 1 ⌈E.toReal ^ (1 / 10 : ℝ)⌉₊ ≤ L := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE)
    (ENNReal.natCast_ne_top L), ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
    max_le_iff, Nat.ceil_le]

omit [IsProbabilityMeasure P] in
private theorem rare_forecastLevel_le
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (hγ : 0 ≤ k.γ₁) (m : ℕ) :
    ∀ᵐ x ∂P, x ∈ R.whole D W (m + 1) →
      R.forecastLevel D k W (m + 1) x ≤ (R.state (m + 1) x).val.2 := by
  filter_upwards [hRun.1.2.2.2.2 m, (hRun.2.1 m).2.2.2.2.2.2.2.2.2,
    actualEnergy_lt_top R P k hγ (m + 1)] with x hx he hE hFull
  obtain ⟨_, _, _, _, _, _, _, _, hNext, _, hIndex, _⟩ := hx
  rw [← hNext] at hIndex
  obtain ⟨hA, hH⟩ := he hFull
  rw [ModifiedRun.forecastLevel, ← hA, ← hH, forecastIndex]
  exact (rare_energyLevel_spec _ hE.ne _).mp
    ⟨(R.state (m + 1) x).property.1, hIndex.1.2⟩

omit [IsProbabilityMeasure P] in
private theorem rare_agree_compl
    (m : ℕ) (x : Ω)
    (hLe : x ∈ R.whole D W (m + 1) →
      R.forecastLevel D k W (m + 1) x ≤ (R.state (m + 1) x).val.2)
    (hx : x ∈ (R.agree D k W (m + 1))ᶜ) :
    x ∈ (R.whole D W (m + 1))ᶜ ∪ (R.whole D W (m + 1) ∩ R.excess D k W (m + 1)) ∪
      (R.whole D W (m + 1) ∩ {x | (R.state (m + 1) x).val.2 = R.forecastLevel D k W (m + 1) x} ∩
        {x | R.τNN D W (m + 2) x ≠ R.T₂NN D k W (m + 1) x}) := by
  by_cases hA : x ∈ R.whole D W (m + 1)
  · rcases (hLe hA).lt_or_eq with hi | hi
    · exact Or.inl (Or.inr ⟨hA, hi⟩)
    · exact Or.inr ⟨⟨hA, hi.symm⟩, fun ht => hx ⟨⟨hA, hi.symm⟩, ht⟩⟩
  · exact Or.inl (Or.inl hA)

omit [IsProbabilityMeasure P] in
private theorem rare_shortening
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {c : ℝ} (m : ℕ)
    (hLife : LifetimeAtConclusion χ ρ c P W (R.t m) (R.stop m) (R.state m)
      (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m)) :
    condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * R.T (m + 1) x ^ (-lambda1Of ϰ))) := by
  have h := hLife.2.2.2.2 (fun x => (R.T (m + 1) x)⁻¹)
    (hRun.2.2.2.1 m).2.1.coe_nnreal_real.inv (ae_of_all _ fun _ => le_rfl)
  let J := {x | ordinaryLifetime S ϰ (R.TNN (m + 1) x) χ ρ (D.base.plan (R.state m x))
    (D.base.continuation (R.state m x)) (shiftNoise W (R.t m) x) <
      Real.toNNReal ((R.T (m + 1) x)⁻¹)⁻¹}
  have heq : (R.whole D W (m + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞) =ᵐ[P] J.indicator 1 := by
    filter_upwards [hRun.2.2.2.2 m] with x hx
    have hT : Real.toNNReal ((R.T (m + 1) x)⁻¹)⁻¹ = R.TNN (m + 1) x := by
      rw [inv_inv]
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ (NNReal.coe_nonneg _)
    have he : x ∈ (R.whole D W (m + 1))ᶜ ↔ R.τNN D W (m + 1) x < R.TNN (m + 1) x :=
      hx.2.1.lt_iff_ne.symm
    have he' : x ∈ J ↔ R.τNN D W (m + 1) x < R.TNN (m + 1) x := by
      change ordinaryLifetime S ϰ (R.TNN (m + 1) x) χ ρ (D.base.plan (R.state m x))
        (D.base.continuation (R.state m x)) (shiftNoise W (R.t m) x) < _ ↔ _
      have hτ : R.τNN D W (m + 1) x = ordinaryLifetime S ϰ (R.TNN (m + 1) x)
        χ ρ (D.base.plan (R.state m x)) (D.base.continuation (R.state m x))
        (shiftNoise W (R.t m) x) := hx.2.2.1
      rw [hT, hτ]
    by_cases hx : x ∈ J
    · rw [indicator_of_mem hx, indicator_of_mem (he.mpr (he'.mp hx))]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (he'.mpr (he.mp h)))]
  refine (condLExp_congr_ae (mΩ := R.G m) heq).le.trans ?_
  change condLExp (R.G m) P (J.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
    (fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * (R.T (m + 1) x)⁻¹ ^ lambda1Of ϰ))) at h
  filter_upwards [h] with x hx
  have hT : 0 ≤ R.T (m + 1) x := NNReal.coe_nonneg _
  simpa only [Real.inv_rpow hT, ← Real.rpow_neg hT] using hx

private theorem rare_tower_bound {G H : MeasurableSpace Ω} (hGH : G ≤ H) (hH : H ≤ mΩ)
    {F f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {C : ℝ}
    (h : condLExp H P F ≤ᵐ[P] fun x => ENNReal.ofReal C * f x) :
    condLExp G P F ≤ᵐ[P] fun x => ENNReal.ofReal C * condLExp G P f x :=
  (condLExp_condLExp_of_le hGH hH F).symm.le.trans
    ((condLExp_mono h).trans (condLExp_mul_of_measurable_left (hGH.trans hH)
      measurable_const hf).le)

private theorem rare_next_shortening
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) {c : ℝ}
    (hc : 0 < c) (hLambda : 0 ≤ lambda1Of ϰ)
    (hShort : condLExp (R.G (m + 1)) P ((R.whole D W (m + 2))ᶜ.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (c⁻¹ * Real.exp (-c * R.T (m + 2) x ^ (-lambda1Of ϰ)))) :
    let j := m + 1
    let N := R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
      {x | R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x}
    let f := fun x => ENNReal.ofReal (Real.exp (-c * R.Xstar D k W j x ^ (lambda1Of ϰ / 10)))
    condLExp (R.G m) P (N.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal c⁻¹ * condLExp (R.G m) P f x := by
  intro j N f
  let A := R.whole D W j
  -- On completion the actual energy gives a stopped-measurable version of the level test.
  let M := A ∩ {x | (R.state j x).val.2 = max 1 ⌈R.X k j x ^ (1 / 10 : ℝ)⌉₊}
  let I := (R.whole D W (j + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞)
  have hM : MeasurableSet[R.G j] M := by
    have hWhole := rare_whole_measurable hRun.1 m
    have hX : Measurable[R.G j, borel ℝ] (R.X k j) := (hRun.2.2.1 j).2.ennreal_toReal
    have hLevel := rare_stateLevel_measurable.comp (hRun.1.2.2.2.1 j).1
    let : MeasurableSpace Ω := R.G j
    exact hWhole.inter (measurableSet_eq_fun hLevel
      (measurable_const.max ((hX.pow_const (1 / 10 : ℝ)).nat_ceil)))
  have hI : AEMeasurable I P := (measurable_const.indicator
    (R.G.le (j + 1) _ (rare_whole_measurable hRun.1 j).compl)).aemeasurable
  have hM_eq : ∀ᵐ x ∂P, x ∈ A → R.X k j x = R.Xstar D k W j x :=
    ((hRun.2.1 m).2.2.2.2.2.2.2.2.2).mono fun x h hx => by
      rw [ModifiedRun.X, ModifiedRun.Xstar, ModifiedRun.XENN, ModifiedRun.XstarENN,
        (h hx).1, (h hx).2]
  have hOn : ∀ᵐ x ∂P, x ∈ A →
      ((R.state j x).val.2 = R.forecastLevel D k W j x ↔ x ∈ M) := by
    filter_upwards [hM_eq] with x he hx
    simp only [M, mem_inter_iff, mem_ofPred_eq, hx, true_and, he hx]
    rfl
  have hMask : N.indicator (1 : Ω → ℝ≥0∞) =ᵐ[P] fun x => M.indicator 1 x * I x := by
    filter_upwards [hOn, nextCap_eq_forecast hRun.2.1 m] with x he ht
    by_cases hx : x ∈ A
    · by_cases hL : (R.state j x).val.2 = R.forecastLevel D k W j x
      · have hMem : x ∈ N ↔ x ∈ (R.whole D W (j + 1))ᶜ := by
          change (x ∈ A ∧ (R.state j x).val.2 = R.forecastLevel D k W j x) ∧
            R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x ↔
            R.τNN D W (j + 1) x ≠ R.TNN (j + 1) x
          have hCap : R.TNN (j + 1) x = R.T₂NN D k W j x := ht hx hL
          rw [hCap]
          simp only [hx, hL, and_self, true_and]
        rw [indicator_of_mem ((he hx).mp hL), Pi.one_apply, one_mul]
        by_cases hN : x ∈ N
        · rw [indicator_of_mem hN, show I x = 1 from indicator_of_mem (hMem.mp hN) _]
          rfl
        · rw [indicator_of_notMem hN, show I x = 0 from indicator_of_notMem
            (fun h => hN (hMem.mpr h)) _]
      · have hN : x ∉ N := fun h => hL h.1.2
        have hM' : x ∉ M := fun h => hL ((he hx).mpr h)
        simp only [indicator_of_notMem hN, indicator_of_notMem hM', zero_mul]
    · have hN : x ∉ N := fun h => hx h.1.1
      have hM' : x ∉ M := fun h => hx h.1
      simp only [indicator_of_notMem hN, indicator_of_notMem hM', zero_mul]
  have hF : AEMeasurable f P :=
    ((hRun.2.1 m).2.2.2.2.2.2.1.mono (hRun.2.1 m).2.1 le_rfl).ennreal_toReal
      |>.pow_const _ |>.const_mul _ |>.exp |>.ennreal_ofReal |>.aemeasurable
  refine rare_tower_bound (R.G.mono (Nat.le_succ m)) (R.G.le j) hF ?_
  refine (condLExp_congr_ae (mΩ := R.G j) hMask).le.trans
    ((condLExp_mul_of_measurable_left (R.G.le j)
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hM) hI).le.trans ?_)
  filter_upwards [hShort, hOn, hRun.1.2.2.2.2 j] with x hTail hOn hStep
  by_cases hx : x ∈ M
  · have hA : x ∈ A := hx.1
    have hL := (hOn hA).mpr hx
    have hT : 0 < R.T (j + 1) x := NNReal.coe_pos.mpr (hStep.1.trans_le hStep.2.1)
    have hLpos : 0 < ((R.state j x).val.2 : ℝ) :=
      Nat.cast_pos.mpr (R.state j x).property.1
    have hInv := (le_inv_comm₀ hT hLpos).mp
      (forecast_stateCap_le_inv_index_internal S (R.state j x))
    have hRoot : R.Xstar D k W j x ^ (1 / 10 : ℝ) ≤ ((R.state j x).val.2 : ℝ) := by
      rw [hL, ModifiedRun.forecastLevel, forecastIndex]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (1 : ℕ) _)
    have hX : 0 ≤ R.Xstar D k W j x := ENNReal.toReal_nonneg
    have hPow : R.Xstar D k W j x ^ (lambda1Of ϰ / 10) ≤ R.T (j + 1) x ^ (-lambda1Of ϰ) := by
      rw [Real.rpow_neg hT.le, ← Real.inv_rpow hT.le,
        show lambda1Of ϰ / 10 = (1 / 10 : ℝ) * lambda1Of ϰ by ring,
        Real.rpow_mul hX]
      exact Real.rpow_le_rpow (by positivity) (hRoot.trans hInv) hLambda
    change M.indicator (1 : Ω → ℝ≥0∞) x * condLExp (R.G j) P I x ≤ ENNReal.ofReal c⁻¹ * f x
    dsimp only [f]
    rw [indicator_of_mem hx, Pi.one_apply, one_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hPow (neg_nonpos.mpr hc.le))
    exact hTail.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp (by positivity)))
  · change M.indicator (1 : Ω → ℝ≥0∞) x * condLExp (R.G j) P I x ≤ ENNReal.ofReal c⁻¹ * f x
    simp only [indicator_of_notMem hx, zero_mul, zero_le]

/-! ## Level excess -/

-- Integer orders permit one full-measure set before choosing an order from the threshold.
private theorem rare_conditional_gaussian {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {B : Set Ω} (hB : MeasurableSet[mΩ] B) {r : Ω → ℝ} (hr : Measurable[H, borel ℝ] r)
    (hr₀ : ∀ x, 0 ≤ r x) {M : ℝ} (hM : 0 < M) {F : ℕ → Ω → ℝ≥0∞}
    (hDom : ∀ p : ℕ, 2 ≤ p → ∀ᵐ x ∂P, x ∈ B →
      ENNReal.ofReal (r x ^ (p : ℝ)) ≤ F p x)
    (hBound : ∀ p : ℕ, 2 ≤ p → condLExp H P (F p) ≤ᵐ[P]
      fun _ => ENNReal.ofReal ((M * Real.sqrt p) ^ (p : ℝ))) :
    condLExp H P (B.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (Real.exp (2 - (r x / (Real.exp 1 * M)) ^ 2)) := by
  let I := B.indicator (1 : Ω → ℝ≥0∞)
  have hI : AEMeasurable I P := (measurable_const.indicator hB).aemeasurable
  have hOne : condLExp H P I ≤ᵐ[P] fun _ => 1 :=
    (condLExp_mono (ae_of_all _ (indicator_le_self' (fun _ _ => zero_le)))).trans
      (ae_of_all _ fun x => congrFun (condLExp_one hH P) x |>.le)
  have hP : ∀ᵐ x ∂P, ∀ p : ℕ, 2 ≤ p →
      ENNReal.ofReal (r x ^ (p : ℝ)) * condLExp H P I x ≤
        ENNReal.ofReal ((M * Real.sqrt p) ^ (p : ℝ)) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : 2 ≤ p
    · have hDom' : (fun x => ENNReal.ofReal (r x ^ (p : ℝ)) * I x) ≤ᵐ[P] F p := by
        filter_upwards [hDom p hp] with x hx
        by_cases h : x ∈ B
        · simpa only [I, indicator_of_mem h, Pi.one_apply, mul_one] using hx h
        · simp only [I, indicator_of_notMem h, mul_zero, zero_le]
      have hPull := condLExp_mul_of_measurable_left hH
        ((hr.pow_const (p : ℝ)).ennreal_ofReal) hI
      exact (hPull.symm.le.trans ((condLExp_mono hDom').trans (hBound p hp))).mono
        fun _ hx _ => hx
    · exact ae_of_all _ fun _ h => (hp h).elim
  filter_upwards [hP, hOne] with x hP hOne
  let d := Real.exp 1 * M
  let q := (r x / d) ^ 2
  let p := ⌊q⌋₊
  have hd : 0 < d := mul_pos (Real.exp_pos _) hM
  have hq : 0 ≤ q := sq_nonneg _
  have hpq : (p : ℝ) ≤ q := Nat.floor_le hq
  have hqp : q < (p : ℝ) + 1 := Nat.lt_floor_add_one q
  change condLExp H P I x ≤ ENNReal.ofReal (Real.exp (2 - q))
  by_cases hp : 2 ≤ p
  · have hpR : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
    have hrx : 0 < r x := by
      by_contra! h
      have he := le_antisymm h (hr₀ x)
      simp [q, he] at hpq
      linarith
    have hpow : 0 < r x ^ (p : ℝ) := Real.rpow_pos_of_pos hrx _
    have hRatio : M * Real.sqrt p / r x ≤ Real.exp (-1) := by
      have hs := Real.sqrt_le_sqrt hpq
      rw [show Real.sqrt q = r x / d from Real.sqrt_sq (div_nonneg hrx.le hd.le)] at hs
      calc
        _ ≤ M * (r x / d) / r x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hM.le) hrx.le
        _ = _ := by
          rw [Real.exp_neg]
          dsimp only [d]
          field_simp [hrx.ne', hM.ne', (Real.exp_pos 1).ne']
    calc
      _ ≤ ENNReal.ofReal ((M * Real.sqrt p) ^ (p : ℝ)) / ENNReal.ofReal (r x ^ (p : ℝ)) :=
        (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hpow).ne')
          (.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hP p hp)
      _ ≤ ENNReal.ofReal (Real.exp (-(p : ℝ))) := by
        rw [← ENNReal.ofReal_div_of_pos hpow, ← Real.div_rpow (by positivity) hrx.le,
          ← neg_one_mul (p : ℝ), Real.exp_mul]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hRatio (by positivity))
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · have hpR : (p : ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    calc
      _ ≤ 1 := hOne
      _ = ENNReal.ofReal (Real.exp 0) := by rw [Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

private theorem rare_contNegHolder_sub_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : α < 0) {I : Set ℝ}
    {U V : ℝ → TestDual E} (hU : IsContNegHolderOn α I U) (hV : IsContNegHolderOn α I V) :
    IsContNegHolderOn α I (U - V) := by
  have hsub {ι : Type} {l : Filter ι} {u v : ι → TestDual E}
      (hu : ∀ᶠ i in l, IsDistribution (u i)) (hv : ∀ᶠ i in l, IsDistribution (v i))
      (h₁ : Tendsto (fun i => negHolderNorm α (u i)) l (𝓝 0))
      (h₂ : Tendsto (fun i => negHolderNorm α (v i)) l (𝓝 0)) :
      Tendsto (fun i => negHolderNorm α (u i - v i)) l (𝓝 0) := by
    have hSum := h₁.add h₂
    rw [zero_add] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hu, hv] with i hui hvi
    rw [sub_eq_add_neg]
    exact (negHolderNorm_add_le_of_isDistribution hα hui hvi.neg).trans_eq
      (by rw [negHolderNorm_neg])
  have hint {f : Torus2 → E} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) : Integrable f :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
  constructor
  · intro t ht
    obtain ⟨hu, f, a, ha, hA⟩ := hU.1 t ht
    obtain ⟨hv, g, b, hb, hB⟩ := hV.1 t ht
    have hfa n := hint (ha n).1
    have hgb n := hint (hb n).1
    refine ⟨hu.sub hv, f - g, a - b, fun n =>
      ⟨(ha n).1.sub (hb n).1, (ha n).2.sub (hb n).2 (hfa n) (hgb n)⟩, ?_⟩
    have h := hsub (.of_forall fun n => hu.sub ((ha n).2.isDistribution (hfa n)))
      (.of_forall fun n => hv.sub ((hb n).2.isDistribution (hgb n))) hA hB
    convert h using 1
    funext n
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U t) (V t) (a n) (b n))
  · intro t ht
    have hDU : ∀ᶠ s in 𝓝[I] t, IsDistribution (U s - U t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hU.1 s hs).1.sub (hU.1 t ht).1
    have hDV : ∀ᶠ s in 𝓝[I] t, IsDistribution (V s - V t) :=
      eventually_mem_nhdsWithin.mono fun s hs => (hV.1 s hs).1.sub (hV.1 t ht).1
    have h := hsub hDU hDV (hU.2 t ht) (hV.2 t ht)
    convert h using 1
    funext s
    exact congrArg (negHolderNorm α) (sub_sub_sub_comm (U s) (V s) (U t) (V t))

/-- Internal (#98; J12). Curvature propagations subtract on a smooth background. -/
private theorem rare_curvPropagation_sub_internal (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) {B : ℝ → Torus2 → Conn}
    (hB : ∀ t ∈ Ioc 0 T, ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj))
    {u₀ v₀ : TestDual Conn} {u v : ℝ → Torus2 → Conn}
    (hu : IsCovHeatPropagationCurv S S.bracket κ T B u₀ u)
    (hv : IsCovHeatPropagationCurv S S.bracket κ T B v₀ v) :
    IsCovHeatPropagationCurv S S.bracket κ T B (u₀ - v₀) (u - v) := by
  obtain ⟨hu, ⟨U, hU, hU₀, hRepU⟩, C, hC⟩ := hu
  obtain ⟨hv, ⟨V, hV, hV₀, hRepV⟩, D, hD⟩ := hv
  refine ⟨⟨hu.1.sub hv.1, fun t ht x => ?_⟩,
    ⟨U - V, rare_contNegHolder_sub_internal (neg_lt_zero.mpr hκ) hU hV,
      by simp only [Pi.sub_apply, hU₀, hV₀], fun t ht => ?_⟩, C + D, fun t ht x => ?_⟩
  · have ht' := interior_subset ht
    have hLap := covLapCurv_sub_of_spatialContDiff S S.bracket ((hB t ht').of_le (by simp))
      ((contDiff_torusLift_slice hu.1 ht').of_le (by simp))
      ((contDiff_torusLift_slice hv.1 ht').of_le (by simp)) x
    change HasDerivAt (fun r => u r x - v r x)
      (covLapCurv S S.bracket (B t) (fun y => u t y - v t y) x) t
    rw [hLap]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  · have hint {f : Torus2 → Conn} (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
        Integrable f :=
      integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hf.continuous)
    exact (hRepU t ht).sub (hRepV t ht) (hint (contDiff_torusLift_slice hu.1 ht))
      (hint (contDiff_torusLift_slice hv.1 ht))
  · change t ^ (κ / 2) * ‖u t x - v t x‖ ≤ C + D
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_nonneg ht.1.le _)).trans
      (by rw [mul_add]; exact add_le_add (hC t ht x) (hD t ht x))

/-- Internal (#98; J12). Evaluate the frozen scalar norm on the prepared smooth flow. -/
private theorem rare_global_higgs_eq_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (u₀ : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A u₀ =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal B u₀ := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B u₀ v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
  unfold covHolderNormOf
  apply le_of_eq
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#98; J12). Recover the negative norm using the subtracted field and the
order-zero remainder. -/
private theorem rare_norm_sub_internal {E : Type*} [NormedAddCommGroup E]
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E} {κ T : ℝ}
    (hκ : 0 ≤ κ) (hT : T ≤ 1) {v w : ℝ → Torus2 → E}
    (hD : ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s)) :
    covHolderNormOf D (-κ) T v ≤
      covHolderNormOf D (-κ) T (v - w) + covHolderNormOf D 0 T w := by
  have hSup {f g : Torus2 → E} :
      (⨆ x, ‖f x‖ₑ) ≤ (⨆ x, ‖(f - g) x‖ₑ) + (⨆ x, ‖g x‖ₑ) := by
    refine iSup_le fun x => ?_
    have hh : ‖f x‖ ≤ ‖(f - g) x‖ + ‖g x‖ := by
      simpa only [Pi.sub_apply, sub_add_cancel] using norm_add_le (f x - g x) (g x)
    have h := ENNReal.ofReal_le_ofReal hh
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      ofReal_norm] at h
    exact h.trans (add_le_add (le_iSup (fun x => ‖(f - g) x‖ₑ) x) (le_iSup (fun x => ‖g x‖ₑ) x))
  have hWt {s b : ℝ} (hs : s ∈ Ioc 0 T) :
      ENNReal.ofReal (min (s ^ ((κ + b) / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (b / 2)) 1) :=
    ENNReal.ofReal_le_ofReal (min_le_min
      (Real.rpow_le_rpow_of_exponent_ge hs.1 (hs.2.trans hT) (by linarith)) le_rfl)
  unfold covHolderNormOf
  simp only [neg_neg, neg_zero, zero_add, zero_div]
  refine max_le ?_ ?_
  · refine iSup₂_le fun s hs => ?_
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ (κ / 2)) 1)))
      (hSup (f := v s) (g := w s))
    rw [mul_add] at h
    have hw : ENNReal.ofReal (min (s ^ (κ / 2)) 1) ≤ ENNReal.ofReal (min (s ^ (0 : ℝ)) 1) := by
      simpa only [add_zero, zero_div] using hWt (b := 0) hs
    exact h.trans (add_le_add
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_left (le_iSup_of_le s (le_iSup_of_le hs (mul_le_mul' hw le_rfl)))))
  · refine iSup₂_le fun s hs => ?_
    have hsum : (∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ) ≤
        (∑ i : Fin 2, ⨆ x, ‖D s i ((v - w) s) x‖ₑ) + (∑ i : Fin 2, ⨆ x, ‖D s i (w s) x‖ₑ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [hD s hs i]; exact hSup
    have h := mul_le_mul' (le_refl (ENNReal.ofReal (min (s ^ ((κ + 1) / 2)) 1))) hsum
    rw [mul_add] at h
    exact h.trans (add_le_add
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
      (le_max_of_le_right (le_iSup_of_le s (le_iSup_of_le hs
        (mul_le_mul' (hWt (b := 1) hs) le_rfl)))))

/-- Internal (#98; J12). Combine the admissible datum and order-zero remainder norms. -/
private theorem rare_propagation_pair_internal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ T : ℝ} (hκ : 0 ≤ κ) (hT : T ≤ 1)
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    {D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E}
    (hUnique : ∀ {u₀ v w}, IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T u₀ w →
      EqOn v w (Ioc 0 T))
    (hSub : ∀ {u₀ v₀ v w},
      IsPropagationFrom L κ T u₀ v → IsPropagationFrom L κ T v₀ w →
      IsPropagationFrom L κ T (u₀ - v₀) (v - w) ∧
        ∀ s ∈ Ioc 0 T, ∀ i, D s i ((v - w) s) = D s i (v s) - D s i (w s))
    {u U : TestDual E} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤) :
    let N := fun α u₀ => ⨅ v, ⨅ _ : IsPropagationFrom L κ T u₀ v, covHolderNormOf D α T v
    N (-κ) u ≤ P → N 0 (u - U) ≤ Q → N (-κ) u ≤ N (-κ) U + Q := by
  intro N hu hR
  have hEx {α u₀ Bnd} (hFin : Bnd ≠ ⊤) (hN : N α u₀ ≤ Bnd) :
      ∃ v, IsPropagationFrom L κ T u₀ v := by
    by_contra h
    have he : N α u₀ = ⊤ := iInf_eq_top.2 fun v =>
      iInf_eq_top.2 fun hv => (h ⟨v, hv⟩).elim
    exact hFin (top_le_iff.mp (he ▸ hN))
  obtain ⟨v, hv⟩ := hEx hP hu
  obtain ⟨w, hw⟩ := hEx hQ hR
  have hEq {α u₀ v} (hv : IsPropagationFrom L κ T u₀ v) :
      N α u₀ = covHolderNormOf D α T v := by
    change (⨅ v', ⨅ _ : IsPropagationFrom L κ T u₀ v', covHolderNormOf D α T v') = _
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    exact le_iInf fun w => le_iInf fun hw => (covHolderNormOf_congr_Ioc D α T (hUnique hv hw)).le
  obtain ⟨hS, hD⟩ := hSub hv hw
  rw [sub_sub_cancel] at hS
  have hB := rare_norm_sub_internal hκ hT hD
  rw [← hEq hS, ← hEq hv, ← hEq hw] at hB
  exact hB.trans (add_le_add le_rfl hR)

/-- Internal (#98; J12). Recover both rough norms from the linear fields and the
order-zero remainders. -/
private theorem rare_rough_pairs_internal (S : YMHSetting n 𝔤 V)
    {κ ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (hκ : 0 < κ) (hκ₂ : κ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    {u U : TestDual Conn} {z Z : TestDual V} {P Q : ℝ≥0∞} (hP : P ≠ ⊤) (hQ : Q ≠ ⊤)
    (hu : globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤ P)
    (hz : globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤ P)
    (hU : globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ A (u - U) ≤ Q)
    (hZ : globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ A (z - Z) ≤ Q) :
    globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A u ≤
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ A U + Q ∧
    globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A z ≤
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ A Z + Q := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  have hSmoothA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torusLift_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  have hT : 0 < T := ENNReal.toReal_pos
    ((timeScale_pos S r γ₀ hε hδ hSmoothA).ne')
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)
  have hT₁ : T ≤ 1 := le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ A 0)))
    ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 T) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  have hBs (s : ℝ) (hs : s ∈ Ioc 0 T) := contDiff_torusLift_slice hBI.1 (Ioc_subset_Icc_self hs)
  constructor
  · simp only [globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ hB] at hu hU ⊢
    refine rare_propagation_pair_internal hκ.le hT₁ (L := fun s => covLapCurv S S.bracket (B s))
      (D := fun s i => covDOneForm S.bracket (B s) i) ?_ ?_ hP hQ hu hU
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ₂ hT hT₁ hBI
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨rare_curvPropagation_sub_internal S hκ hBs hv hw, ?_⟩
      intro s hs i
      funext x
      apply PiLp.ext
      intro j
      let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
      have hv' := p.contDiff.comp (contDiff_torusLift_slice hv.1.1 hs)
      have hw' := p.contDiff.comp (contDiff_torusLift_slice hw.1.1 hs)
      change covD S.bracket (B s) i (fun y => v s y j - w s y j) x =
        covD S.bracket (B s) i (fun y => v s y j) x -
          covD S.bracket (B s) i (fun y => w s y j) x
      exact congrFun (covD_sub_of_contDiff S.bracket (B s)
        (hv'.of_le (by simp)) (hw'.of_le (by simp)) i) x
  · simp only [rare_global_higgs_eq_internal S hB] at hz hZ ⊢
    obtain ⟨W, _, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) hBI.1
    have hInit := restart_isInitialClassFlow_of_smooth_slab S hκ ⟨hT, hT₁⟩ hBI
      (hRep 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨W', hW', _, hRep'⟩ := hInit.1.2.2
    refine rare_propagation_pair_internal hκ.le hT₁ (L := fun s => covLap (higgsAct S) (B s))
      (D := fun s i => covD (higgsAct S) (B s) i) ?_ ?_ hP hQ hz hZ
    · intro u₀ v w hv hw
      exact (existsUnique_isCovHeatPropagation S hκ hκ₂ hT hInit.1.2.1
        ⟨W', hW', hRep'⟩ hInit.2.1 hInit.2.2
        (hv.mem_negHolderSpace_of_nonneg_horizon hT.le)).2 v w hv hw
    · intro u₀ v₀ v w hv hw
      refine ⟨IsCovHeatPropagation.sub hκ hBs hv hw, fun s hs i => ?_⟩
      exact covD_sub_of_contDiff (higgsAct S) (B s)
        ((contDiff_torusLift_slice hv.1.1 hs).of_le (by simp))
        ((contDiff_torusLift_slice hw.1.1 hs).of_le (by simp)) i

omit [IsProbabilityMeasure P] in
private theorem rare_excess_domination
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough J : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hBasic : ModifiedBasicAt D k R P W C₀ J)
    (hγ : 0 ≤ k.γ₁) (ha : 0 < a) (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hJ : 0 < J) (m p : ℕ) :
    let j := m + 1
    let A := R.whole D W j
    let B := A ∩ R.excess D k W j
    let r := fun x => max 0 (R.Xstar D k W j x ^ (a / 10) - J)
    ∀ᵐ x ∂P, x ∈ B → ENNReal.ofReal (r x ^ (p : ℝ)) ≤
      A.indicator (endpointNormPowerSum D k R W (p : ℝ) m) x := by
  intro j A B r
  filter_upwards [hRun.1.2.2.2.2 m, (hRun.2.1 m).2.2.2.2.2.2.2.2.2, hBasic.2 m,
    actualEnergy_lt_top R P k hγ j] with x hStep hComplete hBasic hE hx
  let b := R.state j x
  let z := b.val.1
  let L := R.forecastLevel D k W j x
  let U := endpointLinear D k (R.runInput W m x)
  let Z := (D.base.path (R.runInput W m x)).Z (R.τ D W j x)
  let NA := globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus
  let NH := globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus
  have hWhole : x ∈ A := hx.1
  rw [indicator_of_mem hWhole]
  change ENNReal.ofReal (r x ^ (p : ℝ)) ≤ NA U ^ (p : ℝ) + NH Z ^ (p : ℝ)
  have hr : 0 ≤ r x := le_max_left _ _
  rw [← ENNReal.ofReal_rpow_of_nonneg hr (Nat.cast_nonneg p)]
  suffices h : ENNReal.ofReal (r x) ≤ NA U ∨ ENNReal.ofReal (r x) ≤ NH Z by
    exact h.elim (fun h => (ENNReal.rpow_le_rpow h (Nat.cast_nonneg p)).trans
      (le_add_of_nonneg_right zero_le)) (fun h => (ENNReal.rpow_le_rpow h (Nat.cast_nonneg p)).trans
      (le_add_of_nonneg_left zero_le))
  by_cases hr₀ : r x = 0
  · exact Or.inl (by rw [hr₀, ENNReal.ofReal_zero]; exact zero_le)
  by_contra! h
  have hOut := hComplete hWhole
  have hX : R.Xstar D k W j x = (R.XENN k j x).toReal := by
    have hA : b.val.1.Aplus = R.plannedPlus D W j x := hOut.1
    have hH : b.val.1.Hplus = R.plannedHiggs D j x := hOut.2
    rw [ModifiedRun.Xstar, ModifiedRun.XstarENN, ← hA, ← hH]
    rfl
  have hL : L = max 1 ⌈(R.XENN k j x).toReal ^ (1 / 10 : ℝ)⌉₊ :=
    congrArg (fun X : ℝ => max 1 ⌈X ^ (1 / 10 : ℝ)⌉₊) hX
  have hLevel := (rare_energyLevel_spec (R.XENN k j x) hE.ne L).mpr hL.ge
  have hBase : 0 ≤ R.Xstar D k W j x := ENNReal.toReal_nonneg
  have hRoot : R.Xstar D k W j x ^ (1 / 10 : ℝ) ≤ (L : ℝ) := by
    rw [hX, hL]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (1 : ℕ) _)
  have hPower : R.Xstar D k W j x ^ (a / 10) ≤ (L : ℝ) ^ a := by
    rw [show a / 10 = (1 / 10 : ℝ) * a by ring, Real.rpow_mul hBase]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hBase _) hRoot ha.le
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hLevel.1
  have hBudget : ENNReal.ofReal (r x) + ENNReal.ofReal J ≤ (L : ℝ≥0∞) ^ a := by
    rw [← ENNReal.ofReal_add hr hJ.le, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hLpos]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < R.Xstar D k W j x ^ (a / 10) - J :=
      lt_of_not_ge fun h' => hr₀ (max_eq_left h')
    change max 0 (R.Xstar D k W j x ^ (a / 10) - J) + J ≤ (L : ℝ) ^ a
    rwa [max_eq_right hpos.le, sub_add_cancel]
  have ht : 0 < R.τ D W j x := NNReal.coe_pos.mpr hStep.1
  have ht₁ : R.τ D W j x ≤ 1 :=
    (NNReal.coe_le_coe.mpr hStep.2.1).trans
      ((ordinaryRestart_cap_le_epsilon_internal hε.le (R.state m x)).trans hε₁)
  have hRemBudget : ENNReal.ofReal (J * R.τ D W j x ^ (100 * a)) ≤ ENNReal.ofReal J :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hJ.le (Real.rpow_le_one ht.le ht₁
      (mul_nonneg (by norm_num) ha.le)))
  have hB := (hOrd.2.2.2.1 b).1.1
  obtain ⟨_, _, _, _, hB, _⟩ := hB
  have hPair :=
    rare_rough_pairs_internal S hB hκ hκ₂ hε hε₁ hδ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      ((le_add_of_nonneg_left (zero_le : 0 ≤ NA U)).trans hBasic.2.2.2.2.2.1)
      ((le_add_of_nonneg_left (zero_le : 0 ≤ NH Z)).trans hBasic.2.2.2.2.2.2.1)
      (hBasic.2.2.2.2.2.2.2.1.trans hRemBudget) (hBasic.2.2.2.2.2.2.2.2.trans hRemBudget)
  obtain ⟨_, _, _, _, _, _, _, _, hNext, _, hIndex, _⟩ := hStep
  rw [← hNext] at hIndex
  exact (not_le_of_gt hx.2) (hIndex.2
    ⟨⟨hLevel.1, b.property.2.1, b.property.2.2.1,
      hPair.1.trans ((add_le_add h.1.le le_rfl).trans hBudget),
      hPair.2.trans ((add_le_add h.2.le le_rfl).trans hBudget)⟩, hLevel.2⟩)

private theorem rare_level_partial
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough J M c C : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hBasic : ModifiedBasicAt D k R P W C₀ J) (hMom : CompletedAt D k R P W M)
    (hγ : 0 ≤ k.γ₁) (ha : 0 < a) (hκ : 0 < kappaOf ϰ) (hκ₂ : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hJ : 0 < J) (m : ℕ)
    (hc : c ≤ (2 * (Real.exp 1 * M) ^ 2)⁻¹)
    (hC : Real.exp (2 + (J / (Real.exp 1 * M)) ^ 2) ≤ C) :
    let j := m + 1
    let B := R.whole D W j ∩ R.excess D k W j
    condLExp (R.H D k W j) P (B.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
      fun x => ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-c * R.Xstar D k W j x ^ (a / 5))) := by
  intro j B
  let A := R.whole D W j
  let t (x : Ω) := R.Xstar D k W j x ^ (a / 10)
  let r (x : Ω) := max 0 (t x - J)
  let d := Real.exp 1 * M
  obtain ⟨_, hH, _, _, hF, _, hX, _, _, _⟩ := hRun.2.1 m
  have hB : MeasurableSet[mΩ] B :=
    (R.G.le j _ (rare_whole_measurable hRun.1 m)).inter
      (measurableSet_lt (hF.mono hH le_rfl) ((rare_stateLevel_measurable.comp
        (hRun.1.2.2.2.1 j).1).mono (R.G.le j) le_rfl))
  have ht : Measurable[R.H D k W j, borel ℝ] t := hX.ennreal_toReal.pow_const _
  have hr : Measurable[R.H D k W j, borel ℝ] r := measurable_const.max (ht.sub measurable_const)
  have hTail := rare_conditional_gaussian hH hB hr (fun _ => le_max_left _ _) hMom.1
    (F := fun p => A.indicator (endpointNormPowerSum D k R W (p : ℝ) m))
    (fun p _ => rare_excess_domination hRun hOrd hBasic hγ ha hκ hκ₂ hε hε₁ hδ hJ m p)
    (fun p hp => (hMom.2 m p (by exact_mod_cast hp)).2)
  refine hTail.trans (ae_of_all _ fun x => ?_)
  have hd : 0 < d := mul_pos (Real.exp_pos _) hMom.1
  have ht₀ : 0 ≤ t x := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs : 0 ≤ r x := le_max_left _ _
  have htle : t x ≤ r x + J := sub_le_iff_le_add.mp (le_max_right _ _)
  have hsq : t x ^ 2 ≤ 2 * (r x) ^ 2 + 2 * J ^ 2 := by
    have he := pow_le_pow_left₀ ht₀ htle 2
    nlinarith only [he, sq_nonneg (r x - J)]
  have hscaled : c * t x ^ 2 ≤ (r x / d) ^ 2 + (J / d) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
    rw [inv_mul_eq_div, div_pow, div_pow, ← add_div]
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * d ^ 2) (by positivity : 0 < d ^ 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg d)]
  have htpow : t x ^ 2 = R.Xstar D k W j x ^ (a / 5) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (show 0 ≤ R.Xstar D k W j x from ENNReal.toReal_nonneg)]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((2 + (J / d) ^ 2) + (-c * t x ^ 2))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hscaled]))
    _ ≤ _ := by
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, htpow]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl

/-- Internal (#98; TeX L14645–14710, L15017–15024). The three disagreement tails,
with the level-excess estimate at the partial history and constants uniform in δ. -/
theorem modifiedRareGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    modifiedRareGoal.{uLaw, _, _} S := by
  unfold modifiedRareGoal ForModifiedRuns
  intro χ hχ
  have hBasic := modifiedBasicGoal_internal_thm.{uLaw, _, _} S χ hχ
  have hKernel := modifiedCompletedUniformKernel_internal_thm.{uLaw, _, _} S χ hχ
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  filter_upwards [hBasic, hKernel, hTail] with C₀ hBasic hKernel hTail
  filter_upwards [hBasic, hKernel, eventually_iterationParameterBounds_internal]
    with γ₀ hBasic hKernel hParam
  filter_upwards [hBasic, hKernel, hParam] with γ₁ hBasic hKernel hParam
  filter_upwards [hBasic, hKernel, hParam] with a hBasic hKernel hParam
  filter_upwards [hBasic, hKernel, hParam, hTail] with ϰ hBasic hKernel hParam hTail
  obtain ⟨T₀, hT₀, c₀, hc₀, hTail⟩ := hTail
  obtain ⟨b₄, bᵣ, hb₄, hbᵣ, hBasic⟩ := hBasic
  obtain ⟨g₄, gᵣ, hg₄, hgᵣ, hKernel⟩ := hKernel
  refine ⟨min b₄ g₄, min bᵣ gᵣ, lt_min hb₄ hg₄, lt_min hbᵣ hgᵣ, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨Kb, hKb, hBasic⟩ := hBasic c₄ ⟨hc₄.1, hc₄.2.trans (min_le_left _ _)⟩
    cᵣ ⟨hcᵣ.1, hcᵣ.2.trans (min_le_left _ _)⟩ Krough hKrough
  obtain ⟨Kg, hKg, hKernel⟩ := hKernel c₄ ⟨hc₄.1, hc₄.2.trans (min_le_right _ _)⟩
    cᵣ ⟨hcᵣ.1, hcᵣ.2.trans (min_le_right _ _)⟩ Krough hKrough
  refine ⟨max Kb Kg, hKb.trans_le (le_max_left _ _), ?_⟩
  intro Kmid hKmid
  obtain ⟨εb, hεb, hBasic⟩ := hBasic Kmid ((le_max_left _ _).trans hKmid)
  obtain ⟨εg, hεg, hKernel⟩ := hKernel Kmid ((le_max_right _ _).trans hKmid)
  let ε₀ := min εb (min εg T₀)
  refine ⟨ε₀, ⟨lt_min hεb.1 (lt_min hεg.1 hT₀.1), (min_le_left _ _).trans hεb.2⟩, ?_⟩
  intro ε hε
  have hεb' : ε ≤ εb := hε.2.trans (min_le_left _ _)
  have hεg' : ε ≤ εg := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεT : ε ∈ Ioc 0 T₀ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hε₁ : ε ≤ 1 := hεT.2.trans (hT₀.2.trans (by norm_num))
  obtain ⟨Cb, hCb, hBasic⟩ := hBasic ε ⟨hε.1, hεb'⟩
  obtain ⟨Cg, hCg, hKernel⟩ := hKernel ε ⟨hε.1, hεg'⟩
  refine ⟨max Cb Cg, hCb.trans_le (le_max_left _ _), ?_⟩
  intro Cchange hCchange
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  obtain ⟨δb, hδb, J, hBasic⟩ := hBasic Cchange ((le_max_left _ _).trans hCchange)
  obtain ⟨δg, hδg, M, hKernel⟩ := hKernel Cchange ((le_max_right _ _).trans hCchange)
  refine ⟨min δb δg, lt_min hδb hδg, ?_⟩
  let d := Real.exp 1 * M
  let c := min c₀ (2 * d ^ 2)⁻¹
  let C := max c₀⁻¹ (Real.exp (2 + (J / d) ^ 2))
  refine ⟨(c, C), ?_⟩
  intro ρ hρ δ hδ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  obtain ⟨hJ, hBasic⟩ := hBasic ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ D E hOrd
    P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  obtain ⟨hM, hKernel⟩ := hKernel ρ hρ δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ D E hOrd
    P 𝓕 W hW hNull L₀ hL₀ z hz hAz hHz R hRun
  have hMom := completedAt_of_tested_kernel_internal hW hRun.1 hM hKernel
  have hc : 0 < c := lt_min hc₀ (by dsimp only [d]; positivity)
  have hC : 0 < C := (inv_pos.mpr hc₀).trans_le (le_max_left _ _)
  have hcLe : c ≤ c₀ := min_le_left _ _
  have hCLe : c₀⁻¹ ≤ C := le_max_left _ _
  have hγ : 0 ≤ k.γ₁ := by dsimp only [k]; linarith [hParam.gammaOne_gt]
  have hLambda : 0 ≤ lambda1Of ϰ := pow_nonneg hParam.base_pos.le _
  have hShort (m : ℕ) :
      condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (c₀⁻¹ * Real.exp (-c₀ * R.T (m + 1) x ^ (-lambda1Of ϰ))) := by
    have hMeas := (hRun.1.2.2.2.1 m).1
    have hPreparing : @MeasurablePreparation _ _ _ _ _ _ _ _ _ Ω (R.stop m).measurableSpace
        S (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hOrd.1
      exact ⟨fun φ => ⟨(h₁ φ).1.comp hMeas, (h₁ φ).2.comp hMeas⟩,
        fun F h => (h₂ F h).comp (hMeas.prodMap measurable_id),
        h₃.comp (hMeas.prodMap measurable_id), h₄.comp (hMeas.prodMap measurable_id),
        h₅.comp (hMeas.prodMap measurable_id),
        fun K h => (h₆ K h).comp (hMeas.prodMap measurable_id),
        h₇.comp (hMeas.prodMap measurable_id)⟩
    have hPrep (x : Ω) := (hOrd.2.2.2.1 (R.state m x)).1
    have hRange (x : Ω) : R.T (m + 1) x ∈ Ioc 0 T₀ :=
      ordinaryRestart_preparedCap_range_internal hεT (R.state m x) (hPrep x).1
    exact rare_shortening hRun.1 m
      (hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t m) (R.stop m)
        (clock_ne_top hRun.1 m) (R.state m) hMeas hRange
        (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) hPrep hPreparing)
  refine ⟨hc, hC, fun m => ?_⟩
  have hPartial := rare_level_partial hRun hOrd hBasic hMom hγ hParam.a_pos
    hParam.kappa_pos hParam.kappa_lt_half hε.1 hε₁ hδ.1 hJ m
    (show c ≤ (2 * d ^ 2)⁻¹ from min_le_right _ _)
    (show Real.exp (2 + (J / d) ^ 2) ≤ C from le_max_right _ _)
  refine ⟨rare_agree_measurable hRun m,
    (rare_forecastLevel_le hRun hγ m).mono fun x hx => rare_agree_compl m x hx,
    ?_, ?_, ?_, hPartial⟩
  · refine (hShort m).trans (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hCLe (Real.exp_le_exp.mpr (by
      gcongr
      exact Real.rpow_nonneg (NNReal.coe_nonneg _) _)) (Real.exp_pos _).le hC.le
  · refine (rare_next_shortening hRun m hc₀ hLambda (hShort (m + 1))).trans ?_
    have hMono := condLExp_mono (mΩ := R.G m) (P := P)
      (ae_of_all P fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hcLe)
          (Real.rpow_nonneg (show 0 ≤ R.Xstar D k W (m + 1) y from ENNReal.toReal_nonneg)
            (lambda1Of ϰ / 10)))))
    exact hMono.mono fun _ h => mul_le_mul' (ENNReal.ofReal_le_ofReal hCLe) h
  · have hH := hRun.2.1 m
    exact rare_tower_bound hH.1 hH.2.1
      (((hH.2.2.2.2.2.2.1.mono hH.2.1 le_rfl).ennreal_toReal.pow_const _
        |>.const_mul _ |>.exp |>.ennreal_ofReal).aemeasurable) hPartial

end YangMillsGlobal.Modified
