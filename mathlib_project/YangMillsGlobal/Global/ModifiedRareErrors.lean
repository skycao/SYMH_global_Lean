/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Global.ModifiedFirstMean
import YangMillsGlobal.Global.ModifiedAdjacentBasic
import YangMillsGlobal.Global.ModifiedCompletedMoments
import YangMillsGlobal.Global.ModifiedForecastMomentsFour
import YangMillsGlobal.Global.ModifiedRareEvents
import YangMillsGlobal.Global.ModifiedRareErrorsTwo
import YangMillsGlobal.Global.ModifiedShortenedMoments
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryForecastMajorantFour
import YangMillsGlobal.Global.OrdinaryLifetimeAtThree
import YangMillsGlobal.Probability.CondLExp
import YangMillsGlobal.Probability.CondLExpRpow
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Rare errors for the modified iteration -/
public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified
universe uLaw
private theorem rareErrors_polynomial_exp {c s q : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hq : 0 ≤ q) : ∃ M > (0 : ℝ), ∀ x ≥ (0 : ℝ),
      x ^ q * Real.exp (-c * x ^ s) ≤ M := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / s) c hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max 1 ((max N 1) ^ (q / s)), zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  have heq : (x ^ s) ^ (q / s) = x ^ q := by
    rw [← Real.rpow_mul hx, show s * (q / s) = q by field_simp]
  rw [← heq]
  by_cases hlarge : N ≤ x ^ s
  · exact (hN _ hlarge).le.trans (le_max_left _ _)
  · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx s)
      (le_max_of_le_left (c := (1 : ℝ)) (le_of_not_ge hlarge)) (div_nonneg hq hs.le)
    have hexp : Real.exp (-c * x ^ s) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hx s))
    exact (mul_le_of_le_one_right (by positivity) hexp).trans (hpow.trans (le_max_right _ _))

private theorem rareErrors_subPower {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    |x - y| ^ p ≤ x ^ p + y ^ p := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ hx) hp).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx _))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ hy) hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hy _))

private theorem rareErrors_addPower {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  rcases le_total x y with h | h
  · calc
      _ ≤ (2 * y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hp
      _ = 2 ^ p * y ^ p := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · calc
      _ ≤ (2 * x) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith) hp
      _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private theorem rareErrors_rpow_le_one_add {x p q : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ p ≤ 1 + x ^ q := by
  rcases le_or_gt x 1 with h | h
  · exact (Real.rpow_le_one hx h hp).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.rpow_le_rpow_of_exponent_le h.le hpq).trans (le_add_of_nonneg_left zero_le_one)

private theorem rareErrors_level_power {X A H C L a p : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (ha : 0 < a) (hp : 0 < p)
    (h : L ≤ 1 + max (X ^ (1 / 10 : ℝ)) ((max A H + C) ^ a⁻¹)) :
    let q := max 2 (p / a)
    let K := 2 ^ p * (1 + 2 ^ (p / a) * (1 + C ^ (p / a)))
    L ^ p ≤ K * (X ^ (p / 10) + (1 + A ^ q + H ^ q)) := by
  intro q K
  let U := X ^ (p / 10)
  let V := 1 + A ^ q + H ^ q
  let Y := (max A H + C) ^ a⁻¹
  have hMax : 0 ≤ max A H := hA.trans (le_max_left _ _)
  have hY : 0 ≤ Y := Real.rpow_nonneg (add_nonneg hMax hC) _
  have hU : 0 ≤ U := Real.rpow_nonneg hX _
  have hV : 1 ≤ V := (le_add_of_nonneg_right (Real.rpow_nonneg hA q)).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg hH q))
  have hRoot : (X ^ (1 / 10 : ℝ)) ^ p = U := by
    rw [← Real.rpow_mul hX, show (1 / 10 : ℝ) * p = p / 10 by ring]
  have hYpow : Y ^ p ≤ (2 ^ (p / a) * (1 + C ^ (p / a))) * V := by
    dsimp only [Y]
    rw [← Real.rpow_mul (add_nonneg hMax hC), inv_mul_eq_div]
    have hq : 0 ≤ p / a := (div_pos hp ha).le
    have hmax : (max A H) ^ (p / a) ≤ V := by
      rcases le_total A H with hh | hh
      · rw [max_eq_right hh]
        refine (rareErrors_rpow_le_one_add hH hq (le_max_right 2 _)).trans ?_
        dsimp only [V]
        linarith [Real.rpow_nonneg hA q]
      · rw [max_eq_left hh]
        refine (rareErrors_rpow_le_one_add hA hq (le_max_right 2 _)).trans ?_
        exact le_add_of_nonneg_right (Real.rpow_nonneg hH q)
    calc
      _ ≤ 2 ^ (p / a) * ((max A H) ^ (p / a) + C ^ (p / a)) :=
        rareErrors_addPower hMax hC hq
      _ ≤ 2 ^ (p / a) * (V + C ^ (p / a) * V) := by
        have hCV := le_mul_of_one_le_right (Real.rpow_nonneg hC (p / a)) hV
        gcongr
      _ = _ := by ring
  refine (Real.rpow_le_rpow hL h hp.le).trans ?_
  have hMaxPow : (max (X ^ (1 / 10 : ℝ)) Y) ^ p ≤ U + Y ^ p := by
    rcases le_total (X ^ (1 / 10 : ℝ)) Y with hh | hh
    · rw [max_eq_right hh]; exact le_add_of_nonneg_left hU
    · rw [max_eq_left hh, hRoot]; exact le_add_of_nonneg_right (Real.rpow_nonneg hY p)
  have hB : 1 ≤ 2 ^ (p / a) * (1 + C ^ (p / a)) := by
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow (by norm_num) (by positivity)
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hC _)
  calc
    _ ≤ 2 ^ p * (1 + (max (X ^ (1 / 10 : ℝ)) Y) ^ p) := by
      simpa only [Real.one_rpow] using
        rareErrors_addPower (x := 1) zero_le_one (hY.trans (le_max_right _ _)) hp.le
    _ ≤ 2 ^ p * (V + (2 ^ (p / a) * (1 + C ^ (p / a))) * U +
        (2 ^ (p / a) * (1 + C ^ (p / a))) * V) := by
      have hUB := le_mul_of_one_le_left hU hB
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hV, hUB, hMaxPow, hYpow]
    _ ≤ K * (U + V) := by
      dsimp only [K]
      nth_rw 1 [mul_assoc (2 ^ p) (1 + 2 ^ (p / a) * (1 + C ^ (p / a))) (U + V)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hU]

section Conditional

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem rareErrors_condBound {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F : Ω → ℝ≥0∞} {b : ℝ≥0∞} (h : F ≤ᵐ[P] fun _ => b) :
    condLExp G P F ≤ᵐ[P] fun _ => b := by
  simpa only [condLExp_const hG P b] using (condLExp_mono (mΩ := G) h)

private theorem rareErrors_towerBound {G H : MeasurableSpace Ω} (hGH : G ≤ H) (hH : H ≤ mΩ)
    {F : Ω → ℝ≥0∞} {b : ℝ≥0∞} (h : condLExp H P F ≤ᵐ[P] fun _ => b) :
    condLExp G P F ≤ᵐ[P] fun _ => b :=
  (@condLExp_condLExp_of_le Ω mΩ G H P hGH hH _ _ F).symm.le.trans
    (@rareErrors_condBound Ω mΩ P _ G (hGH.trans hH) _ _ h)

omit [IsProbabilityMeasure P] in
private theorem rareErrors_condAddBound {G : MeasurableSpace Ω}
    {F F₁ F₂ : Ω → ℝ≥0∞} (hF₁ : AEMeasurable F₁ P)
    {B₁ B₂ : Ω → ℝ≥0∞} (hF : F ≤ᵐ[P] F₁ + F₂)
    (h₁ : condLExp G P F₁ ≤ᵐ[P] B₁) (h₂ : condLExp G P F₂ ≤ᵐ[P] B₂) :
    condLExp G P F ≤ᵐ[P] B₁ + B₂ :=
  (condLExp_mono hF).trans ((condLExp_add_left F₂ hF₁).le.trans <| by
    filter_upwards [h₁, h₂] with x hx hy using add_le_add hx hy)

omit [IsProbabilityMeasure P] in
private theorem rareErrors_weightedIndicator {A : Set Ω} {F b : Ω → ℝ≥0∞}
    (hb₀ : ∀ᵐ x ∂P, b x ≠ 0) (hb₁ : ∀ᵐ x ∂P, b x ≠ ⊤) :
    A.indicator F ≤ᵐ[P] (fun x => (b x)⁻¹ * (F x) ^ 2) +
      (fun x => b x * A.indicator (fun _ => 1) x) := by
  filter_upwards [hb₀, hb₁] with x hx₀ hx₁
  by_cases hA : x ∈ A
  · simp only [Pi.add_apply, indicator_of_mem hA, mul_one]
    by_cases hF : F x ≤ b x
    · exact hF.trans le_add_self
    · have hle : b x * F x ≤ F x * F x := mul_le_mul' (le_of_not_ge hF) le_rfl
      have hmul := mul_le_mul' (le_refl (b x)⁻¹) hle
      rw [← mul_assoc, ENNReal.inv_mul_cancel hx₀ hx₁, one_mul, ← pow_two] at hmul
      exact hmul.trans le_self_add
  · simp only [indicator_of_notMem hA, zero_le]

private theorem rareErrors_condWeight {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F b : Ω → ℝ≥0∞} (hF : AEMeasurable F P) (hb : Measurable[G] b)
    {B : Ω → ℝ≥0∞} (hB : condLExp G P F ≤ᵐ[P] B) :
    condLExp G P (fun x => b x * F x) ≤ᵐ[P] fun x => b x * B x :=
  (condLExp_mul_of_measurable_left hG hb hF).le.trans (hB.mono fun _ h => mul_le_mul' le_rfl h)

private theorem rareErrors_bound_weightedIndicator {G H J : MeasurableSpace Ω}
    (hGH : G ≤ H) (hH : H ≤ mΩ) (hGJ : G ≤ J) (hJ : J ≤ mΩ)
    {A : Set Ω} {F b : Ω → ℝ≥0∞} (hF : AEMeasurable F P) (hb : AEMeasurable b P)
    (hb₀ : ∀ᵐ x ∂P, b x ≠ 0) (hb₁ : ∀ᵐ x ∂P, b x ≠ ⊤) {M N : ℝ≥0∞}
    (hM : condLExp H P (fun x => (b x)⁻¹ * (F x) ^ 2) ≤ᵐ[P] fun _ => M)
    (hN : condLExp J P (fun x => b x * A.indicator (fun _ => 1) x) ≤ᵐ[P] fun _ => N) :
    condLExp G P (A.indicator F) ≤ᵐ[P] fun _ => M + N :=
  @rareErrors_condAddBound Ω mΩ P G _ _ _ (hb.inv.mul (hF.pow_const 2)) _ _
    (@rareErrors_weightedIndicator Ω mΩ P A F b hb₀ hb₁)
    (@rareErrors_towerBound Ω mΩ P _ G H hGH hH _ _ hM)
    (@rareErrors_towerBound Ω mΩ P _ G J hGJ hJ _ _ hN)

private theorem rareErrors_condTail (c s q : ℝ) (hc : 0 < c) (hs : 0 < s) (hq : 0 ≤ q) :
    ∃ M > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {G : MeasurableSpace Ω} {F : Ω → ℝ≥0∞} {A : Set Ω} {X : Ω → ℝ},
      G ≤ mΩ → AEMeasurable F P → MeasurableSet[mΩ] A → Measurable[G, borel ℝ] X →
      (∀ᵐ x ∂P, 0 ≤ X x) → ∀ {C K : ℝ}, 0 ≤ C → 0 ≤ K →
      (condLExp G P (fun x => (F x) ^ 2) ≤ᵐ[P] fun x => ENNReal.ofReal (K * (1 + X x) ^ q)) →
      (condLExp G P (A.indicator (fun _ => 1)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (C * Real.exp (-c * X x ^ s))) →
      condLExp G P (A.indicator F) ≤ᵐ[P] fun _ => ENNReal.ofReal (K + C * M) := by
  obtain ⟨M₀, hM₀, hPoly⟩ := rareErrors_polynomial_exp hc hs hq
  let M := 2 ^ q * (1 + M₀)
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro Ω mΩ P hP G F A X hG hF hA hX hX₀ C K hC hK hMom hTail
  let : MeasurableSpace Ω := mΩ
  let b := fun x => ENNReal.ofReal ((1 + X x) ^ q)
  have hb : Measurable[G] b := ((measurable_const.add hX).pow_const q).ennreal_ofReal
  have hb₀ : ∀ᵐ x ∂P, b x ≠ 0 := hX₀.mono fun _ hx =>
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'
  have hb₁ : ∀ᵐ x ∂P, b x ≠ ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  have hI : AEMeasurable (A.indicator (fun _ => (1 : ℝ≥0∞))) P :=
    (measurable_const.indicator hA).aemeasurable
  have h₁ := rareErrors_condWeight hG (hF.pow_const (2 : ℕ)) hb.inv hMom
  have h₁' : condLExp G P (fun x => (b x)⁻¹ * (F x) ^ 2) ≤ᵐ[P] fun _ => ENNReal.ofReal K := by
    filter_upwards [h₁, hb₀, hb₁] with x hx hx₀ hx₁
    refine hx.trans_eq ?_
    change (b x)⁻¹ * ENNReal.ofReal (K * (1 + X x) ^ q) = ENNReal.ofReal K
    rw [ENNReal.ofReal_mul hK, ← show _ = b x from rfl,
      mul_left_comm, ENNReal.inv_mul_cancel hx₀ hx₁, mul_one]
  have h₂ := rareErrors_condWeight hG hI hb hTail
  have h₂' : condLExp G P (fun x => b x * A.indicator (fun _ => 1) x) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (C * M) := by
    filter_upwards [h₂, hX₀] with x hx hX₀
    have hX₁ : 0 ≤ 1 + X x := by linarith
    refine hx.trans ?_
    change ENNReal.ofReal ((1 + X x) ^ q) * ENNReal.ofReal (C * Real.exp (-c * X x ^ s)) ≤ _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hX₁ q)]
    apply ENNReal.ofReal_le_ofReal
    let f := Real.exp (-c * X x ^ s)
    have hf : f ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg hX₀ _))
    calc
      _ = C * ((1 + X x) ^ q * f) := by ring
      _ ≤ C * ((2 ^ q * (1 + X x ^ q)) * f) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.one_rpow] using rareErrors_addPower (x := 1) zero_le_one hX₀ hq
      _ = C * (2 ^ q * (f + X x ^ q * f)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hf (hPoly _ hX₀))
        (Real.rpow_nonneg (by norm_num) _)) hC
  rw [ENNReal.ofReal_add hK (show 0 ≤ C * M by dsimp only [M]; positivity)]
  exact rareErrors_condAddBound (hb.inv.mono hG le_rfl |>.aemeasurable.mul (hF.pow_const (2 : ℕ)))
    (rareErrors_weightedIndicator hb₀ hb₁) h₁' h₂'

end Conditional

section RunBounds

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

omit [IsProbabilityMeasure P] in
private theorem rareErrors_measurable_whole (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    MeasurableSet[R.G (m + 1)] (R.whole D W (m + 1)) :=
  measurableSet_eq_fun (hRun.2.2.2.1 m).2.2.2.1
    ((hRun.2.2.2.1 m).2.1.mono (R.G.mono (Nat.le_succ m)) le_rfl)

omit [IsProbabilityMeasure P] in
private theorem rareErrors_measurable_level :
    Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
  let : MeasurableSpace (OneFormVal 𝔤) := borel _
  let : MeasurableSpace V := borel _
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)

omit [IsProbabilityMeasure P] in
private theorem rareErrors_measurable_on_whole (hW : IsCylindricalWiener 𝓕 P W)
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) {X : Type*} [MeasurableSpace X] [Zero X]
    {f : Ω → X} (hf : Measurable[R.H D k W (m + 1)] f) :
    Measurable[R.G (m + 1)] ((R.whole D W (m + 1)).indicator f) := by
  intro s hs
  let A := R.whole D W (m + 1)
  have hA := rareErrors_measurable_whole hRun m
  have hpre := measurable_on_whole_of_partialHistory_internal hW hRun m hf s hs
  by_cases h₀ : (0 : X) ∈ s
  · suffices A.indicator f ⁻¹' s = (f ⁻¹' s ∩ A) ∪ Aᶜ by rw [this]; exact hpre.union hA.compl
    ext x
    by_cases hx : x ∈ A <;> simp [hx, h₀]
  · suffices A.indicator f ⁻¹' s = f ⁻¹' s ∩ A by rwa [this]
    ext x
    by_cases hx : x ∈ A <;> simp [hx, h₀]

/-- Internal (#98; F). The discrepancy in the two actual durations is bounded
at the preceding history by the shortened-step inverse moment at the incoming history. -/
theorem rareErrors_duration_shortening (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (m : ℕ) {C : ℝ≥0∞}
    (hC : condLExp (R.G (m + 1)) P ((R.whole D W (m + 2))ᶜ.indicator
      (fun x => ENNReal.ofReal (R.τ D W (m + 2) x ^ (-(α * p))))) ≤ᵐ[P] fun _ => C) :
    condLExp (R.G m) P (absMomentIntegrand p (fun x => R.τ D W (m + 2) x ^ (-α) -
      R.T (m + 2) x ^ (-α))) ≤ᵐ[P] fun _ => C := by
  refine (condLExp_mono (mΩ := R.G m) ?_).trans
    (rareErrors_towerBound (R.G.mono (Nat.le_succ m)) (R.G.le (m + 1)) hC)
  filter_upwards [hRun.2.2.2.2 (m + 1)] with x hx
  have hτ : 0 < R.τ D W (m + 2) x := NNReal.coe_pos.mpr hx.1
  have hle : R.τ D W (m + 2) x ≤ R.T (m + 2) x := hx.2.1
  have h_pow := Real.rpow_le_rpow_of_nonpos hτ hle (neg_nonpos.mpr hα.le)
  have hTe : 0 ≤ R.T (m + 2) x ^ (-α) := by positivity [hτ.le.trans hle]
  by_cases h : x ∈ R.whole D W (m + 2)
  · have h' : R.τ D W (m + 2) x = R.T (m + 2) x :=
      congrArg (fun u : ℝ≥0 => (u : ℝ)) h
    simp [absMomentIntegrand, h', h, ENNReal.zero_rpow_of_pos hp]
  · rw [indicator_of_mem h]
    change ENNReal.ofReal |R.τ D W (m + 2) x ^ (-α) - R.T (m + 2) x ^ (-α)| ^ p ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr h_pow), ENNReal.ofReal_rpow_of_nonneg
      (sub_nonneg.mpr h_pow) hp.le]
    apply ENNReal.ofReal_le_ofReal
    rw [show -(α * p) = -α * p by ring, Real.rpow_mul hτ.le]
    exact Real.rpow_le_rpow (sub_nonneg.mpr h_pow) (sub_le_self _ hTe) hp.le

omit [IsProbabilityMeasure P] in
/-- Internal (#98; F). On the first two agreement tests the two caps coincide.
Only the mismatch-restricted inverse-cap moments enter the duration difference. -/
theorem rareErrors_duration_difference_of_cap_moments {α p : ℝ} (hp : 0 < p)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) {C C₂ : ℝ≥0∞} :
    let j := m + 1
    let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
    let f := fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-(α * p)))
    let g := fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-(α * p)))
    MeasurableSet[mΩ] A →
    (condLExp (R.G m) P (A.indicator f) ≤ᵐ[P] fun _ => C) →
    (condLExp (R.G m) P (A.indicator g) ≤ᵐ[P] fun _ => C₂) →
    condLExp (R.G m) P (absMomentIntegrand p (fun x => R.T (j + 1) x ^ (-α) -
      R.T₂ D k W j x ^ (-α))) ≤ᵐ[P] fun _ => C + C₂ := by
  intro j A f g hA hC hC₂
  have hf : Measurable[mΩ] f :=
    (((hRun.1.2.2.2.1 j).2.1.mono (R.G.le j) le_rfl).coe_nnreal_real.pow_const _).ennreal_ofReal
  refine rareErrors_condAddBound (hf.indicator hA).aemeasurable ?_ hC hC₂
  filter_upwards [nextCap_eq_forecast hRun.2.1 m] with x hx
  have hT : 0 ≤ R.T (j + 1) x := NNReal.coe_nonneg _
  have hT₂ : 0 ≤ R.T₂ D k W j x := NNReal.coe_nonneg _
  by_cases h : x ∈ A
  · change ENNReal.ofReal |R.T (j + 1) x ^ (-α) - R.T₂ D k W j x ^ (-α)| ^ p ≤
      A.indicator f x + A.indicator g x
    rw [indicator_of_mem h, indicator_of_mem h, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    dsimp only [f, g]
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hT _) (Real.rpow_nonneg hT₂ _),
      show -(α * p) = -α * p by ring, Real.rpow_mul hT, Real.rpow_mul hT₂]
    exact ENNReal.ofReal_le_ofReal
      (rareErrors_subPower (Real.rpow_nonneg hT _) (Real.rpow_nonneg hT₂ _) hp.le)
  · have h' : x ∈ R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} :=
      not_not.mp h
    have ht : R.T (j + 1) x = R.T₂ D k W j x := congrArg (fun t : ℝ≥0 => (t : ℝ)) (hx h'.1 h'.2)
    simp [absMomentIntegrand, ht, ENNReal.zero_rpow_of_pos hp]

/-- Internal (#98; F). A uniform cap moment on the mismatch event and the
pathwise level bound on its complement give the full integer-cap estimate. -/
theorem rareErrors_integer_moment_of_cap_moment {p M : ℝ} (hp : 0 < p)
    (m : ℕ) {C : ℝ≥0∞} :
    let j := m + 1
    let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
    let I := {x | R.T (j + 1) x = (R.L j x)⁻¹}
    let f := fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-p))
    (∀ᵐ x ∂P, x ∉ A → x ∈ I → R.L j x ≤ M) →
    (condLExp (R.G m) P (A.indicator f) ≤ᵐ[P] fun _ => C) →
    condLExp (R.G m) P (I.indicator f) ≤ᵐ[P] fun _ => ENNReal.ofReal (M ^ p) + C := by
  intro j A I f hBound hC
  let K := ENNReal.ofReal (M ^ p)
  have hConst : condLExp (R.G m) P (fun _ : Ω => K) ≤ᵐ[P] fun _ => K :=
    (rareErrors_condBound (R.G.le m) (ae_of_all P fun _ => le_rfl))
  refine rareErrors_condAddBound aemeasurable_const ?_ hConst hC
  filter_upwards [hBound] with x hx
  by_cases hI : x ∈ I
  · by_cases hA : x ∈ A
    · simp only [Pi.add_apply, indicator_of_mem hI, indicator_of_mem hA, le_add_self]
    · have hL : 0 ≤ R.L j x := Nat.cast_nonneg _
      have hX : f x ≤ K := by
        change ENNReal.ofReal (R.T (j + 1) x ^ (-p)) ≤ ENNReal.ofReal (M ^ p)
        rw [show R.T (j + 1) x = (R.L j x)⁻¹ from hI, Real.inv_rpow hL, Real.rpow_neg hL, inv_inv]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hL (hx hA hI) hp.le)
      exact (le_of_eq (indicator_of_mem hI f)).trans (hX.trans le_self_add)
  · simp only [indicator_of_notMem hI, zero_le]

/-- Internal (#98; F). A deterministic inverse-duration envelope reduces the
actual first-group discard to the mismatch-cap and shortened-step moments. -/
theorem rareErrors_actual_discard_of_envelope {p d M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) {C Cs : ℝ≥0∞} :
    let j := m + 1
    let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
    let short := (R.whole D W (j + 1))ᶜ
    (∀ᵐ x ∂P, |R.first (j + 1) x| ≤ M * R.τ D W (j + 1) x ^ (-d)) →
    MeasurableSet[mΩ] A →
    (condLExp (R.G m) P (A.indicator (fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-(d * p)))))
      ≤ᵐ[P] fun _ => C) →
    (condLExp (R.G j) P (short.indicator (fun x => ENNReal.ofReal (R.τ D W (j + 1) x ^ (-(d * p)))))
      ≤ᵐ[P] fun _ => Cs) →
    condLExp (R.G m) P ((R.agree D k W j)ᶜ.indicator (absMomentIntegrand p (R.first (j + 1))))
      ≤ᵐ[P] fun _ => ENNReal.ofReal (M ^ p) * (C + Cs) := by
  intro j A short hEnv hA hC hCs
  let f := fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-(d * p)))
  let g := fun x => ENNReal.ofReal (R.τ D W (j + 1) x ^ (-(d * p)))
  let J := (R.agree D k W j)ᶜ
  have hPoint : J.indicator (absMomentIntegrand p (R.first (j + 1))) ≤ᵐ[P]
      fun x => ENNReal.ofReal (M ^ p) * (A.indicator f x + short.indicator g x) := by
    filter_upwards [hEnv, nextCap_eq_forecast hRun.2.1 m] with x hx hcap
    by_cases hJ : x ∈ J
    · rw [indicator_of_mem hJ]
      have hτ : 0 ≤ R.τ D W (j + 1) x := NNReal.coe_nonneg _
      have hBase : absMomentIntegrand p (R.first (j + 1)) x ≤ ENNReal.ofReal (M ^ p) * g x := by
        change ENNReal.ofReal |R.first (j + 1) x| ^ p ≤ _
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        calc
          _ ≤ ENNReal.ofReal ((M * R.τ D W (j + 1) x ^ (-d)) ^ p) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hx hp.le)
          _ = _ := by
            dsimp only [g]
            rw [Real.mul_rpow hM (Real.rpow_nonneg hτ _), ← Real.rpow_mul hτ, neg_mul,
              ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
      by_cases hShort : x ∈ short
      · rw [indicator_of_mem hShort]
        exact hBase.trans (mul_le_mul' le_rfl le_add_self)
      · have hWhole : x ∈ R.whole D W (j + 1) := not_not.mp hShort
        have hA' : x ∈ A := by
          by_contra hA'
          have hm : x ∈ R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} :=
            not_not.mp hA'
          exact hJ ⟨hm, (show R.τNN D W (j + 1) x = R.TNN (j + 1) x from hWhole).trans
            (hcap hm.1 hm.2)⟩
        have hEq : g x = f x := by
          dsimp only [g, f]
          rw [show R.τ D W (j + 1) x = R.T (j + 1) x from congrArg NNReal.toReal hWhole]
        rw [indicator_of_mem hA']
        exact hBase.trans (mul_le_mul' le_rfl (hEq.le.trans le_self_add))
    · simp only [indicator_of_notMem hJ, zero_le]
  have hf : Measurable[mΩ] f :=
    (((hRun.1.2.2.2.1 j).2.1.mono (R.G.le j) le_rfl).coe_nnreal_real.pow_const _).ennreal_ofReal
  have hg : Measurable[mΩ] g :=
    (((hRun.1.2.2.2.1 j).2.2.2.1.mono (R.G.le _) le_rfl).coe_nnreal_real.pow_const _).ennreal_ofReal
  have hshort : MeasurableSet[mΩ] short := R.G.le _ _ (rareErrors_measurable_whole hRun.1 j).compl
  have hCs' := rareErrors_towerBound (R.G.mono (Nat.le_succ m)) (R.G.le j) hCs
  have hs := rareErrors_condAddBound (hf.indicator hA).aemeasurable
    (ae_of_all P fun _ => le_rfl) hC hCs'
  exact (condLExp_mono hPoint).trans (rareErrors_condWeight (R.G.le m)
    ((hf.indicator hA).aemeasurable.add (hg.indicator hshort).aemeasurable)
    (measurable_const (a := ENNReal.ofReal (M ^ p))) hs)

private theorem rareErrors_forecast_next_shortening_uniform (c C Cp p : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hCp : 0 < Cp) (hp : 0 < p) (hℓ : 0 < lambda1Of ϰ) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      IsCylindricalWiener 𝓕 P W → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      RareAt D k R P W c C → ∀ m : ℕ,
      let j := m + 1
      let N := R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
        {x | R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x}
      AEMeasurable (R.firstForecast D k W (j + 1)) P →
      (condLExp (R.H D k W j) P (absMomentIntegrand (2 * p) (R.firstForecast D k W (j + 1))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (Cp * R.T₂ D k W j x ^ (-4 * p))) →
      condLExp (R.G m) P (N.indicator (absMomentIntegrand p (R.firstForecast D k W (j + 1))))
        ≤ᵐ[P] fun _ => ENNReal.ofReal M := by
  obtain ⟨M₀, hM₀, hPoly⟩ := rareErrors_polynomial_exp hc hℓ
    (show 0 ≤ 4 * p by positivity)
  refine ⟨Cp + C * M₀, by positivity, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hW hRun hRare m j N hFirst hMoment
  let A := R.whole D W j
  let L := fun x => (R.state j x).val.2
  let L' := R.forecastLevel D k W j
  let M : Set Ω := A ∩ {x | L x = A.indicator L' x}
  let B := (R.whole D W (j + 1))ᶜ
  let I : Ω → ℝ≥0∞ := B.indicator (fun _ => 1)
  let F := absMomentIntegrand p (R.firstForecast D k W (j + 1))
  let b := fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-4 * p))
  obtain ⟨hGH, hH, _, _, hL', hT₂, _, _, hPos, _⟩ := hRun.2.1 m
  have hb : Measurable[R.H D k W j] b := by
    exact (hT₂.coe_nnreal_real.pow_const _).ennreal_ofReal
  have hAbs : AEMeasurable (fun x => |R.firstForecast D k W (j + 1) x|) P :=
    continuous_abs.measurable.comp_aemeasurable hFirst
  have hF : AEMeasurable F P := hAbs.ennreal_ofReal.pow_const _
  have hbA : Measurable[R.G j] (A.indicator b) :=
    rareErrors_measurable_on_whole hW hRun.1 m hb
  have hM : MeasurableSet[R.G j] M := (rareErrors_measurable_whole hRun.1 m).inter
    (measurableSet_eq_fun (rareErrors_measurable_level.comp (hRun.1.2.2.2.1 j).1)
      (rareErrors_measurable_on_whole hW hRun.1 m hL'))
  have hShort : MeasurableSet[mΩ] B := R.G.le _ _ (rareErrors_measurable_whole hRun.1 j).compl
  have hI : AEMeasurable I P := (measurable_const.indicator hShort).aemeasurable
  have hcond₁ : condLExp (R.H D k W j) P (fun x => (b x)⁻¹ * (F x) ^ 2) ≤ᵐ[P]
      fun _ => ENNReal.ofReal Cp := by
    have he : (fun x => (F x) ^ (2 : ℕ)) =
        absMomentIntegrand (2 * p) (R.firstForecast D k W (j + 1)) := by
      funext x
      simp only [F, absMomentIntegrand, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        Nat.cast_ofNat, mul_comm p]
    change condLExp (R.H D k W j) P (fun x => (b x)⁻¹ * (fun y => (F y) ^ (2 : ℕ)) x) ≤ᵐ[P] _
    rw [he]
    have h := rareErrors_condWeight hH (hAbs.ennreal_ofReal.pow_const (2 * p)) hb.inv hMoment
    refine h.trans ?_
    filter_upwards [hPos] with x hx
    have hpos : 0 < R.T₂ D k W j x := NNReal.coe_pos.mpr hx.1
    have hb₀ : b x ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne'
    change (b x)⁻¹ * ENNReal.ofReal (Cp * R.T₂ D k W j x ^ (-4 * p)) ≤ _
    rw [ENNReal.ofReal_mul hCp.le, ← show _ = b x from rfl, mul_left_comm,
      ENNReal.inv_mul_cancel hb₀ ENNReal.ofReal_ne_top, mul_one]
  have hcond₂ : condLExp (R.G j) P (fun x => b x * N.indicator (fun _ => 1) x) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (C * M₀) := by
    have hMask : (fun x => b x * N.indicator (fun _ => 1) x) =ᵐ[P]
        (fun x => M.indicator (A.indicator b) x * I x) := by
      filter_upwards [nextCap_eq_forecast hRun.2.1 m] with x hcap
      by_cases hA : x ∈ A
      · by_cases hL : L x = L' x
        · have hM' : x ∈ M := ⟨hA, by
            change L x = A.indicator L' x
            rwa [indicator_of_mem hA]⟩
          have hN : x ∈ N ↔ x ∈ B := by
            change (x ∈ A ∧ L x = L' x) ∧ R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x ↔
              R.τNN D W (j + 1) x ≠ R.TNN (j + 1) x
            rw [← hcap hA hL]
            simp only [hA, hL, true_and, j]
          change _ = M.indicator (A.indicator b) x * B.indicator (fun _ => 1) x
          rw [indicator_of_mem hM', indicator_of_mem hA]
          by_cases hB : x ∈ B
          · rw [indicator_of_mem hB, indicator_of_mem (hN.mpr hB)]
          · rw [indicator_of_notMem hB, indicator_of_notMem (fun h => hB (hN.mp h))]
        · have hn : x ∉ N := fun h => hL h.1.2
          have hm : x ∉ M := fun h => hL ((indicator_of_mem hA L').symm ▸ h.2)
          simp only [indicator_of_notMem hn, indicator_of_notMem hm, mul_zero, zero_mul]
      · have hn : x ∉ N := fun h => hA h.1.1
        have hm : x ∉ M := fun h => hA h.1
        simp only [indicator_of_notMem hn, indicator_of_notMem hm, mul_zero, zero_mul]
    refine (condLExp_congr_ae (mΩ := R.G j) hMask).le.trans ?_
    have htail := (hRare.2.2 j).2.2.1
    refine (rareErrors_condWeight (R.G.le j) hI (hbA.indicator hM) htail).trans ?_
    filter_upwards [nextCap_eq_forecast hRun.2.1 m, hPos] with x hcap hx
    by_cases hm : x ∈ M
    · have hA := hm.1
      have hL : L x = L' x := by
        have he : L x = A.indicator L' x := hm.2
        rwa [indicator_of_mem hA] at he
      have hT : R.T (j + 1) x = R.T₂ D k W j x := congrArg (fun u : ℝ≥0 => (u : ℝ)) (hcap hA hL)
      have ht : 0 < R.T₂ D k W j x := NNReal.coe_pos.mpr hx.1
      rw [indicator_of_mem hm, indicator_of_mem hA, hT]
      change ENNReal.ofReal (R.T₂ D k W j x ^ (-4 * p)) * ENNReal.ofReal
        (C * Real.exp (-c * R.T₂ D k W j x ^ (-lambda1Of ϰ))) ≤ _
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := hPoly (R.T₂ D k W j x)⁻¹ (inv_nonneg.mpr ht.le)
      rw [Real.inv_rpow ht.le, Real.inv_rpow ht.le,
        ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le] at hh
      simp only [← neg_mul] at hh
      calc
        _ = C * (R.T₂ D k W j x ^ (-4 * p) *
            Real.exp (-c * R.T₂ D k W j x ^ (-lambda1Of ϰ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hC.le
    · simp only [indicator_of_notMem hm, zero_mul, zero_le]
  have hb₀ : ∀ᵐ x ∂P, b x ≠ 0 := hPos.mono fun _ hx =>
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hx.1) _)).ne'
  have hb₁ : ∀ᵐ x ∂P, b x ≠ ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  have h := rareErrors_bound_weightedIndicator hGH hH (R.G.mono (Nat.le_succ m)) (R.G.le j)
    hF ((hb.mono hH le_rfl).aemeasurable) hb₀ hb₁ hcond₁ hcond₂
  simpa only [ENNReal.ofReal_add hCp.le (mul_nonneg hC.le hM₀.le)] using h

/-- Internal (#98; F). The forecast discarded on next shortening has bounded
moments by the unrestricted forecast estimate and J12's shortening tail. The
forecast cap is pulled out of the stopped history only on previous completion. -/
theorem rareErrors_forecast_next_shortening (c C Cp p : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hCp : 0 < Cp) (hp : 0 < p) (hℓ : 0 < lambda1Of ϰ) :
    ∃ M > (0 : ℝ), ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      IsCylindricalWiener 𝓕 P W → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      RareAt D k R P W c C → ∀ m : ℕ,
      let j := m + 1
      let N := R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
        {x | R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x}
      AEMeasurable (R.firstForecast D k W (j + 1)) P →
      (condLExp (R.H D k W j) P (absMomentIntegrand (2 * p) (R.firstForecast D k W (j + 1))) ≤ᵐ[P]
        fun x => ENNReal.ofReal (Cp * R.T₂ D k W j x ^ (-4 * p))) →
      condLExp (R.G m) P (N.indicator (absMomentIntegrand p (R.firstForecast D k W (j + 1))))
        ≤ᵐ[P] fun _ => ENNReal.ofReal M :=
  (rareErrors_forecast_next_shortening_uniform (S := S) (χ := χ) (a := a) (ε := ε) (δ := δ)
    (γ₀ := γ₀) c C Cp p hc hC hCp hp hℓ).imp fun _ h => ⟨h.1, h.2 (ρ := ρ)⟩

/-- Internal (#98; F). At the preceding history, the actual energy has uniform
moments on disagreement of the completion and level tests. -/
theorem rareErrors_actual_energy_on_mismatch (c C M K p : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hM : 0 < M) (hK : 0 ≤ K) (hp : 0 < p) (ha : 0 < a) :
    ∃ J > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      IsModifiedRun D k χ ρ P 𝓕 W b₀ R → RareAt D k R P W c C →
      (∀ m : ℕ, ∀ᵐ x ∂P, R.X k (m + 1) x ≤ M * R.τ D W (m + 1) x ^ (-40 : ℝ)) →
      (∀ m : ℕ, condLExp (R.G m) P ((R.whole D W (m + 1))ᶜ.indicator
        (fun x => ENNReal.ofReal (R.τ D W (m + 1) x ^ (-(40 * p))))) ≤ᵐ[P]
          fun _ => ENNReal.ofReal K) →
      ∀ m : ℕ, let j := m + 1
      let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
      condLExp (R.G m) P (A.indicator (fun x => ENNReal.ofReal (R.X k j x ^ p))) ≤ᵐ[P]
        fun _ => ENNReal.ofReal J := by
  obtain ⟨J₀, hJ₀, hPoly⟩ := rareErrors_polynomial_exp hc (show 0 < a / 5 by positivity) hp.le
  refine ⟨M ^ p * K + C * J₀, by positivity, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hRun hRare hXinv hShort m j A
  let B := R.whole D W j
  let E := B ∩ R.excess D k W j
  let Y := fun x => ENNReal.ofReal (R.τ D W j x ^ (-(40 * p)))
  let X := fun x => ENNReal.ofReal (R.X k j x ^ p)
  let X' := fun x => ENNReal.ofReal (R.Xstar D k W j x ^ p)
  have hτ := ((hRun.1.2.2.2.1 m).2.2.2.1.mono (R.G.le j) le_rfl).coe_nnreal_real
  have hY : Measurable[mΩ] Y := (hτ.pow_const _).ennreal_ofReal
  have hB : MeasurableSet[mΩ] B := R.G.le _ _ (rareErrors_measurable_whole hRun.1 m)
  have h₁ := rareErrors_condWeight (R.G.le m) (hY.indicator hB.compl).aemeasurable
    (measurable_const (a := ENNReal.ofReal (M ^ p))) (hShort m)
  have hH := hRun.2.1 m
  have hXm : Measurable[R.H D k W j] X' :=
    (hH.2.2.2.2.2.2.1.ennreal_toReal.pow_const _).ennreal_ofReal
  have hE : MeasurableSet[mΩ] E := hB.inter
    (measurableSet_lt (hH.2.2.2.2.1.mono hH.2.1 le_rfl)
      ((rareErrors_measurable_level.comp (hRun.1.2.2.2.1 j).1).mono (R.G.le _) le_rfl))
  have h₀ : A.indicator X ≤ᵐ[P]
      (fun x => ENNReal.ofReal (M ^ p) * Bᶜ.indicator Y x) +
      (fun x => X' x * E.indicator (1 : Ω → ℝ≥0∞) x) := by
    filter_upwards [hXinv m, hH.2.2.2.2.2.2.2.2.2, rareErrors_level_energy hRun.1 m]
      with x hx hEq hL
    by_cases hA : x ∈ A
    · rw [indicator_of_mem hA]
      by_cases hB : x ∈ B
      · obtain ⟨hAeq, hHeq⟩ := hEq hB
        have hX : R.X k j x = R.Xstar D k W j x := by
          simp only [j, ModifiedRun.X, ModifiedRun.XENN, ModifiedRun.Xstar, ModifiedRun.XstarENN,
            hAeq, hHeq]
        have hL₁ : 1 ≤ (R.state j x).val.2 := (R.state j x).property.1
        have hL₀ : (0 : ℝ) ≤ R.L j x := Nat.cast_nonneg _
        have hRoot : R.Xstar D k W j x ^ (1 / 10 : ℝ) ≤ R.L j x := by
          rw [← hX]
          refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hL (by norm_num)).trans_eq ?_
          rw [← Real.rpow_mul hL₀, show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one]
        have hLe : R.forecastLevel D k W j x ≤ (R.state j x).val.2 :=
          max_le hL₁ (Nat.ceil_le.mpr hRoot)
        have hNe : (R.state j x).val.2 ≠ R.forecastLevel D k W j x := fun he => hA ⟨hB, he⟩
        have hEx : x ∈ E := ⟨hB, lt_of_le_of_ne hLe (Ne.symm hNe)⟩
        change X x ≤ ENNReal.ofReal (M ^ p) * Bᶜ.indicator Y x + X' x * E.indicator 1 x
        rw [indicator_of_mem hEx, Pi.one_apply, mul_one, show X x = X' x by simp [X, X', hX]]
        exact le_add_self
      · change X x ≤ ENNReal.ofReal (M ^ p) * Bᶜ.indicator Y x + X' x * E.indicator 1 x
        rw [indicator_of_mem hB]
        refine le_trans ?_ le_self_add
        dsimp only [X, Y]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
        apply ENNReal.ofReal_le_ofReal
        have ht : 0 ≤ R.τ D W j x := NNReal.coe_nonneg _
        refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hx hp.le).trans_eq ?_
        rw [Real.mul_rpow hM.le (Real.rpow_nonneg ht _), ← Real.rpow_mul ht, neg_mul]
    · simp only [indicator_of_notMem hA, zero_le]
  have h₂ := rareErrors_condWeight hH.2.1 (measurable_const.indicator hE).aemeasurable hXm
    (hRare.2.2 m).2.2.2.2.2
  have h₂' : condLExp (R.H D k W j) P (fun x => X' x * E.indicator 1 x) ≤ᵐ[P]
      fun _ => ENNReal.ofReal (C * J₀) := by
    refine h₂.trans (ae_of_all _ fun x => ?_)
    change ENNReal.ofReal (R.Xstar D k W j x ^ p) * (ENNReal.ofReal C *
      ENNReal.ofReal (Real.exp (-c * R.Xstar D k W j x ^ (a / 5)))) ≤ _
    have hN : 0 ≤ R.Xstar D k W j x := ENNReal.toReal_nonneg
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN _), ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hPoly _ hN) hC.le)
  have h := rareErrors_condAddBound (aemeasurable_const.mul (hY.indicator hB.compl).aemeasurable)
    h₀ h₁ (rareErrors_towerBound hH.1 hH.2.1 h₂')
  refine h.trans (ae_of_all _ fun _ => ?_)
  change ENNReal.ofReal (M ^ p) * ENNReal.ofReal K + ENNReal.ofReal (C * J₀) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Internal (#98; F). Combine J9 and J10 at orders at least two. -/
theorem rareErrors_endpoint_moments (hRun : PartialData D k P 𝓕 W R) {C : ℝ} {Cs : ℝ → ℝ}
    (hCompleted : CompletedAt D k R P W C) (hShortened : ShortenedAt D k R P W Cs)
    (q : ℝ) (hq : 2 ≤ q) (m : ℕ) :
    AEMeasurable (endpointNormPowerSum D k R W q m) P ∧
      condLExp (R.G m) P (endpointNormPowerSum D k R W q m) ≤ᵐ[P]
        fun _ => ENNReal.ofReal ((C * Real.sqrt q) ^ q + Cs q) := by
  let j := m + 1
  let A := R.whole D W j
  let F := endpointNormPowerSum D k R W q m
  obtain ⟨hF, hFbd⟩ := hCompleted.2 m q hq
  obtain ⟨hCs, hShort⟩ := hShortened q (one_le_two.trans hq)
  obtain ⟨hS, hSbd⟩ := hShort m
  have hSplit : F = A.indicator F + Aᶜ.indicator F := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hGH := hRun m
  have hG := rareErrors_towerBound hGH.1 hGH.2.1 hFbd
  constructor
  · exact (hF.add hS).congr (ae_of_all _ fun x => congrFun hSplit.symm x)
  · have h := rareErrors_condAddBound hF (ae_of_all P fun x => (congrFun hSplit x).le) hG hSbd
    refine h.trans (ae_of_all _ fun _ => ?_)
    change ENNReal.ofReal ((C * Real.sqrt q) ^ q) + ENNReal.ofReal (Cs q) ≤ _
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg (mul_nonneg hCompleted.1.le (Real.sqrt_nonneg _)) _)
      hCs.le]

omit [IsProbabilityMeasure P] in
private theorem rareErrors_level_pointwise (hRun : RunData D k χ ρ P 𝓕 W b₀ R)
    {C₀ Krough C : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hBasic : ModifiedBasicAt D k R P W C₀ C) (hC : 0 < C) (hγ : 0 ≤ k.γ₁)
    (ha : 0 < a) (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) (p : ℝ) (hp : 0 < p) (m : ℕ) :
    let j := m + 1
    let q := max 2 (p / a)
    let K := 2 ^ p * (1 + 2 ^ (p / a) * (1 + C ^ (p / a)))
    let N := endpointNormPowerSum D k R W q m
    (fun x => ENNReal.ofReal (R.L j x) ^ p) ≤ᵐ[P]
      (fun x => ENNReal.ofReal K * (ENNReal.ofReal (R.X k j x) ^ (p / 10))) +
      (fun x => ENNReal.ofReal K * (1 + N x)) := by
  intro j q K N
  have hK : 0 < K := by dsimp only [K]; positivity
  have hq₀ : 0 ≤ q := zero_le_two.trans (le_max_left _ _)
  filter_upwards [rareErrors_level_upper hRun hOrd hBasic hC hγ ha hκ hε hδ m] with x hx
  let z := (R.state j x).val.1
  let i := R.runInput W m x
  let A₀ := globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus (endpointLinear D k i)
  let H₀ := globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
    ε δ (rOf ϰ) γ₀ z.Aplus ((D.base.path i).Z (R.τ D W j x))
  have hL : 0 ≤ R.L j x := Nat.cast_nonneg _
  have h := rareErrors_level_power ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hC.le hL ha hp (show R.L j x ≤ 1 + max (R.X k j x ^ (1 / 10 : ℝ))
      ((max A₀.toReal H₀.toReal + C) ^ a⁻¹) from hx)
  have hX₀ : 0 ≤ R.X k j x := ENNReal.toReal_nonneg
  calc
    _ = ENNReal.ofReal (R.L j x ^ p) := ENNReal.ofReal_rpow_of_nonneg hL hp.le
    _ ≤ ENNReal.ofReal (K * (R.X k j x ^ (p / 10) + (1 + A₀.toReal ^ q + H₀.toReal ^ q))) :=
      ENNReal.ofReal_le_ofReal h
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_add (Real.rpow_nonneg hX₀ _)
        (by positivity), mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq₀,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq₀]
      change ENNReal.ofReal K * ENNReal.ofReal (R.X k j x ^ (p / 10)) + _ ≤
        ENNReal.ofReal K * (ENNReal.ofReal (R.X k j x) ^ (p / 10)) +
          ENNReal.ofReal K * (1 + (A₀ ^ q + H₀ ^ q))
      rw [← ENNReal.ofReal_rpow_of_nonneg hX₀ (by positivity : 0 ≤ p / 10), ← add_assoc]
      gcongr <;> exact ENNReal.ofReal_toReal_le

/-- Internal (#98; F). The completed and shortened endpoint linear moments
give the conditional level moment at the preceding stopped history. -/
theorem rareErrors_level_moment (C₀ Krough C Cc : ℝ) (Cs : ℝ → ℝ) (p : ℝ)
    (hC : 0 < C) (hCc : 0 < Cc) (hCs : ∀ q ≥ 1, 0 < Cs q) (hp : 0 < p) (ha : 0 < a)
    (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      0 ≤ k.γ₁ → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      (∀ {E : Set (Input S ϰ a ε δ γ₀)}, OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
        ModifiedBasicAt D k R P W C₀ C → CompletedAt D k R P W Cc →
        ShortenedAt D k R P W Cs → ∀ m : ℕ,
        condMoment P (R.G m) p (R.L (m + 1)) ≤ᵐ[P] fun x => ENNReal.ofReal M *
          condMoment P (R.G m) (p / 10) (R.X k (m + 1)) x + ENNReal.ofReal M) := by
  let q := max 2 (p / a)
  let Cp := (Cc * Real.sqrt q) ^ q + Cs q
  let K := 2 ^ p * (1 + 2 ^ (p / a) * (1 + C ^ (p / a)))
  let M := K * (1 + Cp)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hq : 2 ≤ q := le_max_left _ _
  have hCs' := hCs q (one_le_two.trans hq)
  have hCq : 0 < Cp := by dsimp only [Cp]; positivity
  refine ⟨M, by dsimp only [M]; positivity, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hγ hRun E hOrd hBasic hCompleted hShortened m
  let j := m + 1
  let X := fun x => ENNReal.ofReal (R.X k j x) ^ (p / 10)
  let N := endpointNormPowerSum D k R W q m
  have hX : AEMeasurable X P := ((hRun.2.2.1 j).2.mono (R.G.le j) le_rfl).ennreal_toReal
    |>.ennreal_ofReal |>.pow_const _ |>.aemeasurable
  obtain ⟨hN, hBound⟩ := rareErrors_endpoint_moments hRun.2.1 hCompleted hShortened q hq m
  have hPoint := rareErrors_level_pointwise hRun.1 hOrd hBasic hC hγ ha hκ hε hδ p hp m
  have h₁ := condLExp_mul_of_measurable_left (R.G.le m)
    (measurable_const (a := ENNReal.ofReal K)) hX
  have hN' : condLExp (R.G m) P (fun x => 1 + N x) ≤ᵐ[P]
      fun _ => 1 + ENNReal.ofReal Cp := by
    refine (condLExp_add_left (mΩ := R.G m) N aemeasurable_const).le.trans ?_
    rw [condLExp_const (R.G.le m) P 1]
    exact hBound.mono (fun _ h => add_le_add_right h 1)
  have h₂ := rareErrors_condWeight (R.G.le m) (aemeasurable_const.add hN)
    (measurable_const (a := ENNReal.ofReal K)) hN'
  have hd := rareErrors_condAddBound (aemeasurable_const.mul hX) hPoint h₁.le h₂
  refine hd.trans ?_
  have hKM : K ≤ M := le_mul_of_one_le_right hK.le (by linarith)
  filter_upwards with x
  change ENNReal.ofReal K * condLExp (R.G m) P X x + ENNReal.ofReal K * (1 + ENNReal.ofReal Cp) ≤ _
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hCq.le,
    ← ENNReal.ofReal_mul hK.le]
  exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hKM) le_rfl) le_rfl

/-- Internal (#98; F). The actual cap has a bounded inverse moment on the
completion-and-level mismatch, using the restricted energy moment and both
endpoint linear moments. -/
theorem rareErrors_actual_cap_on_mismatch (C₀ Krough C Cc J p : ℝ) (Cs : ℝ → ℝ)
    (hC : 0 < C) (hCc : 0 < Cc) (hJ : 0 ≤ J) (hCs : ∀ q ≥ 1, 0 < Cs q) (hp : 0 < p)
    (ha : 0 < a) (hκ : kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      0 ≤ k.γ₁ → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      (∀ {E : Set (Input S ϰ a ε δ γ₀)}, OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
        ModifiedBasicAt D k R P W C₀ C → CompletedAt D k R P W Cc → ShortenedAt D k R P W Cs →
        (∀ b : RestartState S ϰ a ε δ γ₀, (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤
          2 / ε * (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal +
            δ⁻¹ + ε⁻¹ + (b.val.2 : ℝ)) →
        ∀ m : ℕ, let j := m + 1
        let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
        (condLExp (R.G m) P (A.indicator (fun x => ENNReal.ofReal (R.X k j x ^ p))) ≤ᵐ[P]
          fun _ => ENNReal.ofReal J) →
        condLExp (R.G m) P (A.indicator (fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-p)))) ≤ᵐ[P]
          fun _ => ENNReal.ofReal M) := by
  let q := max 2 (p / a)
  let K := 2 ^ p * (1 + 2 ^ (p / a) * (1 + C ^ (p / a)))
  let B := 2 / ε + δ⁻¹ + ε⁻¹ + 1
  let Q := B ^ p * (2 ^ p * (1 + 2 ^ p))
  let Cq := (Cc * Real.sqrt q) ^ q + Cs q
  have hε₀ := hε.1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hq : 2 ≤ q := le_max_left _ _
  have hCs' := hCs q (one_le_two.trans hq)
  have hCq : 0 < Cq := by dsimp only [Cq]; positivity
  refine ⟨Q * (1 + K) * (2 + J + Cq), by positivity, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hγ hRun E hOrd hBasic hCompl hShort hCap m j A hX
  let X := fun x => ENNReal.ofReal (R.X k j x ^ p)
  let N := endpointNormPowerSum D k R W q m
  let F := fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-p))
  have hPast := hRun.2.1 m
  have hA : MeasurableSet[mΩ] A := ((R.G.le _ _ (rareErrors_measurable_whole hRun.1 m)).inter
    (measurableSet_eq_fun ((rareErrors_measurable_level.comp (hRun.1.2.2.2.1 j).1).mono
      (R.G.le _) le_rfl) (hPast.2.2.2.2.1.mono hPast.2.1 le_rfl))).compl
  have hXm : Measurable[mΩ] X := ((hRun.2.2.1 j).2.mono (R.G.le j) le_rfl).ennreal_toReal
    |>.pow_const _ |>.ennreal_ofReal
  obtain ⟨hN, hNm⟩ := rareErrors_endpoint_moments hRun.2.1 hCompl hShort q hq m
  have hPoint : A.indicator F ≤ᵐ[P]
      fun x => ENNReal.ofReal (Q * (1 + K)) * (2 + A.indicator X x + N x) := by
    filter_upwards [rareErrors_level_pointwise hRun.1 hOrd hBasic hC hγ ha hκ hε hδ p hp m]
      with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h]
      have hX₀ : 0 ≤ R.X k j x := ENNReal.toReal_nonneg
      have hL₀ : 0 ≤ R.L j x := Nat.cast_nonneg _
      have ht : 0 ≤ R.T (j + 1) x := NNReal.coe_nonneg _
      have hI : (R.T (j + 1) x)⁻¹ ≤ B * (1 + R.X k j x + R.L j x) := by
        have hh := hCap (R.state j x)
        change (R.T (j + 1) x)⁻¹ ≤ 2 / ε * R.X k j x + δ⁻¹ + ε⁻¹ + R.L j x at hh
        refine hh.trans ?_
        calc
          _ = 2 / ε * R.X k j x + (δ⁻¹ + ε⁻¹) + R.L j x := by ring
          _ ≤ B * R.X k j x + B + B * R.L j x := by
            refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ hX₀) ?_) ?_
            · dsimp only [B]
              linarith only [inv_nonneg.mpr hδ.le, inv_nonneg.mpr hε₀.le]
            · dsimp only [B]
              linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₀.le]
            · exact le_mul_of_one_le_left hL₀ (by
                dsimp only [B]
                linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₀.le,
                  inv_nonneg.mpr hδ.le, inv_nonneg.mpr hε₀.le])
          _ = _ := by ring
      have hbase := Real.rpow_le_rpow (inv_nonneg.mpr ht) hI hp.le
      rw [Real.inv_rpow ht, ← Real.rpow_neg ht, Real.mul_rpow hB.le (by positivity)] at hbase
      have hF : F x ≤ ENNReal.ofReal Q * (1 + X x + ENNReal.ofReal (R.L j x) ^ p) := by
        dsimp only [F, X]
        rw [ENNReal.ofReal_rpow_of_nonneg hL₀ hp.le, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hX₀ _),
          ← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg hL₀ _),
          ← ENNReal.ofReal_mul hQ.le]
        apply ENNReal.ofReal_le_ofReal
        rw [show Q * (1 + R.X k j x ^ p + R.L j x ^ p) =
          B ^ p * ((2 ^ p * (1 + 2 ^ p)) * (1 + R.X k j x ^ p + R.L j x ^ p)) by
          dsimp only [Q]; ring]
        refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hB.le _))
        rw [show 1 + R.X k j x + R.L j x = 1 + (R.X k j x + R.L j x) by ring]
        refine (rareErrors_addPower zero_le_one (add_nonneg hX₀ hL₀) hp.le).trans ?_
        rw [Real.one_rpow]
        have hh := rareErrors_addPower hX₀ hL₀ hp.le
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [hh, Real.rpow_nonneg hX₀ p, Real.rpow_nonneg hL₀ p,
          Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
      have hPower : ENNReal.ofReal (R.X k j x) ^ (p / 10) ≤ 1 + X x := by
        rw [ENNReal.ofReal_rpow_of_nonneg hX₀ (by positivity), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hX₀ _)]
        exact ENNReal.ofReal_le_ofReal
          (rareErrors_rpow_le_one_add hX₀ (by positivity) (by linarith))
      have hLv : ENNReal.ofReal (R.L j x) ^ p ≤ ENNReal.ofReal K * (2 + X x + N x) := by
        change ENNReal.ofReal (R.L j x) ^ p ≤ ENNReal.ofReal K *
          (ENNReal.ofReal (R.X k j x) ^ (p / 10)) + ENNReal.ofReal K * (1 + N x) at hx
        refine hx.trans ?_
        rw [← mul_add]
        refine mul_le_mul' le_rfl ((add_le_add hPower le_rfl).trans_eq ?_)
        rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num]
        ac_rfl
      refine hF.trans ?_
      rw [ENNReal.ofReal_mul hQ.le, ENNReal.ofReal_add zero_le_one hK.le, ENNReal.ofReal_one,
        mul_assoc (ENNReal.ofReal Q)]
      apply mul_le_mul' le_rfl
      rw [add_mul, one_mul]
      exact add_le_add ((add_le_add (by norm_num) le_rfl).trans le_self_add) hLv
    · simp only [indicator_of_notMem h, zero_le]
  have hSum := rareErrors_condAddBound (aemeasurable_const.add (hXm.indicator hA).aemeasurable)
    (F := fun x => 2 + A.indicator X x + N x) (ae_of_all P fun _ => le_rfl)
    (rareErrors_condAddBound aemeasurable_const (ae_of_all P fun _ => le_rfl)
      (rareErrors_condBound (R.G.le m) (ae_of_all P fun _ => le_rfl)) hX) hNm
  have hPull := rareErrors_condWeight (R.G.le m)
    ((aemeasurable_const.add (hXm.indicator hA).aemeasurable).add hN)
    (measurable_const (a := ENNReal.ofReal (Q * (1 + K)))) hSum
  refine (condLExp_mono hPoint).trans (hPull.trans (ae_of_all _ fun _ => ?_))
  change ENNReal.ofReal (Q * (1 + K)) * (2 + ENNReal.ofReal J + ENNReal.ofReal Cq) ≤ _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by norm_num) hJ,
    ← ENNReal.ofReal_add (by positivity) hCq.le, ← ENNReal.ofReal_mul (by positivity)]

/-- Internal (#98; F). J12 and E bound the discarded forecast and the
inverse forecast-cap moment on completion-and-level mismatch. -/
theorem rareErrors_forecast_disagreement_of_moments (c C Dcap p : ℝ) (Cp : ℝ → ℝ)
    (hc : 0 < c) (hC : 0 < C) (hDcap : 0 < Dcap) (hp : 1 ≤ p)
    (hCp : ∀ q ≥ 1, 0 < Cp q) (ha : 0 < a) (hℓ : 0 < lambda1Of ϰ) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      IsCylindricalWiener 𝓕 P W → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
      RareAt D k R P W c C → UnrestrictedAt D k R P W Cp →
      (∀ m x, R.T (m + 1) x ≤ 1) →
      (∀ m : ℕ, ∀ᵐ x ∂P, (R.T₂ D k W (m + 1) x)⁻¹ ≤ Dcap * (1 + R.Xstar D k W (m + 1) x)) →
      ∀ m : ℕ, (condLExp (R.G m) P ((R.agree D k W (m + 1))ᶜ.indicator
        (absMomentIntegrand p (R.firstForecast D k W (m + 2)))) ≤ᵐ[P]
          fun _ => ENNReal.ofReal M) ∧
        condLExp (R.G m) P ((R.whole D W (m + 1) ∩
          {x | (R.state (m + 1) x).val.2 = R.forecastLevel D k W (m + 1) x})ᶜ.indicator
          (fun x => ENNReal.ofReal (R.T₂ D k W (m + 1) x ^ (-2 * p)))) ≤ᵐ[P]
          fun _ => ENNReal.ofReal M := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hCpP := hCp p hp
  let q := 4 * p
  let r := 10 * q
  have hq : 1 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r, q]; positivity
  let K := (Cp p + 1) * Dcap ^ q
  let J := K * 2 ^ q * (1 + Cp q)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hCpQ := hCp q hq
  have hJ : 0 < J := by dsimp only [J]; positivity
  obtain ⟨M₁, hM₁, hTail₁⟩ := rareErrors_condTail.{uLaw} c (lambda1Of ϰ) r hc hℓ hr
  obtain ⟨M₂, hM₂, hTail₂⟩ := rareErrors_condTail.{uLaw} c (a / 5) q hc (by positivity)
    (zero_le_one.trans hq)
  obtain ⟨M₃, hM₃, hNext⟩ := rareErrors_forecast_next_shortening_uniform
    (S := S) (χ := χ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀) c C (Cp p) p hc hC hCpP hp₀ hℓ
  refine ⟨(J + C * M₁) + (K + C * M₂) + M₃, by positivity, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hW hRun hRare hE hT₁ hInv m
  let j := m + 1
  let X := R.Xstar D k W j
  let F := absMomentIntegrand p (R.firstForecast D k W (j + 1))
  let U := fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-2 * p))
  let f := fun x => max (F x) (U x)
  let F₂ := fun x => (f x) ^ (2 : ℕ)
  let A := R.whole D W j
  let B := A ∩ R.excess D k W j
  let N := A ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x} ∩
      {x | R.τNN D W (j + 1) x ≠ R.T₂NN D k W j x}
  obtain ⟨hGH, hH, _, _, hL', ht₂, hX, _, hPos, _⟩ := hRun.2.1 m
  have hXm : Measurable[R.H D k W j, borel ℝ] X := hX.ennreal_toReal
  have hA : MeasurableSet[mΩ] A := R.G.le _ _ (rareErrors_measurable_whole hRun.1 m)
  have hB : MeasurableSet[mΩ] B := hA.inter (measurableSet_lt (hL'.mono hH le_rfl)
    ((rareErrors_measurable_level.comp (hRun.1.2.2.2.1 j).1).mono (R.G.le _) le_rfl))
  obtain ⟨_, _, hFirst, _, _, hAnalytic⟩ := (hE p hp).2 m
  have hF : AEMeasurable F P :=
    (continuous_abs.measurable.comp_aemeasurable hFirst).ennreal_ofReal.pow_const _
  have hU : Measurable[R.H D k W j] U := (ht₂.coe_nnreal_real.pow_const _).ennreal_ofReal
  have hf : AEMeasurable f P := hF.max ((hU.mono hH le_rfl).aemeasurable)
  have hSq : (fun x => (F x) ^ (2 : ℕ)) =
      absMomentIntegrand (2 * p) (R.firstForecast D k W (j + 1)) := by
    funext x
    simp only [F, absMomentIntegrand, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat, mul_comm p]
  have hCapSq : (fun x => (U x) ^ (2 : ℕ)) =
      (fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-4 * p))) := by
    funext x
    have ht₀ : 0 ≤ R.T₂ D k W j x := NNReal.coe_nonneg _
    dsimp only [U]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht₀ _), ← Real.rpow_natCast,
      ← Real.rpow_mul ht₀, show (-2 * p) * (↑(2 : ℕ) : ℝ) = -4 * p by push_cast; ring]
  have hMoment : condLExp (R.H D k W j) P F₂ ≤ᵐ[P] fun x =>
      ENNReal.ofReal ((Cp p + 1) * R.T₂ D k W j x ^ (-4 * p)) := by
    have hAmeas := hF.pow_const (2 : ℕ)
    have hFirstSq : condLExp (R.H D k W j) P (fun x => (F x) ^ (2 : ℕ)) ≤ᵐ[P]
        fun x => ENNReal.ofReal (Cp p * R.T₂ D k W j x ^ (-4 * p)) := by
      rw [hSq]
      exact hAnalytic
    have hCapCond : condLExp (R.H D k W j) P (fun x => (U x) ^ (2 : ℕ)) ≤ᵐ[P]
        fun x => (U x) ^ (2 : ℕ) := by
      rw [condLExp_eq_self hH P (hU.pow_const (2 : ℕ))]
    have hL := rareErrors_condAddBound hAmeas (F := F₂) (ae_of_all P fun x => by
      change (max (F x) (U x)) ^ (2 : ℕ) ≤ (F x) ^ (2 : ℕ) + (U x) ^ (2 : ℕ)
      rcases le_total (F x) (U x) with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add)
      hFirstSq hCapCond
    refine hL.trans (ae_of_all P fun x => ?_)
    change ENNReal.ofReal (Cp p * R.T₂ D k W j x ^ (-4 * p)) + (U x) ^ (2 : ℕ) ≤ _
    have ht₀ : 0 ≤ R.T₂ D k W j x := NNReal.coe_nonneg _
    have he := Real.rpow_nonneg ht₀ (-4 * p)
    rw [congrFun hCapSq x, ← ENNReal.ofReal_add (mul_nonneg hCpP.le he) he]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  have hMomH : condLExp (R.H D k W j) P F₂ ≤ᵐ[P]
      fun x => ENNReal.ofReal (K * (1 + X x) ^ q) := by
    refine hMoment.trans ?_
    filter_upwards [hInv m, hPos] with x hx ht
    have ht₀ : 0 < R.T₂ D k W j x := NNReal.coe_pos.mpr ht.1
    have hX₀ : 0 ≤ X x := ENNReal.toReal_nonneg
    apply ENNReal.ofReal_le_ofReal
    rw [show -4 * p = -q by dsimp only [q]; ring, Real.rpow_neg ht₀.le,
      ← Real.inv_rpow ht₀.le]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr ht₀.le) hx
      (zero_le_one.trans hq)) (by positivity : 0 ≤ Cp p + 1)).trans_eq ?_
    rw [Real.mul_rpow hDcap.le (by positivity), ← mul_assoc]
  have hBM := hTail₂ hH hf hB hXm (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hC.le hK.le hMomH (by
    change condLExp (R.H D k W j) P (B.indicator (1 : Ω → ℝ≥0∞)) ≤ᵐ[P] _
    simpa only [A, B, X, j, ENNReal.ofReal_mul hC.le] using (hRare.2.2 m).2.2.2.2.2)
  have hBM' := rareErrors_towerBound hGH hH hBM
  have hTprev (x : Ω) : 0 ≤ (R.T j x)⁻¹ := inv_nonneg.mpr (NNReal.coe_nonneg _)
  let Z := fun x => (R.T j x)⁻¹
  have hZ : Measurable[R.G m, borel ℝ] Z := (hRun.1.2.2.2.1 m).2.1.coe_nnreal_real.inv
  let Y := fun x => R.XstarENN D k W j x ^ q
  obtain ⟨hEmeas, _, _, hEmom, _, _⟩ := (hE q hq).2 m
  have hY : AEMeasurable Y P := hEmeas.pow_const _
  have hDom : (fun x => ENNReal.ofReal (K * (1 + X x) ^ q)) ≤ᵐ[P]
      fun x => ENNReal.ofReal (K * 2 ^ q) * (1 + Y x) := ae_of_all _ fun x => by
    have hX₀ : 0 ≤ X x := ENNReal.toReal_nonneg
    change ENNReal.ofReal (K * (1 + X x) ^ q) ≤ ENNReal.ofReal (K * 2 ^ q) * (1 + Y x)
    calc
      _ ≤ ENNReal.ofReal (K * (2 ^ q * (1 + X x ^ q))) := by
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        simpa only [Real.one_rpow] using rareErrors_addPower zero_le_one hX₀ (zero_le_one.trans hq)
      _ ≤ _ := by
        have hh : 0 ≤ K * 2 ^ q := by positivity
        rw [← mul_assoc, ENNReal.ofReal_mul hh,
          ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hX₀ _), ENNReal.ofReal_one,
          ← ENNReal.ofReal_rpow_of_nonneg hX₀ (zero_le_one.trans hq)]
        exact mul_le_mul' le_rfl (add_le_add_right (ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le
          (zero_le_one.trans hq)) 1)
  have hY' : condLExp (R.G m) P (fun x => 1 + Y x) ≤ᵐ[P]
      fun x => 1 + ENNReal.ofReal (Cp q * R.T j x ^ (-10 * q)) := by
    refine (condLExp_add_left (mΩ := R.G m) Y aemeasurable_const).le.trans ?_
    rw [condLExp_const (R.G.le m) P 1]
    exact hEmom.mono (fun _ h => add_le_add_right h 1)
  have hMomG : condLExp (R.G m) P F₂ ≤ᵐ[P] fun x => ENNReal.ofReal (J * (1 + Z x) ^ r) := by
    have h := rareErrors_condWeight (R.G.le m) (aemeasurable_const.add hY)
      (measurable_const (a := ENNReal.ofReal (K * 2 ^ q))) hY'
    refine (condLExp_condLExp_of_le hGH hH F₂).symm.le.trans
      ((condLExp_mono (hMomH.trans hDom)).trans (h.trans ?_))
    filter_upwards [hRun.1.2.2.2.2 m] with x hx
    have ht : 0 < R.T j x := NNReal.coe_pos.mpr (hx.1.trans_le hx.2.1)
    have hz : 1 ≤ Z x := (one_le_inv₀ ht).2 (hT₁ m x)
    have hz₀ : 0 ≤ Z x := hTprev x
    have hzPow := Real.one_le_rpow hz hr
    have hCpow : 0 ≤ Cp q * R.T j x ^ (-10 * q) :=
      mul_nonneg hCpQ.le (Real.rpow_nonneg ht.le _)
    have hBase : R.T j x ^ (-10 * q) = Z x ^ r := by
      rw [show -10 * q = -r by dsimp only [r]; ring, Real.rpow_neg ht.le]
      exact (Real.inv_rpow ht.le _).symm
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hCpow,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * 2 ^ q)]
    apply ENNReal.ofReal_le_ofReal
    rw [hBase]
    calc
      _ ≤ (K * 2 ^ q) * (Z x ^ r + Cp q * Z x ^ r) := by gcongr
      _ = J * Z x ^ r := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz₀ (by linarith) hr) hJ.le
  have hAM := hTail₁ (R.G.le m) hf hA.compl hZ (ae_of_all _ hTprev) hC.le hJ.le hMomG (by
    filter_upwards [(hRare.2.2 m).2.2.1] with x hx
    change condLExp (R.G m) P (Aᶜ.indicator (1 : Ω → ℝ≥0∞)) x ≤
      ENNReal.ofReal (C * Real.exp (-c * (R.T j x)⁻¹ ^ lambda1Of ϰ))
    rw [Real.inv_rpow (show 0 ≤ R.T j x from NNReal.coe_nonneg _),
      ← Real.rpow_neg (show 0 ≤ R.T j x from NNReal.coe_nonneg _)]
    exact hx)
  have hNM := hNext hW hRun hRare m hFirst hAnalytic
  have hSplit : (R.agree D k W j)ᶜ.indicator F ≤ᵐ[P]
      Aᶜ.indicator f + (B.indicator f + N.indicator F) := by
    filter_upwards [(hRare.2.2 m).2.1] with x hx
    by_cases h : x ∈ (R.agree D k W j)ᶜ
    · rw [indicator_of_mem h]
      change F x ≤ Aᶜ.indicator f x + (B.indicator f x + N.indicator F x)
      rcases hx h with (hA | hB) | hN
      · rw [indicator_of_mem (show x ∈ Aᶜ from hA)]; exact (le_max_left _ _).trans le_self_add
      · rw [indicator_of_mem (show x ∈ B from hB)]
        exact (le_max_left _ _).trans (le_self_add.trans le_add_self)
      · rw [indicator_of_mem (show x ∈ N from hN)]; exact le_add_self.trans le_add_self
    · simp only [indicator_of_notMem h, zero_le]
  have hBC := rareErrors_condAddBound (hf.indicator hB) (ae_of_all P fun _ => le_rfl) hBM' hNM
  have hAll := rareErrors_condAddBound (hf.indicator hA.compl) hSplit hAM hBC
  constructor
  · refine hAll.trans (ae_of_all _ fun _ => ?_)
    simp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (by positivity) hM₃.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
  · let bad := (A ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
    have hDis : bad.indicator U ≤ᵐ[P] Aᶜ.indicator f + B.indicator f := by
      filter_upwards [(hRare.2.2 m).2.1] with x hx
      by_cases hbad : x ∈ bad
      · have h : x ∈ (R.agree D k W j)ᶜ := fun h => hbad h.1
        rw [indicator_of_mem hbad]
        change U x ≤ Aᶜ.indicator f x + B.indicator f x
        rcases hx h with (hA | hB) | hN
        · rw [indicator_of_mem (show x ∈ Aᶜ from hA)]; exact (le_max_right _ _).trans le_self_add
        · rw [indicator_of_mem (show x ∈ B from hB)]; exact (le_max_right _ _).trans le_add_self
        · exact (hbad hN.1).elim
      · simp only [indicator_of_notMem hbad, zero_le]
    refine (rareErrors_condAddBound (hf.indicator hA.compl) hDis hAM hBM').trans
      (ae_of_all _ fun _ => ?_)
    simp only [Pi.add_apply]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hM₃.le)

/-- Internal (#98; F). The decrease error is uniformly bounded in conditional
moments once the same decrease is bounded at both elapsed endpoints. -/
theorem rareErrors_decrease_of_envelope (c C p : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hp : 0 < p) (hℓ : 0 < lambda1Of ϰ) :
    ∃ M > (0 : ℝ), ∀ {ρ : ℝ → ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
      {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients}
      {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕} {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
      {b₀ : RestartState S ϰ a ε δ γ₀},
      RunData D k χ ρ P 𝓕 W b₀ R → RareAt D k R P W c C →
      (∀ m : ℕ, ∀ᵐ x ∂P, ∀ s ∈ Ioc 0 (R.T (m + 1) x),
        0 ≤ decrease D k (R.state m x) s ∧ decrease D k (R.state m x) s ≤ R.X k m x) →
      ∀ m : ℕ, condLExp (R.G m) P
        (absMomentIntegrand p (R.decPlanned D k (m + 2) - R.decActual D k W (m + 2)))
        ≤ᵐ[P] fun _ => ENNReal.ofReal M := by
  obtain ⟨M₀, hM₀, hPoly⟩ := rareErrors_polynomial_exp hc hℓ (show 0 ≤ 10 * p by positivity)
  refine ⟨C * M₀, mul_pos hC hM₀, ?_⟩
  intro ρ Ω mΩ P hP 𝓕 D k R W b₀ hRun hRare hDec m
  let j := m + 1
  let B := (R.whole D W (j + 1))ᶜ
  let w := fun x => ENNReal.ofReal (R.T (j + 1) x ^ (-(10 * p)))
  let I : Ω → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hShort : MeasurableSet[mΩ] B := R.G.le _ _ (rareErrors_measurable_whole hRun j).compl
  have hI : AEMeasurable I P := (measurable_const.indicator hShort).aemeasurable
  have hw : Measurable[R.G j] w := ((hRun.2.2.2.1 j).2.1.coe_nnreal_real.pow_const _).ennreal_ofReal
  have hPoint : absMomentIntegrand p (R.decPlanned D k (m + 2) - R.decActual D k W (m + 2))
      ≤ᵐ[P] fun x => w x * I x := by
    filter_upwards [hDec j, hRun.2.2.2.2 j, rareErrors_level_energy hRun m] with x hDec hStep hX
    have hτ : 0 < R.τ D W (j + 1) x := NNReal.coe_pos.mpr hStep.1
    have hle : R.τ D W (j + 1) x ≤ R.T (j + 1) x := hStep.2.1
    have hT : 0 < R.T (j + 1) x := hτ.trans_le hle
    by_cases hx : x ∈ R.whole D W (j + 1)
    · have hEq : R.τ D W (j + 1) x = R.T (j + 1) x :=
        congrArg (fun t : ℝ≥0 => (t : ℝ)) hx
      simp [absMomentIntegrand, ModifiedRun.decPlanned, ModifiedRun.decActual, j, hEq,
        ENNReal.zero_rpow_of_pos hp]
    · have hd := hDec _ ⟨hT, le_rfl⟩
      have hd' := hDec _ ⟨hτ, hle⟩
      have hdiff : |decrease D k (R.state j x) (R.T (j + 1) x) -
          decrease D k (R.state j x) (R.τ D W (j + 1) x)| ≤ R.X k j x :=
        abs_le.2 ⟨by linarith [hd.1, hd'.2], by linarith [hd'.1, hd.2]⟩
      have hL : 0 < R.L j x := Nat.cast_pos.mpr (R.state j x).property.1
      have hCap : R.L j x ≤ (R.T (j + 1) x)⁻¹ :=
        (le_inv_comm₀ hT hL).mp (forecast_stateCap_le_inv_index_internal S (R.state j x))
      have hXT : R.X k j x ≤ (R.T (j + 1) x) ^ (-10 : ℝ) :=
        hX.trans ((Real.rpow_le_rpow hL.le hCap (by norm_num)).trans_eq
          ((Real.inv_rpow hT.le _).trans (Real.rpow_neg hT.le _).symm))
      change ENNReal.ofReal |decrease D k (R.state j x) (R.T (j + 1) x) -
        decrease D k (R.state j x) (R.τ D W (j + 1) x)| ^ p ≤ w x * I x
      rw [show I x = 1 from indicator_of_mem hx _, mul_one,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      apply ENNReal.ofReal_le_ofReal
      exact (Real.rpow_le_rpow (abs_nonneg _) (hdiff.trans hXT) hp.le).trans_eq (by
        rw [← Real.rpow_mul hT.le, neg_mul])
  have hWeighted := rareErrors_condWeight (R.G.le j) hI hw ((hRare.2.2 j).2.2.1)
  refine (condLExp_mono (mΩ := R.G m) hPoint).trans
    (rareErrors_towerBound (R.G.mono (Nat.le_succ m)) (R.G.le j) (hWeighted.trans ?_))
  filter_upwards [hRun.2.2.2.2 j] with x hx
  have hT : 0 < R.T (j + 1) x := NNReal.coe_pos.mpr (hx.1.trans_le hx.2.1)
  change ENNReal.ofReal (R.T (j + 1) x ^ (-(10 * p))) * ENNReal.ofReal
      (C * Real.exp (-c * R.T (j + 1) x ^ (-lambda1Of ϰ))) ≤ _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hh := hPoly (R.T (j + 1) x)⁻¹ (inv_nonneg.mpr hT.le)
  rw [Real.inv_rpow hT.le, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le, ← Real.rpow_neg hT.le] at hh
  calc
    _ = C * (R.T (j + 1) x ^ (-(10 * p)) *
        Real.exp (-c * R.T (j + 1) x ^ (-lambda1Of ϰ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hC.le

private theorem rareErrors_uniform_at (C₀ Krough Cb Cc c C c₀ : ℝ) (Cs Cp : ℝ → ℝ)
    (hCb : 0 < Cb) (hCc : 0 < Cc) (hc : 0 < c) (hC : 0 < C) (hc₀ : 0 < c₀)
    (hCs : ∀ p ≥ 1, 0 < Cs p) (hCp : ∀ p ≥ 1, 0 < Cp p)
    (hp : Proofs.IterationParameterBounds γ₀ k.γ₁ a ϰ) (hK : 0 ≤ k.Kmid)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ)
    (hCap : ∀ b : RestartState S ϰ a ε δ γ₀,
      (stateCap S ϰ a ε δ γ₀ b : ℝ)⁻¹ ≤ 2 / ε *
        (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal + δ⁻¹ + ε⁻¹ + ↑b.val.2) :
    ∃ B : ℝ → ℝ → ℝ, ∀ {ρ : ℝ → ℝ} (D : ModifiedData S ϰ a ε δ γ₀)
      {E : Set (Input S ϰ a ε δ γ₀)},
      OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      (∀ b : RestartState S ϰ a ε δ γ₀, ∀ t ∈ Ioc 0 (stateCap S ϰ a ε δ γ₀ b : ℝ),
        (0 ≤ decrease D k b t ∧ decrease D k b t ≤
          (covEnergy S (rOf ϰ) k.γ₁ 3 b.val.1.Aplus b.val.1.Hplus).toReal) ∧
        ∀ {U : TestDual V} {v : ℝ → Torus2 → V}, IsRepresentedBy U b.val.1.Hplus →
          IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t (D.base.plan b).Bplus U v →
          eLpNorm (v t) 4 volume ≤ eLpNorm b.val.1.Hplus 4 volume) →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 mΩ} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
        {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} {b₀ : RestartState S ϰ a ε δ γ₀},
        IsCylindricalWiener 𝓕 P W → IsModifiedRun D k χ ρ P 𝓕 W b₀ R →
        ModifiedBasicAt D k R P W C₀ Cb → CompletedAt D k R P W Cc → ShortenedAt D k R P W Cs →
        RareAt D k R P W c C → UnrestrictedAt D k R P W Cp →
        (∀ m, LifetimeAtConclusion χ ρ c₀ P W (R.t m) (R.stop m) (R.state m)
          (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m)) →
        RareErrorsAt D k R P W B := by
  classical
  have hℓ : 0 < lambda1Of ϰ := pow_pos hp.base_pos _
  have hκ := show kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2) from ⟨hp.kappa_pos, hp.kappa_lt_half⟩
  have ha := hp.a_pos
  have ha₁ : a ≤ 1 := by linarith [hp.curvature_young, hp.kappa_pos]
  have hγ : 0 ≤ k.γ₁ := by linarith [hp.gammaOne_gt]
  have hγ₀ := hp.gammaZero_gt.le
  have hγ₅ : k.γ₁ ∈ Icc (0 : ℝ) 5 := ⟨hγ, hp.gammaOne_lt.le⟩
  obtain ⟨ME, hME, hEnergy⟩ := rareErrors_energy_le_inverse_previous
    (S := S) (χ := χ) (a := a) (δ := δ) C₀ Cb hCb hε hp.r_ge_four hγ₀ hγ₅
  obtain ⟨MI, hMI, hInt⟩ := rareErrors_integer_cap_on_match (S := S) (k := k) (a := a)
    hε hp.r_ge_four hγ₀ hγ₅
  obtain ⟨MF, hMF, hFirst⟩ := rareErrors_actual_first_envelope (S := S) (χ := χ)
    C₀ Krough Cb k.Kmid k.γ₁ hκ ⟨ha.le, ha₁⟩ hε hδ hγ₀ hp.r_ge_four
    ⟨hp.gammaOne_gt.le, hp.gammaOne_lt.le⟩ hCb hK
  let Pos := {q : ℝ // 0 < q}
  let High := {q : ℝ // 1 ≤ q}
  let q40 (q : Pos) : Pos := ⟨40 * q, mul_pos (by norm_num) q.property⟩
  let q12 (q : Pos) : Pos := ⟨12 * q, mul_pos (by norm_num) q.property⟩
  let Dcap := 2 / ε + δ⁻¹ + ε⁻¹ + 2
  have hεp : 0 < ε := hε.1
  have hDcap : 0 < Dcap := by dsimp only [Dcap]; positivity
  choose CI hCI hInv using fun q : Pos => rareErrors_inverse_of_lifetime (S := S)
    (χ := χ) (ϰ := ϰ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀) c₀ q hc₀ q.property hℓ
  choose CE hCE hBadE using fun q : Pos => rareErrors_actual_energy_on_mismatch (S := S)
    (χ := χ) (ϰ := ϰ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀)
      c C ME (CI (q40 q)) q hc hC hME (hCI _) q.property ha
  choose CA hCA hBadA using fun q : Pos => rareErrors_actual_cap_on_mismatch (S := S)
    (χ := χ) C₀ Krough Cb Cc (CE q) q Cs hCb hCc (hCE _).le hCs q.property ha hκ hε hδ
  choose CL hCL hLevel using fun q : Pos => rareErrors_level_moment (S := S) (χ := χ)
    C₀ Krough Cb Cc Cs q hCb hCc hCs q.property ha hκ hε hδ
  choose CF hCF hForecast using fun q : High => rareErrors_forecast_disagreement_of_moments
    (S := S) (χ := χ) (ϰ := ϰ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀)
      c C Dcap q Cp hc hC hDcap q.property hCp ha hℓ
  choose CD hCD hDec using fun q : Pos => rareErrors_decrease_of_envelope (S := S)
    (χ := χ) (ϰ := ϰ) (a := a) (ε := ε) (δ := δ) (γ₀ := γ₀) c C q hc hC q.property hℓ
  let high (α p : ℝ) : High := ⟨max 1 (max p (α * p)), le_max_left _ _⟩
  let total (q r : Pos) (s : High) := CD q + (CI r + CA r + CF s) + (MI ^ (q : ℝ) + CA q) +
    CL q + MF ^ (q : ℝ) * (CA (q12 q) + CI (q12 q)) + (1 + CF s)
  refine ⟨fun α p => if h : 0 < α ∧ 0 < p then
    total ⟨p, h.2⟩ ⟨α * p, mul_pos h.1 h.2⟩ (high α p) else 1, ?_⟩
  intro ρ D E hOrd hPrep Ω mΩ P hP 𝓕 R W b₀ hW hRun hBasic hComp hShort hRare hE hLife α p hα hp₀
  let q : Pos := ⟨p, hp₀⟩
  let r : Pos := ⟨α * p, mul_pos hα hp₀⟩
  let s := high α p
  have hpos : 0 < α ∧ 0 < p := ⟨hα, hp₀⟩
  simp only [dite_eq_left hpos]
  change 0 < total q r s ∧ _
  have hTotal : 0 < total q r s := by
    dsimp only [total]
    positivity [hCD q, hCI r, hCA r, hCF s, hCA q, hCL q, hCA (q12 q), hCI (q12 q)]
  refine ⟨hTotal, fun m => ?_⟩
  let j := m + 1
  let A := (R.whole D W j ∩ {x | (R.state j x).val.2 = R.forecastLevel D k W j x})ᶜ
  have hA : MeasurableSet[mΩ] A := ((R.G.le _ _ (rareErrors_measurable_whole hRun.1 m)).inter
    (measurableSet_eq_fun ((rareErrors_measurable_level.comp (hRun.1.2.2.2.1 j).1).mono
      (R.G.le _) le_rfl) ((hRun.2.1 m).2.2.2.2.1.mono (hRun.2.1 m).2.1 le_rfl))).compl
  have hT₁ m x : R.T (m + 1) x ≤ 1 := (forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _).trans
    ((min_le_left _ _).trans hε.2)
  have hShortM (q : Pos) (m : ℕ) := (hInv q hRun.1 m (hT₁ m) (hLife m)).2
  have hAct (q : Pos) := hBadA q hγ hRun hOrd hBasic hComp hShort hCap m
    (hBadE q hRun hRare (hEnergy hRun.1 hBasic) (hShortM (q40 q)) m)
  have hFcast (m : ℕ) : ∀ᵐ x ∂P,
      (R.T₂ D k W (m + 1) x)⁻¹ ≤ Dcap * (1 + R.Xstar D k W (m + 1) x) := by
    filter_upwards [rareErrors_forecast_inverse hκ.1 hCap hRun.2.1 m] with x hx
    have hX : 0 ≤ R.Xstar D k W (m + 1) x := ENNReal.toReal_nonneg
    have hr : R.Xstar D k W (m + 1) x ^ (1 / 10 : ℝ) ≤ 1 + R.Xstar D k W (m + 1) x := by
      simpa only [Real.rpow_one] using rareErrors_rpow_le_one_add hX
        (show 0 ≤ (1 / 10 : ℝ) by norm_num) (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    calc
      _ ≤ (2 / ε + 1) * R.Xstar D k W (m + 1) x + (δ⁻¹ + ε⁻¹ + 2) := by linarith
      _ ≤ Dcap * R.Xstar D k W (m + 1) x + Dcap := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hX) ?_
        · dsimp only [Dcap]; linarith [inv_nonneg.mpr hδ.le, inv_nonneg.mpr hεp.le]
        · dsimp only [Dcap]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hεp.le]
      _ = _ := by ring
  obtain ⟨hFor, hForCap⟩ := hForecast s hW hRun hRare hE hT₁ hFcast m
  have hForCap' := (condLExp_mono (mΩ := R.G m) (Y := A.indicator
      (fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-2 * (s : ℝ))))) (X := A.indicator
      (fun x => ENNReal.ofReal (R.T₂ D k W j x ^ (-(α * p))))) (by
    filter_upwards [(hRun.2.1 m).2.2.2.2.2.2.2.2.1] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA]
      apply ENNReal.ofReal_le_ofReal
      have ht : 0 < R.T₂ D k W j x := NNReal.coe_pos.mpr hx.1
      have ht₁ : R.T₂ D k W j x ≤ 1 :=
        (forecast_cap_le_min_internal S hε.1.le hδ.le _ _ _).trans ((min_le_left _ _).trans hε.2)
      exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by
        have hh : α * p ≤ (s : ℝ) := (le_max_right _ _).trans (le_max_right _ _)
        linarith [r.property])
    · simp only [indicator_of_notMem hxA, zero_le])).trans hForCap
  have hDuration₁ := rareErrors_duration_shortening hRun.1 hα hp₀ m (hShortM r j)
  have hDuration₂ := rareErrors_duration_difference_of_cap_moments hp₀ hRun m hA (hAct r) hForCap'
  have hBound := hInt hRun.2.1 m
  have hInteger := rareErrors_integer_moment_of_cap_moment hp₀ m
    (hBound.mono fun x hx hxA hEq => (hx (not_not.mp hxA).1 (not_not.mp hxA).2).2 hEq) (hAct q)
  have hLv := hLevel q hγ hRun hOrd hBasic hComp hShort m
  have hFirst' := hFirst rfl rfl hRun hOrd hBasic
    (fun b t ht U v hU hv => (hPrep b t ht).2 hU hv) m
  have hActual := rareErrors_actual_discard_of_envelope hp₀ hMF.le hRun m hFirst' hA
    (hAct (q12 q)) (hShortM (q12 q) j)
  have hDecrease := hDec q hRun.1 hRare (fun m => ae_of_all _ fun x t ht => (hPrep _ t ht).1) m
  have hFor' := rareErrors_condAddBound aemeasurable_const (F := (R.agree D k W j)ᶜ.indicator
    (absMomentIntegrand p (R.firstForecast D k W (j + 1)))) (F₁ := fun _ => 1) (by
      apply ae_of_all P
      intro x
      by_cases h : x ∈ (R.agree D k W j)ᶜ
      · rw [indicator_of_mem h]
        change ENNReal.ofReal |R.firstForecast D k W (j + 1) x| ^ p ≤
          1 + ((R.agree D k W j)ᶜ.indicator (absMomentIntegrand (s : ℝ)
            (R.firstForecast D k W (j + 1)))) x
        rw [indicator_of_mem h]
        simp only [absMomentIntegrand,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_le_one.trans s.property),
          ← ENNReal.ofReal_one]
        rw [← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)]
        have hps : p ≤ (s : ℝ) := (le_max_left _ _).trans (le_max_right _ _)
        exact ENNReal.ofReal_le_ofReal (rareErrors_rpow_le_one_add (abs_nonneg _) hp₀.le hps)
      · simp only [indicator_of_notMem h, zero_le])
    (rareErrors_condBound (R.G.le m) (ae_of_all P fun _ => le_rfl)) hFor
  filter_upwards [hDuration₁, hDuration₂, hInteger, hLv, hActual, hDecrease, hFor']
    with x h₁ h₂ hi hl ha hd hf
  have hCa := (hCA r).le
  have hCapQ := (hCA q).le
  have hFp := (hCF s).le
  have hCd := (hCD q).le
  have hCl := (hCL q).le
  have hI0 := hCI r
  have hIs := hCI (q12 q)
  have hAs := (hCA (q12 q)).le
  have hI1 := Real.rpow_nonneg hMI.le p
  have hF1 := Real.rpow_nonneg hMF.le p
  have hActual₀ := mul_nonneg hF1 (add_nonneg hAs hIs)
  refine ⟨hd.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [total]; linarith
  · refine (add_le_add h₁ h₂).trans ?_
    rw [← ENNReal.ofReal_add hCa hFp, ← ENNReal.ofReal_add hI0 (add_nonneg hCa hFp)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [total]; linarith)
  · refine hi.trans ?_
    rw [← ENNReal.ofReal_add hI1 hCapQ]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [total]; linarith)
  · have hcL : CL q ≤ total q r s := by
      dsimp only [total]; linarith
    exact hl.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hcL) le_rfl)
      (ENNReal.ofReal_le_ofReal hcL))
  · refine ha.trans ?_
    rw [← ENNReal.ofReal_add hAs hIs, ← ENNReal.ofReal_mul hF1]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [total]; linarith)
  · refine hf.trans ?_
    change 1 + ENNReal.ofReal (CF s) ≤ _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hFp]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [total]; linarith)

end RunBounds

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#98; F). Assemble the rare errors using E's exact unrestricted
forecast conclusion, on the common parameter range of the same run. -/
theorem rareErrorsGoal_of_unrestrictedForecast (S : YMHSetting n 𝔤 V)
    (hE : unrestrictedForecastGoal.{uLaw, _, _} S) : rareErrorsGoal.{uLaw, _, _} S := by
  classical
  unfold rareErrorsGoal
  have hBasic := modifiedBasicGoal_internal_thm.{uLaw, _, _} S
  have hComp := modifiedCompletedGoal_internal_thm.{uLaw, _, _} S
  have hShort := modifiedShortenedGoal_internal_thm.{uLaw, _, _} S
  have hRare := modifiedRareGoal_internal_thm.{uLaw, _, _} S
  unfold modifiedBasicGoal at hBasic
  unfold modifiedCompletedGoal at hComp
  unfold modifiedShortenedGoal at hShort
  unfold modifiedRareGoal at hRare
  unfold unrestrictedForecastGoal at hE
  have hRows := rareErrors_forModifiedRuns_prod hBasic (rareErrors_forModifiedRuns_prod hComp
    (rareErrors_forModifiedRuns_prod hShort (rareErrors_forModifiedRuns_prod hRare hE)))
  intro χ hχ
  specialize hRows χ hχ
  have hTail := universalLifetimeAtSmallCap_internal_thm.{uLaw, _, _} S χ hχ
  filter_upwards [hRows, rareErrors_prepared_envelopes.{uLaw, _, _} S, hTail]
    with C₀ hRows hPrep hTail
  have hParam := Proofs.eventually_iterationParameterBounds_internal
  filter_upwards [hRows, hPrep, inverseCap_internal S, hParam]
    with γ₀ hRows hPrep hInv hParam
  filter_upwards [hRows, hPrep, hInv, hParam] with γ₁ hRows hPrep hInv hParam
  filter_upwards [hRows, hPrep, hInv, hParam] with a hRows hPrep hInv hParam
  filter_upwards [hRows, hPrep, hInv, hParam, hTail] with ϰ hRows hPrep hInv hParam hTail
  obtain ⟨a₄, aᵣ, ha₄, haᵣ, hRows⟩ := hRows
  obtain ⟨b₄, bᵣ, hb₄, hbᵣ, hPrep⟩ := hPrep
  obtain ⟨T₀, hT₀, c₀, hc₀, hTail⟩ := hTail
  refine ⟨min a₄ b₄, min aᵣ bᵣ, lt_min ha₄ hb₄, lt_min haᵣ hbᵣ, ?_⟩
  intro c₄ hc₄ cᵣ hcᵣ Krough hKrough
  obtain ⟨Kmin, hKmin, hRows⟩ := hRows c₄ (Ioc_subset_Ioc_right (min_le_left _ _) hc₄)
    cᵣ (Ioc_subset_Ioc_right (min_le_left _ _) hcᵣ) Krough hKrough
  obtain ⟨e₁, he₁, hPrep⟩ := hPrep Krough hKrough
  refine ⟨Kmin, hKmin, fun Kmid hKmid => ?_⟩
  obtain ⟨e₂, he₂, hRows⟩ := hRows Kmid hKmid
  let e := min e₂ (min e₁ T₀)
  refine ⟨e, ⟨lt_min he₂.1 (lt_min he₁ hT₀.1), (min_le_left _ _).trans he₂.2⟩, ?_⟩
  intro ε hε
  have hε₂ : ε ∈ Ioc 0 e₂ := Ioc_subset_Ioc_right (min_le_left _ _) hε
  have hε₁ : ε ∈ Ioc 0 e₁ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hεT : ε ∈ Ioc 0 T₀ := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hεsmall : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hεT.2.trans (hT₀.2.trans (by norm_num))⟩
  obtain ⟨Cmin, hCmin, hRows⟩ := hRows ε hε₂
  obtain ⟨d₁, hd₁, hInv⟩ := hInv ε ⟨hε.1, hε₂.2.trans he₂.2⟩
  refine ⟨Cmin, hCmin, fun Cchange hChange => ?_⟩
  let k : Coefficients := ⟨γ₁, c₄, cᵣ, Kmid, Cchange⟩
  obtain ⟨d₂, hd₂, ⟨Cb, Cc, Cs, ⟨c, C⟩, Cp⟩, hRows⟩ := hRows Cchange hChange
  let d := min d₁ d₂
  have hLocal (δ : ℝ) (hδ : δ ∈ Ioc 0 d) : ∃ B : ℝ → ℝ → ℝ,
      ∀ ρ ∈ mollifierClass, ∀ (D : ModifiedData S ϰ a ε δ γ₀) (E : Set (Input S ϰ a ε δ γ₀)),
      OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E →
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)),
        IsCylindricalWiener 𝓕 P W → (∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N) →
        ∀ (L₀ : ℝ), 1 ≤ L₀ → ∀ (z : Split 𝔤 V) (hz : IsLAdmissible S ϰ a ε δ γ₀ ⌈L₀⌉₊ z),
          z.Aminus ∈ negHolderSpace (-kappaOf ϰ) → z.Hminus ∈ negHolderSpace (-kappaOf ϰ) →
          ∀ R : ModifiedRun S ϰ a ε δ γ₀ 𝓕,
            IsModifiedRun D k χ ρ P 𝓕 W ⟨(z, ⌈L₀⌉₊), hz⟩ R →
              RareErrorsAt D k R P W B := by
    have hδ₂ : δ ∈ Ioc 0 d₂ := Ioc_subset_Ioc_right (min_le_right _ _) hδ
    by_cases hPos : 0 < Cb ∧ 0 < Cc δ ∧ 0 < c ∧ 0 < C ∧
        (∀ p ≥ 1, 0 < Cs δ p) ∧ (∀ p ≥ 1, 0 < Cp δ p)
    · obtain ⟨hb, hcc, hc, hC, hs, hp⟩ := hPos
      obtain ⟨B, hB⟩ := rareErrors_uniform_at (S := S) (k := k) (χ := χ)
        C₀ Krough Cb (Cc δ) c C c₀ (Cs δ) (Cp δ) hb hcc hc hC hc₀ hs hp hParam
        (hKmin.le.trans hKmid) hεsmall hδ.1
        (hInv δ (Ioc_subset_Ioc_right (min_le_left _ _) hδ))
      refine ⟨B, ?_⟩
      intro ρ hρ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
      obtain ⟨⟨_, hBasic⟩, hComp, hShort, hRare, hE⟩ := hRows ρ hρ δ hδ₂ D E hOrd P 𝓕 W
        hW hNull L₀ hL₀ z hz hAz hHz R hRun
      refine hB D hOrd (hPrep hε₁ rfl (Ioc_subset_Ioc_right (min_le_right _ _) hc₄)
        (Ioc_subset_Ioc_right (min_le_right _ _) hcᵣ) hOrd) hW hRun hBasic hComp hShort hRare hE
        fun m => ?_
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
      have hPrepared (x : Ω) := (hOrd.2.2.2.1 (R.state m x)).1
      exact hTail ρ hρ a ε δ γ₀ hε.1 hδ.1 P 𝓕 W hW hNull (R.t m) (R.stop m)
        (clock_ne_top hRun.1 m) (R.state m) hMeas
        (fun x => ordinaryRestart_preparedCap_range_internal hεT (R.state m x) (hPrepared x).1)
        (D.base.plan ∘ R.state m) (D.base.continuation ∘ R.state m) hPrepared hPreparing
    · refine ⟨fun _ _ => 1, ?_⟩
      intro ρ hρ D E hOrd Ω mΩ P hProb 𝓕 hRight W hW hNull L₀ hL₀ z hz hAz hHz R hRun
      obtain ⟨hBasic, hComp, hShort, hRare, hE⟩ := hRows ρ hρ δ hδ₂ D E hOrd P 𝓕 W
        hW hNull L₀ hL₀ z hz hAz hHz R hRun
      exact (hPos ⟨hBasic.1, hComp.1, hRare.1, hRare.2.1,
        fun p hp => (hShort p hp).1, fun p hp => (hE p hp).1⟩).elim
  refine ⟨d, lt_min hd₁ hd₂,
    fun δ => if hδ : δ ∈ Ioc 0 d then Classical.choose (hLocal δ hδ) else fun _ _ => 1, ?_⟩
  intro ρ hρ δ hδ
  simpa only [dite_eq_left hδ] using Classical.choose_spec (hLocal δ hδ) ρ hρ

/-- Internal (#98; F). The rare-error and level bounds follow from the
unrestricted forecast moments on the common parameter range. -/
theorem rareErrorsGoal_internal_thm (S : YMHSetting n 𝔤 V) :
    rareErrorsGoal.{uLaw, _, _} S :=
  rareErrorsGoal_of_unrestrictedForecast S (unrestrictedForecastGoal_internal_thm S)

end YangMillsGlobal.Modified
