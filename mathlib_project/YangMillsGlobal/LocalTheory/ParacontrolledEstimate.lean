/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.ParacontrolledReconstruction

import YangMillsGlobal.Frozen.Section7.SolDifferentRegularitiesWeights
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Paracontrolled estimates

The resonant frequency bound and the two weighted Schauder estimates in
`Yang-Mills_Global.tex` L10078–10092 and L10442–10482.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct InnerProductSpace

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Pt" => weightedPointwiseENorm

private theorem weighted_pointwise_at_le {E : Type*} [NormedAddCommGroup E] {T η : ℝ}
    (f : ℝ → Torus2 → E) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ENNReal.ofReal (t ^ (-η / 2)) * ‖f t x‖ₑ ≤ Pt T η f :=
  le_iSup₂_of_le t ht (le_iSup (fun y => ENNReal.ofReal (t ^ (-η / 2)) * ‖f t y‖ₑ) x)

private theorem small_power {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    {k j : ℕ} (hj : k + 4 ≤ j) : x ^ j ≤ x ^ k / 16 := by
  calc
    x ^ j ≤ x ^ (k + 4) := pow_le_pow_of_le_one hx (by linarith) hj
    _ = x ^ k * x ^ 4 := pow_add _ _ _
    _ ≤ x ^ k * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' _) (by positivity)
    _ = x ^ k / 16 := by ring

/-- Internal (L10453–10457). The two exponents leave a summable strict gap after the
resonance constraint. -/
theorem paracontrolled_resonant_majorant :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
      (∑' v : ParacontrolledResonantPairs T (thetaOf ϰ),
        ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * thetaOf ϰ) *
          (d v.1.2) ^ (1 + kappaOf ϰ))) ≤ ENNReal.ofReal C := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  let θ := thetaOf ϰ
  let κ := kappaOf ϰ
  have hθ : 0 < θ := pow_pos hϰ.1 _
  have hθ' : θ ≤ 1 / 16 := by
    simpa [θ, thetaOf] using small_power hϰ.1.le hϰ.2.le (k := 0) (j := 16) (by decide)
  have hκ : 0 ≤ κ := pow_nonneg hϰ.1.le _
  have hκ' : κ ≤ θ / 16 := small_power hϰ.1.le hϰ.2.le (by decide : 16 + 4 ≤ 64)
  have hgap : 0 < θ - 2 * θ ^ 2 - κ := by nlinarith [mul_le_mul_of_nonneg_left hθ' hθ.le]
  have hden : 0 < 1 - θ := by linarith
  let b := 1 + 2 * θ - (1 + κ) / (1 - θ)
  have hb : 0 < b := by
    dsimp [b]
    apply sub_pos.mpr
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  obtain ⟨A, hA, hhead⟩ := sum_dyadic_head_rpow_le (show 0 < 1 + κ by linarith)
  have hrow (x : ℝ) (hx : 0 < x) :
      (∑' l : ℕ, if d l ≤ x then ENNReal.ofReal ((d l) ^ (1 + κ)) else 0) ≤
        ENNReal.ofReal (A * x ^ (1 + κ)) := by
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hhead x hx L)
  obtain ⟨B, hB, htail⟩ := sum_dyadic_tail_rpow_neg_le hb
  have hcols : (∑' k : ℕ, ENNReal.ofReal ((d k) ^ (-b))) ≤ ENNReal.ofReal B := by
    refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
    have hh := htail 1 one_pos L
    have hd (k : ℕ) : (1 : ℝ) ≤ d k := one_le_pow₀ (by norm_num)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa [hd] using hh)
  refine ⟨A * B, mul_pos hA hB, fun T => ?_⟩
  let F (k l : ℕ) := ENNReal.ofReal ((d k) ^ (-1 - 2 * θ)) *
    if d l ≤ (d k) ^ (1 / (1 - θ)) then ENNReal.ofReal ((d l) ^ (1 + κ)) else 0
  have hF (v : ParacontrolledResonantPairs T θ) :
      d v.1.2 ≤ (d v.1.1) ^ (1 / (1 - θ)) := by
    have hv : (d v.1.2) ^ (1 - θ) ≤ d v.1.1 := (lt_of_not_ge v.property.2.2.1).le
    have hh := Real.rpow_le_rpow (by positivity) hv (one_div_nonneg.mpr hden.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hden.ne', Real.rpow_one] at hh
  calc
    _ ≤ ∑' v : ParacontrolledResonantPairs T θ, F v.1.1 v.1.2 := by
      apply tsum_le_tsum
      intro v
      dsimp only [F]
      rw [ite_eq_left (hF v)]
      exact (ENNReal.ofReal_mul (by positivity : 0 ≤ (d v.1.1) ^ (-1 - 2 * θ))).le
    _ ≤ ∑' k : ℕ, ∑' l : ℕ, F k l := by
      rw [← tsum_prod]
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective (fun v : ℕ × ℕ => F v.1 v.2)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal A * ENNReal.ofReal ((d k) ^ (-b)) := by
      apply tsum_le_tsum
      intro k
      simp only [F, ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (hrow _ (by positivity)) _).trans_eq ?_
      rw [ENNReal.ofReal_mul hA.le, ← mul_left_comm,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d k) ^ (-1 - 2 * θ)),
        ← Real.rpow_mul (by positivity : 0 ≤ d k), ← Real.rpow_add (by positivity : 0 < d k)]
      rw [show -1 - 2 * θ + 1 / (1 - θ) * (1 + κ) = -b by
        dsimp [b]
        rw [div_eq_mul_inv, one_mul, div_eq_mul_inv]
        ring]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hA.le]
      exact mul_le_mul_right hcols _

section Estimate

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
  (KF K0 : OperatorKernel (NoiseSpace 𝔤 V))
  (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
  (Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V)
  (i l : Fin 2) (W : ℕ → ℝ → Torus2 → NoiseSpace 𝔤 V)

local notation "D" => makeEnhancedData S B ϰ T K0 χ ρ m input
local notation "g" => EnhancedAnsatz.linear (EnhancedData.ansatz D)
local notation "G" => xStructureLinearSum T (m + 1) g
local notation "F" => xStructureLowSource S B T (thetaOf ϰ) (m + 1) Q i W g
local notation "Wsum" => xStructureReconstruct T W
local notation "Res" => ParacontrolledResonantPairs T (thetaOf ϰ)
local notation "X" => enhancedDataSize S B ϰ T D
local notation "η₁" => (-1 + reg1Of ϰ - kappaOf ϰ)
local notation "Z" => solNorm (yAct S) B T (1 - reg1Of ϰ) η₁ W
local notation "dg" => (fun (k : ℕ) (t : ℝ) (x : Torus2) => covD (yAct S) (B t) l (g k t) x)
local notation "Xerr" => paracontrolledStructureError S B KF K0 χ Q i Wsum G F
local notation "para" => EnhancedData.paracontrolled D i l
local notation "p₁" => paracontrolledResonantTensor T (thetaOf ϰ) Xerr dg

include S B KF K0 χ ρ ϰ T m input Q i l W
/-- Internal (L10449–10457). Multiply the structure bound by one derivative of a linear block
and sum its resonant majorant. The structure estimate is a conditional internal input. -/
theorem paracontrolled_p1_pointwise_le_of_structure
    {C : ℝ} (hC : 0 < C)
    (hres : (∑' v : Res, ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * thetaOf ϰ) *
      (d v.1.2) ^ (1 + kappaOf ϰ))) ≤ ENNReal.ofReal C)
    (hstructure : ∀ j, lowDyadicScale T ≤ d j →
      Pt T η₁ (Xerr j) ≤
        ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
          ENNReal.ofReal ((d j) ^ (-1 - 2 * thetaOf ϰ)) * Z * X) :
    Pt T η₁ p₁ ≤ ENNReal.ofReal (C ^ 2 * T ^ ((1 - lambda1Of ϰ) / 2)) *
      Z * X ^ 2 := by
  let a := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let c := ENNReal.ofReal C
  let w (v : Res) := ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * thetaOf ϰ) *
    (d v.1.2) ^ (1 + kappaOf ϰ))
  have hg := (enhancedDataSize_linear_and_para_le S B ϰ T D i l).1
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η₁ / 2)) *
    ‖∑' v : Res, Xerr v.1.1 t x ⊗ₜ[ℝ] dg v.1.2 t x‖ₑ ≤ _
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' v : Res, c * a * Z * X ^ 2 * w v := by
      apply tsum_le_tsum
      intro v
      dsimp only
      rw [TensorProduct.enorm_tmul, ← mul_assoc]
      have h₁ : ENNReal.ofReal (t ^ (-η₁ / 2)) * ‖Xerr v.1.1 t x‖ₑ ≤
          c * a * ENNReal.ofReal ((d v.1.1) ^ (-1 - 2 * thetaOf ϰ)) * Z * X :=
        (weighted_pointwise_at_le (η := η₁) (Xerr v.1.1) ht x).trans (hstructure _ v.property.1)
      have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ (-kappaOf ϰ) g).mp
        hg v.1.2 v.property.2.1
      have hw := enorm_word_le_modSolBlockNorm (act := yAct S) (B := B)
        (ϰ := ϰ) (α := -kappaOf ϰ) (f := g v.1.2) (w := [some l])
        (by positivity : 0 < d v.1.2) (by change 1 ≤ 10; decide) ht x
      have h₂ : ‖dg v.1.2 t x‖ₑ ≤ ENNReal.ofReal ((d v.1.2) ^ (1 + kappaOf ϰ)) * X := by
        refine (hw.trans (mul_le_mul_right hb _)).trans_eq ?_
        simp only [show parabolicOrder [some l] = 1 from rfl, Nat.cast_one, neg_neg, add_comm]
      refine (mul_le_mul' h₁ h₂).trans_eq ?_
      dsimp only [w]
      rw [ENNReal.ofReal_mul (by positivity), pow_two]
      ac_rfl
    _ ≤ c * a * Z * X ^ 2 * c := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right hres _
    _ = _ := by
      unfold c a
      rw [ENNReal.ofReal_mul (sq_nonneg C), pow_two C, ENNReal.ofReal_mul hC.le]
      ac_rfl

end Estimate

/-- Internal (L10462–10481). The exact exponents for the two weighted Schauder steps and their
absorption into the target time factor. -/
theorem paracontrolled_estimate_exponents :
    ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      let θ := thetaOf ϰ
      let κ := kappaOf ϰ
      let lam := lambdaOf ϰ
      let lam1 := lambda1Of ϰ
      let a := reg1Of ϰ
      let δ := deltaLossOf ϰ
      let η := -1 + a - κ
      let ν₁ := -1 + a - lam
      let ν₂ := -1 + a + 3 * θ - lam
      a = reg2Of ϰ ∧ 0 < θ ∧ θ < 1 / 2 ∧ 0 < 2 * θ ∧ 2 * θ ≤ 1 ∧
      0 < 1 - a - 4 * θ ∧ 1 ≤ rOf ϰ ∧ -θ + 2 / rOf ϰ ≤ 0 ∧
      -2 < ν₁ ∧ ν₁ ≤ η ∧ -2 < ν₂ ∧ ν₂ ≤ η ∧ η < 0 ∧
      -2 < η ∧ 0 < 2 - 2 * θ + η ∧ 3 * θ ≤ 1 - a ∧
      0 ≤ (η - ν₁) / 2 - δ ∧
      (1 - lam1) / 2 ≤ (η - ν₂) / 2 - δ + (1 - a - 4 * θ) / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have bound {j k : ℕ} (h : k + 4 ≤ j) := small_power hϰ.1.le hϰ.2.le h
  have h₄ : ϰ ^ 4 ≤ 1 / 16 := by simpa using bound (k := 0) (j := 4) (by decide)
  have h₁₆ := bound (by decide : 4 + 4 ≤ 16)
  have h₃₂ := bound (by decide : 4 + 4 ≤ 32)
  have h₆₄ := bound (by decide : 4 + 4 ≤ 64)
  have h₁₂₈ := bound (by decide : 16 + 4 ≤ 128)
  have h₂₅₆ := bound (by decide : 4 + 4 ≤ 256)
  have p₂ : 0 ≤ ϰ ^ 2 := by positivity
  have p₄ : 0 ≤ ϰ ^ 4 := by positivity
  have p₁₆ : 0 < ϰ ^ 16 := pow_pos hϰ.1 _
  have p₃₂ : 0 ≤ ϰ ^ 32 := by positivity
  have p₆₄ : 0 ≤ ϰ ^ 64 := by positivity
  have pr : 0 < ϰ ^ (128 : ℕ) := pow_pos hϰ.1 _
  have r_eq : rOf ϰ = (ϰ ^ (128 : ℕ))⁻¹ := by
    unfold rOf
    rw [zpow_neg]
    rfl
  dsimp only [reg1Of, reg2Of, thetaOf, kappaOf, lambdaOf, lambda1Of, deltaLossOf]
  rw [r_eq, div_inv_eq_mul]
  refine ⟨rfl, p₁₆, by linarith, by linarith, by linarith, by linarith,
    one_le_inv_iff₀.mpr ⟨pr, by linarith⟩, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem nlBlockNorm_shift_uniform (S : YMHSetting n 𝔤 V)
    (χ : ℝ → ℝ) (hχ : χ ∈ dyadicCutoffClass)
    {α α' ν : ℝ} (hα : α ≤ α') (hν : ν ≤ 0) (hν' : α + ν - α' ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) (K : OperatorKernel Y)
        {T : ℝ} {j : ℕ} (f : ℝ → Torus2 → Y),
      0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ d j →
      nlBlockNorm (yAct S) B K χ T α ν (d j) f ≤
        ENNReal.ofReal C * nlBlockNorm (yAct S) B K χ T α' (α + ν - α') (d j) f := by
  obtain ⟨C, hC⟩ := Section7Draft.sol_different_regularities_weights (𝔤 := 𝔤) (E := Y)
    (α₁ := α + 2) (α₂ := α' + 2) hν hν' (by linarith) (by linarith)
    (show 0 < (1 / 16 : ℝ) by norm_num)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro B K T j f hT hT' hj
  classical
  unfold nlBlockNorm
  split
  · have h := hC (yAct S) B T j (dyadicDuhamel K χ (d j) f) hT hT' hj
      (fun t _ ht => funext fun x => dyadicDuhamel_eq_zero_of_le hχ K _ f (by
        rw [div_mul_eq_div_div]
        exact ht.le) x)
    rw [show (α' + 2 + (α + ν - α') - (α + 2 + ν)) / 2 = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · rw [ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))).ne')]

/-- Internal (L8318–8337, L10442–10470). Shift regularity into the time weight for a
lag-supported Duhamel block, preserving its integrability guard. -/
theorem paracontrolled_nlBlockNorm_regularity_shift
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : OperatorKernel Y) (χ : ℝ → ℝ) (hχ : χ ∈ dyadicCutoffClass)
    {α α' ν T : ℝ} (hα : α ≤ α') (hν : ν ≤ 0) (hν' : α + ν - α' ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (f : ℝ → Torus2 → Y), 0 < T → T ≤ 1 / 128 →
      lowDyadicScale T ≤ d j →
      nlBlockNorm (yAct S) B K χ T α ν (d j) f ≤
        ENNReal.ofReal C * nlBlockNorm (yAct S) B K χ T α' (α + ν - α') (d j) f := by
  obtain ⟨C, hC, hshift⟩ := nlBlockNorm_shift_uniform S χ hχ hα hν hν'
  exact ⟨C, hC, hshift B K⟩

private theorem weighted_essSup_le_Pt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T η : ℝ}
    (f : ℝ → Torus2 → E) (hf : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ)) :
    schauderWeightedJointENorm T η f ≤ Pt T η f := by
  let s := Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)
  have hmeas : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hw : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2)) s :=
    continuous_fst.continuousOn.rpow_const fun z hz => Or.inl hz.1.1.ne'
  have hm : AEStronglyMeasurable (Function.uncurry (schauderWeightedField η f))
      (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    exact (hw.smul hf).aestronglyMeasurable hmeas
  change eLpNorm (Function.uncurry (schauderWeightedField η f)) ⊤
    (schauderCylinder T) ≤ _
  rw [eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem hmeas] with z hz
  rw [Function.uncurry, schauderWeightedField, enorm_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg hz.1.1.le _)]
  exact le_iSup₂_of_le z.1 hz.1 (le_iSup_of_le z.2 le_rfl)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (L10462–10471). Produce the unweighted input integrability required by the second
weighted Schauder estimate from a finite positive-time weighted supremum and continuity. -/
theorem paracontrolled_integrable_of_pointwise_bound
    {T η : ℝ} (hT : 0 < T) (hη : -2 < η) (f : ℝ → Torus2 → Y)
    (hf : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ))
    (hfin : Pt T η f < ⊤) :
    Integrable (Function.uncurry f) (schauderCylinder T) := by
  exact integrable_of_weightedJointENorm_lt_top hT hη ((weighted_essSup_le_Pt f hf).trans_lt hfin)

private theorem schauder_loss_with_scale {T N ν η δ : ℝ}
    (hT : 0 < T) (hT' : T ≤ 1 / 128) (hN : lowDyadicScale T ≤ N) (hνη : ν ≤ η)
    {A : ℝ≥0∞} (hA : A ≤ ENNReal.ofReal (T ^ (-δ))) :
    A * ENNReal.ofReal (max (N ^ (ν - η)) (lowDyadicScale T ^ (ν - η))) ≤
      ENNReal.ofReal ((128 : ℝ) ^ ((η - ν) / 2) * T ^ ((η - ν) / 2 - δ)) := by
  let L := lowDyadicScale T
  have hL := isGreatest_lowDyadicScale hT hT'
  have hLp : 0 < L := by
    obtain ⟨j, hj⟩ := hL.1.1
    change 0 < lowDyadicScale T
    rw [← hj]
    positivity
  have hmax : max (N ^ (ν - η)) (L ^ (ν - η)) = L ^ (ν - η) :=
    max_eq_right (Real.rpow_le_rpow_of_nonpos hLp hN (sub_nonpos.mpr hνη))
  have hpow := rpow_neg_le_of_isGreatest_lowScale_le hT hL (sub_nonneg.mpr hνη) le_rfl
  rw [neg_sub, Real.mul_rpow (by norm_num) hT.le] at hpow
  rw [hmax]
  refine (mul_le_mul' hA (ENNReal.ofReal_le_ofReal hpow)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_left_comm, ← Real.rpow_add hT]
  rw [show -δ + (η - ν) / 2 = (η - ν) / 2 - δ by ring]

/-- Internal (L10442–10448, L10462–10471). Apply the two weighted Schauder estimates after the
regularity and weight shifts. The inputs here are the projected pieces. -/
theorem paracontrolled_weighted_schauder_inputs (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q : OperatorKernel (OneFormVal 𝔤)} {p : OperatorKernel V}
          {f₁ f₂ : ℝ → Torus2 → Y},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
          ContinuousOn (Function.uncurry f₁) (Ioc (0 : ℝ) T ×ˢ univ) →
          Integrable (Function.uncurry f₂) (schauderCylinder T) →
          let η := -1 + reg1Of ϰ - kappaOf ϰ
          let θ := thetaOf ϰ
          let α := -1 + reg2Of ϰ
          let ν := -lambdaOf ϰ
          let δ := deltaLossOf ϰ
          let KF := yKernel q p
          nlNorm (yAct S) B KF χ T α ν f₁ ≤
            ENNReal.ofReal (C * T ^ ((lambdaOf ϰ - kappaOf ϰ) / 2 - δ)) * Pt T η f₁ ∧
          nlNorm (yAct S) B KF χ T α ν f₂ ≤
            ENNReal.ofReal (C * T ^ ((lambdaOf ϰ - 3 * θ - kappaOf ϰ) / 2 - δ)) *
              timeRegLrENorm T (-θ) (ENNReal.ofReal (rOf ϰ)) (fun t x => t ^ (-η / 2) • f₂ t x)
    := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S,
    Section7Draft.weighted_covariant_schauder_two S] with C₀ h₁ h₂
  filter_upwards [h₁, h₂, paracontrolled_estimate_exponents,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ h₁ h₂ he hϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let θ := thetaOf ϰ
  let α := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let δ := deltaLossOf ϰ
  let ν₁ := α + ν - 0
  let ν₂ := α + ν - (-3 * θ)
  let r := ENNReal.ofReal (rOf ϰ)
  dsimp only at he
  obtain ⟨ha, hθ, hθ', _, _, _, hr, hrθ, hv₁, hv₁η, hv₂, hv₂η, hη,
    hη', hη₂, hαθ, _, _⟩ := he
  have hν₁ : ν₁ = -1 + reg1Of ϰ - lambdaOf ϰ := by simp [ν₁, α, ν, ha, sub_eq_add_neg]
  have hν₂ : ν₂ = -1 + reg1Of ϰ + 3 * θ - lambdaOf ϰ := by
    dsimp [ν₂, α, ν]
    rw [← ha]
    ring
  have hν : ν ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hν₁' : -2 < ν₁ := hν₁.symm ▸ hv₁
  have hν₂' : -2 < ν₂ := hν₂.symm ▸ hv₂
  have hν₁η : ν₁ ≤ η := hν₁.symm ▸ hv₁η
  have hν₂η : ν₂ ≤ η := hν₂.symm ▸ hv₂η
  have hr' : 1 ≤ r := by simpa [r] using ENNReal.ofReal_le_ofReal hr
  have hα' : α ≤ -3 * θ := by dsimp [α]; rw [← ha]; linarith
  intro χ hχ
  obtain ⟨A, hA⟩ := h₁ 0 η ν₁ hη' hη.le hν₁' (hν₁η.trans hη.le) χ hχ
  obtain ⟨B', hB'⟩ := h₂ (-3 * θ) (-2 * θ) η ν₂
    (by linarith) (by linarith) hη' hη.le hν₂' (hν₂η.trans hη.le) r hr' χ hχ
  let M₁ := max A 1
  let M₂ := max B' 1
  have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hM₂ : 0 < M₂ := zero_lt_one.trans_le (le_max_right _ _)
  let K₁ := M₁ * (128 : ℝ) ^ ((η - ν₁) / 2)
  let K₂ := M₂ * (128 : ℝ) ^ ((η - ν₂) / 2)
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have e₁ : (η - ν₁) / 2 - δ = (lambdaOf ϰ - kappaOf ϰ) / 2 - δ := by
    rw [hν₁]
    dsimp [η]
    ring
  have e₂ : (η - ν₂) / 2 - δ = (lambdaOf ϰ - 3 * θ - kappaOf ϰ) / 2 - δ := by
    rw [hν₂]
    dsimp [η]
    ring
  obtain ⟨C₁, hC₁, hs₁⟩ :=
    nlBlockNorm_shift_uniform S χ hχ (hα'.trans (by linarith)) hν (hν₁η.trans hη.le)
  obtain ⟨C₂, hC₂, hs₂⟩ :=
    nlBlockNorm_shift_uniform S χ hχ hα' hν (hν₂η.trans hη.le)
  let C := max (C₁ * K₁) (C₂ * K₂)
  refine ⟨C, (mul_pos hC₁ hK₁).trans_le (le_max_left _ _), ?_⟩
  intro T A₀ B q p f₁ f₂ hT hT' hflow hloss hq hp hf₁ hf₂
  dsimp only
  let KF := yKernel q p
  have combine {A' M K : ℝ} (hAM : A' ≤ M) (hM : 0 ≤ M) {j : ℕ}
      (hj : lowDyadicScale T ≤ d j) {v : ℝ} (hvη : v ≤ η)
      (hK : M * (128 : ℝ) ^ ((η - v) / 2) = K) :
      ENNReal.ofReal A' * lossFactor S C₀ ϰ T B *
        ENNReal.ofReal (max ((d j) ^ (v - η)) (lowDyadicScale T ^ (v - η))) ≤
          ENNReal.ofReal (K * T ^ ((η - v) / 2 - δ)) := by
    rw [mul_assoc, ← hK, mul_assoc, ENNReal.ofReal_mul hM]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hAM) (schauder_loss_with_scale hT hT' hj hvη hloss)
  have finish {c k e : ℝ} (hc : 0 ≤ c) (hck : c * k ≤ C) (M : ℝ≥0∞) :
      ENNReal.ofReal c * (ENNReal.ofReal (k * T ^ e) * M) ≤
        ENNReal.ofReal (C * T ^ e) * M := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc, ← mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hck
      (Real.rpow_nonneg hT.le _))) _
  constructor
  · apply (nlNorm_le_iff (act := yAct S) (B := B) KF χ _ _ f₁).2
    intro j hj
    have hb := ((hA (φ := f₁) hT hT' hflow hp hj).1 q hq).1 (by linarith : 0 < 2 + η)
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hb
    have hbound := mul_le_mul' (combine (le_max_left A 1) hM₁.le hj hν₁η rfl)
      (weighted_essSup_le_Pt (η := η) f₁ hf₁)
    rw [← e₁]
    exact (hs₁ B KF f₁ hT hT' hj).trans
      ((mul_le_mul_right (hb.trans hbound) _).trans (finish hC₁.le (le_max_left _ _) _))
  · apply (nlNorm_le_iff (act := yAct S) (B := B) KF χ _ _ f₂).2
    intro j hj
    let w := timeRegLrENorm T (-θ) r (fun t x => t ^ (-η / 2) • f₂ t x)
    have hb := ((hB' (φ := f₂) hT hT' hflow hp hj).1 q hq).1
      (by dsimp [η, θ]; linarith) hf₂
    have hrReal : r.toReal = rOf ϰ := ENNReal.toReal_ofReal (by linarith)
    rw [show -2 * θ / 2 = -θ by ring, hrReal] at hb
    let L := ENNReal.ofReal ((d j) ^ (-(-3 * θ)))
    have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr (by dsimp [L]; positivity)).ne'
    have hP : ENNReal.ofReal ((d j) ^ (-(-2 * θ) + 2 / rOf ϰ)) ≤ L := by
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
    let z := nlBlockNorm (yAct S) B KF χ T (-3 * θ) ν₂ (d j) f₂
    let R := ENNReal.ofReal (K₂ * T ^ ((η - ν₂) / 2 - δ))
    have hmul : z * L ≤ R * w * L := calc
      _ = L * z := mul_comm _ _
      _ ≤ _ := hb
      _ ≤ (R * L) * w :=
        mul_le_mul_left (mul_le_mul' (combine (le_max_left B' 1) hM₂.le hj hν₂η rfl) hP) _
      _ = _ := by ac_rfl
    have hu := (ENNReal.le_div_iff_mul_le (Or.inl hL) (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
    rw [ENNReal.mul_div_cancel_right hL ENNReal.ofReal_ne_top] at hu
    rw [← e₂]
    exact (hs₂ B KF f₂ hT hT' hj).trans
      ((mul_le_mul_right hu _).trans (finish hC₂.le (le_max_right _ _) _))

private theorem tensorNlSeminorm_eq_zero_of_ae
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : OperatorKernel Y) (χ : ℝ → ℝ) (T α ν : ℝ) {ι : Type*}
    (b : Module.Basis ι ℝ (equivariantTensorProjections S)) (f : ℝ → Torus2 → Y₂)
    (hf : Function.uncurry f =ᵐ[schauderCylinder T] (0 : ℝ × Torus2 → Y₂)) :
    tensorNlSeminorm S B K χ T α ν b f = 0 := by
  apply le_antisymm _ zero_le
  unfold tensorNlSeminorm
  refine iSup_le fun j => ?_
  apply (nlNorm_le_iff (act := yAct S) (B := B) K χ α ν _).2
  intro k hk
  have h : Function.uncurry (fun t x => (b j).val (f t x)) =ᵐ[schauderCylinder T]
      Function.uncurry (0 : ℝ → Torus2 → Y) := by
    filter_upwards [hf] with z hz
    change (b j).val (f z.1 z.2) = 0
    rw [show f z.1 z.2 = 0 from hz, map_zero]
  rw [nlBlockNorm_congr_ae_cylinder (yAct S) B K χ α ν _ h,
    nlBlockNorm_zero (act := yAct S) (B := B)]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem pointwise_projection_le (L : Y₂ →L[ℝ] Y) {T η : ℝ}
    (f : ℝ → Torus2 → Y₂) :
    Pt T η (fun t x => L (f t x)) ≤ ENNReal.ofReal ‖L‖ * Pt T η f := by
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  have h : ‖L (f t x)‖ₑ ≤ ENNReal.ofReal ‖L‖ * ‖f t x‖ₑ := by
    rw [← ofReal_norm (L (f t x)), ← ofReal_norm (f t x), ← ENNReal.ofReal_mul L.opNorm_nonneg]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm (f t x))
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (weighted_pointwise_at_le (η := η) f ht x) (ENNReal.ofReal ‖L‖)

private theorem bounded_contraction_projection
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (L : Y₂ →L[ℝ] Y) {T η : ℝ}
    (u : ℝ → Torus2 → Y) (v : ℝ → Torus2 → Y₂)
    (hu : ContinuousOn (Function.uncurry u) (Ioc (0 : ℝ) T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ))
    (hu' : Pt T η u < ⊤) (hv' : ∃ U : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖v t x‖ ≤ U) :
    let f := fun t x => L (paracontrolledContraction Q (u t x) (v t x))
    ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ) ∧ Pt T η f < ⊤ := by
  intro f
  let M := (paracontrolledContraction Q).toContinuousBilinearMap
  obtain ⟨A, hA, hM⟩ := M.isBoundedBilinearMap.bound
  obtain ⟨U, hU⟩ := hv'
  constructor
  · exact L.continuous.comp_continuousOn ((M.continuous.comp_continuousOn hu).clm_apply hv)
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (‖L‖ * A) * Pt T η u * ENNReal.ofReal U) ?_
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu'.ne)
        ENNReal.ofReal_ne_top))
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    let m := M (u t x) (v t x)
    have h₁ : ‖L m‖ₑ ≤ ENNReal.ofReal ‖L‖ * ‖m‖ₑ := by
      rw [← ofReal_norm (L m), ← ofReal_norm m, ← ENNReal.ofReal_mul L.opNorm_nonneg]
      exact ENNReal.ofReal_le_ofReal (L.le_opNorm m)
    have h₂ : ENNReal.ofReal ‖M (u t x) (v t x)‖ ≤ ENNReal.ofReal (A * ‖u t x‖ * ‖v t x‖) :=
      ENNReal.ofReal_le_ofReal (hM (u t x) (v t x))
    rw [ofReal_norm, ENNReal.ofReal_mul (mul_nonneg hA.le (norm_nonneg _)),
      ENNReal.ofReal_mul hA.le, ofReal_norm, ofReal_norm] at h₂
    have hp := h₁.trans (mul_le_mul_right h₂ _)
    have hwt : ENNReal.ofReal (t ^ (-η / 2)) * ‖u t x‖ₑ ≤ Pt T η u :=
      weighted_pointwise_at_le (η := η) u ht x
    have hvb : ‖v t x‖ₑ ≤ ENNReal.ofReal U := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hU t ht x)
    refine (mul_le_mul_right hp _).trans ?_
    rw [ENNReal.ofReal_mul L.opNorm_nonneg]
    convert mul_le_mul' (mul_le_mul_right hwt (ENNReal.ofReal ‖L‖ * ENNReal.ofReal A))
      hvb using 1
    ac_rfl

private theorem absorb_estimate_times {T C A B G τ e₁ e₂ h : ℝ}
    (hT : 0 < T) (hT' : T ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (he₁ : 0 ≤ e₁) (he₂ : τ ≤ e₂ + h) (Z X : ℝ≥0∞) :
    ENNReal.ofReal (C * T ^ e₁) * (ENNReal.ofReal (A * T ^ τ) * Z * X ^ 2) +
        ENNReal.ofReal (C * T ^ e₂) *
          (ENNReal.ofReal B * (ENNReal.ofReal (G * T ^ h) * Z) * X ^ 2) ≤
      ENNReal.ofReal (C * (A + B * G)) * ENNReal.ofReal (T ^ τ) * Z * X ^ 2 := by
  have h₁ : T ^ e₁ ≤ 1 := Real.rpow_le_one hT.le hT' he₁
  have h₂ : T ^ (e₂ + h) ≤ T ^ τ := Real.rpow_le_rpow_of_exponent_ge hT hT' he₂
  have H₁ : ENNReal.ofReal (C * T ^ e₁) * (ENNReal.ofReal (A * T ^ τ) * Z * X ^ 2) ≤
      ENNReal.ofReal (C * A) * ENNReal.ofReal (T ^ τ) * Z * X ^ 2 := by
    have hc : ENNReal.ofReal (C * T ^ e₁) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC h₁)
    refine (mul_le_mul_left hc _).trans_eq ?_
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hC]
    ac_rfl
  have H₂ : ENNReal.ofReal (C * T ^ e₂) *
      (ENNReal.ofReal B * (ENNReal.ofReal (G * T ^ h) * Z) * X ^ 2) ≤
      ENNReal.ofReal (C * (B * G)) * ENNReal.ofReal (T ^ τ) * Z * X ^ 2 := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hG,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hB]
    have he : ENNReal.ofReal (T ^ e₂) * ENNReal.ofReal (T ^ h) ≤ ENNReal.ofReal (T ^ τ) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT]
      exact ENNReal.ofReal_le_ofReal h₂
    convert mul_le_mul_right he
      (ENNReal.ofReal C * ENNReal.ofReal B * ENNReal.ofReal G * Z * X ^ 2) using 1 <;> ac_rfl
  refine (add_le_add H₁ H₂).trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul, mul_add,
    ENNReal.ofReal_add (mul_nonneg hC hA) (mul_nonneg hC (mul_nonneg hB hG))]

/-- Internal proof of `local:prop-paracontrolled` (L10078–10092, L10431–10482). -/
theorem paracontrolled_estimate_internal (S : YMHSetting n 𝔤 V)
    {ι : Type*} (b : Module.Basis ι ℝ (equivariantTensorProjections S)) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧
      ∀ c : ℝ, 0 < c → ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
            {ρ : ℝ → ℝ} (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {W : ℕ → ℝ → Torus2 → Y},
            ρ ∈ mollifierClass →
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (oneFormAct S.bracket) T B p' →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            (∀ j, lowDyadicScale T ≤ d j →
              ∀ t ∈ Ioc (0 : ℝ) T, t < c / (d j) ^ 2 → W j t = 0) →
            ∀ i l : Fin 2,
              let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
              let KF := yKernel q p
              let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
              let θ := thetaOf ϰ
              let g := D.ansatz.linear
              let cap := (Finset.range (m + 2)).filter fun k => lowDyadicScale T ≤ d k
              let F := fun t x => ∑ k ∈ cap,
                ∑ l' ∈ (Finset.range (k + 1)).filter (fun l' =>
                    lowDyadicScale T ≤ d l' ∧ d l' ≤ (d k) ^ (1 - θ)),
                  Q (W l' t x) (covD (yAct S) (B t) i (g k t) x)
              let Wsum := fun t x => ∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, W j t x
              let Res := {v : ℕ × ℕ // lowDyadicScale T ≤ d v.1 ∧ lowDyadicScale T ≤ d v.2 ∧
                ¬ d v.1 ≤ (d v.2) ^ (1 - θ) ∧ ¬ d v.2 ≤ (d v.1) ^ (1 - θ)}
              let e := stdOrthonormalBasis ℝ Y
              let f := fun t x => (∑' v : Res,
                  dyadicDuhamel KF χ (d v.1.1) F t x ⊗ₜ[ℝ]
                    covD (yAct S) (B t) l (g v.1.2 t) x) -
                (if i = l then (sigmaSq ρ ε + cRho ρ ε) / 4 else 0) •
                  ∑ a, Q (Wsum t x) (e a) ⊗ₜ[ℝ] e a
              tensorNlSeminorm S B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) b f ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
                  solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) W *
                  (enhancedDataSize S B ϰ T D) ^ 2 := by
  classical
  filter_upwards [paracontrolled_structure_internal S, xStructure_duhamel_regular_of_bounded S,
    paracontrolled_weighted_schauder_inputs S] with C₀ hs hr hw
  filter_upwards [hs, hr, hw, paracontrolled_estimate_exponents, paracontrolled_resonant_majorant]
    with ϰ hs hr hw hexp hres
  let θ := thetaOf ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let α := 1 - reg1Of ϰ
  let τ := (1 - lambda1Of ϰ) / 2
  let e₁ := (lambdaOf ϰ - kappaOf ϰ) / 2 - deltaLossOf ϰ
  let e₂ := (lambdaOf ϰ - 3 * θ - kappaOf ϰ) / 2 - deltaLossOf ϰ
  let h := (α - 4 * θ) / 2
  dsimp only at hexp
  obtain ⟨_, hθ, hθ', h2θ, h2θ', hα, hr₁, _, _, _, _, _, hη, hη', _, _, he₁, he₂⟩ := hexp
  have hθle : θ ≤ 1 / 2 := hθ'.le
  have hθone : θ < 1 := hθ'.trans (by norm_num)
  have hα' : 0 < α := by dsimp [α]; linarith
  have hα₂ : 2 * (2 * θ) < α := by dsimp [α]; linarith
  have he₁' : 0 ≤ e₁ := by dsimp [e₁]; linarith
  have he₂' : τ ≤ e₂ + h := by dsimp [τ, e₂, h, α, θ]; linarith
  have hr₁' : 1 ≤ ENNReal.ofReal (rOf ϰ) := by simpa using ENNReal.ofReal_le_ofReal hr₁
  intro χ hχ
  obtain ⟨T₀, hT₀, hTmax, hs⟩ := hs χ hχ
  obtain ⟨Cw, hCw, hw⟩ := hw χ hχ
  obtain ⟨R, hR, hres⟩ := hres
  refine ⟨T₀, hT₀, hTmax, ?_⟩
  intro c hc Q hQ
  obtain ⟨Cs, hCs, hs⟩ := hs η le_rfl hη.le c hc Q hQ
  obtain ⟨Ch, hCh, hh⟩ := xStructure_weighted_reconstruction_holder (yAct S)
    (η := η) h2θ h2θ' hα₂ hc
  obtain ⟨Cp, _, hpt⟩ := xStructure_weighted_reconstruction_le (yAct S) hα'
  let C := max Cs R
  have hC : 0 < C := hCs.trans_le (le_max_left _ _)
  let L (j : ι) : Y₂ →L[ℝ] Y := (b j).val.toContinuousLinearMap
  have hYoung (j : ι) := paracontrolled_p2_temporal_le_of_regular Q (b j).val hθ hθle hr₁'
  choose Cy hCy hY using hYoung
  let inst : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let U := 1 + ∑ j : ι, (‖L j‖ + Cy j)
  have hU : 0 < U := by
    unfold U
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ =>
      add_nonneg (L j).opNorm_nonneg (hCy j).le)
  have hUj (j : ι) : ‖L j‖ ≤ U ∧ Cy j ≤ U := by
    have hu : ‖L j‖ + Cy j ≤ U :=
      (Finset.single_le_sum (f := fun k => ‖L k‖ + Cy k)
        (fun k _ => add_nonneg (L k).opNorm_nonneg (hCy k).le) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (hCy j).le).trans hu,
      (le_add_of_nonneg_left (L j).opNorm_nonneg).trans hu⟩
  let Cfinal := Cw * (U * C ^ 2 + U * Ch)
  refine ⟨Cfinal, by dsimp [Cfinal]; positivity, ?_⟩
  intro T A₀ B q p' p ρ m input W _hρ hT hT' hflow hloss hq hp' hp hsupport i l
  let KF := yKernel q p
  let K0 := yKernel p' p
  let D := makeEnhancedData S B ϰ T K0 χ ρ m input
  let Z := solNorm (yAct S) B T α η W
  let X := enhancedDataSize S B ϰ T D
  let raw := paracontrolledEstimateSource S B KF K0 χ ρ ϰ T m input Q i l W
  have hTmax' := hT'.trans hTmax
  have hTle : T ≤ 1 := hTmax'.trans (by norm_num)
  change tensorNlSeminorm S B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) b raw ≤
    ENNReal.ofReal Cfinal * ENNReal.ofReal (T ^ τ) * Z * X ^ 2
  by_cases hz : Z = 0 ∨ X = 0
  · have hzero := paracontrolled_raw_eq_zero_of_norm_eq_zero S B KF K0 χ ρ ϰ T m input Q i l W
      hT hθ hθone hr₁ hz
    rw [tensorNlSeminorm_eq_zero_of_ae S B KF χ T _ _ b raw hzero]
    exact zero_le
  have hZ₀ : Z ≠ 0 := fun hz' => hz (Or.inl hz')
  have hX₀ : X ≠ 0 := fun hx' => hz (Or.inr hx')
  have hcoef :
      ENNReal.ofReal Cfinal * ENNReal.ofReal (T ^ τ) ≠ 0 := by
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by dsimp [Cfinal]; positivity)).ne'
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  by_cases hZ : Z = ⊤
  · rw [hZ, ENNReal.mul_top hcoef, ENNReal.top_mul (pow_ne_zero 2 hX₀)]
    exact le_top
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.top_pow (by norm_num), ENNReal.mul_top (mul_ne_zero hcoef hZ₀)]
    exact le_top
  have hZf : Z < ⊤ := lt_top_iff_ne_top.mpr hZ
  have hXf : X < ⊤ := lt_top_iff_ne_top.mpr hX
  let g := D.ansatz.linear
  let G := xStructureLinearSum T (m + 1) g
  let F := xStructureLowSource S B T θ (m + 1) Q i W g
  let Wsum := xStructureReconstruct T W
  let dg (k : ℕ) (t : ℝ) (x : Torus2) := covD (yAct S) (B t) l (g k t) x
  let err := paracontrolledStructureError S B KF K0 χ Q i Wsum G F
  let v := D.paracontrolled i l
  let p₁ := paracontrolledResonantTensor T θ err dg
  let p₂ := fun t x => paracontrolledContraction Q (Wsum t x) (v t x)
  obtain ⟨hg, hcap⟩ := makeEnhancedData_linear_cap S B ϰ T K0 χ ρ m input
  have hdg (j : ℕ) (hj : m + 1 < j) : dg j = 0 := by
    funext t x
    simp [dg, g, D, hg, xStructureCappedBlocks, hj.not_ge, covD, torusPartial]
  have hsplit : raw = p₁ + p₂ := by
    funext t x
    let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
    let k : ℝ := if i = l then (sigmaSq ρ ε + cRho ρ ε) / 4 else 0
    exact paracontrolled_resonant_split T θ k Q Wsum (fun j => dyadicDuhamel KF χ (d j) F)
      (fun j t x => covD (yAct S) (B t) i (dyadicDuhamel K0 χ (d j) G t) x)
      dg hθle hdg t x
  obtain ⟨hgSize, hvSize⟩ := enhancedDataSize_linear_and_para_le S B ϰ T D i l
  have hGF := xStructure_capped_sources_regular S B (m + 1) Q i W g hc hsupport hZf
    (by rw [show xStructureCappedBlocks g (m + 1) = g from hcap]; exact hgSize.trans_lt hXf)
  have hOut (j : ℕ) (_ : j ≤ 2 * (m + 1)) (hj : lowDyadicScale T ≤ d j) :
      solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel KF χ (d j) F) < ⊤ ∧
        solBlockNorm (yAct S) B T 2 0 (d j) (dyadicDuhamel K0 χ (d j) G) < ⊤ := by
    have hf := hr χ hχ hT hTmax' hflow hloss hq hp' hp hj hGF.2.2.2.1 hGF.2.2.2.2
    have hg' := hr χ hχ hT hTmax' hflow hloss hq hp' hp hj hGF.1.1 hGF.1.2
    exact ⟨hf.2.1, hg'.2.2.1⟩
  obtain ⟨hhCont, hhBound⟩ := hh W hT hTmax' hsupport hZf
  rw [show (α - 2 * (2 * thetaOf ϰ)) / 2 = h by dsimp [h, θ]; ring] at hhBound
  have hcont : ContinuousOn (Function.uncurry Wsum) (Ioc (0 : ℝ) T ×ˢ univ) := by
    have hweight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (η / 2))
        (Ioc (0 : ℝ) T ×ˢ univ) :=
      continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
    refine (hweight.smul (hhCont.mono (prod_mono Ioc_subset_Icc_self Subset.rfl))).congr ?_
    intro z hz
    change Wsum z.1 z.2 =
      z.1 ^ (η / 2) • (if z.1 = 0 then 0 else z.1 ^ (-η / 2) • Wsum z.1 z.2)
    rw [ite_eq_right hz.1.1.ne', smul_smul, ← Real.rpow_add hz.1.1,
      show η / 2 + -η / 2 = 0 by ring, Real.rpow_zero, one_smul]
  have hptfin : Pt T η Wsum < ⊤ :=
    (hpt W hT hTmax').trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ))
  have hp₁ := paracontrolled_p1_continuous_of_rows S B KF K0 χ ρ ϰ T m input Q i l W
    hθle hXf hcont hOut
  have hv := paracontrolled_para_regular S B K0 χ ρ ϰ T m input i l hθle hXf
    (fun j hj hj' => (hOut j hj hj').2)
  have hp₁b : Pt T η p₁ ≤ ENNReal.ofReal (C ^ 2 * T ^ τ) * Z * X ^ 2 := by
    apply paracontrolled_p1_pointwise_le_of_structure S B KF K0 χ ρ ϰ T m input Q i l W hC
      ((hres T).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    intro j hj
    have hstruct := hs (g := g) (m + 1) hT hT' hflow hloss hq hp' hp hj hsupport i
    change Pt T η (err j) ≤ ENNReal.ofReal Cs * ENNReal.ofReal (T ^ τ) *
      ENNReal.ofReal ((d j) ^ (-1 - 2 * θ)) * Z *
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (xStructureCappedBlocks g (m + 1)) at hstruct
    rw [hcap] at hstruct
    exact hstruct.trans (mul_le_mul' (by gcongr; exact le_max_left _ _) hgSize)
  rw [hsplit]
  unfold tensorNlSeminorm
  refine iSup_le fun j => ?_
  let f₁ := fun t x => L j (p₁ t x)
  let f₂ := fun t x => L j (p₂ t x)
  change nlNorm (yAct S) B KF χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
    (fun t x => (b j).val ((p₁ + p₂) t x)) ≤ _
  simp only [Pi.add_apply, map_add]
  refine (nlNorm_add_le (act := yAct S) (B := B) KF χ _ _ f₁ f₂).trans ?_
  have hf₁ : ContinuousOn (Function.uncurry f₁) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (L j).continuous.comp_continuousOn hp₁
  have hf₂r := bounded_contraction_projection Q (L j) Wsum v hcont hv.1 hptfin hv.2
  have hf₂ : Integrable (Function.uncurry f₂) (schauderCylinder T) :=
    paracontrolled_integrable_of_pointwise_bound hT hη' f₂ hf₂r.1 hf₂r.2
  obtain ⟨hn₁, hn₂⟩ := hw hT hTmax' hflow hloss hq hp hf₁ hf₂
  have hp₁' : Pt T η f₁ ≤ ENNReal.ofReal ((U * C ^ 2) * T ^ τ) * Z * X ^ 2 := by
    refine (pointwise_projection_le (L j) p₁).trans ((mul_le_mul'
      (ENNReal.ofReal_le_ofReal (hUj j).1) hp₁b).trans_eq ?_)
    rw [mul_assoc U, ENNReal.ofReal_mul hU.le]
    ac_rfl
  have hholdFin := hhBound.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ))
  have hvFin := hvSize.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hX))
  have hp₂' : timeRegLrENorm T (-θ) (ENNReal.ofReal (rOf ϰ))
      (fun t x => t ^ (-η / 2) • f₂ t x) ≤
        ENNReal.ofReal U * (ENNReal.ofReal (Ch * T ^ h) * Z) * X ^ 2 :=
    (hY j hT hTle hhCont hholdFin hv.1 hv.2 hvFin).trans
      (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hUj j).2) hhBound) hvSize)
  exact (add_le_add (hn₁.trans (mul_le_mul_right hp₁' _))
    (hn₂.trans (mul_le_mul_right hp₂' _))).trans
      (absorb_estimate_times hT hTle hCw.le (by positivity) hU.le hCh.le he₁' he₂' Z X)

end YangMillsGlobal.Proofs

end
