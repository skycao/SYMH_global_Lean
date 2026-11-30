/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.IsYEquivariant
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.ModSolBlockNorm
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.ThetaOf
public import YangMillsGlobal.Frozen.Params.ThetaPrimeOf
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Provider for the frozen anchor `trichotomy_two_v1`

Exports `YangMillsGlobal.Proofs.Section8.trichotomy_two`.
The sealed anchor uses this provider.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section8

private theorem trichotomyTwo_weightedJointENorm_word_lt_top
    {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T α η M : ℝ} (hM : 0 < M) {f : SchauderCylinderField E}
    (hf : solBlockNorm act B T α η M f < ⊤)
    {w : List (Option (Fin 2))} (hw : parabolicOrder w ≤ 10) :
    schauderWeightedJointENorm T η (spaceTimeDerivativeWord act B T f w) < ⊤ := by
  let m : Fin 11 := ⟨parabolicOrder w, Nat.lt_succ_of_le hw⟩
  have hmem : w ∈ spaceTimeWords m := (mem_spaceTimeWords_iff _ _).2 rfl
  have hbound := weightedWordSup_le_solBlockNorm (act := act) (B := B) (T := T) α η M f m hmem
  have hword := ENNReal.lt_top_of_mul_ne_top_right (hbound.trans_lt hf).ne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne'
  have hmeasure : schauderCylinder T = volume.restrict (Ioc 0 T ×ˢ (univ : Set Torus2)) :=
    Measure.restrict_prod_eq_prod_univ _
  have hset : MeasurableSet (Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hcont := ((isParabolicC10On_of_solBlockNorm_ne_top hf.ne) w hw).1
  have hweight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2)) (Ioc 0 T ×ˢ univ) :=
    continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  have hmeas : AEStronglyMeasurable
      (Function.uncurry (schauderWeightedField η (spaceTimeDerivativeWord act B T f w)))
      (schauderCylinder T) := hmeasure.symm ▸ (hweight.smul hcont).aestronglyMeasurable hset
  rw [schauderWeightedJointENorm, schauderJointSup, eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_enorm_bound ?_).trans_lt hword
  rw [hmeasure]
  filter_upwards [ae_restrict_mem hset] with z hz
  change ‖z.1 ^ (-η / 2) • spaceTimeDerivativeWord act B T f w z.1 z.2‖ₑ ≤ _
  rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.1.le _)]
  refine le_iSup_of_le z.1 (le_iSup_of_le hz.1 ?_)
  exact le_iSup (fun x => ENNReal.ofReal (z.1 ^ (-η / 2)) *
    ‖spaceTimeDerivativeWord act B T f w z.1 x‖ₑ) z.2

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L10231–10236 and L8653–8667. Finite input norms give joint L¹
of the product and both differentiated products by the time weight envelope. -/
theorem trichotomy_two_integrable_inputs
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ϰ : ℝ)
    {T η M N α : ℝ} (hT : 0 < T) (hη : -2 < η)
    (hM : 0 < M) (hN : 0 < N) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (W g : ℝ → Torus2 → Y) (i : Fin 2)
    (hW : solBlockNorm (yAct S) B T α η M W < ⊤)
    (hg : modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g < ⊤) :
    let d := fun F s => covD (yAct S) (B s) i (F s)
    Integrable (Function.uncurry (fun s y => Q (W s y) (g s y))) (schauderCylinder T) ∧
      Integrable (Function.uncurry (fun s y => Q (W s y) (d g s y))) (schauderCylinder T) ∧
      Integrable (Function.uncurry (fun s y => Q (d W s y) (g s y))) (schauderCylinder T) := by
  have hg₀ : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 N g < ⊤ :=
    (le_self_add : _ ≤ modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g).trans_lt hg
  have hnil : parabolicOrder [] ≤ 10 := by decide
  have hone : parabolicOrder [some i] ≤ 10 := (by decide : 1 ≤ 10)
  have product_integrable {f₁ f₂ : SchauderCylinderField Y}
      (hf₁ : schauderWeightedJointENorm T η f₁ < ⊤)
      (hf₂ : schauderWeightedJointENorm T 0 f₂ < ⊤) :
      Integrable (Function.uncurry (fun t x => Q (f₁ t x) (f₂ t x))) (schauderCylinder T) := by
    apply integrable_of_weightedJointENorm_lt_top hT hη
    have hle := weightedJointENorm_bilinear_le Q.toContinuousBilinearMap f₁ f₂
      (T := T) (η₁ := η) (η₂ := 0)
    simpa only [add_zero, LinearMap.toContinuousBilinearMap_apply] using hle.trans_lt
      (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hf₁ hf₂))
  have hW₀ := trichotomyTwo_weightedJointENorm_word_lt_top hM hW hnil
  have hW₁ := trichotomyTwo_weightedJointENorm_word_lt_top hM hW hone
  have hG₀ := trichotomyTwo_weightedJointENorm_word_lt_top hN hg₀ hnil
  have hG₁ := trichotomyTwo_weightedJointENorm_word_lt_top hN hg₀ hone
  exact ⟨product_integrable hW₀ hG₀, product_integrable hW₀ hG₁, product_integrable hW₁ hG₀⟩

/-- Internal, TeX L10231–10236. Apply covariant Leibniz on each time slice and use
linearity of the integral on the two integrable Duhamel rows. -/
theorem dyadicDuhamel_bilinear_covD_eq_sub
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hQ : IsYEquivariant S Q) {T K : ℝ}
    (B : ℝ → Torus2 → OneFormVal 𝔤) (P : OperatorKernel Y) (χ : ℝ → ℝ)
    (W g : ℝ → Torus2 → Y) (hW : schauderSliceC1 T W) (hg : schauderSliceC1 T g)
    (i : Fin 2) (hRows : DyadicRowsPreserveL1 P χ T K) :
    let d := fun F s => covD (yAct S) (B s) i (F s)
    let F := fun s y => Q (W s y) (d g s y)
    let G := fun s y => Q (d W s y) (g s y)
    Integrable (Function.uncurry F) (schauderCylinder T) →
      Integrable (Function.uncurry G) (schauderCylinder T) →
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        dyadicDuhamel P χ K F t x =
          dyadicDuhamel P χ K (d (fun s y => Q (W s y) (g s y))) t x -
            dyadicDuhamel P χ K G t x := by
  intro d F G hF hG t ht x
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = dyadicDuhamel P χ K (F + G) t x :=
      (dyadicDuhamel_add P χ K (hRows F hF t ht x) (hRows G hG t ht x)).symm
    _ = _ := by
      refine dyadicDuhamel_congr_Ioo P χ K ?_ x
      intro s hs
      funext y
      exact (covD_bilinear_eq_add_of_sliceC1 S Q hQ B W g hW hg i s
        ⟨hs.1, hs.2.le.trans ht.2⟩ y).symm

private theorem trichotomyTwo_weightedJointENorm_word_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α η M : ℝ} (hM : 0 < M) (f : SchauderCylinderField E)
    (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 10) :
    schauderWeightedJointENorm T η (spaceTimeDerivativeWord act B T f w) ≤
      ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) * solBlockNorm act B T α η M f := by
  by_cases hf : solBlockNorm act B T α η M f = ⊤
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM _)).ne']
    exact le_top
  have hfinite := trichotomyTwo_weightedJointENorm_word_lt_top hM (lt_top_iff_ne_top.mpr hf) hw
  have hmeas := aestronglyMeasurable_of_eLpNorm_ne_top hfinite.ne
  rw [schauderWeightedJointENorm, schauderJointSup, eLpNorm_exponent_top hmeas]
  refine (eLpNormEssSup_le_of_ae_enorm_bound ?_).trans
    (weightedWordSup_le_scaled_solBlockNorm act B hM f w hw)
  have hmeasure : schauderCylinder T = volume.restrict (Ioc 0 T ×ˢ (univ : Set Torus2)) :=
    Measure.restrict_prod_eq_prod_univ _
  rw [hmeasure]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
  change ‖z.1 ^ (-η / 2) • spaceTimeDerivativeWord act B T f w z.1 z.2‖ₑ ≤ _
  rw [enorm_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.1.le _)]
  exact le_iSup_of_le z.1 (le_iSup_of_le hz.1 (le_iSup_of_le z.2 le_rfl))

/-- Internal, TeX L10224–10230. Use weighted joint Schauder at input order zero
and extract the two pointwise input bounds. -/
theorem eventually_trichotomy_two_joint_branch (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : OperatorKernel V} {P : OperatorKernel Y} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            ∀ i : Fin 2,
              let K : ℝ := (2 : ℝ) ^ j
              let M : ℝ := (2 : ℝ) ^ l
              let N : ℝ := (2 : ℝ) ^ k
              let η : ℝ := -1 + reg1Of ϰ - kappaOf ϰ
              let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
              let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
              let D := fun F => dyadicDuhamel P χ K F
              let d := fun F s => covD (yAct S) (B s) i (F s)
              let A := ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
                ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ))
              let U := fun F => weightedWordSup (yAct S) B T η (D F) []
              U (fun s y => Q (W s y) (d g s y)) ≤
                A * ENNReal.ofReal (N ^ (2 * kappaOf ϰ) * (N / K)) * X * Z := by
  filter_upwards [eventually_section7_dyadic_weighted_joint S] with C₀ hC₀
  filter_upwards [hC₀, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    eventually_trichotomy_q1_first_summand_exponents] with ϰ hjoint hsmall hexponents
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  have hreg : 0 ≤ reg1Of ϰ := by unfold reg1Of; positivity
  have hreg₁ : reg1Of ϰ ≤ 1 := pow_le_one₀ hsmall.1.le hsmall.2.le
  have hκ : 0 ≤ kappaOf ϰ := by unfold kappaOf; positivity
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hsmall.1.le hsmall.2 (by decide)
  have hη : -2 < η := by dsimp [η]; linarith only [hreg, hκ₁]
  have hη₀ : η ≤ 0 := by dsimp [η]; linarith only [hreg₁, hκ]
  have hα : 0 ≤ α := sub_nonneg.mpr hreg₁
  have hα₁ : α / 2 ≤ 1 := by dsimp [α]; linarith only [hreg]
  have htimeExponent : 1 / 2 - lambdaOf ϰ ≤ α / 2 - deltaLossOf ϰ := by
    dsimp [α, lambdaOf, reg1Of, deltaLossOf]
    have hlam : 0 ≤ ϰ ^ (4 : ℕ) := by positivity
    dsimp [kappaOf] at hκ
    linarith only [hexponents.2.2.2.2, hlam, hκ]
  intro χ hχ Q
  obtain ⟨Cjoint, hCjoint, hbound⟩ := hjoint η η hη hη₀ hη hη₀ χ hχ
  let Cbilin := schauderBilinearBound Q
  have hCjoint₀ : 0 < Cjoint := zero_lt_one.trans_le hCjoint
  have hCbilin : 0 < Cbilin := by unfold Cbilin schauderBilinearBound; positivity
  refine ⟨Cjoint * Cbilin * 128, by positivity, ?_⟩
  intro T A₀ B p P j l k W g hT hT₀ hB hLoss hp hP hj hl i
  let K := (2 : ℝ) ^ j
  let M := (2 : ℝ) ^ l
  let N := (2 : ℝ) ^ k
  let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
  let Z := solBlockNorm (yAct S) B T α η M W
  let F := fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)
  have hK : 0 < K := by positivity
  have hM : 0 < M := by positivity
  have hN : 0 < N := by positivity
  have hnil : parabolicOrder [] ≤ 10 := by decide
  have hone : parabolicOrder [some i] ≤ 10 := (by decide : 1 ≤ 10)
  have horder₀ : parabolicOrder [] = 0 := rfl
  have horder₁ : parabolicOrder [some i] = 1 := rfl
  have hW : schauderWeightedJointENorm T η W ≤ ENNReal.ofReal (M ^ (-α)) * Z := by
    simpa only [spaceTimeDerivativeWord, horder₀, Nat.cast_zero, add_zero] using
      trichotomyTwo_weightedJointENorm_word_le (yAct S) B (T := T) (α := α) (η := η) hM W [] hnil
  have hg : schauderWeightedJointENorm T 0 (fun s => covD (yAct S) (B s) i (g s)) ≤
      ENNReal.ofReal (N ^ (1 + kappaOf ϰ)) * X := by
    have hword := trichotomyTwo_weightedJointENorm_word_le (yAct S) B
      (T := T) (α := -kappaOf ϰ) (η := 0) hN g [some i] hone
    rw [horder₁, Nat.cast_one, neg_neg, add_comm (kappaOf ϰ)] at hword
    exact hword.trans (mul_le_mul_right (le_self_add : _ ≤ X) _)
  have hF : schauderWeightedJointENorm T η F ≤
      ENNReal.ofReal Cbilin * ((ENNReal.ofReal (M ^ (-α)) * Z) *
        (ENNReal.ofReal (N ^ (1 + kappaOf ϰ)) * X)) := by
    have hprod := weightedJointENorm_bilinear_le Q.toContinuousBilinearMap
      (T := T) (η₁ := η) (η₂ := 0) W (fun s => covD (yAct S) (B s) i (g s))
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (norm_nonneg _)]
      at hprod
    simp only [add_zero, LinearMap.toContinuousBilinearMap_apply] at hprod
    exact hprod.trans (mul_le_mul_right (mul_le_mul' hW hg) (ENNReal.ofReal Cbilin))
  have hnl := hbound hT hT₀ hB hp hj hP 0 none F
    (show schauderInputOrder none < 2 + η from by change 0 < 2 + η; linarith only [hη])
    (show schauderDerivativeInputPremises (yAct S) B T F none from trivial)
  simp only [inputNormalization, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    schauderDifferentiatedInput, schauderWeightedScale, sub_self, max_self, mul_one] at hnl
  have hout := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm
    S B P χ (T := T) (α := 0) (η := η) hK F [] hnil
  simp only [zero_add, horder₀, Nat.cast_zero, add_zero] at hout
  have hMscale := rpow_neg_le_of_isGreatest_lowScale_le hT
    (isGreatest_lowDyadicScale hT hT₀) hα hl
  rw [Real.mul_rpow (by norm_num) hT.le] at hMscale
  have hMtime : M ^ (-α) * T ^ (-deltaLossOf ϰ) ≤ 128 * T ^ (1 / 2 - lambdaOf ϰ) := by
    have h128 : (128 : ℝ) ^ (α / 2) ≤ 128 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 128) hα₁
    have hT₁ : T ≤ 1 := hT₀.trans (by norm_num)
    calc
      _ ≤ (128 * T ^ (α / 2)) * T ^ (-deltaLossOf ϰ) :=
        mul_le_mul_of_nonneg_right
          (hMscale.trans (mul_le_mul_of_nonneg_right h128 (Real.rpow_nonneg hT.le _)))
          (Real.rpow_nonneg hT.le _)
      _ = 128 * T ^ (α / 2 - deltaLossOf ϰ) := by
        rw [mul_assoc, ← Real.rpow_add hT, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hT hT₁ htimeExponent) (by norm_num)
  have hMtime' := ENNReal.ofReal_le_ofReal hMtime
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128)] at hMtime'
  have hfrequency :
      ENNReal.ofReal (K ^ (-2 : ℝ)) * ENNReal.ofReal (N ^ (1 + kappaOf ϰ)) =
        ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ)) *
          ENNReal.ofReal (N ^ (2 * kappaOf ϰ) * (N / K)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hN.le _))]
    congr 1
    have hKpower : K ^ (-2 : ℝ) = K ^ (-1 : ℝ) * K ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hK]
      norm_num
    have hNpower : N ^ (1 + kappaOf ϰ) = (N ^ (-kappaOf ϰ) * N ^ (2 * kappaOf ϰ)) * N := by
      calc
        _ = (N ^ (-kappaOf ϰ) * N ^ (2 * kappaOf ϰ)) * N ^ (1 : ℝ) := by
          rw [← Real.rpow_add hN, ← Real.rpow_add hN]
          congr 1
          ring
        _ = _ := by rw [Real.rpow_one]
    rw [hKpower, hNpower, div_eq_mul_inv, Real.rpow_neg_one]
    ac_rfl
  have hestimate := hout.trans (mul_le_mul_right (hnl.trans
    (mul_le_mul' (mul_le_mul_right hLoss _) hF)) _)
  change weightedWordSup (yAct S) B T η (dyadicDuhamel P χ K F) [] ≤
    ENNReal.ofReal (Cjoint * Cbilin * 128) * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
      ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ)) *
      ENNReal.ofReal (N ^ (2 * kappaOf ϰ) * (N / K)) * X * Z
  calc
    _ ≤ (ENNReal.ofReal (M ^ (-α)) * ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) *
        (ENNReal.ofReal Cjoint * ENNReal.ofReal Cbilin) *
        (ENNReal.ofReal (K ^ (-2 : ℝ)) * ENNReal.ofReal (N ^ (1 + kappaOf ϰ))) * X * Z := by
      exact hestimate.trans_eq (by ac_rfl)
    _ ≤ (ENNReal.ofReal 128 * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ))) *
        (ENNReal.ofReal Cjoint * ENNReal.ofReal Cbilin) *
        (ENNReal.ofReal (K ^ (-2 : ℝ)) * ENNReal.ofReal (N ^ (1 + kappaOf ϰ))) * X * Z := by
      gcongr
    _ = _ := by
      rw [hfrequency, ENNReal.ofReal_mul (mul_nonneg hCjoint₀.le hCbilin.le),
        ENNReal.ofReal_mul hCjoint₀.le]
      ac_rfl

private theorem trichotomyTwo_divergence_weightedWordSup_le
    {T η σ : ℝ} (hησ : η ≤ σ) (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (F : ℝ → Torus2 → Y) :
    weightedWordSup (yAct S) B T η F [] ≤
      ENNReal.ofReal (T ^ ((σ - η) / 2)) * weightedWordSup (yAct S) B T σ F [] := by
  simp only [weightedWordSup, ENNReal.mul_iSup]
  refine iSup_mono fun t => iSup_mono fun ht => iSup_mono fun x => ?_
  rw [show -η / 2 = (σ - η) / 2 + -σ / 2 by ring, Real.rpow_add ht.1,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
  have hpow : t ^ ((σ - η) / 2) ≤ T ^ ((σ - η) / 2) :=
    Real.rpow_le_rpow ht.1.le ht.2 (by linarith only [hησ])
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _

private theorem trichotomyTwo_divergence_frequency_factors
    {K N lam κ : ℝ} (hK : 0 < K) (hN : 0 < N) :
    ENNReal.ofReal (K ^ (lam + 2 * κ)) * ENNReal.ofReal (N ^ (-lam + κ)) =
      ENNReal.ofReal (N ^ (-κ)) * ENNReal.ofReal ((K * N) ^ (2 * κ) * (K / N) ^ lam) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _)]
  apply congrArg ENNReal.ofReal
  rw [Real.mul_rpow hK.le hN.le, Real.div_rpow hK.le hN.le, div_eq_mul_inv,
    ← Real.rpow_neg hN.le, Real.rpow_add hK, show -lam + κ = -κ + (2 * κ + -lam) by ring,
    Real.rpow_add hN, Real.rpow_add hN]
  ring

/-- Internal, TeX L10231–10268. Use the covariant product rule and the weighted
temporal estimate at input order one and temporal exponent minus lambda. -/
theorem eventually_trichotomy_two_divergence_branch (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ c : ℝ, 0 < c → ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : OperatorKernel V} {P : OperatorKernel Y} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g < ⊤ →
            solBlockNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ)
              ((2 : ℝ) ^ l) W < ⊤ →
            ∀ i : Fin 2,
              let K : ℝ := (2 : ℝ) ^ j
              let M : ℝ := (2 : ℝ) ^ l
              let N : ℝ := (2 : ℝ) ^ k
              let η : ℝ := -1 + reg1Of ϰ - kappaOf ϰ
              let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
              let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
              let D := fun F => dyadicDuhamel P χ K F
              let d := fun F s => covD (yAct S) (B s) i (F s)
              let A := ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
                ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ))
              let U := fun F => weightedWordSup (yAct S) B T η (D F) []
              U (d (fun s y => Q (W s y) (g s y))) ≤
                A * ENNReal.ofReal ((K * N) ^ (2 * kappaOf ϰ) * (K / N) ^ lambdaOf ϰ) * X * Z := by
  filter_upwards [eventually_section7_dyadic_weighted_temporal S] with C₀ hTemporal
  filter_upwards [hTemporal, eventually_trichotomy_q1_first_summand_exponents,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hSchauder hExp hϰ
  let lam := lambdaOf ϰ
  let κ := kappaOf ϰ
  let σ := -lam - 2 * κ
  let η := -1 + reg1Of ϰ - κ
  let b := lam + κ
  let r := ENNReal.ofReal (rOf ϰ)
  obtain ⟨haκ, hησ, horder, hrate, htime⟩ := hExp
  change -lam ≤ -κ at haκ
  change η + 2 * κ ≤ -lam at hησ
  change -1 < σ + -lam at horder
  change 1 / 2 - lam ≤ -deltaLossOf ϰ + (1 + -lam - reg1Of ϰ - κ) / 2 at htime
  have hlam : 0 < lam := pow_pos hϰ.1 _
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hreg : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hNegLam : -lam < 0 := neg_neg_of_pos hlam
  have hLamLower : -1 ≤ -lam := by dsimp [σ] at horder; linarith only [horder, hκ]
  have hσLower : -2 < σ := by linarith only [horder, hlam]
  have hσUpper : σ ≤ 0 := by dsimp [σ]; linarith only [hlam, hκ]
  have hησ' : η ≤ σ := by linarith only [hησ]
  have hη : -2 < η := by dsimp [η, σ] at horder ⊢; linarith only [horder, hlam, hreg]
  have hr : 1 ≤ rOf ϰ := one_le_rOf hϰ.1 (by linarith only [hϰ.2])
  have hr' : 1 ≤ r := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hrate' : 2 / r.toReal ≤ 2 * κ := by
    change 2 / (ENNReal.ofReal (rOf ϰ)).toReal ≤ 2 * ϰ ^ (64 : ℕ)
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hr)]
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change 2 / ((ϰ ^ (128 : ℕ))⁻¹) ≤ _
    rwa [div_inv_eq_mul]
  intro χ hχ c hc Q hQ
  obtain ⟨C₁, hC₁, hSchauder⟩ := hSchauder (-lam) σ σ
    (by linarith only [hLamLower]) hNegLam.le hσLower hσUpper hσLower hσUpper r hr' χ hχ
  obtain ⟨C₂, hC₂, hTransfer⟩ := exists_solBlockNorm_le_rpow_mul_solBlockNorm
    (𝔤 := 𝔤) (E := Y) (α₁ := b) (η₁ := σ) (α₂ := 1 - reg1Of ϰ) (η₂ := η)
    (by dsimp [b, σ, η]; linarith) hησ' hc
  obtain ⟨C₃, hC₃, hProduct⟩ :=
    timeRegLrENorm_weighted_bilinear_le S Q (ϰ := ϰ) (a := -lam) (b := b) (β := b) (η := σ)
      ⟨hLamLower, haκ⟩ hNegLam (by dsimp [b]; linarith only [hlam, hκ])
      (by dsimp [σ] at horder; dsimp [b]; linarith only [horder])
      (by dsimp [b]; linarith only [hκ]) hr hc
  refine ⟨C₁ * C₃ * C₂, mul_pos (mul_pos (zero_lt_one.trans_le hC₁) hC₃) hC₂, ?_⟩
  intro T A₀ B p P j l k W g hT hT' hB hLoss hp hP hj hl hSupport hg hW i
  let K : ℝ := (2 : ℝ) ^ j
  let M : ℝ := (2 : ℝ) ^ l
  let N : ℝ := (2 : ℝ) ^ k
  let X := modSolBlockNorm (yAct S) B ϰ T (-κ) N g
  let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
  let Z' := solBlockNorm (yAct S) B T b σ M W
  let F : ℝ → Torus2 → Y := fun s y => Q (W s y) (g s y)
  let dF := schauderSpatialInput (yAct S) B i F
  let D := dyadicDuhamel P χ K dF
  let loss := lossFactor S C₀ ϰ T B
  let R := timeRegLrENorm T (-lam / 2) r (schauderWeightedField σ F)
  let L := nlBlockNorm (yAct S) B P χ T 0 σ K dF
  change weightedWordSup (yAct S) B T η D [] ≤ ENNReal.ofReal (C₁ * C₃ * C₂) *
    ENNReal.ofReal (T ^ (1 / 2 - lam)) * ENNReal.ofReal (K ^ (-1 : ℝ)) *
    ENNReal.ofReal (N ^ (-κ)) * ENNReal.ofReal ((K * N) ^ (2 * κ) * (K / N) ^ lam) * X * Z
  have hK : 0 < K := pow_pos (by norm_num) _
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num) (n := j)
  have hM₁ : 1 ≤ M := one_le_pow₀ (by norm_num) (n := l)
  have hN : 0 < N := pow_pos (by norm_num) _
  have hT₁ : T ≤ 1 := hT'.trans (by norm_num)
  have hZ' : Z' ≤ ENNReal.ofReal C₂ * Z := by
    have h := hTransfer (yAct S) B T M W hT hT' hl hSupport
    have hexp : (1 - reg1Of ϰ + η - (b + σ)) / 2 = 0 := by dsimp [η, b, σ]; ring
    simpa only [hexp, Real.rpow_zero, mul_one] using h
  have hZ'fin : Z' < ⊤ := hZ'.trans_lt (ENNReal.mul_lt_top (by simp) hW)
  have hg₀ : solBlockNorm (yAct S) B T (-κ) 0 N g < ⊤ :=
    (le_self_add : _ ≤ X).trans_lt hg
  have hSliceW := schauderSliceC1_of_parabolic S B hB.2.1 W
    (isParabolicC10On_of_solBlockNorm_ne_top hW.ne)
  have hSliceg := schauderSliceC1_of_parabolic S B hB.2.1 g
    (isParabolicC10On_of_solBlockNorm_ne_top hg₀.ne)
  obtain ⟨hF, hLeft, hRight⟩ := trichotomy_two_integrable_inputs S Q ϰ hT hη
    (zero_lt_one.trans_le hM₁) hN B W g i hW hg
  have hInput : schauderDerivativeInputPremises (yAct S) B T F (some i) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact Q.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp₂
        (hSliceW t ht) (hSliceg t ht)
    · change Integrable (Function.uncurry dF) (schauderCylinder T)
      refine (hLeft.add hRight).congr ?_
      have hmeasure : schauderCylinder T =
          volume.restrict (Ioc 0 T ×ˢ (univ : Set Torus2)) :=
        Measure.restrict_prod_eq_prod_univ _
      rw [hmeasure]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
      exact (covD_bilinear_eq_add_of_sliceC1 S Q hQ B W g hSliceW hSliceg i z.1 hz.1 z.2).symm
  have hR : R ≤ ENNReal.ofReal C₃ * ENNReal.ofReal (N ^ (-lam + κ)) * X * Z' := by
    have h := hProduct [] (by decide) hT hT₁ hM₁ hN hSupport hZ'fin hg
    have hnil : parabolicOrder [] = 0 := rfl
    simp only [hnil, Nat.cast_zero, neg_add_cancel, add_zero, Real.rpow_zero, mul_one,
      ENNReal.ofReal_mul hC₃.le] at h
    exact h
  have hBlock : ENNReal.ofReal (K ^ (-1 : ℝ)) * L ≤
      ENNReal.ofReal C₁ * loss * ENNReal.ofReal (K ^ (lam + 2 / r.toReal)) * R := by
    have hm : schauderInputOrder (some i) < 2 + -lam + σ := by
      change (1 : ℝ) < _
      linarith only [horder]
    have hd := hSchauder hT hT' hB hp hj hP 0 (some i) F hm hF hInput
    simpa only [inputNormalization, neg_zero, zero_sub, schauderDifferentiatedInput,
      schauderWeightedScale, sub_self, Real.rpow_zero, max_self, ENNReal.ofReal_one,
      mul_one, schauderTemporalScale, neg_neg] using hd
  have hExtract : weightedWordSup (yAct S) B T σ D [] ≤
      ENNReal.ofReal (K ^ (-1 : ℝ)) * (ENNReal.ofReal (K ^ (-1 : ℝ)) * L) := by
    have h := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm S B P χ
      (T := T) (α := 0) (η := σ) hK dF [] (by decide)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ← Real.rpow_add hK]
    norm_num [parabolicOrder] at h ⊢
    exact h
  have hTime : ENNReal.ofReal (T ^ ((σ - η) / 2)) *
      ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ≤ ENNReal.ofReal (T ^ (1 / 2 - lam)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁
      (by dsimp [σ, η]; linarith only [htime]))
  have hFreq : ENNReal.ofReal (K ^ (lam + 2 / r.toReal)) ≤
      ENNReal.ofReal (K ^ (lam + 2 * κ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hK₁ (add_le_add_right hrate' lam))
  calc
    weightedWordSup (yAct S) B T η D [] ≤
        ENNReal.ofReal (T ^ ((σ - η) / 2)) * weightedWordSup (yAct S) B T σ D [] :=
      trichotomyTwo_divergence_weightedWordSup_le hησ' S B D
    _ ≤ ENNReal.ofReal (T ^ ((σ - η) / 2)) * (ENNReal.ofReal (K ^ (-1 : ℝ)) *
        (ENNReal.ofReal C₁ * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
          ENNReal.ofReal (K ^ (lam + 2 * κ)) *
          (ENNReal.ofReal C₃ * ENNReal.ofReal (N ^ (-lam + κ)) * X * (ENNReal.ofReal C₂ * Z)))) :=
      mul_le_mul_right (hExtract.trans (mul_le_mul_right
        (hBlock.trans (mul_le_mul' (mul_le_mul' (mul_le_mul_right hLoss _) hFreq)
          (hR.trans (mul_le_mul_right hZ' _)))) _)) _
    _ = ENNReal.ofReal (C₁ * C₃ * C₂) *
        (ENNReal.ofReal (T ^ ((σ - η) / 2)) * ENNReal.ofReal (T ^ (-deltaLossOf ϰ))) *
        ENNReal.ofReal (K ^ (-1 : ℝ)) *
        (ENNReal.ofReal (K ^ (lam + 2 * κ)) * ENNReal.ofReal (N ^ (-lam + κ))) * X * Z := by
      rw [ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC₁) hC₃.le),
        ENNReal.ofReal_mul (zero_le_one.trans hC₁)]
      ac_rfl
    _ ≤ _ := by
      rw [trichotomyTwo_divergence_frequency_factors hK hN]
      simpa only [mul_assoc] using mul_le_mul_left
        (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
          (mul_le_mul_right hTime _) _) _) _) _) _

private theorem trichotomyTwo_highLow_schauder
    (S : YMHSetting n 𝔤 V) {C T K a η r δ : ℝ}
    {B : SchauderCylinderField (OneFormVal 𝔤)} {P : OperatorKernel Y} {χ : ℝ → ℝ}
    {Λ : ℝ≥0∞} {f : SchauderCylinderField Y}
    (hT : 0 < T) (hK : 0 < K) (hr : 0 ≤ r) (haη : 0 < 2 + a + η)
    (hΛ : Λ ≤ ENNReal.ofReal (T ^ (-δ)))
    (hS : WeightedTemporalEstimate (yAct S) B P χ T K a η η
      (ENNReal.ofReal r) (ENNReal.ofReal C * Λ))
    (hf : Integrable (Function.uncurry f) (schauderCylinder T)) :
    weightedWordSup (yAct S) B T η (dyadicDuhamel P χ K f) [] ≤
      ENNReal.ofReal (C * T ^ (-δ) * K ^ (-2 - a + 2 / r)) *
        timeRegLrENorm T (a / 2) (ENNReal.ofReal r) (schauderWeightedField η f) := by
  have h := hS 0 none f haη hf trivial
  simp only [inputNormalization, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    schauderDifferentiatedInput, schauderWeightedScale, sub_self, max_self, mul_one,
    schauderTemporalScale, ENNReal.toReal_ofReal hr] at h
  have hword := weightedWordSup_dyadicDuhamel_le_scaled_nlBlockNorm
    (T := T) (α := 0) (η := η) S B P χ hK f [] (by decide)
  simp only [show parabolicOrder [] = 0 by rfl, Nat.cast_zero, zero_add, add_zero] at hword
  calc
    _ ≤ _ := hword
    _ ≤ ENNReal.ofReal (K ^ (-2 : ℝ)) *
        ((ENNReal.ofReal C * ENNReal.ofReal (T ^ (-δ))) *
          ENNReal.ofReal (K ^ (-a + 2 / r)) *
          timeRegLrENorm T (a / 2) (ENNReal.ofReal r) (schauderWeightedField η f)) :=
      mul_le_mul_right (h.trans (mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_right hΛ _) _) _)) _
    _ = (ENNReal.ofReal C * ENNReal.ofReal (T ^ (-δ)) *
        (ENNReal.ofReal (K ^ (-2 : ℝ)) * ENNReal.ofReal (K ^ (-a + 2 / r)))) *
        timeRegLrENorm T (a / 2) (ENNReal.ofReal r) (schauderWeightedField η f) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hT.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), ← Real.rpow_add hK,
        ← ENNReal.ofReal_mul' (Real.rpow_nonneg hK.le _),
        show (-2 : ℝ) + (-a + 2 / r) = -2 - a + 2 / r by ring]

private theorem trichotomyTwo_highLow_product
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    {ϰ a v β η c : ℝ} (ha : a ∈ Icc (-1 : ℝ) (-kappaOf ϰ)) (ha₀ : a < 0)
    (hv : 0 < v) (hv₁ : v ≤ 1) (hr : 1 ≤ rOf ϰ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T M N : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {W g : ℝ → Torus2 → Y},
        0 < T → T ≤ 1 → 1 ≤ M → 0 < N →
        (∀ t ∈ Ioc (0 : ℝ) T, t < c / M ^ 2 → W t = 0) →
        solBlockNorm (yAct S) B T β η M W < ⊤ →
        modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g < ⊤ →
        ∀ i : Fin 2,
          timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
              (schauderWeightedField η fun t x => Q (covD (yAct S) (B t) i (W t) x) (g t x)) ≤
            ENNReal.ofReal (C * M ^ (1 - a - β + v) * N ^ (a + kappaOf ϰ)) *
              modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g *
              solBlockNorm (yAct S) B T β η M W := by
  have hb : 0 < -a + v := by linarith only [ha₀, hv]
  have hb₂ : -a + v ≤ 2 := by linarith only [ha.1, hv₁]
  have hab : 0 < a + (-a + v) := by linarith only [hv]
  obtain ⟨C, hC, h⟩ :=
    timeRegLrENorm_weighted_bilinear_le S Q (β := β) (η := η) ha ha₀ hb hb₂ hab hr hc
  refine ⟨C, hC, ?_⟩
  intro T M N B W g hT hT₁ hM hN hW hZ hX i
  have hi : parabolicOrder [some i] ≤ 8 := (by decide : 1 ≤ 8)
  have hbound := h [some i] hi hT hT₁ hM hN hW hZ hX
  rw [show parabolicOrder [some i] = 1 by rfl, Nat.cast_one,
    show -β + (-a + v) + 1 = 1 - a - β + v by ring] at hbound
  exact hbound

/-- Internal, TeX L9150–9175 and L10268–10283. Use the two high-low temporal
exponents and the singleton case of the summation bound. -/
theorem eventually_trichotomy_two_highLow_branch (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ c : ℝ, 0 < c → ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y,
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : OperatorKernel V} {P : OperatorKernel Y} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - thetaOf ϰ) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g < ⊤ →
            solBlockNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ)
              ((2 : ℝ) ^ l) W < ⊤ →
            ∀ i : Fin 2,
              let K : ℝ := (2 : ℝ) ^ j
              let M : ℝ := (2 : ℝ) ^ l
              let N : ℝ := (2 : ℝ) ^ k
              let η : ℝ := -1 + reg1Of ϰ - kappaOf ϰ
              let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
              let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
              let D := fun F => dyadicDuhamel P χ K F
              let d := fun F s => covD (yAct S) (B s) i (F s)
              let A := ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
                ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ))
              let U := fun F => weightedWordSup (yAct S) B T η (D F) []
              U (fun s y => Q (d W s y) (g s y)) ≤
                A * ENNReal.ofReal (K ^ (-lambdaOf ϰ)) * X * Z := by
  classical
  filter_upwards [eventually_section7_dyadic_weighted_temporal S] with C₀ hC₀
  filter_upwards [hC₀, eventually_trichotomy_q1_highLow_exponents,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hS hExp hϰ
  let κ := kappaOf ϰ
  let ρ := reg1Of ϰ
  let θ := thetaOf ϰ
  let lam := lambdaOf ϰ
  let δ := deltaLossOf ϰ
  let r := rOf ϰ
  let α := -2 * κ
  let β := 1 - ρ
  let η := -1 + ρ - κ
  let γ := -2 * ρ / θ
  let τ := -1 + lam - γ
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hθ : 0 < θ := pow_pos hϰ.1 _
  have hθ₁ : θ < 1 := pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide)
  have hr : 1 ≤ r := one_le_rOf hϰ.1 (hϰ.2.le.trans (by norm_num))
  have hR : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hinvr : 1 / r = ϰ ^ 128 := by simp [r, rOf, zpow_neg]
  have htwor : 2 / r = 2 * ϰ ^ 128 := by rw [← hinvr]; ring
  obtain ⟨hαη, hβ, hη, hgap, hdecay, hτ, hbudget⟩ := hExp
  change -1 - η < α ∧ α < 0 at hαη
  change 0 < β ∧ β < 1 at hβ
  change -1 < η ∧ η ≤ 0 at hη
  change (1 - θ) * (1 - α - β) < θ * (1 + α) at hgap
  change γ + η - η < α - (1 - θ) / θ * (1 - α - β) - 2 * ϰ ^ 128 at hdecay
  change -1 + lam + 2 * ρ / θ ≤ 0 at hτ
  have hτ₀ : τ ≤ 0 := by
    dsimp [τ, γ]
    rw [show -1 + lam - (-2 * ρ / θ) = -1 + lam + 2 * ρ / θ by ring]
    exact hτ
  rw [← htwor] at hdecay
  let σ₀ := γ - α + 2 / r + (1 - θ) / θ * (1 - α - β)
  have hσ₀ : σ₀ < 0 := by dsimp [σ₀]; linarith only [hdecay]
  have hεcap : 0 < (1 - θ) / θ := div_pos (sub_pos.mpr hθ₁) hθ
  have hσcap : 0 < -σ₀ / 2 := by linarith only [hσ₀]
  -- The same ε controls the Hölder exponent and the decay of the dyadic sum.
  have hκε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 κ := Ioo_mem_nhdsGT hκ
  have hex := hκε.and
    (((eventually_lt_nhds hεcap).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds hσcap).filter_mono nhdsWithin_le_nhds).and
        (eventually_sum_dyadic_high_low_le hθ hθ₁ hαη.2 hβ.2 hgap hdecay)))
  obtain ⟨ε, ⟨hε, hεκ⟩, hεθ, hεσ, Csum, hCsum, hsum⟩ := hex.exists
  let v := θ * ε / (1 - θ)
  let σ := σ₀ + 2 * ε
  have hv : 0 < v := div_pos (mul_pos hθ hε) (sub_pos.mpr hθ₁)
  have hv₁ : v ≤ 1 := (div_le_iff₀ (sub_pos.mpr hθ₁)).2
    (by linarith only [(lt_div_iff₀ hθ).mp hεθ])
  have hσ : σ ≤ 0 := by dsimp [σ]; linarith only [hεσ]
  have hGain : 1 / 2 - lam ≤ -δ + (-σ / 2) + (-τ / 2) := by
    have hq : 1 - α - β = ρ + 2 * κ := by dsimp [α, β]; ring
    have hhalf : (1 - θ) / (2 * θ) = (1 - θ) / θ / 2 := by
      rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
    change 1 / 2 - lam ≤
      -δ + ρ / θ - (1 - θ) / (2 * θ) * (ρ + 2 * κ) -
        ϰ ^ 128 - 2 * κ + (1 - lam) / 2 - ρ / θ at hbudget
    rw [hhalf, ← hinvr] at hbudget
    have hexp : -δ + (-σ / 2) + (-τ / 2) =
        -δ + ρ / θ - (1 - θ) / θ / 2 * (ρ + 2 * κ) -
          1 / r - κ - ε + (1 - lam) / 2 - ρ / θ := by
      dsimp [σ, σ₀, τ]
      rw [hq]
      dsimp only [α]
      ring
    rw [hexp]
    linarith only [hbudget, hεκ]
  have hη₂ : -2 < η := by linarith only [hη.1]
  have hα₁ : -1 ≤ α := by linarith only [hαη.1, hη.2]
  have hακ : α ≤ -κ := by dsimp [α]; linarith only [hκ]
  have hminκ : (-1 : ℝ) ∈ Icc (-1 : ℝ) (-κ) := ⟨le_rfl, hα₁.trans hακ⟩
  have hακ' : α ∈ Icc (-1 : ℝ) (-κ) := ⟨hα₁, hακ⟩
  intro χ hχ c hc Q
  obtain ⟨S₁, hS₁, hSch₁⟩ := hS (-1) η η (by norm_num) (by norm_num)
    hη₂ hη.2 hη₂ hη.2 _ hR χ hχ
  obtain ⟨S₂, _, hSch₂⟩ := hS α η η (by linarith only [hα₁]) hαη.2.le
    hη₂ hη.2 hη₂ hη.2 _ hR χ hχ
  obtain ⟨D₁, hD₁, hProd₁⟩ := trichotomyTwo_highLow_product S Q (β := β) (η := η)
    hminκ (by norm_num) hv hv₁ hr hc
  obtain ⟨D₂, hD₂, hProd₂⟩ := trichotomyTwo_highLow_product S Q (β := β) (η := η)
    hακ' hαη.2 hv hv₁ hr hc
  let Cbase := max (S₁ * D₁) (S₂ * D₂)
  have hCbase : 0 < Cbase := (mul_pos (zero_lt_one.trans_le hS₁) hD₁).trans_le (le_max_left _ _)
  let C := Cbase * Csum * (128 : ℝ) ^ (-σ / 2) * (128 : ℝ) ^ (-τ / 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T A₀ B p P j l k W g hT hT₀ hB hLoss hp hP hj hl hk hMN hW hX hZ i
  let K : ℝ := 2 ^ j
  let M : ℝ := 2 ^ l
  let N : ℝ := 2 ^ k
  let X := modSolBlockNorm (yAct S) B ϰ T (-κ) N g
  let Z := solBlockNorm (yAct S) B T β η M W
  let f : SchauderCylinderField Y := fun t x => Q (covD (yAct S) (B t) i (W t) x) (g t x)
  let U := weightedWordSup (yAct S) B T η (dyadicDuhamel P χ K f) []
  change U ≤ ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lam)) *
    ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-κ)) *
    ENNReal.ofReal (K ^ (-lam)) * X * Z
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hN : 0 < N := by dsimp [N]; positivity
  have hT₁ : T ≤ 1 := hT₀.trans (by norm_num)
  have hf : Integrable (Function.uncurry f) (schauderCylinder T) :=
    (trichotomy_two_integrable_inputs S Q ϰ hT hη₂ hM hN B W g i hZ hX).2.2
  let temporal (a : ℝ) := timeRegLrENorm T (a / 2) (ENNReal.ofReal r) (schauderWeightedField η f)
  -- Factor out N^(-κ), leaving the high-frequency power N^(a-α) in each summand.
  let block (a : ℝ) := K ^ (γ - a + 2 / r) * N ^ (a - α) * M ^ (1 - a - β + v)
  let F := Cbase * T ^ (-δ) * K ^ (-γ - 2) * N ^ (-κ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbound (a D E : ℝ) (hE : 0 ≤ E) (hDE : D * E ≤ Cbase)
      (hs : U ≤ ENNReal.ofReal (D * T ^ (-δ) * K ^ (-2 - a + 2 / r)) * temporal a)
      (ht : temporal a ≤ ENNReal.ofReal (E * M ^ (1 - a - β + v) * N ^ (a + κ)) * X * Z) :
      U ≤ ENNReal.ofReal (F * block a) * X * Z := by
    calc
      U ≤ ENNReal.ofReal (D * T ^ (-δ) * K ^ (-2 - a + 2 / r)) *
          (ENNReal.ofReal (E * M ^ (1 - a - β + v) * N ^ (a + κ)) * X * Z) :=
        hs.trans (mul_le_mul_right ht _)
      _ = (ENNReal.ofReal (D * T ^ (-δ) * K ^ (-2 - a + 2 / r)) *
          ENNReal.ofReal (E * M ^ (1 - a - β + v) * N ^ (a + κ))) * X * Z := by ac_rfl
      _ = ENNReal.ofReal
            (D * E * T ^ (-δ) * K ^ (-γ - 2) * N ^ (-κ) * block a) * X * Z := by
        have hnonneg : 0 ≤ E * M ^ (1 - a - β + v) * N ^ (a + κ) := by positivity
        rw [← ENNReal.ofReal_mul' hnonneg]
        congr 3
        dsimp [block, α]
        rw [show -2 - a + 2 / r = (-γ - 2) + (γ - a + 2 / r) by ring,
          show a + κ = -κ + (a - -2 * κ) by ring, Real.rpow_add hK, Real.rpow_add hN]
        ring
      _ ≤ _ := by
        apply mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        dsimp [F]
        gcongr
  have haη₁ : 0 < 2 + (-1 : ℝ) + η := by linarith only [hη.1]
  have haη₂ : 0 < 2 + α + η := by linarith only [hαη.1]
  have hU₁ := hbound (-1) S₁ D₁ hD₁.le (le_max_left _ _)
    (trichotomyTwo_highLow_schauder S hT hK (zero_le_one.trans hr) haη₁ hLoss
      (hSch₁ hT hT₀ hB hp hj hP) hf)
    (hProd₁ hT hT₁ hM₁ hN hW hZ hX i)
  have hU₂ := hbound α S₂ D₂ hD₂.le (le_max_right _ _)
    (trichotomyTwo_highLow_schauder S hT hK (zero_le_one.trans hr) haη₂ hLoss
      (hSch₂ hT hT₀ hB hp hj hP) hf)
    (hProd₂ hT hT₁ hM₁ hN hW hZ hX i)
  -- The (k, l) pair belongs to both filters of the finite sum.
  let L := max k l + 1
  let Nlo := lowDyadicScale T
  have hlo := isGreatest_lowDyadicScale hT hT₀
  have hlo₁ : 1 ≤ Nlo :=
    (by norm_num : (1 : ℝ) ≤ 2).trans (isGreatest_dyadic_lowScale_bounds hT hT₀ hlo).1
  let high := (Finset.range L).filter (fun m => Nlo ≤ (2 : ℝ) ^ m)
  let low (m : ℕ) := (Finset.range L).filter
    (fun n => Nlo ≤ (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ m) ^ (1 - θ))
  let summand (m n : ℕ) :=
    min (K ^ (γ + η - η + 1 + 2 / r) * ((2 : ℝ) ^ m) ^ (-1 - α) *
      ((2 : ℝ) ^ n) ^ (2 - β + v))
      (K ^ (γ + η - η - α + 2 / r) * ((2 : ℝ) ^ n) ^ (1 - α - β + v))
  have hk' : k ∈ high := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)), hk⟩
  have hl' : l ∈ low k := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)), hl, hMN⟩
  have hsingle : min (block (-1)) (block α) ≤ Csum * Nlo ^ σ := by
    have hsum' := hsum Nlo hlo₁ K hj L
    have hnonneg (m n : ℕ) : 0 ≤ summand m n := by dsimp [summand]; positivity
    have heq : min (block (-1)) (block α) = summand k l := by
      dsimp [block, summand, M, N]
      rw [add_sub_cancel_right, sub_self, Real.rpow_zero, mul_one, sub_neg_eq_add]
      norm_num
    have hexp : γ + η - η - α + 2 / r + (1 - θ) / θ * (1 - α - β) + 2 * ε = σ := by
      dsimp [σ, σ₀]
      ring
    calc
      _ = _ := heq
      _ ≤ ∑ n ∈ low k, summand k n := Finset.single_le_sum (fun n _ => hnonneg k n) hl'
      _ ≤ ∑ m ∈ high, ∑ n ∈ low m, summand m n :=
        Finset.single_le_sum (fun m _ => Finset.sum_nonneg (fun n _ => hnonneg m n)) hk'
      _ ≤ _ := by rw [← hexp]; exact hsum'
  have hU : U ≤ ENNReal.ofReal (F * (Csum * Nlo ^ σ)) * X * Z := by
    rcases le_total (block (-1)) (block α) with h | h
    · rw [min_eq_left h] at hsingle
      exact hU₁.trans (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsingle hF)) _) _)
    · rw [min_eq_right h] at hsingle
      exact hU₂.trans (mul_le_mul_left (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsingle hF)) _) _)
  -- Convert the two remaining nonpositive scale powers using the dyadic floor.
  have hσfloor : Nlo ^ σ ≤ (128 * T) ^ (-σ / 2) := by
    simpa only [neg_neg] using rpow_neg_le_of_isGreatest_lowScale_le hT hlo
      (neg_nonneg.mpr hσ) le_rfl
  have hτfloor : K ^ τ ≤ (128 * T) ^ (-τ / 2) := by
    simpa only [neg_neg] using rpow_neg_le_of_isGreatest_lowScale_le hT hlo
      (neg_nonneg.mpr hτ₀) hj
  have htime : T ^ (-δ + (-σ / 2) + (-τ / 2)) ≤ T ^ (1 / 2 - lam) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ hGain
  have hcoeff : F * (Csum * Nlo ^ σ) ≤ C * T ^ (1 / 2 - lam) * K ^ (-1 : ℝ) *
      N ^ (-κ) * K ^ (-lam) := by
    dsimp [F]
    rw [show -γ - 2 = -1 + -lam + τ by dsimp [τ]; ring,
      Real.rpow_add hK, Real.rpow_add hK]
    calc
      _ ≤ Cbase * T ^ (-δ) *
          (K ^ (-1 : ℝ) * K ^ (-lam) * (128 * T) ^ (-τ / 2)) *
          N ^ (-κ) * (Csum * (128 * T) ^ (-σ / 2)) := by gcongr
      _ = C * T ^ (-δ + (-σ / 2) + (-τ / 2)) * K ^ (-1 : ℝ) * N ^ (-κ) * K ^ (-lam) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le,
          Real.rpow_add hT, Real.rpow_add hT]
        dsimp [C]
        ring
      _ ≤ _ := by gcongr
  apply hU.trans
  apply mul_le_mul_left (mul_le_mul_left ?_ _) _
  rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hT.le _),
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hK.le _),
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hN.le _),
    ← ENNReal.ofReal_mul' (Real.rpow_nonneg hK.le _)]
  exact ENNReal.ofReal_le_ofReal hcoeff

/-- Internal, TeX L10216–10283. Combine the joint and product-rule branches,
use the q1 exponent closure, and retain only finite, nonzero input norms. -/
theorem eventually_trichotomy_two_endpoint (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ c : ℝ, 0 < c → ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ, 0 < C ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : OperatorKernel V} {P : OperatorKernel Y} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - thetaOf ϰ) →
            ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
              (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            ∀ i : Fin 2,
              weightedWordSup (yAct S) B T (-1 + reg1Of ϰ - kappaOf ϰ)
                  (dyadicDuhamel P χ ((2 : ℝ) ^ j)
                    (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y))) [] ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                  solBlockNorm (yAct S) B T (1 - reg1Of ϰ)
                    (-1 + reg1Of ϰ - kappaOf ϰ) ((2 : ℝ) ^ l) W := by
  filter_upwards [eventually_trichotomy_two_joint_branch S,
    eventually_trichotomy_two_divergence_branch S, eventually_trichotomy_two_highLow_branch S,
    section7_dyadic_rows_preserveL1_of_finite_loss S] with C₀ hJ hD hH hRows
  filter_upwards [hJ, hD, hH, eventually_trichotomy_q1_closure,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ϰ hJ hD hH hclose hϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  have hκ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  have hη : -2 < η := by
    have hreg : 0 ≤ reg1Of ϰ := by unfold reg1Of; positivity
    dsimp [η]
    linarith only [hreg, hκ]
  intro χ hχ c hc Q hQ
  obtain ⟨Cj, hCj, hjoint⟩ := hJ χ hχ Q
  obtain ⟨Cd, _, hdivergence⟩ := hD χ hχ c hc Q hQ
  obtain ⟨Ch, _, hhighLow⟩ := hH χ hχ c hc Q
  let C := max Cj (max Cd Ch)
  have hC : 0 < C := hCj.trans_le (le_max_left _ _)
  refine ⟨C * 2, by positivity, ?_⟩
  intro T A₀ B p P j l k W g hT hT₀ hB hLoss hp hP hj hl hk hMN hKN hW i
  let K := (2 : ℝ) ^ j
  let M := (2 : ℝ) ^ l
  let N := (2 : ℝ) ^ k
  let X := modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) N g
  let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
  let d := fun (f : ℝ → Torus2 → Y) s => covD (yAct S) (B s) i (f s)
  let F := fun s y => Q (W s y) (d g s y)
  let G := fun s y => Q (d W s y) (g s y)
  let J := d (fun s y => Q (W s y) (g s y))
  let U := fun f => weightedWordSup (yAct S) B T η (dyadicDuhamel P χ K f) []
  let A := fun c' : ℝ => ENNReal.ofReal c' * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
    ENNReal.ofReal (K ^ (-1 : ℝ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ))
  let b := 2 * K ^ (-2 * thetaOf ϰ)
  have hK₁ : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hN₁ : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hM : 0 < M := by positivity
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  change U F ≤ ENNReal.ofReal (C * 2) * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
    ENNReal.ofReal (K ^ (-1 - 2 * thetaOf ϰ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ)) * X * Z
  suffices h : U F ≤ A C * ENNReal.ofReal b * X * Z by
    refine h.trans_eq ?_
    dsimp only [A, b]
    have hpow : K ^ (-1 - 2 * thetaOf ϰ) = K ^ (-1 : ℝ) * K ^ (-2 * thetaOf ϰ) := by
      rw [← Real.rpow_add hK]
      congr 1
      ring
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      hpow, ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
    ac_rfl
  have hzero (hF : ∀ s ∈ Ioc (0 : ℝ) T, F s = 0) : U F = 0 := by
    apply le_antisymm ?_ bot_le
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    have hDt : dyadicDuhamel P χ K F t x = 0 := by
      rw [dyadicDuhamel_congr_Ioo P χ K
        (fun s hs => hF s ⟨hs.1, hs.2.le.trans ht.2⟩) x]
      simp [dyadicDuhamel]
    change ENNReal.ofReal (t ^ (-η / 2)) * ‖dyadicDuhamel P χ K F t x‖ₑ ≤ 0
    simp [hDt]
  have hg : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 N g ≤ X := le_self_add
  by_cases hZ₀ : Z = 0
  · rw [hzero, hZ₀, mul_zero]
    intro s hs
    have hs₀ := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hM W hZ₀ s hs).1
    funext y
    simp [F, hs₀]
  by_cases hX₀ : X = 0
  · rw [hzero, hX₀, mul_zero, zero_mul]
    have hg₀ := le_antisymm (hg.trans_eq hX₀) bot_le
    intro s hs
    have hs₀ := (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B hN g hg₀ s hs).2 i
    funext y
    simp [F, d, hs₀]
  have hAb : A C * ENNReal.ofReal b ≠ 0 := by
    dsimp only [A, b]
    simp only [mul_ne_zero_iff, ENNReal.ofReal_ne_zero_iff]
    exact ⟨⟨⟨⟨hC, Real.rpow_pos_of_pos hT _⟩, Real.rpow_pos_of_pos hK _⟩,
      Real.rpow_pos_of_pos hN _⟩, mul_pos zero_lt_two (Real.rpow_pos_of_pos hK _)⟩
  by_cases hX : X = ⊤
  · rw [hX, ENNReal.mul_top hAb, ENNReal.top_mul hZ₀]
    exact le_top
  by_cases hZ : Z = ⊤
  · rw [hZ, ENNReal.mul_top (mul_ne_zero hAb hX₀)]
    exact le_top
  have hXf := lt_top_iff_ne_top.mpr hX
  have hZf := lt_top_iff_ne_top.mpr hZ
  have hsliceW := schauderSliceC1_of_parabolic S B hB.2.1 W
    (isParabolicC10On_of_solBlockNorm_ne_top hZ)
  have hsliceG := schauderSliceC1_of_parabolic S B hB.2.1 g
    (isParabolicC10On_of_solBlockNorm_ne_top (hg.trans_lt hXf).ne)
  have hrow := hRows ϰ χ hχ hT hT₀ hK hB.2.1 hp hP (hLoss.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨_, hF, hG⟩ := trichotomy_two_integrable_inputs S Q ϰ hT hη hM hN B W g i hZf hXf
  have hsplit := dyadicDuhamel_bilinear_covD_eq_sub S Q hQ B P χ W g hsliceW hsliceG i hrow hF hG
  have hsum : U F ≤ U J + U G := by
    refine iSup₂_le fun t ht => iSup_le fun x => ?_
    change ENNReal.ofReal (t ^ (-η / 2)) * ‖dyadicDuhamel P χ K F t x‖ₑ ≤ _
    rw [hsplit t ht x]
    have hsub : ‖dyadicDuhamel P χ K J t x - dyadicDuhamel P χ K G t x‖ₑ ≤
        ‖dyadicDuhamel P χ K J t x‖ₑ + ‖dyadicDuhamel P χ K G t x‖ₑ := by
      simpa only [sub_eq_add_neg, enorm_neg] using
        enorm_add_le (dyadicDuhamel P χ K J t x) (-dyadicDuhamel P χ K G t x)
    refine (mul_le_mul_right hsub _).trans ?_
    rw [mul_add]
    have hpoint (f : ℝ → Torus2 → Y) :
        ENNReal.ofReal (t ^ (-η / 2)) * ‖dyadicDuhamel P χ K f t x‖ₑ ≤ U f :=
      le_iSup_of_le t (le_iSup_of_le ht (le_iSup
        (fun y => ENNReal.ofReal (t ^ (-η / 2)) * ‖dyadicDuhamel P χ K f t y‖ₑ) x))
    exact add_le_add (hpoint J) (hpoint G)
  let bJ := N ^ (2 * kappaOf ϰ) * (N / K)
  let bD := (K * N) ^ (2 * kappaOf ϰ) * (K / N) ^ lambdaOf ϰ
  let bH := K ^ (-lambdaOf ϰ)
  have hraise {C' : ℝ} {b' : ℝ≥0∞} (h' : C' ≤ C) :
      A C' * b' * X * Z ≤ A C * b' * X * Z := by
    dsimp only [A]
    gcongr
  have hleft : U F ≤ A C * ENNReal.ofReal bJ * X * Z :=
    (hjoint hT hT₀ hB hLoss hp hP hj hl i).trans (hraise (le_max_left _ _))
  have hdiv : U J ≤ A C * ENNReal.ofReal bD * X * Z :=
    (hdivergence hT hT₀ hB hLoss hp hP hj hl hW hXf hZf i).trans
      (hraise ((le_max_left _ _).trans (le_max_right _ _)))
  have hhigh : U G ≤ A C * ENNReal.ofReal bH * X * Z :=
    (hhighLow hT hT₀ hB hLoss hp hP hj hl hk hMN hW hXf hZf i).trans
      (hraise ((le_max_right _ _).trans (le_max_right _ _)))
  have hright : U F ≤ A C * ENNReal.ofReal (bD + bH) * X * Z := by
    rw [ENNReal.ofReal_add (by dsimp [bD]; positivity) (by dsimp [bH]; positivity)]
    simpa only [mul_add, add_mul] using hsum.trans (add_le_add hdiv hhigh)
  have hmin : U F ≤ A C * ENNReal.ofReal (min bJ (bD + bH)) * X * Z := by
    rw [ENNReal.ofReal_min, mul_min, min_mul, min_mul]
    exact le_min hleft hright
  exact hmin.trans (mul_le_mul_left (mul_le_mul_left
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hclose K N hK₁ hN₁ hKN)) _) _) _)

/-- Internal, TeX L10201–10214. Use a comparable shorter horizon keeping all scales
above the floor. Restrict the kernels and transfer the two block norms and the loss cap. -/
theorem eventually_trichotomy_two_all_weights (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ η : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η → η ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y, IsYEquivariant S Q →
        ∃ C : ℝ,
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : OperatorKernel V} {P : OperatorKernel Y} {j l k : ℕ}
            {W g : ℝ → Torus2 → Y},
            0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            SchauderKernelChoice S T B p P →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - thetaOf ϰ) →
            ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
              (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            ∀ i : Fin 2,
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η / 2)) *
                  ‖dyadicDuhamel P χ ((2 : ℝ) ^ j)
                    (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x‖ₑ) ≤
                ENNReal.ofReal C * ENNReal.ofReal (T ^ (1 / 2 - lambdaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                  modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                  solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η ((2 : ℝ) ^ l) W := by
  filter_upwards [eventually_trichotomy_two_endpoint S, eventually_ge_atTop (0 : ℝ)] with
    C₀ hendpoint hC₀
  filter_upwards [hendpoint, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hendpoint hϰ
  let η₀ := -1 + reg1Of ϰ - kappaOf ϰ
  let α := 1 / 2 - lambdaOf ϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hweight : roughDataWeightOf ϰ ≤ 1 := by
    have hκle : kappaOf ϰ ≤ (1 / 2 : ℝ) ^ (64 : ℕ) := pow_le_pow_left₀ hϰ.1.le hϰ.2.le _
    have h := hκle.trans (by norm_num : (1 / 2 : ℝ) ^ (64 : ℕ) ≤ 1 / 2)
    rw [roughDataWeightOf]
    linarith only [h]
  have hα : 0 ≤ α :=
    sub_nonneg.mpr ((pow_le_pow_left₀ hϰ.1.le hϰ.2.le 4).trans
      (by norm_num : (1 / 2 : ℝ) ^ (4 : ℕ) ≤ 1 / 2))
  have hθ : 0 ≤ thetaOf ϰ := by unfold thetaOf; positivity
  have hδ : 0 ≤ deltaLossOf ϰ := by unfold deltaLossOf; positivity
  intro χ hχ η hη _ c hc Q hQ
  obtain ⟨C, hC, hbound⟩ := hendpoint χ hχ c hc Q hQ
  let R := max 1 (1 / (32 * c))
  let a := (η - η₀) / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hη) zero_le_two
  refine ⟨C * R ^ a, ?_⟩
  intro T A₀ B p P j l k W g _ hT₀ hB hLoss hp hP hj hl _ hMN hKN hW i
  let K := (2 : ℝ) ^ j
  let M := (2 : ℝ) ^ l
  let N := (2 : ℝ) ^ k
  let F := fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)
  let X := fun τ => modSolBlockNorm (yAct S) B ϰ τ (-kappaOf ϰ) N g
  let Z := solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η M W
  let A := fun τ => ENNReal.ofReal C * ENNReal.ofReal (τ ^ α) *
    ENNReal.ofReal (K ^ (-1 - 2 * thetaOf ϰ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ))
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  change ENNReal.ofReal (t ^ (-η / 2)) * ‖dyadicDuhamel P χ K F t x‖ₑ ≤
    ENNReal.ofReal (C * R ^ a) * ENNReal.ofReal (T ^ α) *
      ENNReal.ofReal (K ^ (-1 - 2 * thetaOf ϰ)) * ENNReal.ofReal (N ^ (-kappaOf ϰ)) * X T * Z
  by_cases htK : t ≤ 1 / (16 * K ^ 2)
  · simp [dyadicDuhamel_eq_zero_of_le hχ P K F htK x]
  by_cases htM : t ≤ c / M ^ 2
  · simp [F, dyadicDuhamel_bilinear_eq_zero_of_input_support P χ K Q
      (fun s => covD (yAct S) (B s) i (g s)) ht htM hW x]
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hMN' : M ≤ N :=
    hMN.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN (sub_le_self 1 hθ))
  obtain ⟨T', htT', hT'T, hcomp, hj', hl', hk'⟩ :=
    exists_horizon_for_trichotomy_floor ht hT₀ hc hj hl hMN' (le_of_not_ge htK) (le_of_not_ge htM)
  have hT' : 0 < T' := ht.1.trans_le htT'
  have ht' : t ∈ Ioc (0 : ℝ) T' := ⟨ht.1, htT'⟩
  have hB' := isYMFlowFrom_mono_horizon S hT' hT'T hB
  have hp' : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T' B p :=
    IsFundamentalSolOn.mono_horizon hT'T hp
  have hP' : SchauderKernelChoice S T' B p P := by
    rcases hP with ⟨q, hq, hP⟩ | ⟨q, hq, hP⟩
    · exact Or.inl ⟨q, IsCovHeatKernelCurv.mono_horizon S S.bracket hT'T hq, hP⟩
    · exact Or.inr ⟨q, IsFundamentalSolOn.mono_horizon hT'T hq, hP⟩
  have hLoss' : lossFactor S C₀ ϰ T' B ≤ ENNReal.ofReal (T' ^ (-deltaLossOf ϰ)) :=
    ((lossFactor_mono_time S hC₀ hweight B hT'T).trans hLoss).trans
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hT' hT'T (neg_nonpos.mpr hδ)))
  have hW' : ∀ s ∈ Ioc (0 : ℝ) T', s < c / M ^ 2 → W s = 0 :=
    fun s hs => hW s ⟨hs.1, hs.2.trans hT'T⟩
  have hend := hbound (W := W) (g := g) hT' (hT'T.trans hT₀) hB' hLoss' hp' hP'
    hj' hl' hk' hMN hKN hW' i
  let Z' := solBlockNorm (yAct S) B T' (1 - reg1Of ϰ) η₀ M W
  have hpoint : ENNReal.ofReal (t ^ (-η₀ / 2)) * ‖dyadicDuhamel P χ K F t x‖ₑ ≤
      A T' * X T' * Z' := by
    refine le_trans ?_ hend
    simp only [weightedWordSup, spaceTimeDerivativeWord]
    exact le_iSup_of_le t (le_iSup_of_le ht' (le_iSup
      (fun y => ENNReal.ofReal (t ^ (-η₀ / 2)) * ‖dyadicDuhamel P χ K F t y‖ₑ) x))
  have hX : X T' ≤ X T := modSolBlockNorm_restrict_le (neg_lt_zero.mpr hκ) hT'T N g
  have hZ : Z' ≤ ENNReal.ofReal (T' ^ a) * Z :=
    solBlockNorm_restrict_le_rpow_mul hT' hT'T hη (1 - reg1Of ϰ) M W
  have hA : A T' ≤ A T := by
    dsimp only [A]
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT'.le hT'T hα)) _) _) _
  have hscale : ENNReal.ofReal (t ^ (-a)) * ENNReal.ofReal (T' ^ a) ≤ ENNReal.ofReal (R ^ a) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.rpow_neg ht.1.le,
      mul_comm, ← div_eq_mul_inv, ← Real.div_rpow hT'.le ht.1.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (div_nonneg hT'.le ht.1.le) ((div_le_iff₀ ht.1).mpr hcomp) ha)
  calc
    _ = ENNReal.ofReal (t ^ (-a)) *
        (ENNReal.ofReal (t ^ (-η₀ / 2)) * ‖dyadicDuhamel P χ K F t x‖ₑ) := by
      rw [show -η / 2 = -a + -η₀ / 2 by dsimp [a]; ring, Real.rpow_add ht.1,
        ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
    _ ≤ ENNReal.ofReal (t ^ (-a)) * (A T * X T * (ENNReal.ofReal (T' ^ a) * Z)) :=
      mul_le_mul_right (hpoint.trans (mul_le_mul' (mul_le_mul' hA hX) hZ)) _
    _ = (ENNReal.ofReal (t ^ (-a)) * ENNReal.ofReal (T' ^ a)) * (A T * X T * Z) := by ac_rfl
    _ ≤ ENNReal.ofReal (R ^ a) * (A T * X T * Z) := mul_le_mul_left hscale _
    _ = _ := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl

/-- TeX L10134–10137 and L10201–10284. Apply the estimate for the two kernel choices. -/
theorem trichotomy_two (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass, ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ η₁ : ℝ, -1 + reg1Of ϰ - kappaOf ϰ ≤ η₁ → η₁ ≤ 0 → ∀ c : ℝ, 0 < c →
      ∀ Q : NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V →ₗ[ℝ] NoiseSpace 𝔤 V, IsYEquivariant S Q →
        ∃ C : ℝ,
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {j l k : ℕ}
            {W g : ℝ → Torus2 → NoiseSpace 𝔤 V},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
            lowDyadicScale T ≤ (2 : ℝ) ^ j → lowDyadicScale T ≤ (2 : ℝ) ^ l →
            lowDyadicScale T ≤ (2 : ℝ) ^ k →
            (2 : ℝ) ^ l ≤ ((2 : ℝ) ^ k) ^ (1 - thetaOf ϰ) →
            ((2 : ℝ) ^ j ≤ ((2 : ℝ) ^ k) ^ (1 - thetaPrimeOf ϰ) ∨
              (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ j) ^ (1 - thetaPrimeOf ϰ)) →
            (∀ t ∈ Ioc (0 : ℝ) T, t < c / ((2 : ℝ) ^ l) ^ 2 → W t = 0) →
            ∀ i : Fin 2,
              (∀ q, IsCovHeatKernelCurv S S.bracket T B q →
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η₁ / 2)) *
                    ‖dyadicDuhamel (yKernel q p) χ ((2 : ℝ) ^ j)
                      (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x‖ₑ) ≤
                  ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 : ℝ) / 2 - lambdaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                    modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                    solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η₁ ((2 : ℝ) ^ l) W) ∧
              (∀ p', IsCovHeatKernel (oneFormAct S.bracket) T B p' →
                (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ENNReal.ofReal (t ^ (-η₁ / 2)) *
                    ‖dyadicDuhamel (yKernel p' p) χ ((2 : ℝ) ^ j)
                      (fun s y => Q (W s y) (covD (yAct S) (B s) i (g s) y)) t x‖ₑ) ≤
                  ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 : ℝ) / 2 - lambdaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-1 - 2 * thetaOf ϰ)) *
                    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-kappaOf ϰ)) *
                    modSolBlockNorm (yAct S) B ϰ T (-kappaOf ϰ) ((2 : ℝ) ^ k) g *
                    solBlockNorm (yAct S) B T (1 - reg1Of ϰ) η₁ ((2 : ℝ) ^ l) W) :=
  by
    filter_upwards [eventually_trichotomy_two_all_weights S] with C₀ hC₀
    filter_upwards [hC₀] with ϰ hϰ
    intro χ hχ
    refine ⟨1 / 128, by norm_num, ?_⟩
    intro η hη hη₀ c hc Q hQ
    obtain ⟨C, h⟩ := hϰ χ hχ η hη hη₀ c hc Q hQ
    refine ⟨C, ?_⟩
    intro T A₀ B p j l k W g hT hT₀ hB hLoss hp hj hl hk hMN hKN hW i
    exact ⟨fun q hq => h (W := W) (g := g) hT hT₀ hB hLoss hp
      (Or.inl ⟨q, hq, rfl⟩) hj hl hk hMN hKN hW i,
      fun p' hp' => h (W := W) (g := g) hT hT₀ hB hLoss hp
        (Or.inr ⟨p', hp', rfl⟩) hj hl hk hMN hKN hW i⟩

end YangMillsGlobal.Proofs.Section8

end
