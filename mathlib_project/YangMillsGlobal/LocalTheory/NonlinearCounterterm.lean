/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.YAct
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Local.NlNorm
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.ModSolNorm

import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderOne
import YangMillsGlobal.Frozen.Section7.WeightedCovariantSchauderTwo
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SchauderAndParaproduct
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Linear counterterm estimates

Internal bounds for the linear counterterms of `Yang-Mills_Global.tex` §8.5 (L10053–10059).
The capped stochastic sequence is controlled by its modified solution norm and the
remainder by weighted reconstruction from the solution norms.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤}
  {T α η : ℝ} {W : ℕ → ℝ → Torus2 → E}

private theorem counterterm_weighted_block_le {j : ℕ} (hj : lowDyadicScale T ≤ d j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖t ^ (-η / 2) • W j t x‖ₑ ≤ ENNReal.ofReal (d j ^ (-α)) * solNorm act B T α η W := by
  have hword := enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (η := η) (α := α)
    (f := W j) (w := []) (show 0 < d j by positivity) (by decide) ht x
  simp only [schauderWeightedField, spaceTimeDerivativeWord,
    show parabolicOrder [] = 0 from rfl, Nat.cast_zero, add_zero] at hword
  exact hword.trans (mul_le_mul_right ((solNorm_le_iff α η W).1 le_rfl j hj) _)

private theorem counterterm_dyadic_tail_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 / 128 →
      (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ENNReal.ofReal (d j.1 ^ (-α))) ≤
        ENNReal.ofReal C * ENNReal.ofReal (T ^ (α / 2)) := by
  obtain ⟨C, hC, htail⟩ := sum_dyadic_ge_lowScale_rpow_le (lam := 1 - α) (by linarith)
  refine ⟨C, hC, fun {T} hT hTmax => ?_⟩
  let J : Set ℕ := {j | lowDyadicScale T ≤ d j}
  change (∑' j : J, ENNReal.ofReal (d j.1 ^ (-α))) ≤ _
  rw [tsum_subtype J (fun j => ENNReal.ofReal (d j ^ (-α)))]
  refine ENNReal.tsum_le_of_sum_range_le fun L => ?_
  simp only [Set.indicator_apply, J, Set.mem_ofPred_eq, ← Finset.sum_filter]
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_sum_of_nonneg]
  · have h := htail T hT _ (isGreatest_lowDyadicScale hT hTmax) L
    rw [show 1 - (1 - α) = α by ring] at h
    exact ENNReal.ofReal_le_ofReal h
  · intro j _
    positivity

private theorem counterterm_weighted_norm_series_le {D : ℝ≥0∞}
    (hD : (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ENNReal.ofReal (d j.1 ^ (-α))) ≤ D)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ‖t ^ (-η / 2) • W j t x‖ₑ) ≤
      D * solNorm act B T α η W := by
  calc
    _ ≤ ∑' j : {j : ℕ // lowDyadicScale T ≤ d j},
        ENNReal.ofReal (d j.1 ^ (-α)) * solNorm act B T α η W :=
      tsum_le_tsum fun j => counterterm_weighted_block_le j.2 ht x
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left hD _

/-- Internal (L10067–10071). Weighted reconstruction from a solution norm with positive
spatial regularity gains the dyadic tail factor `T ^ (α / 2)`. -/
theorem iSup_weighted_enorm_tsum_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) {T η : ℝ}
        (W : ℕ → ℝ → Torus2 → E), 0 < T → T ≤ 1 / 128 →
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖t ^ (-η / 2) • ∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, W j t x‖ₑ) ≤
          ENNReal.ofReal C * ENNReal.ofReal (T ^ (α / 2)) * solNorm act B T α η W := by
  obtain ⟨C, hC, htail⟩ := counterterm_dyadic_tail_le hα
  refine ⟨C, hC, fun act B {T η} W hT hTmax => iSup₂_le fun t ht => iSup_le fun x => ?_⟩
  let J := {j : ℕ // lowDyadicScale T ≤ d j}
  calc
    ‖t ^ (-η / 2) • ∑' j : J, W j t x‖ₑ ≤ ∑' j : J, ‖t ^ (-η / 2) • W j t x‖ₑ := by
      simp only [enorm_smul, ENNReal.tsum_mul_left]
      exact mul_le_mul_right enorm_tsum_le_tsum_enorm _
    _ ≤ _ := counterterm_weighted_norm_series_le (htail hT hTmax) ht x

omit [FiniteDimensional ℝ 𝔤] in
private theorem counterterm_timeReg_block_le {ϰ a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) (-kappaOf ϰ)) {j : ℕ} (hj : lowDyadicScale T ≤ d j) :
    timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ)) (W j) ≤
      ENNReal.ofReal (d j ^ (a + kappaOf ϰ)) * modSolNorm act B ϰ T (-kappaOf ϰ) W := by
  have hd : 0 < d j := by positivity
  have h :=
    (modSolNorm_le_iff (act := act) (B := B) (T := T) ϰ (-kappaOf ϰ) W).1 le_rfl j hj
  have hterm : ENNReal.ofReal (d j ^ (-a + -kappaOf ϰ)) *
      timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ)) (W j) ≤
        modSolBlockNorm act B ϰ T (-kappaOf ϰ) (d j) (W j) := by
    unfold modSolBlockNorm
    refine le_trans ?_ le_add_self
    apply le_iSup_of_le a
    apply le_iSup_of_le ha
    apply le_iSup_of_le (0 : Fin 11)
    simp [spaceTimeWords, spaceTimeDerivativeWord]
  have hcancel : ENNReal.ofReal (d j ^ (a + kappaOf ϰ)) *
      ENNReal.ofReal (d j ^ (-a + -kappaOf ϰ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd]
    rw [show a + kappaOf ϰ + (-a + -kappaOf ϰ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  simpa only [← mul_assoc, hcancel, one_mul] using
    mul_le_mul_right (hterm.trans h) (ENNReal.ofReal (d j ^ (a + kappaOf ϰ)))

private theorem counterterm_timeReg_finset_sum_le {ι : Type*} {a : ℝ} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (s : Finset ι) (f : ι → ℝ → Torus2 → E) :
    timeRegLrENorm T a r (fun t x => ∑ j ∈ s, f j t x) ≤
      ∑ j ∈ s, timeRegLrENorm T a r (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : Function.uncurry (fun (_ : ℝ) (_ : Torus2) => (0 : E)) = 0 := rfl
    simp [timeRegLrENorm, timeHolderLrENorm, hzero, aestronglyMeasurable_zero]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (timeRegLrENorm_add_le T a hr (f j) _).trans (add_le_add_right ih _)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L10067). Read the temporal regularity `a / 2` of a capped linear sum from the
order-zero term of the modified solution norm at exponent `a`, uniformly in the cap. -/
theorem timeRegLrENorm_capped_sum_le_modSolNorm {ϰ a : ℝ} (hr : 1 ≤ rOf ϰ)
    (ha : -1 ≤ a) (haκ : a < -kappaOf ϰ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ)
        (U : ℕ → ℝ → Torus2 → E) (J : ℕ),
        timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
            (fun t x => ∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j),
              U j t x) ≤ ENNReal.ofReal C * modSolNorm act B ϰ T (-kappaOf ϰ) U := by
  obtain ⟨C, hC, htail⟩ := sum_dyadic_tail_rpow_neg_le (b := -(a + kappaOf ϰ)) (by linarith)
  refine ⟨C, hC, fun act B T U J => ?_⟩
  let cap := (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j)
  have hsum : (∑ j ∈ cap, ENNReal.ofReal (d j ^ (a + kappaOf ϰ))) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := htail 1 (by norm_num) (J + 1)
    simp only [neg_neg, Real.one_rpow, mul_one] at h
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        one_le_pow₀ (by norm_num)⟩) (fun _ _ _ => by positivity)).trans h
  refine (counterterm_timeReg_finset_sum_le (ENNReal.one_le_ofReal.mpr hr) cap U).trans ?_
  calc
    _ ≤ ∑ j ∈ cap, ENNReal.ofReal (d j ^ (a + kappaOf ϰ)) *
        modSolNorm act B ϰ T (-kappaOf ϰ) U :=
      Finset.sum_le_sum fun j hj => counterterm_timeReg_block_le ⟨ha, haκ.le⟩
        (Finset.mem_filter.mp hj).2
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_left hsum _

end Reconstruction

private theorem counterterm_timeReg_comp_le (A : Y →L[ℝ] Y) {C T a : ℝ}
    (hC : 0 < C) (hA : ∀ u : Y, ‖A u‖ ≤ C * ‖u‖)
    {r : ℝ≥0∞} {g : ℝ → Torus2 → Y} (ha : a < 0) (hg : timeRegLrENorm T a r g < ⊤) :
    timeRegLrENorm T a r (fun t x => A (g t x)) ≤
      ENNReal.ofReal C * timeRegLrENorm T a r g := by
  classical
  have hgGuard : AEStronglyMeasurable (Function.uncurry g) (schauderCylinder T) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => g s x) (Ioc 0 T) := by
    by_contra h
    simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_right h, lt_self_iff_false] at hg
  have hAGuard : AEStronglyMeasurable (Function.uncurry (fun t x => A (g t x)))
      (schauderCylinder T) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => A (g s x)) (Ioc 0 T) :=
    ⟨A.continuous.comp_aestronglyMeasurable hgGuard.1,
      hgGuard.2.mono fun _ hx => A.integrable_comp hx⟩
  simp only [timeRegLrENorm, ite_eq_left ha, ite_eq_left hgGuard, ite_eq_left hAGuard]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, g s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, A (g s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => A (G t x) := by
    filter_upwards [hgGuard.2] with x hx
    exact A.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (f : Torus2 → Y) :
      eLpNorm (fun x => A (f x)) r volume ≤ ENNReal.ofReal C * eLpNorm f r volume := by
    by_cases hf : AEStronglyMeasurable f volume
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (A.continuous.comp_aestronglyMeasurable hf)
        (Eventually.of_forall fun x => hA (f x)) r
    · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by simp [hC])]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ ENNReal.ofReal C * timeHolderLrENorm T (1 + a) r G
  simp only [timeHolderLrENorm, mul_add, ENNReal.mul_iSup]
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => A ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    simpa only [div_eq_mul_inv, mul_assoc] using
      mul_le_mul_left (hLp (G t - G s)) (ENNReal.ofReal ((t - s) ^ (1 + a)))⁻¹

private theorem counterterm_capped_integrable {ϰ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (U : ℕ → ℝ → Torus2 → Y) (J : ℕ)
    (hU : modSolNorm act B ϰ T (-kappaOf ϰ) U < ⊤) :
    Integrable (fun z : ℝ × Torus2 =>
      ∑ j ∈ (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j), U j z.1 z.2)
      (schauderCylinder T) := by
  classical
  apply integrable_finsetSum
  intro j hj
  have hblock := (modSolNorm_le_iff (act := act) (B := B) (T := T) ϰ (-kappaOf ϰ) U).1
    le_rfl j (Finset.mem_filter.mp hj).2
  have hsol : solBlockNorm act B T (-kappaOf ϰ) 0 (d j) (U j) < ⊤ :=
    (le_self_add.trans hblock).trans_lt hU
  have hcont : ContinuousOn (Function.uncurry (U j)) (Ioc 0 T ×ˢ univ) :=
    ((isParabolicC10On_of_solBlockNorm_ne_top hsol.ne) [] (by decide)).1
  have hmeas : AEStronglyMeasurable (Function.uncurry (U j)) (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  refine memLp_one_iff_integrable.mp (MemLp.of_enorm_bound hmeas
    (C := ENNReal.ofReal (d j ^ kappaOf ϰ) * modSolNorm act B ϰ T (-kappaOf ϰ) U)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.ne) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc)] with z hz
  have h := enorm_word_le_modSolBlockNorm (act := act) (B := B) (ϰ := ϰ)
    (α := -kappaOf ϰ) (f := U j) (w := []) (show 0 < d j by positivity) (by decide) hz z.2
  simpa only [Function.uncurry, spaceTimeDerivativeWord, show parabolicOrder [] = 0 from rfl,
    Nat.cast_zero, add_zero, neg_neg] using h.trans (mul_le_mul_right hblock _)

private theorem counterterm_weighted_remainder_le {T η α β : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y}
    {Wd Wr : ℕ → ℝ → Torus2 → Y} (A : Y →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ u : Y, ‖A u‖ ≤ C * ‖u‖) (hd : solNorm act B T α η Wd < ⊤)
    (hr : solNorm act B T β η Wr < ⊤) {D R : ℝ≥0∞}
    (hD : (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ENNReal.ofReal (d j.1 ^ (-α))) ≤ D)
    (hR : (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, ENNReal.ofReal (d j.1 ^ (-β))) ≤ R) :
    eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) •
      A (∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, (Wd j z.1 z.2 + Wr j z.1 z.2)))
        ⊤ (schauderCylinder T) ≤
        ENNReal.ofReal C * (D * solNorm act B T α η Wd + R * solNorm act B T β η Wr) := by
  let noiseMeasurableSpace : MeasurableSpace Y := borel Y
  let noiseBorelSpace : BorelSpace Y := ⟨rfl⟩
  let J := {j : ℕ // lowDyadicScale T ≤ d j}
  have hmeasBlock {γ : ℝ} {W : ℕ → ℝ → Torus2 → Y} (hW : solNorm act B T γ η W < ⊤)
      (j : J) : AEStronglyMeasurable (Function.uncurry (W j)) (schauderCylinder T) := by
    have hb := ((solNorm_le_iff γ η W).1 le_rfl j.1 j.2).trans_lt hW
    have hcont : ContinuousOn (Function.uncurry (W j)) (Ioc 0 T ×ˢ univ) :=
      ((isParabolicC10On_of_solBlockNorm_ne_top hb.ne) [] (by decide)).1
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  have hsum : AEStronglyMeasurable
      (fun z : ℝ × Torus2 => ∑' j : J, (Wd j z.1 z.2 + Wr j z.1 z.2)) (schauderCylinder T) :=
    AEMeasurable.aestronglyMeasurable
      (AEMeasurable.tsum fun j : J => ((hmeasBlock hd j).add (hmeasBlock hr j)).aemeasurable)
  have hweight : AEStronglyMeasurable (fun z : ℝ × Torus2 => z.1 ^ (-η / 2))
      (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Ioc.prod MeasurableSet.univ)
    exact continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  have hmeas : AEStronglyMeasurable (fun z : ℝ × Torus2 => z.1 ^ (-η / 2) •
      A (∑' j : J, (Wd j z.1 z.2 + Wr j z.1 z.2))) (schauderCylinder T) :=
    hweight.smul (A.continuous.comp_aestronglyMeasurable hsum)
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc)] with z hz
  rw [← A.map_smul]
  have hbound (u : Y) : ‖A u‖ₑ ≤ ENNReal.ofReal C * ‖u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hA u)
  refine (hbound _).trans (mul_le_mul_right ?_ _)
  calc
    _ ≤ ∑' j : J, ‖z.1 ^ (-η / 2) • (Wd j z.1 z.2 + Wr j z.1 z.2)‖ₑ := by
      simp only [enorm_smul, ENNReal.tsum_mul_left]
      exact mul_le_mul_right enorm_tsum_le_tsum_enorm _
    _ ≤ ∑' j : J, (‖z.1 ^ (-η / 2) • Wd j z.1 z.2‖ₑ +
        ‖z.1 ^ (-η / 2) • Wr j z.1 z.2‖ₑ) :=
      tsum_le_tsum fun j => by rw [smul_add]; exact enorm_add_le _ _
    _ ≤ _ := by
      rw [tsum_add]
      exact add_le_add (counterterm_weighted_norm_series_le hD hz z.2)
        (counterterm_weighted_norm_series_le hR hz z.2)

private theorem counterterm_scale_le {T b δ : ℝ} (hT : 0 < T) (hTmax : T ≤ 1 / 128)
    (hb : 0 ≤ b) {j : ℕ} (hj : lowDyadicScale T ≤ d j) :
    ENNReal.ofReal (d j ^ (-b)) * ENNReal.ofReal (T ^ (-δ)) ≤
      ENNReal.ofReal ((128 : ℝ) ^ (b / 2)) * ENNReal.ofReal (T ^ (b / 2 - δ)) := by
  have hd := rpow_neg_le_of_isGreatest_lowScale_le hT (isGreatest_lowDyadicScale hT hTmax) hb hj
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) hT.le,
    ENNReal.ofReal_mul (by positivity), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hT, sub_eq_add_neg]

private theorem counterterm_rescale {T α s δ C : ℝ} {j : ℕ} {X Λ R : ℝ≥0∞}
    (hT : 0 < T) (hTmax : T ≤ 1 / 128) (hj : lowDyadicScale T ≤ d j)
    (hb : 0 ≤ -(α + s)) (hΛ : Λ ≤ ENNReal.ofReal (T ^ (-δ)))
    (h : ENNReal.ofReal (d j ^ (-α)) * X ≤
      ENNReal.ofReal C * Λ * ENNReal.ofReal (d j ^ s) * R) :
    X ≤ ENNReal.ofReal C * ENNReal.ofReal ((128 : ℝ) ^ (-(α + s) / 2)) *
      ENNReal.ofReal (T ^ (-(α + s) / 2 - δ)) * R := by
  have hd : 0 < d j := by positivity
  have hcancel : ENNReal.ofReal (d j ^ α) * ENNReal.ofReal (d j ^ (-α)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hs : ENNReal.ofReal (d j ^ α) * ENNReal.ofReal (d j ^ s) =
      ENNReal.ofReal (d j ^ (α + s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd]
  calc
    X = ENNReal.ofReal (d j ^ α) * (ENNReal.ofReal (d j ^ (-α)) * X) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ ENNReal.ofReal (d j ^ α) * (ENNReal.ofReal C * Λ * ENNReal.ofReal (d j ^ s) * R) :=
      mul_le_mul_right h _
    _ = ENNReal.ofReal C * (ENNReal.ofReal (d j ^ (α + s)) * Λ) * R := by
      rw [← hs]
      ac_rfl
    _ ≤ _ := by
      have hscale := counterterm_scale_le (δ := δ) hT hTmax hb hj
      rw [neg_neg] at hscale
      have hbound := (mul_le_mul_right hΛ _).trans hscale
      simpa only [mul_assoc] using mul_le_mul_left (mul_le_mul_right hbound (ENNReal.ofReal C)) R

/-- Internal (job P8; `local:lem-8pi-counterterm` L10053–10059 for one linear map; proof
L10061–10071). For a linear `L : Y → Y`, the capped linear object `Ψ = Σ_{k ∈ cap J} U_k` and
`W = Σ'_{N ≥ N_lo} (Wd_N + Wr_N)`, the forcing `L(Ψ + W)` satisfies
`‖·‖_{𝒩^{−1+ϱ₂,−λ}} ≤ C T^{(1−λ₁)/2} (‖U‖_{S̃^{−κ}} + ‖Wd‖_{S^{5κ,−λ}} +
T^{1/2} ‖Wr‖_{S^{1−ϱ₁,−λ}})`,
with `C` uniform in `J`. Route: `L(Ψ + W) = L Ψ + L W` and `nlNorm_add_le`; A-021 (2) for `L Ψ`
at `(α, β, η, ν, r) = (−1+ϱ₂, −2κ, 0, −λ, r)`, where the source's `‖Ψ‖_{C_t^{−κ} L_x^r}`
(L10067) is read from `modSolBlockNorm` at `a = −2κ` (`M^{κ} ‖Ψ_M‖_{C_t^{−κ}L^r} ≤ ‖Ψ‖_{S̃^{−κ}}`,
summed over `M` with a constant depending on `ϰ`); A-021 (1) for `L W` at
`(α, η, ν) = (−1+ϱ₂, −λ, −λ)` with `‖t^{λ/2} W‖_{L^∞} ≤ Σ_N (‖t^{λ/2} Wd_N‖ + ‖t^{λ/2} Wr_N‖)`.
The consumer instantiates `L = (1/8π) Cov^𝔤_V` on the `𝔤²` slot (L8160, kernel `𝔮`) and
`L = 𝖬` on the `V` slot (L8189, kernel `𝔭`), `Wd = S + h`, `Wr = R + φ_R`. Assumption
higgs-initial and the §8.2 bounds are not premises (they enter in the consumer). -/
theorem nlCounterterm_linear_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ L : Y →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
          {k : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {U Wd Wr : ℕ → ℝ → Torus2 → Y} (J : ℕ),
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        (IsCovHeatKernelCurv S S.bracket T B k ∨ IsCovHeatKernel (oneFormAct S.bracket) T B k) →
          let cap := (Finset.range (J + 1)).filter fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j
          let F : ℝ → Torus2 → Y := fun t x =>
            L ((∑ j ∈ cap, U j t x) +
              ∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, (Wd j t x + Wr j t x))
          nlNorm (yAct S) B (yKernel k p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) F ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) U +
                solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) Wd +
                ENNReal.ofReal (T ^ (1 / 2 : ℝ)) *
                  solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr) := by
  filter_upwards [Section7Draft.weighted_covariant_schauder_one S,
    Section7Draft.weighted_covariant_schauder_two S] with C₀ hOne hTwo
  filter_upwards [hOne, hTwo, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hOne hTwo hϰ
  let κ := kappaOf ϰ
  let lam := lambdaOf ϰ
  let α := -1 + reg2Of ϰ
  let β := 1 - reg1Of ϰ
  let δ := deltaLossOf ϰ
  let q := (1 - lambda1Of ϰ) / 2
  let r := ENNReal.ofReal (rOf ϰ)
  let s := 2 * κ + 2 / rOf ϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hpow {m : ℕ} (hm : 6 ≤ m) : ϰ ^ m ≤ ϰ ^ (2 : ℕ) / 16 := calc
    ϰ ^ m ≤ ϰ ^ (6 : ℕ) := pow_le_pow_of_le_one hϰ.1.le hϰ₁ hm
    _ = ϰ ^ 2 * ϰ ^ 4 := by ring
    _ ≤ ϰ ^ 2 * (1 / 2 : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _) (by positivity)
    _ = _ := by ring
  have h₂ : ϰ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have h₃₂ := hpow (show 6 ≤ 32 by decide)
  have h₆₄ := hpow (show 6 ≤ 64 by decide)
  have h₁₂₈ := hpow (show 6 ≤ 128 by decide)
  have h₂₅₆ := hpow (show 6 ≤ 256 by decide)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκsmall : κ ≤ 1 / 16 := by dsimp [κ, kappaOf]; linarith
  have hLam : 0 ≤ lam := pow_nonneg hϰ.1.le _
  have hLamsmall : lam ≤ 1 := pow_le_one₀ hϰ.1.le hϰ₁
  have hβ : 0 < β := by dsimp [β, reg1Of]; linarith
  have hα : 0 ≤ -α := by dsimp [α, reg2Of]; linarith
  have hr := one_le_rOf hϰ.1 hϰ₁
  have hr' : 1 ≤ r := ENNReal.one_le_ofReal.mpr hr
  have hRecip : 2 / rOf ϰ = 2 * ϰ ^ (128 : ℕ) := by
    rw [rOf, zpow_neg, div_inv_eq_mul]
    rfl
  have hs : 0 ≤ -(α + s) := by
    dsimp [α, s, reg2Of, κ, kappaOf]
    rw [hRecip]
    linarith
  have hUexp : q ≤ -(α + s) / 2 - δ := by
    dsimp [q, α, s, δ, reg2Of, κ, kappaOf, deltaLossOf, lambda1Of]
    rw [hRecip]
    linarith only [h₃₂, h₆₄, h₁₂₈, h₂₅₆, sq_nonneg ϰ]
  have hWexp : q ≤ -α / 2 - δ := by
    dsimp [q, α, δ, reg2Of, deltaLossOf, lambda1Of]
    linarith only [h₃₂, h₂₅₆, sq_nonneg ϰ]
  have hRexp : q + 1 / 2 ≤ -α / 2 - δ + β / 2 := by
    dsimp [q, α, β, δ, reg1Of, reg2Of, deltaLossOf, lambda1Of]
    linarith only [h₃₂, h₂₅₆, sq_nonneg ϰ]
  intro L χ hχ
  obtain ⟨C₁, hAnchor₁⟩ := hOne α (-lam) (-lam) (by linarith) (by linarith)
    (by linarith) (by linarith) χ hχ
  obtain ⟨C₂, hAnchor₂⟩ := hTwo α (-2 * κ) 0 (-lam) (by linarith) (by linarith)
    (by norm_num) le_rfl (by linarith) (by linarith) r hr' χ hχ
  obtain ⟨Cg, hCg, hTime⟩ := timeRegLrENorm_capped_sum_le_modSolNorm
    (𝔤 := 𝔤) (E := Y) hr (a := -2 * κ) (by linarith) (by linarith)
  obtain ⟨Cd, hCd, hTaild⟩ := counterterm_dyadic_tail_le (α := 5 * κ) (by positivity)
  obtain ⟨Cr, hCr, hTailr⟩ := counterterm_dyadic_tail_le hβ
  let A := L.toContinuousLinearMap
  let CL := 1 + ‖A‖
  have hCL : 0 < CL := by dsimp [CL]; positivity
  have hA (u : Y) : ‖A u‖ ≤ CL * ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg u))
  let Ku := max C₂ 1 * (128 : ℝ) ^ (-(α + s) / 2)
  let Kw := max C₁ 1 * (128 : ℝ) ^ (-α / 2)
  have hKu : 0 < Ku := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity)
  have hKw : 0 < Kw := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity)
  let Cu := Ku * (CL * Cg)
  let Cw := Kw * (CL * max Cd Cr)
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCw : 0 < Cw := by
    exact mul_pos hKw (mul_pos hCL (hCd.trans_le (le_max_left _ _)))
  let C := max Cu Cw
  have hC : 0 < C := hCu.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro T A₀ B p k U Wd Wr J hT hTmax hB hLoss hp hk
  let cap := (Finset.range (J + 1)).filter (fun j => lowDyadicScale T ≤ d j)
  let g : ℝ → Torus2 → Y := fun t x => ∑ j ∈ cap, U j t x
  let w : ℝ → Torus2 → Y := fun t x =>
    ∑' j : {j : ℕ // lowDyadicScale T ≤ d j}, (Wd j t x + Wr j t x)
  let X := modSolNorm (yAct S) B ϰ T (-κ) U
  let Zd := solNorm (yAct S) B T (5 * κ) (-lam) Wd
  let Zr := solNorm (yAct S) B T β (-lam) Wr
  let Q := ENNReal.ofReal (T ^ q)
  let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Fg : ℝ → Torus2 → Y := fun t x => A (g t x)
  let Fw : ℝ → Torus2 → Y := fun t x => A (w t x)
  change nlNorm (yAct S) B (yKernel k p) χ T α (-lam)
    (fun t x => L (g t x + w t x)) ≤ ENNReal.ofReal C * Q * (X + Zd + P * Zr)
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hQ : Q ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  by_cases hfin : X + Zd + P * Zr = ⊤
  · rw [hfin, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' hQ)]
    exact le_top
  obtain ⟨hXd, hPr⟩ := ENNReal.add_ne_top.mp hfin
  obtain ⟨hX, hZd⟩ := ENNReal.add_ne_top.mp hXd
  have hZr : Zr < ⊤ := lt_top_iff_ne_top.mpr fun hz => hPr (by rw [hz, ENNReal.mul_top hP])
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have htime : timeRegLrENorm T (-κ) r g ≤ ENNReal.ofReal Cg * X := by
    have h := hTime (yAct S) B T U J
    rw [show -2 * κ / 2 = -κ by ring] at h
    exact h
  have hFgInt : Integrable (Function.uncurry Fg) (schauderCylinder T) :=
    A.integrable_comp (counterterm_capped_integrable (ϰ := ϰ) (yAct S) U J hX.lt_top)
  have hFgNorm : timeRegLrENorm T (-κ) r Fg ≤ ENNReal.ofReal (CL * Cg) * X := by
    rw [ENNReal.ofReal_mul hCL.le, mul_assoc]
    exact (counterterm_timeReg_comp_le A hCL hA (neg_lt_zero.mpr hκ)
      (htime.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX.lt_top))).trans
        (mul_le_mul_right htime _)
  let K := yKernel k p
  have hgBound : nlNorm (yAct S) B K χ T α (-lam) Fg ≤ ENNReal.ofReal C * Q * X := by
    apply (nlNorm_le_iff (act := yAct S) (B := B) K χ α (-lam) Fg).mpr
    intro j hj
    obtain ⟨hc, hf⟩ := hAnchor₂ (φ := Fg) hT hTmax hB hp hj
    have horder : 0 < 2 + -2 * κ + 0 := by linarith
    have hraw := hk.elim (fun h => (hc k h).1 horder hFgInt)
      (fun h => (hf k h).1 horder hFgInt)
    have hfloor : 1 ≤ lowDyadicScale T :=
      (by norm_num : (1 : ℝ) ≤ 2).trans
        (isGreatest_dyadic_lowScale_bounds hT hTmax (isGreatest_lowDyadicScale hT hTmax)).1
    have hweight : max (d j ^ (-lam - 0)) (lowDyadicScale T ^ (-lam - 0)) ≤ 1 := by
      rw [sub_zero]
      exact max_le (Real.rpow_le_one_of_one_le_of_nonpos (hfloor.trans hj) (neg_nonpos.mpr hLam))
        (Real.rpow_le_one_of_one_le_of_nonpos hfloor (neg_nonpos.mpr hLam))
    rw [show -2 * κ / 2 = -κ by ring, show -(-2 * κ) + 2 / r.toReal = s by
      rw [show r.toReal = rOf ϰ from ENNReal.toReal_ofReal (zero_le_one.trans hr)]
      dsimp [s]
      ring] at hraw
    simp only [neg_zero, zero_div, Real.rpow_zero, one_smul] at hraw
    have hraw' : ENNReal.ofReal (d j ^ (-α)) * nlBlockNorm (yAct S) B K χ T α (-lam) (d j) Fg ≤
        ENNReal.ofReal (max C₂ 1) * lossFactor S C₀ ϰ T B * ENNReal.ofReal (d j ^ s) *
          timeRegLrENorm T (-κ) r Fg := by
      refine hraw.trans ?_
      have hM : ENNReal.ofReal (max (d j ^ (-lam - 0)) (lowDyadicScale T ^ (-lam - 0))) ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hweight
      conv_rhs => rw [← mul_one (ENNReal.ofReal (max C₂ 1) * lossFactor S C₀ ϰ T B)]
      exact mul_le_mul_left (mul_le_mul_left (mul_le_mul'
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) hM) _) _
    have hu := counterterm_rescale hT hTmax hj hs hLoss hraw'
    have hQ' : ENNReal.ofReal (T ^ (-(α + s) / 2 - δ)) ≤ Q :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hUexp)
    calc
      _ ≤ ENNReal.ofReal Ku * Q * (ENNReal.ofReal (CL * Cg) * X) := by
        rw [show ENNReal.ofReal Ku = ENNReal.ofReal (max C₂ 1) *
          ENNReal.ofReal ((128 : ℝ) ^ (-(α + s) / 2)) from
            ENNReal.ofReal_mul (zero_le_one.trans (le_max_right _ _))]
        exact hu.trans (mul_le_mul' (mul_le_mul_right hQ' _) hFgNorm)
      _ = ENNReal.ofReal Cu * Q * X := by
        rw [show ENNReal.ofReal Cu = ENNReal.ofReal Ku * ENNReal.ofReal (CL * Cg) from
          ENNReal.ofReal_mul hKu.le]
        ac_rfl
      _ ≤ _ := mul_le_mul_left
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _
  have hwBound : nlNorm (yAct S) B K χ T α (-lam) Fw ≤ ENNReal.ofReal C * Q * (Zd + P * Zr) := by
    apply (nlNorm_le_iff (act := yAct S) (B := B) K χ α (-lam) Fw).mpr
    intro j hj
    let Rw := eLpNorm (fun z : ℝ × Torus2 => z.1 ^ (-(-lam) / 2) • Fw z.1 z.2)
      ⊤ (schauderCylinder T)
    obtain ⟨hc, hf⟩ := hAnchor₁ (φ := Fw) hT hTmax hB hp hj
    have horder : 0 < 2 + -lam := by linarith
    have hraw := hk.elim (fun h => (hc k h).1 horder) (fun h => (hf k h).1 horder)
    simp only [sub_self, Real.rpow_zero, max_self, ENNReal.ofReal_one, mul_one] at hraw
    have hraw' : ENNReal.ofReal (d j ^ (-α)) * nlBlockNorm (yAct S) B K χ T α (-lam) (d j) Fw ≤
        ENNReal.ofReal (max C₁ 1) * lossFactor S C₀ ϰ T B * ENNReal.ofReal (d j ^ (0 : ℝ)) *
          Rw := by
      rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      exact hraw.trans (mul_le_mul_left
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _)
    have hu := counterterm_rescale hT hTmax hj (by simpa only [add_zero] using hα) hLoss hraw'
    simp only [add_zero] at hu
    have hTd : ENNReal.ofReal (T ^ (5 * κ / 2)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (Real.rpow_le_one hT.le hT₁ (by positivity : 0 ≤ 5 * κ / 2))
    let Pb := ENNReal.ofReal (T ^ (β / 2))
    let Pa := ENNReal.ofReal (T ^ (-α / 2 - δ))
    let M := ENNReal.ofReal (max Cd Cr)
    have hRw : Rw ≤ ENNReal.ofReal (CL * max Cd Cr) * (Zd + Pb * Zr) := by
      refine (counterterm_weighted_remainder_le A hCL.le hA hZd.lt_top hZr
        (hTaild hT hTmax) (hTailr hT hTmax)).trans ?_
      have hdBound : ENNReal.ofReal Cd * ENNReal.ofReal (T ^ (5 * κ / 2)) * Zd ≤ M * Zd := by
        simpa only [mul_one] using mul_le_mul_left
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left Cd Cr)) hTd) Zd
      have hrBound : ENNReal.ofReal Cr * Pb * Zr ≤ M * (Pb * Zr) := by
        rw [← mul_assoc M]
        exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right Cd Cr)) _) _
      rw [ENNReal.ofReal_mul hCL.le, mul_assoc (ENNReal.ofReal CL), mul_add M]
      exact mul_le_mul_right (add_le_add hdBound hrBound) _
    have hPa : Pa ≤ Q :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hWexp)
    have hPb : Pa * Pb ≤ Q * P := by
      dsimp [Pa, Pb, Q, P]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hRexp)
    calc
      _ ≤ ENNReal.ofReal Kw * Pa * Rw := by
        simpa only [Kw, ENNReal.ofReal_mul (zero_le_one.trans (le_max_right C₁ 1))] using hu
      _ ≤ ENNReal.ofReal Kw * Pa * (ENNReal.ofReal (CL * max Cd Cr) * (Zd + Pb * Zr)) :=
        mul_le_mul_right hRw _
      _ = ENNReal.ofReal Cw * (Pa * Zd + (Pa * Pb) * Zr) := by
        rw [show ENNReal.ofReal Cw = ENNReal.ofReal Kw * ENNReal.ofReal (CL * max Cd Cr) from
          ENNReal.ofReal_mul hKw.le]
        rw [mul_assoc Pa, ← mul_add Pa]
        ac_rfl
      _ ≤ ENNReal.ofReal Cw * Q * (Zd + P * Zr) := by
        rw [mul_assoc (ENNReal.ofReal Cw), mul_add Q, ← mul_assoc Q]
        exact mul_le_mul_right (add_le_add (mul_le_mul_left hPa _) (mul_le_mul_left hPb _)) _
      _ ≤ _ := mul_le_mul_left
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _
  have hsplit : (fun t x => L (g t x + w t x)) = Fg + Fw := by
    funext t x
    exact L.map_add _ _
  rw [hsplit]
  refine (nlNorm_add_le (act := yAct S) (B := B) K χ α (-lam) Fg Fw).trans ?_
  calc
    _ ≤ ENNReal.ofReal C * Q * X + ENNReal.ofReal C * Q * (Zd + P * Zr) :=
      add_le_add hgBound hwBound
    _ = _ := by rw [← mul_add, add_assoc]

end YangMillsGlobal.Proofs

end
