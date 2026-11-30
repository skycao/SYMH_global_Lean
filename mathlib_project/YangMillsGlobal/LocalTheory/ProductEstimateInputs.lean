/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.SolutionNorms
public import YangMillsGlobal.LocalTheory.SchauderInterfaces
public import YangMillsGlobal.LocalTheory.CovariantAnsatz

import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.LocalTheory.TemporalProduct

/-! # Inputs for the product and paraproduct estimates

Internal single-pair estimates for `Yang-Mills_Global.tex` §7.3 (L8842–9180).
The solution norms control the pointwise and joint weighted sizes of the empty and first
spatial words. Early-time vanishing permits raising the weight on a supported block.
The spatial and integrability lemmas supply the weighted Schauder premises, and the
temporal product bound supplies the negative regularity estimate.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

section WordBounds

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : SchauderCylinderField (OneFormVal 𝔤)}
  {T α η M : ℝ} {f : SchauderCylinderField E} {w : List (Option (Fin 2))}

omit [FiniteDimensional ℝ 𝔤] in
private theorem weightedWord_at_le_sup {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖schauderWeightedField η (spaceTimeDerivativeWord act B T f w) t x‖ₑ ≤
      weightedWordSup act B T η f w := by
  rw [schauderWeightedField, enorm_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _)]
  exact le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl)

/-- Internal, TeX L8879–8896, L8989–8993 and L9049–9112. Select the word in the block norm
and evaluate its weighted supremum at a point. The empty and first spatial words give the
bounds for the field and its covariant derivative. -/
theorem enorm_weightedWord_le_solBlockNorm (hM : 0 < M) (hw : parabolicOrder w ≤ 10)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖schauderWeightedField η (spaceTimeDerivativeWord act B T f w) t x‖ₑ ≤
      ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) * solBlockNorm act B T α η M f :=
  (weightedWord_at_le_sup ht x).trans (weightedWordSup_le_scaled_solBlockNorm act B hM f w hw)

/-- Internal, TeX L8941–8950 and L9150–9156. Use the unweighted solution-block summand of the
modified norm to bound a word at a point. -/
theorem enorm_word_le_modSolBlockNorm {ϰ : ℝ} (hM : 0 < M) (hw : parabolicOrder w ≤ 10)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    ‖spaceTimeDerivativeWord act B T f w t x‖ₑ ≤
      ENNReal.ofReal (M ^ (-α + (parabolicOrder w : ℝ))) * modSolBlockNorm act B ϰ T α M f := by
  have hBase : solBlockNorm act B T α 0 M f ≤ modSolBlockNorm act B ϰ T α M f := le_self_add
  refine le_trans ?_ (mul_le_mul_right hBase _)
  simpa only [schauderWeightedField, neg_zero, zero_div, Real.rpow_zero, one_smul] using
    enorm_weightedWord_le_solBlockNorm (act := act) (B := B) (η := 0) (f := f) hM hw ht x

/-- Internal, TeX L8884–8888 and L9055–9059. On the supported times a nonpositive power of
time is bounded by its value at the lower cutoff. -/
theorem rpow_half_le_of_cutoff_le {c M t η : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hη : η ≤ 0) (ht : c / M ^ 2 ≤ t) :
    t ^ (η / 2) ≤ c ^ (η / 2) * M ^ (-η) := by
  calc
    _ ≤ (c / M ^ 2) ^ (η / 2) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hc (sq_pos_of_pos hM)) ht (by linarith)
    _ = _ := by
      rw [Real.div_rpow hc.le (sq_nonneg M), ← Real.rpow_natCast_mul hM.le,
        show (↑(2 : ℕ) : ℝ) * (η / 2) = η by push_cast; ring,
        Real.rpow_neg hM.le, div_eq_mul_inv]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal, TeX L8884–8888 and L9055–9059. Raise the weight of a block supported after
the cutoff. Each word vanishes before the cutoff and the ratio of the weights is bounded
on its complement. -/
theorem weightedWordSup_le_of_cutoff {η' c : ℝ} (hc : 0 < c) (hM : 0 < M) (hη : η ≤ η')
    (hSupport : ∀ t ∈ Ioc (0 : ℝ) T, t < c / M ^ 2 → f t = 0) :
    weightedWordSup act B T η' f w ≤
      ENNReal.ofReal (c ^ ((η - η') / 2) * M ^ (η' - η)) * weightedWordSup act B T η f w := by
  unfold weightedWordSup
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  by_cases hEarly : t < c / M ^ 2
  · rw [spaceTimeDerivativeWord_eq_zero_of_forall_Ioc hSupport w t ht hEarly, Pi.zero_apply,
      enorm_zero, mul_zero]
    exact zero_le
  · have hratio := rpow_half_le_of_cutoff_le hc hM (sub_nonpos.mpr hη) (le_of_not_gt hEarly)
    rw [neg_sub] at hratio
    rw [show -η' / 2 = (η - η') / 2 + -η / 2 by ring, Real.rpow_add ht.1,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hratio)
      (le_iSup₂_of_le t ht (le_iSup_of_le x le_rfl))

private theorem ae_mem_schauderCylinder (T : ℝ) :
    ∀ᵐ z ∂schauderCylinder T, z ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
  exact ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal, TeX L8879–8896 and L9049–9112. On the positive cylinder the joint essential
supremum of a parabolic word is bounded by its pointwise weighted supremum. This also
applies at a raised weight after the cutoff comparison. -/
theorem schauderWeightedJointENorm_word_le_weightedWordSup
    (hf : IsParabolicC10On act B T f) (hw : parabolicOrder w ≤ 10) :
    schauderWeightedJointENorm T η (spaceTimeDerivativeWord act B T f w) ≤
      weightedWordSup act B T η f w := by
  have hweight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2))
      (Ioc (0 : ℝ) T ×ˢ univ) :=
    continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  have hcont := hweight.smul (hf w hw).1
  have hmeas : AEStronglyMeasurable
      (Function.uncurry (schauderWeightedField η (spaceTimeDerivativeWord act B T f w)))
      (schauderCylinder T) := by
    rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  change eLpNorm _ ⊤ (schauderCylinder T) ≤ _
  rw [eLpNorm_exponent_top hmeas]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    ((ae_mem_schauderCylinder T).mono fun z hz => weightedWord_at_le_sup hz.1 z.2)

end WordBounds

section Pairs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal, TeX L8989–8993 and L9056–9078. Swap the two representation relations
in the equivariance of the bilinear map. -/
theorem isYEquivariant_flip {S : YMHSetting n 𝔤 V} {Q : SchauderBilinear 𝔤 V}
    (hQ : IsYEquivariant S Q) : IsYEquivariant S Q.flip :=
  fun g u u' v v' hu hv => hQ g v v' u u' hv hu

/-- Internal, TeX L8879–8896, L8941–8950 and L9065–9112. A finite solution-block norm
certifies the parabolic class, from which we recover spatial slice regularity. -/
theorem schauderSliceC1_of_solBlockNorm_lt_top (S : YMHSetting n 𝔤 V)
    {T α η M : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
    (hB : IsYMFlowOn S (Ioc 0 T) B) {U : SchauderCylinderField Y}
    (hU : solBlockNorm (yAct S) B T α η M U < ⊤) :
    schauderSliceC1 T U :=
  schauderSliceC1_of_parabolic S B hB U (isParabolicC10On_of_solBlockNorm_ne_top hU.ne)

/-- Internal, TeX L8941–8950 and L9098–9112. Compose the two spatial slices with the
continuous bilinear map. -/
theorem schauderSliceC1_bilinear (Q : SchauderBilinear 𝔤 V)
    {T : ℝ} {U W : SchauderCylinderField Y}
    (hU : schauderSliceC1 T U) (hW : schauderSliceC1 T W) :
    schauderSliceC1 T (fun t x => Q (U t x) (W t x)) := by
  intro t ht
  exact (Q.toContinuousBilinearMap.contDiff.comp (hU t ht)).clm_apply (hW t ht)

/-- Internal, TeX L8887–8896, L8941–8950 and L9065–9168. Multiply the weighted joint
bounds and integrate the resulting time power. Use the empty or first spatial field
in either slot to obtain the three bilinear forcings. -/
theorem integrable_bilinear_of_weightedJointENorm_lt_top (Q : SchauderBilinear 𝔤 V)
    {T η₁ η₂ : ℝ} (hT : 0 < T) (hη : -2 < η₁ + η₂) {U W : SchauderCylinderField Y}
    (hU : schauderWeightedJointENorm T η₁ U < ⊤) (hW : schauderWeightedJointENorm T η₂ W < ⊤) :
    Integrable (Function.uncurry (fun t x => Q (U t x) (W t x))) (schauderCylinder T) :=
  integrable_of_weightedJointENorm_lt_top hT hη
    ((weightedJointENorm_bilinear_le Q.toContinuousBilinearMap U W).trans_lt
      (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, enorm_lt_top⟩)
        (ENNReal.mul_lt_top hU hW)))

/-- Internal, TeX L8941–8950 and L9098–9112. On the positive cylinder the covariant
Leibniz rule expresses the differentiated product as a sum of two joint L¹ products. -/
theorem integrable_schauderSpatialInput_bilinear (S : YMHSetting n 𝔤 V)
    (Q : SchauderBilinear 𝔤 V) (hQ : IsYEquivariant S Q)
    {T η₁ η₂ : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)} {U W : SchauderCylinderField Y}
    (hT : 0 < T) (hη : -2 < η₁ + η₂) (hU : schauderSliceC1 T U) (hW : schauderSliceC1 T W)
    (i : Fin 2) (hU₀ : schauderWeightedJointENorm T η₁ U < ⊤)
    (hW₀ : schauderWeightedJointENorm T η₂ W < ⊤)
    (hU₁ : schauderWeightedJointENorm T η₁ (schauderSpatialInput (yAct S) B i U) < ⊤)
    (hW₁ : schauderWeightedJointENorm T η₂ (schauderSpatialInput (yAct S) B i W) < ⊤) :
    Integrable (Function.uncurry
      (schauderSpatialInput (yAct S) B i (fun t x => Q (U t x) (W t x)))) (schauderCylinder T) := by
  have hRight := integrable_bilinear_of_weightedJointENorm_lt_top Q hT hη hU₀ hW₁
  have hLeft := integrable_bilinear_of_weightedJointENorm_lt_top Q hT hη hU₁ hW₀
  refine (hRight.add hLeft).congr ((ae_mem_schauderCylinder T).mono fun z hz => ?_)
  exact (covD_bilinear_eq_add_of_sliceC1 S Q hQ B U W hU hW i z.1 hz.1 z.2).symm

/-- Internal (L8941–8950, L9150–9156). Generalize
`timeRegLrENorm_weighted_bilinear_le` using `timeRegWord_le_modSolBlockNorm`,
`exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm`, and
`exists_timeRegLrENorm_bilinear_le_of_bounded` with the bilinear arguments flipped. -/
theorem timeRegLrENorm_weighted_bilinear_word_le
    (S : YMHSetting n 𝔤 V) (Q : SchauderBilinear 𝔤 V) {ϰ α a b β η c : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) α) (ha₀ : a < 0) (hb : 0 < b) (hb₂ : b ≤ 2)
    (hab : 0 < a + b) (hr : 1 ≤ rOf ϰ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : List (Option (Fin 2))), parabolicOrder w ≤ 8 →
      ∀ {T M N : ℝ} {B : SchauderCylinderField (OneFormVal 𝔤)}
        {U W : SchauderCylinderField Y},
        0 < T → T ≤ 1 → 0 < M → 1 ≤ N →
        (∀ t ∈ Icc (0 : ℝ) T, t < c / N ^ 2 → W t = 0) →
        modSolBlockNorm (yAct S) B ϰ T α M U < ⊤ →
        solBlockNorm (yAct S) B T β η N W < ⊤ →
        timeRegLrENorm T (a / 2) (ENNReal.ofReal (rOf ϰ))
            (schauderWeightedField η fun t x =>
              Q (U t x) (spaceTimeDerivativeWord (yAct S) B T W w t x)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (M ^ (a - α) *
            N ^ (-β + b + (parabolicOrder w : ℝ))) *
          modSolBlockNorm (yAct S) B ϰ T α M U * solBlockNorm (yAct S) B T β η N W := by
  let r := ENNReal.ofReal (rOf ϰ)
  have hr' : 1 ≤ r := by simpa [r] using ENNReal.ofReal_le_ofReal hr
  have haNeg : a / 2 < 0 := by linarith
  have hbPos : 0 < b / 2 := by linarith
  let L := Q.toContinuousBilinearMap.flip
  obtain ⟨C₁, hC₁, hProduct⟩ :=
    exists_timeRegLrENorm_bilinear_le_of_bounded L (a := a / 2) (b := b / 2)
      (by linarith [ha.1]) haNeg hbPos (by linarith) (by linarith) hr'
  obtain ⟨C₂, hC₂, hHolder⟩ :=
    exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm (𝔤 := 𝔤) (E := Y)
      (α := β) (η := η) hb.le hb₂ hc
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro w hw T M N B U W hT hT₁ hM hN hSupport hUfin hWfin
  let X := modSolBlockNorm (yAct S) B ϰ T α M U
  let Z := solBlockNorm (yAct S) B T β η N W
  let A : ℝ := M ^ (a - α)
  let D : ℝ := N ^ (-β + b + (parabolicOrder w : ℝ))
  let f := schauderWeightedField η (spaceTimeDerivativeWord (yAct S) B T W w)
  have hweight : ContinuousOn (fun z : ℝ × Torus2 => z.1 ^ (-η / 2))
      (Ioc (0 : ℝ) T ×ˢ univ) :=
    continuous_fst.continuousOn.rpow_const fun _ hz => Or.inl hz.1.1.ne'
  have hW := isParabolicC10On_of_solBlockNorm_ne_top hWfin.ne
  have hPositive : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ) :=
    hweight.smul (hW w (hw.trans (by decide))).1
  have hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) := by
    intro z hz
    rcases hz.1.1.eq_or_lt with hz₀ | hzPos
    · have hCut : 0 < c / N ^ 2 := div_pos hc (pow_pos (zero_lt_one.trans_le hN) _)
      have hNear : {p : ℝ × Torus2 | p.1 < c / N ^ 2} ∈ 𝓝 z :=
        continuous_fst.continuousAt (Iio_mem_nhds (hz₀ ▸ hCut))
      refine (continuousWithinAt_const (b := (0 : Y))).congr_of_eventuallyEq_of_mem ?_ hz
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear] with p hp hpCut
      have hZero := spaceTimeDerivativeWord_eq_zero_of_forall_Icc
        (act := yAct S) (B := B) hSupport w p.1 hp.1 hpCut
      simp [f, Function.uncurry, schauderWeightedField, hZero]
    · have hNear : {p : ℝ × Torus2 | 0 < p.1} ∈ 𝓝 z :=
        continuous_fst.continuousAt (Ioi_mem_nhds hzPos)
      apply (hPositive z ⟨⟨hzPos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hNear] with p hp hpPos
      exact ⟨⟨hpPos, hp.1.2⟩, hp.2⟩
  have hfReg : timeRegLrENorm T (b / 2) ⊤ f ≤ ENNReal.ofReal (C₂ * D) * Z := by
    rw [timeRegLrENorm, ite_eq_right hbPos.not_gt, ite_eq_right hbPos.ne']
    exact hHolder w hw (yAct S) B T N W hN hSupport
  have hBase : solBlockNorm (yAct S) B T α 0 M U ≤ X := le_self_add
  have hU : ContinuousOn (Function.uncurry U) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (isParabolicC10On_of_solBlockNorm_ne_top (hBase.trans_lt hUfin).ne [] (by decide)).1
  have hUbound : ∃ K : ℝ, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, ‖U t x‖ ≤ K := by
    let K := ENNReal.ofReal (M ^ (-α)) * X
    have hK : K ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUfin).ne
    refine ⟨K.toReal, fun t ht x => ?_⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hK, ofReal_norm]
    simpa [K, X, parabolicOrder, spaceTimeDerivativeWord] using
      (enorm_word_le_modSolBlockNorm (act := yAct S) (B := B) (w := []) hM (by decide) ht x :
        ‖U t x‖ₑ ≤ ENNReal.ofReal (M ^ (-α + (parabolicOrder [] : ℝ))) * X)
  have hUReg : timeRegLrENorm T (a / 2) r U ≤ ENNReal.ofReal A * X := by
    simpa [r, A, X, spaceTimeDerivativeWord] using
      timeRegWord_le_modSolBlockNorm (yAct S) B hM ha U 0 [] ((mem_spaceTimeWords_iff _ _).2 rfl)
  have hEq : (schauderWeightedField η fun t x =>
      Q (U t x) (spaceTimeDerivativeWord (yAct S) B T W w t x)) =
      fun t x => L (f t x) (U t x) := by
    funext t x
    simp [L, f, schauderWeightedField, LinearMap.toContinuousBilinearMap_apply, map_smul]
  rw [hEq]
  calc
    _ ≤ ENNReal.ofReal C₁ * timeRegLrENorm T (b / 2) ⊤ f * timeRegLrENorm T (a / 2) r U :=
      hProduct hT hT₁ hf hU hUbound
        (hUReg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUfin))
        (hfReg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWfin))
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (C₂ * D) * Z) * (ENNReal.ofReal A * X) :=
      mul_le_mul' (mul_le_mul_right hfReg _) hUReg
    _ = ENNReal.ofReal (C₁ * C₂) * ENNReal.ofReal (A * D) * X * Z := by
      have hA : 0 ≤ A := Real.rpow_nonneg hM.le _
      rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_mul hA]
      ac_rfl

end Pairs

end YangMillsGlobal.Proofs

end
