module

public import YangMillsGlobal.YMFlow.FlatHeat.CircleApproximation
public import YangMillsGlobal.YMFlow.FlatHeat.TorusSmoothing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # Flat heat evolution on continuous fields on the two-torus -/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private abbrev Circle := AddCircle (2 * Real.pi)

private noncomputable def gaussianWeight (p : ℝ × ℝ) : ℝ := Real.exp (-p.1^2) * Real.exp (-p.2^2)

private theorem integrable_gaussianWeight : Integrable gaussianWeight := by
  have hi : Integrable (fun y : ℝ => Real.exp (-y^2)) := by
    simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)
  exact hi.mul_prod hi

private theorem gaussianWeight_nonneg (p : ℝ × ℝ) : 0 ≤ gaussianWeight p :=
  mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

private noncomputable def gaussianPoint (t : ℝ) (p : ℝ × ℝ) : Torus2 :=
  torusProj ![Real.sqrt (4*t)*p.1, Real.sqrt (4*t)*p.2]

private theorem continuous_gaussianPoint :
    Continuous (fun z : ℝ × (ℝ × ℝ) => gaussianPoint z.1 z.2) := by
  apply torusProj_isOpenQuotientMap.continuous.comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp <;> fun_prop

private noncomputable def torusGaussianAverage (f : C(Torus2, E)) (t : ℝ) : E :=
  ((Real.sqrt Real.pi)⁻¹)^2 • ∫ p : ℝ × ℝ, gaussianWeight p • f (gaussianPoint t p)

private theorem integrable_gaussianTest (f : C(Torus2, E)) (t : ℝ) :
    Integrable (fun p => gaussianWeight p • f (gaussianPoint t p)) := by
  have hw : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  have h := f.continuous.comp (continuous_gaussianPoint.comp
    ((continuous_const (y := t)).prodMk continuous_id))
  exact (integrable_gaussianWeight.mul_const ‖f‖).mono' (hw.smul h).aestronglyMeasurable
    (Eventually.of_forall fun p => (norm_smul_le _ _).trans (by
      rw [Real.norm_of_nonneg (gaussianWeight_nonneg p)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (gaussianWeight_nonneg p)))

private theorem continuous_torusGaussianAverage (f : C(Torus2, E)) :
    Continuous (torusGaussianAverage f) := by
  apply Continuous.const_smul
  apply continuous_of_dominated (bound := fun p => gaussianWeight p * ‖f‖)
    (fun t => (integrable_gaussianTest f t).1) _ (integrable_gaussianWeight.mul_const _) _
  · exact fun _ => Eventually.of_forall fun p => (norm_smul_le _ _).trans (by
      rw [Real.norm_of_nonneg (gaussianWeight_nonneg p)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (gaussianWeight_nonneg p))
  · exact Eventually.of_forall fun p => ((f.continuous.comp (continuous_gaussianPoint.comp
      (continuous_id.prodMk (continuous_const (y := p)))))).const_smul _

private theorem torusGaussianAverage_zero (f : C(Torus2, E)) : torusGaussianAverage f 0 = f 0 := by
  have hz (p : ℝ × ℝ) : gaussianPoint 0 p = 0 := by
    ext j
    fin_cases j <;> simp [gaussianPoint, torusProj]
  have hgauss : (∫ s : ℝ, Real.exp (-s^2)) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using (integral_gaussian (1:ℝ))
  simp_rw [torusGaussianAverage, hz, integral_smul_const]
  have hmass : (∫ p, gaussianWeight p) = Real.sqrt Real.pi * Real.sqrt Real.pi := by
    change (∫ p : ℝ × ℝ, Real.exp (-p.1^2) * Real.exp (-p.2^2) ∂(volume.prod volume)) = _
    rw [integral_prod_mul (fun x : ℝ => Real.exp (-x^2)) (fun y : ℝ => Real.exp (-y^2)), hgauss]
  rw [hmass, smul_smul]
  simp [smul_eq_mul, pow_two, (Real.sqrt_pos.mpr Real.pi_pos).ne', mul_assoc]

private noncomputable def torusPair (p : Circle × Circle) : Torus2 :=
  (MeasurableEquiv.piFinTwo (fun _ => Circle)).symm p

private theorem continuous_torusPair : Continuous torusPair :=
  (Homeomorph.piFinTwo (fun _ => Circle)).symm.continuous

private theorem torusPair_coe (u v : ℝ) :
    torusPair (u, v) = torusProj ![u,v] := by
  ext j
  fin_cases j <;> simp [torusProj, torusPair, MeasurableEquiv.piFinTwo, piFinTwoEquiv]

private theorem continuous_circleKernel {t : ℝ} (ht : 0 < t) : Continuous (circleHeatKernel t) := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => circleHeatKernel t (x : Circle)) := by
    apply contDiffOn_univ.mp
    exact contDiffOn_circleHeatKernel_lift.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  exact hs.continuous

private theorem torusKernel_integral_prod (f : C(Torus2, E)) {t : ℝ} (ht : 0 < t) :
    (∫ x, torusHeatKernel t x • f x) = ∫ u : Circle, circleHeatKernel t u •
      ∫ v : Circle, circleHeatKernel t v • f (torusPair (u,v)) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => Circle)
  let k := circleHeatKernel t
  have hk := continuous_circleKernel ht
  let g (p : Circle × Circle) := k p.2 • f (torusPair p)
  have hg : Continuous g := (hk.comp continuous_snd).smul (f.continuous.comp continuous_torusPair)
  let G : C(Circle, E) := ⟨fun u => ∫ v, g (u,v), by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun u v => g (u,v)) hg isCompact_univ)⟩
  let h (p : Circle × Circle) := k p.1 • g p
  have hh : Continuous h := (hk.comp continuous_fst).smul hg
  have he : MeasurePreserving e volume (volume.prod volume) := volume_preserving_piFinTwo _
  calc
    _ = ∫ x : Torus2, h (e x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [h, g, k, torusPair, e, torusHeatKernel, Fin.prod_univ_two, mul_smul,
        MeasurableEquiv.piFinTwo_apply]
      rw [show ![x 0, x 1] = x by ext j; fin_cases j <;> rfl]
    _ = ∫ p, h p ∂(volume.prod volume) := he.integral_comp' h
    _ = _ := by
      rw [integral_prod h (hh.integrable_of_hasCompactSupport (.of_compactSpace _))]
      apply integral_congr_ae
      filter_upwards with u using integral_smul (k u) (fun v => g (u,v))

private theorem torusGaussianAverage_eq (f : C(Torus2, E)) {t : ℝ} (ht : 0 < t) :
    torusGaussianAverage f t = ∫ x, torusHeatKernel t x • f x := by
  let k := circleHeatKernel t
  have hk := continuous_circleKernel ht
  let g (p : Circle × Circle) := k p.2 • f (torusPair p)
  have hg : Continuous g := (hk.comp continuous_snd).smul (f.continuous.comp continuous_torusPair)
  let G : C(Circle, E) := ⟨fun u => ∫ v, g (u,v), by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun u v => g (u,v)) hg isCompact_univ)⟩
  have houter : (∫ x, torusHeatKernel t x • f x) = ∫ u, k u • G u := torusKernel_integral_prod f ht
  let b := Real.sqrt (4*t)
  let c := (Real.sqrt Real.pi)⁻¹
  have hinner (a : ℝ) : G ((b*a : ℝ) : Circle) =
      c • ∫ y : ℝ, Real.exp (-y^2) • f (gaussianPoint t (a,y)) := by
    let h : C(Circle, E) := ⟨fun z => f (torusPair ((b*a : ℝ),z)),
      f.continuous.comp (continuous_torusPair.comp (continuous_const.prodMk continuous_id))⟩
    have hga := (circleGaussianAverage_eq h ht).symm
    change G _ = c • _
    simpa only [circleGaussianAverage, h, ContinuousMap.coe_mk, torusPair_coe, gaussianPoint,
      G, g, k, b, c] using hga
  rw [houter, ← circleGaussianAverage_eq G ht]
  unfold torusGaussianAverage circleGaussianAverage
  change c^2 • (∫ p : ℝ × ℝ, gaussianWeight p • f (gaussianPoint t p) ∂(volume.prod volume)) =
    c • ∫ a : ℝ, Real.exp (-a^2) • G ((b*a : ℝ) : Circle)
  rw [integral_prod _ (integrable_gaussianTest f t)]
  change c^2 • _ = c • ∫ a : ℝ, Real.exp (-a^2) • G ((b*a : ℝ) : Circle)
  simp_rw [hinner, smul_comm (Real.exp _) c, integral_smul, ← mul_smul, sq]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  simp only [gaussianWeight, mul_smul, integral_smul, sq]

/-- The flat torus heat operator with its specified value at time zero. -/
@[expose] noncomputable def flatHeatOperator (t : ℝ) : C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  if ht : 0 < t then torusConvolutionCLM (torusHeatJet ⟨t,ht⟩).1.1
  else ContinuousLinearMap.id ℝ _

theorem flatHeatOperator_zero : flatHeatOperator (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  simp [flatHeatOperator]

theorem flatHeatOperator_nonpos {t : ℝ} (ht : t ≤ 0) :
    flatHeatOperator (E := E) t = ContinuousLinearMap.id ℝ _ := by
  rw [flatHeatOperator, dite_eq_right ht.not_gt]

theorem flatHeatOperator_apply_pos {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) (x : Torus2) :
    flatHeatOperator t f x = ∫ y, torusHeatKernel t y • f (x - y) := by
  rw [flatHeatOperator, dite_eq_left ht, torusConvolutionCLM_apply]
  simp only [torusConvolution, torusHeatJet_value]

theorem norm_flatHeatOperator_le_one (t : ℝ) : ‖flatHeatOperator (E := E) t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [flatHeatOperator, dite_eq_left ht]
    apply norm_torusConvolutionCLM_le_one
    · intro y
      rw [torusHeatJet_value]
      exact (torusHeatKernel_pos ht _).le
    · simp only [torusHeatJet_value, integral_torusHeatKernel ht]
  · rw [flatHeatOperator, dite_eq_right ht]
    exact ContinuousLinearMap.norm_id_le

private noncomputable def translateTest (f : C(Torus2, E)) : C(Torus2, C(Torus2, E)) :=
  (⟨fun p : Torus2 × Torus2 => f (p.2-p.1),
    f.continuous.comp (continuous_snd.sub continuous_fst)⟩ : C(Torus2 × Torus2,E)).curry

theorem continuousOn_flatHeatOperator_apply (f : C(Torus2, E)) :
    ContinuousOn (fun t => flatHeatOperator t f) (Ici 0) := by
  apply (continuous_torusGaussianAverage (translateTest f)).continuousOn.congr
  intro t ht
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    change flatHeatOperator 0 f = _
    rw [flatHeatOperator_zero, torusGaussianAverage_zero]
    ext x
    change f x = f (x-0)
    rw [sub_zero]
  · rw [torusGaussianAverage_eq _ h]
    ext x
    rw [flatHeatOperator_apply_pos h]
    let L := ContinuousMap.evalCLM ℝ (M := E) x
    let k := (torusHeatJet ⟨t,h⟩).1.1
    have hi : Integrable (fun z => k z • translateTest f z) :=
      (k.continuous.smul (translateTest f).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simpa only [L, k, map_smul, ContinuousMap.evalCLM_apply, translateTest,
      ContinuousMap.curry_apply, ContinuousMap.coe_mk, torusHeatJet_value] using
      L.integral_comp_comm hi

/-- Heat evolution of the first jet. The derivative is transported by the same heat operator. -/
@[expose] noncomputable def flatHeatC1 (t : ℝ) (f : torusC1Submodule E) : torusC1Submodule E :=
  ⟨(flatHeatOperator t f.1.1, flatHeatOperator t f.1.2), fun x => by
    by_cases ht : 0 < t
    · simp only [flatHeatOperator, dite_eq_left ht]
      simpa only [Function.comp_def, torusConvolutionCLM_apply] using
        hasFDerivAt_torusConvolution (torusHeatJet ⟨t,ht⟩).1.1 f x
    · simp only [flatHeatOperator, dite_eq_right ht, ContinuousLinearMap.id_apply]
      exact f.2 x⟩

theorem flatHeatC1_value (t : ℝ) (f : torusC1Submodule E) :
    (flatHeatC1 t f).1.1 = flatHeatOperator t f.1.1 := by unfold flatHeatC1; rfl

theorem flatHeatC1_derivative (t : ℝ) (f : torusC1Submodule E) :
    (flatHeatC1 t f).1.2 = flatHeatOperator t f.1.2 := by unfold flatHeatC1; rfl

theorem flatHeatC1_zero (f : torusC1Submodule E) : flatHeatC1 0 f = f := by
  apply torusC1_ext_value
  simp [flatHeatC1_value, flatHeatOperator_zero]

theorem continuousOn_flatHeatC1 (f : torusC1Submodule E) :
    ContinuousOn (fun t => flatHeatC1 t f) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply Continuous.subtype_mk
  exact (continuousOn_flatHeatOperator_apply f.1.1).domRestrict.prodMk
    (continuousOn_flatHeatOperator_apply f.1.2).domRestrict

theorem norm_flatHeatC1_le (t : ℝ) (f : torusC1Submodule E) : ‖flatHeatC1 t f‖ ≤ ‖f‖ := by
  change max ‖flatHeatOperator t f.1.1‖ ‖flatHeatOperator t f.1.2‖ ≤ max ‖f.1.1‖ ‖f.1.2‖
  apply max_le_max
  all_goals
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatOperator_le_one _)

private noncomputable abbrev gaussLaw (s : ℝ≥0) := ProbabilityTheory.gaussianReal 0 (2*s)

private noncomputable def axisShift (i : Fin 2) (y : Circle) : Torus2 := Pi.single i y

private theorem continuous_axisShift (i : Fin 2) : Continuous (axisShift i) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · subst j
    simp only [axisShift, Pi.single_eq_same]
    exact continuous_id
  · simpa [axisShift, he] using (continuous_const (X := Circle) (y := (0 : Circle)))

private noncomputable def axisHeat (i : Fin 2) (s : ℝ≥0) (f : C(Torus2, E)) : C(Torus2, E) :=
  ⟨fun x => ∫ y : ℝ, f (x - axisShift i (y : Circle)) ∂gaussLaw s, by
    have hj : Continuous fun y : ℝ => axisShift i (y : Circle) :=
      (continuous_axisShift i).comp (AddCircle.continuous_mk' _)
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · exact fun x => (f.continuous.comp (continuous_const.sub hj)).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
    · exact integrable_const _
    · exact Eventually.of_forall fun _ => f.continuous.comp (continuous_id.sub continuous_const)⟩

private theorem axisHeat_zero (i : Fin 2) (f : C(Torus2, E)) : axisHeat i 0 f = f := by
  ext x
  simp [axisHeat, gaussLaw, axisShift, ProbabilityTheory.gaussianReal_zero_var]

private theorem axisHeat_add (i : Fin 2) (s t : ℝ≥0) (f : C(Torus2, E)) :
    axisHeat i (s+t) f = axisHeat i s (axisHeat i t f) := by
  ext x
  let g (u : ℝ) := f (x - axisShift i (u : Circle))
  have hg : Continuous g := f.continuous.comp (continuous_const.sub
    ((continuous_axisShift i).comp (AddCircle.continuous_mk' _)))
  have hmu : gaussLaw s ∗ gaussLaw t = gaussLaw (s+t) := by
    simp only [gaussLaw, ProbabilityTheory.gaussianReal_conv_gaussianReal, add_zero, mul_add]
  have hi : Integrable g (gaussLaw s ∗ gaussLaw t) := Integrable.of_bound
    hg.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  change (∫ a, g a ∂gaussLaw (s+t)) = ∫ a : ℝ, ∫ b : ℝ,
    f (x - axisShift i (a : Circle) - axisShift i (b : Circle)) ∂gaussLaw t ∂gaussLaw s
  rw [← hmu, integral_conv hi]
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  change f (x - Pi.single i ((a+b : ℝ) : Circle)) = _
  rw [AddCircle.coe_add, Pi.single_add, sub_add_eq_sub_sub]
  rfl

private theorem axisHeat_comm (i j : Fin 2) (s t : ℝ≥0) (f : C(Torus2, E)) :
    axisHeat i s (axisHeat j t f) = axisHeat j t (axisHeat i s f) := by
  ext x
  let g (p : ℝ × ℝ) := f (x - axisShift i (p.1 : Circle) - axisShift j (p.2 : Circle))
  have haxis (i : Fin 2) : Continuous fun u : ℝ => axisShift i (u : Circle) :=
    (continuous_axisShift i).comp (AddCircle.continuous_mk' _)
  have hg : Continuous g := f.continuous.comp ((continuous_const.sub
    ((haxis i).comp continuous_fst)).sub ((haxis j).comp continuous_snd))
  have hi : Integrable g ((gaussLaw s).prod (gaussLaw t)) := Integrable.of_bound
    hg.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  change (∫ a, ∫ b, g (a,b) ∂gaussLaw t ∂gaussLaw s) = _
  rw [← integral_prod _ hi, integral_prod_symm g hi]
  apply integral_congr_ae
  filter_upwards with b
  apply integral_congr_ae
  filter_upwards with a
  change f (_ - _ - _) = f (_ - _ - _)
  congr 1
  abel

private theorem flatHeatOperator_axes (s : ℝ≥0) (f : C(Torus2, E)) :
    flatHeatOperator (s : ℝ) f = axisHeat 0 s (axisHeat 1 s f) := by
  rcases eq_or_lt_of_le s.2 with hs | hs
  · have : s = 0 := NNReal.coe_injective hs.symm
    subst s
    simp [flatHeatOperator_zero, axisHeat_zero]
  change 0 < (s : ℝ) at hs
  ext x
  let q : C(Torus2, E) := ⟨fun z => f (x-z), f.continuous.comp (continuous_const.sub continuous_id)⟩
  let p (u : Circle) : C(Circle, E) := ⟨fun v => q (torusPair (u,v)),
    q.continuous.comp (continuous_torusPair.comp (continuous_const.prodMk continuous_id))⟩
  let k := circleHeatKernel (s : ℝ)
  let g (z : Circle × Circle) := k z.2 • q (torusPair z)
  have hg : Continuous g := ((continuous_circleKernel hs).comp continuous_snd).smul
    (q.continuous.comp continuous_torusPair)
  let G : C(Circle, E) := ⟨fun u => ∫ v : Circle, g (u,v), by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun u v => g (u,v)) hg isCompact_univ)⟩
  trans ∫ z, torusHeatKernel (s:ℝ) z • q z
  · exact flatHeatOperator_apply_pos hs f x
  trans ∫ u : Circle, k u • G u
  · exact torusKernel_integral_prod q hs
  trans ∫ a : ℝ, G (a : Circle) ∂gaussLaw s
  · simpa only [k, gaussLaw, Real.toNNReal_coe] using
      integral_circleHeatKernel_eq_gaussianReal (t := (s : ℝ)) hs G
  apply integral_congr_ae
  filter_upwards with a
  trans ∫ b : ℝ, p (a : Circle) (b : Circle) ∂gaussLaw s
  · simpa only [G, g, p, k, ContinuousMap.coe_mk, gaussLaw, Real.toNNReal_coe] using
      integral_circleHeatKernel_eq_gaussianReal (t := (s : ℝ)) hs (p (a : Circle))
  apply integral_congr_ae
  filter_upwards with b
  change f (x - torusPair ((a : Circle),(b : Circle))) =
    f (x - axisShift 0 (a : Circle) - axisShift 1 (b : Circle))
  rw [← sub_add_eq_sub_sub]
  congr 2
  ext j
  fin_cases j <;> simp [torusPair, MeasurableEquiv.piFinTwo, piFinTwoEquiv, axisShift]

/-- The Gaussian heat evolution is a semigroup, including either zero-time endpoint. -/
theorem flatHeatOperator_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flatHeatOperator (E := E) (s+t) = (flatHeatOperator s).comp (flatHeatOperator t) := by
  lift s to ℝ≥0 using hs
  lift t to ℝ≥0 using ht
  apply ContinuousLinearMap.ext
  intro f
  change flatHeatOperator (↑(s+t : ℝ≥0) : ℝ) f = flatHeatOperator (s:ℝ) (flatHeatOperator (t:ℝ) f)
  simp only [flatHeatOperator_axes, axisHeat_add]
  rw [axisHeat_comm 0 1 t s]

theorem flatHeatSmoothing_value {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) :
    (flatHeatSmoothing E t f).1.1 = flatHeatOperator t f := by
  ext x
  rw [flatHeatSmoothing_pos E ht, torusConvolutionToC1CLM_value,
    flatHeatOperator, dif_pos ht, torusConvolutionCLM_apply]

/-- Splitting each positive time into two steps gains one further spatial derivative. -/
theorem contDiff_flatHeatOperator_apply {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) :
    ContDiff ℝ (⊤ : ℕ∞) (flatHeatOperator t f ∘ torusProj) := by
  apply contDiff_infty.2
  intro m
  induction m generalizing E t with
  | zero => exact contDiff_zero.mpr ((flatHeatOperator t f).continuous.comp
      torusProj_isOpenQuotientMap.continuous)
  | succ m ih =>
    let s := t/2
    have hs : 0 < s := half_pos ht
    let g := flatHeatSmoothing E s f
    have hval : (flatHeatC1 s g).1.1 = flatHeatOperator t f := by
      rw [flatHeatC1_value, flatHeatSmoothing_value hs, show t = s+s by dsimp [s]; ring,
        flatHeatOperator_add s s hs.le hs.le]
      rfl
    have hder (x : Fin 2 → ℝ) :
        HasFDerivAt (flatHeatOperator t f ∘ torusProj) (flatHeatOperator s g.1.2 (torusProj x)) x := by
      rw [← hval]
      exact (flatHeatC1 s g).2 x
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, by simp, ?_⟩
    have heq : fderiv ℝ (flatHeatOperator t f ∘ torusProj) = flatHeatOperator s g.1.2 ∘ torusProj :=
      funext fun x => (hder x).fderiv
    rw [heq]
    exact ih hs g.1.2

end YangMillsGlobal

end
