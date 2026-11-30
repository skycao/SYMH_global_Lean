/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RoughPropagation
public import YangMillsGlobal.Heat.PositiveTimeHigherSpatialRegularity
import YangMillsGlobal.Heat.PositiveTimeDifferentiated
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Uniqueness of the rough divergence-form heat evolution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

private abbrev TimeSpace := ℝ × (Fin 2 → ℝ)

section ClassicalToMild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def liftFieldPath {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : TimeSpace => f p.1 (torusProj p.2)) (I ×ˢ univ)) :
    C(I, C(Torus2, E)) :=
  (⟨fun q : I × Torus2 => f q.1 q.2, continuous_torusLift_slab hf⟩ :
    C(I × Torus2, E)).curry

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem liftFieldPath_apply {I : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : TimeSpace => f p.1 (torusProj p.2)) (I ×ˢ univ))
    (t : I) (x : Torus2) : liftFieldPath hf t x = f t x := rfl

private theorem hasDerivAt_fieldPath_of_eval {a b : ℝ} (hab : a ≤ b)
    (u v : C(Icc a b, C(Torus2, E))) (hDeriv : ∀ r ∈ Ioo a b, ∀ x : Torus2,
      HasDerivAt (fun s => IccExtend hab u s x) (IccExtend hab v r x) r)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (IccExtend hab u) (IccExtend hab v t) t := by
  let U := IccExtend hab u
  let V := IccExtend hab v
  have hU : Continuous U := u.continuous.Icc_extend' (h := hab)
  have hV : Continuous V := v.continuous.Icc_extend' (h := hab)
  have hFTC (r : ℝ) (hr : r ∈ Ioo a b) : U a + (∫ s in a..r, V s) = U r := by
    ext x
    let ev : C(Torus2, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ x
    have hI : IntervalIntegrable V volume a r := hV.intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le
      (ev.continuous.comp hU).continuousOn
      (fun s (hs : s ∈ Ioo a r) => hDeriv s ⟨hs.1, hs.2.trans hr.2⟩ x)
      ((ev.continuous.comp hV).intervalIntegrable a r)
    change (∫ s in a..r, ev (V s)) = U r x - U a x at h
    rw [ev.intervalIntegral_comp_comm hI] at h
    change U a x + ev (∫ s in a..r, V s) = U r x
    rw [h]
    abel
  have hI : IntervalIntegrable V volume a t := hV.intervalIntegrable _ _
  have hD := intervalIntegral.integral_hasDerivAt_right hI
    hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  apply (hD.const_add (U a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact (hFTC s hs).symm

private noncomputable local instance roughClassicalGraphNormedSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1Submodule (E := E)

private noncomputable def spatialGraphPartial (j : Fin 2) :
    torusC1Submodule E →L[ℝ] C(Torus2, E) :=
  (ContinuousLinearMap.compLeftContinuous ℝ Torus2
    (ContinuousLinearMap.apply ℝ E (Pi.single j 1))).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL)

private noncomputable def slabProductPartial {a b : ℝ} (j : Fin 2)
    (P : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (u : C(Icc a b, torusC1Submodule E)) :
    C(Icc a b, C(Torus2, E)) :=
  ⟨fun s => spatialGraphPartial j (torusC1CoefficientCLM (P s) (u s)),
    (spatialGraphPartial j).continuous.comp
      (((torusC1CoefficientCLM (E := E)).continuous.comp P.continuous).clm_apply u.continuous)⟩

omit [CompleteSpace E] in
private theorem slabProductPartial_apply {a b : ℝ} (j : Fin 2)
    (P : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (u : C(Icc a b, torusC1Submodule E))
    (s : Icc a b) (x : Torus2) :
    slabProductPartial j P u s x = (torusC1CoefficientCLM (P s) (u s)).1.2 x (Pi.single j 1) := rfl

omit [CompleteSpace E] in
private theorem graphProduct_value_eq {a b : ℝ}
    (P : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, torusC1Submodule E)) (s : Icc a b) :
    (torusC1CoefficientCLM (P s) (u s)).1.1 =
      heatSlabCoefficientCLM (torusC1SlabCoefficientValue P) (torusC1SlabValue u) s := by
  apply ContinuousMap.ext
  intro x
  rw [torusC1CoefficientCLM_apply, heatSlabCoefficientCLM_apply,
    torusC1SlabCoefficientValue_apply, torusC1SlabValue_apply]

private theorem flatHeatEvolutionPartial_graphProduct {a b : ℝ} (j : Fin 2)
    (P : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, torusC1Submodule E)) (s : Icc a b) {r : ℝ} (hr : 0 < r) :
    flatHeatEvolutionPartial j r
        (heatSlabCoefficientCLM (torusC1SlabCoefficientValue P) (torusC1SlabValue u) s) =
      flatHeatEvolution (Real.toNNReal r) (slabProductPartial j P u s) := by
  let q := torusC1CoefficientCLM (P s) (u s)
  let r₀ := Real.toNNReal r
  have hr₀ : (r₀ : ℝ) = r := Real.coe_toNNReal _ hr.le
  have hpos : (0 : ℝ) < r₀ := hr₀.symm ▸ hr
  have hq := contDiff_torusC1Value q
  have hPart : slabProductPartial j P u s =
      ⟨torusPartial j q.1.1, continuous_torusPartial hq j⟩ := by
    apply ContinuousMap.ext
    intro x
    rw [slabProductPartial_apply]
    exact (torusPartial_eq_torusC1Submodule_snd q j x).symm
  rw [← graphProduct_value_eq, hPart, flatHeatEvolution_torusPartial_eq j hpos q.1.1 hq, hr₀]

private noncomputable def divergenceSlabForcing {a b : ℝ}
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (u : C(Icc a b, torusC1Submodule E)) :
    C(Icc a b, C(Torus2, E)) :=
  heatSlabCoefficientCLM (torusC1SlabCoefficientValue c) (torusC1SlabValue u) +
    ∑ j, slabProductPartial j (B j) u

omit [CompleteSpace E] in
private theorem divergenceSlabForcing_apply {a b : ℝ}
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (u : C(Icc a b, torusC1Submodule E))
    (s : Icc a b) (x : Torus2) :
    divergenceSlabForcing B c u s x =
      (∑ j, (B j s).1.1 x (torusPartial j (u s).1.1 x)) +
        ((c s).1.1 x + ∑ j, torusPartial j (B j s).1.1 x) ((u s).1.1 x) := by
  simp only [divergenceSlabForcing, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply, torusC1SlabValue_apply,
    slabProductPartial_apply, torusC1CoefficientCLM_gradient_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ← torusPartial_eq_torusC1Submodule_snd, Finset.sum_add_distrib]
  abel

private theorem divergence_integral_eq_forcing {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    (∫ s in a..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - s))
      (IccExtend hab (divergenceSlabForcing B c u) s)) =
      weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        0 a (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue c)
          (torusC1SlabValue u))) t +
        ∑ j, weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) 0 a
          (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue (B j))
            (torusC1SlabValue u))) t := by
  let P := heatSlabCoefficientCLM (torusC1SlabCoefficientValue c) (torusC1SlabValue u)
  let J (j : Fin 2) := slabProductPartial j (B j) u
  let H (s : ℝ) := flatHeatEvolution (E := E) (Real.toNNReal ((t : ℝ) - s))
  have hI (v : C(Icc a b, C(Torus2, E))) :
      IntervalIntegrable (fun s => H s (IccExtend hab v s)) volume a t :=
    intervalIntegrable_flatHeatEvolution_delay v.continuous.Icc_extend'.continuousOn
  have hSum (s : ℝ) : IccExtend hab (divergenceSlabForcing B c u) s =
      IccExtend hab P s + ∑ j, IccExtend hab (J j) s := by
    simp only [divergenceSlabForcing, IccExtend, Function.comp_apply, ContinuousMap.add_apply,
      ContinuousMap.sum_apply, P, J]
  have hDrift (j : Fin 2) : (∫ s in a..(t : ℝ), H s (IccExtend hab (J j) s)) =
      ∫ s in a..(t : ℝ), flatHeatEvolutionPartial j ((t : ℝ) - s) (IccExtend hab
        (heatSlabCoefficientCLM (torusC1SlabCoefficientValue (B j)) (torusC1SlabValue u)) s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    exact (flatHeatEvolutionPartial_graphProduct j (B j) u (projIcc a b hab s)
      (sub_pos.mpr hs.2)).symm
  change (∫ s in a..(t : ℝ), H s (IccExtend hab (divergenceSlabForcing B c u) s)) = _
  simp only [hSum, map_add, Fin.sum_univ_two]
  rw [intervalIntegral.integral_add (hI P) ((hI (J 0)).add (hI (J 1))),
    intervalIntegral.integral_add (hI (J 0)) (hI (J 1)), hDrift, hDrift]
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul, H, P]

/-- A classical divergence-form solution on a closed slab satisfies the
actual flat mild equation with its own initial slice. -/
theorem exists_isLiftedDivergenceHeatSlabMild_of_classical {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u : ℝ → Torus2 → E) (hu : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Icc a b) u) :
    ∃ U : C(Icc a b, C(Torus2, E)),
      (∀ (t : Icc a b) (x : Torus2), U t x = u t x) ∧
      IsLiftedDivergenceHeatSlabMild hab B c
        (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) (U ⟨a, le_rfl, hab.le⟩) U := by
  have hOne : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  let B₁ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le hOne)
  let c₁ := torusC1SlabOfContDiffOn hab (hc.of_le hOne)
  let v := torusC1SlabOfContDiffOn hab (hu.1.of_le hOne)
  let U := torusC1SlabValue v
  let F := divergenceSlabForcing B₁ c₁ v
  have hU (t : Icc a b) (x : Torus2) : U t x = u t x := by
    rw [torusC1SlabValue_apply, torusC1SlabOfContDiffOn_apply]
  have hUl (t : Icc a b) : (U t : Torus2 → E) = u t := funext (hU t)
  have hBl (j : Fin 2) (t : Icc a b) : (B₁ j t).1.1 = B j t :=
    funext fun x => torusC1SlabOfContDiffOn_apply hab _ t x
  have hcl (t : Icc a b) : (c₁ t).1.1 = c t :=
    funext fun x => torusC1SlabOfContDiffOn_apply hab _ t x
  have hLap (j : Fin 2) : ContinuousOn
      (fun p : TimeSpace => torusPartial j (torusPartial j (u p.1)) (torusProj p.2))
      (Icc a b ×ˢ univ) := by
    have h₁ := contDiffOn_torusPartial_lift (f := u) hab (m := 1)
      (hu.1.of_le (by simp)) j
    exact (contDiffOn_torusPartial_lift (f := fun r => torusPartial j (u r)) hab (m := 0)
      (by simpa only [zero_add] using h₁) j).continuousOn
  let L := liftFieldPath (f := fun s x =>
    torusPartial 0 (torusPartial 0 (u s)) x + torusPartial 1 (torusPartial 1 (u s)) x)
    ((hLap 0).add (hLap 1))
  let V := L + F
  have hL (t : Icc a b) (x : Torus2) :
      L t x = ∑ j, torusPartial j (torusPartial j (u t)) x := by
    rw [Fin.sum_univ_two]
    exact rfl
  have hV (t : Icc a b) (x : Torus2) : V t x = torusDivergenceHeatOperator B c t (u t) x := by
    change L t x + F t x = _
    rw [hL, divergenceSlabForcing_apply, hcl, ← torusC1SlabValue_apply, hUl]
    simp only [hBl, torusDivergenceHeatOperator]
  let Ua := U ⟨a, le_rfl, hab.le⟩
  have hUa : IccExtend hab.le U a = Ua := IccExtend_of_mem hab.le U ⟨le_rfl, hab.le⟩
  have hValue (s : ℝ) (hs : s ∈ Icc a b) (x : Torus2) : IccExtend hab.le U s x = u s x := by
    rw [IccExtend_of_mem hab.le U hs]
    exact hU ⟨s, hs⟩ x
  have hPDE (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      HasDerivAt (fun r => IccExtend hab.le U r x) (IccExtend hab.le V s x) s := by
    have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
    rw [IccExtend_of_mem hab.le V hs', hV]
    apply (hu.2 s (by rwa [interior_Icc]) x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hValue r (Ioo_subset_Icc_self hr) x
  have hEq (s : ℝ) (hs : s ∈ Ioo a b) (x : Torus2) :
      IccExtend hab.le V s x =
        (∑ j, torusPartial j (torusPartial j (IccExtend hab.le U s : C(Torus2, E))) x) +
          IccExtend hab.le F s x := by
    have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
    rw [IccExtend_of_mem hab.le V hs', IccExtend_of_mem hab.le U hs',
      IccExtend_of_mem hab.le F hs', hUl]
    exact congrArg (fun z : E => z + F ⟨s, hs'⟩ x) (hL ⟨s, hs'⟩ x)
  refine ⟨U, hU, fun t => ?_⟩
  have hSol := flatHeatEvolution_duhamel (t := (t : ℝ)) t.property.1
    (U.continuous.Icc_extend' (h := hab.le)).continuousOn
    (F.continuous.Icc_extend' (h := hab.le)).continuousOn
    (fun s hs => hasDerivAt_fieldPath_of_eval hab.le U V hPDE ⟨hs.1, hs.2.trans_le t.property.2⟩)
    (fun s hs => by
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
      rw [IccExtend_of_mem hab.le U hs', hUl]
      exact contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) hs')
    (fun s hs => hEq s ⟨hs.1, hs.2.trans_le t.property.2⟩)
  rw [IccExtend_of_mem hab.le U t.property, hUa,
    divergence_integral_eq_forcing hab.le B₁ c₁ v t] at hSol
  simpa only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, add_assoc]
    using hSol

end ClassicalToMild

section ZeroTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem torusPartial_sub_of_contDiff {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) :
    torusPartial j (fun x => u x - v x) = fun x => torusPartial j u x - torusPartial j v x := by
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hU := hu.differentiable (by simp) y
  have hV := hv.differentiable (by simp) y
  have h := hU.hasFDerivAt.sub hV.hasFDerivAt
  change HasFDerivAt ((fun x => u x - v x) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hU,
    torusPartial_torusProj hV, h.fderiv]
  rfl

omit [CompleteSpace E] in
private theorem contDiff_torusPartial_lift_of_two {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))
  rw [show torusPartial j u ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j]
  exact h

omit [CompleteSpace E] in
private theorem torusDivergenceHeatOperator_sub
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (t : ℝ) {u v : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator B c t (fun y => u y - v y) x =
      torusDivergenceHeatOperator B c t u x - torusDivergenceHeatOperator B c t v x := by
  have hPart (j : Fin 2) := torusPartial_sub_of_contDiff (hu.of_le (by norm_num))
    (hv.of_le (by norm_num)) j
  have h₂ (j : Fin 2) := torusPartial_sub_of_contDiff
    (contDiff_torusPartial_lift_of_two hu j) (contDiff_torusPartial_lift_of_two hv j) j
  simp only [torusDivergenceHeatOperator, hPart, h₂, map_sub, Finset.sum_sub_distrib]
  abel

omit [CompleteSpace E] in
private theorem isClassicalSolOn_sub {I : Set ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    {u v : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (torusDivergenceHeatOperator B c) I u)
    (hv : IsClassicalSolOn (torusDivergenceHeatOperator B c) I v) :
    IsClassicalSolOn (torusDivergenceHeatOperator B c) I (fun t x => u t x - v t x) := by
  refine ⟨hu.1.sub hv.1, fun t ht x => ?_⟩
  change HasDerivAt (fun r => u r x - v r x)
    (torusDivergenceHeatOperator B c t (fun y => u t y - v t y) x) t
  rw [torusDivergenceHeatOperator_sub B c t
    (contDiff_torusLift_slice (f := u) (hu.1.of_le (by simp)) (interior_subset ht))
    (contDiff_torusLift_slice (f := v) (hv.1.of_le (by simp)) (interior_subset ht))]
  exact (hu.2 t ht x).sub (hv.2 t ht x)

omit [CompleteSpace E] in
private noncomputable def liftPositiveField {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : TimeSpace => f p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (t : ℝ) : C(Torus2, E) :=
  if ht : t ∈ Ioc 0 T then liftFieldPath hf ⟨t, ht⟩ else 0

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem liftPositiveField_apply {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : TimeSpace => f p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) : liftPositiveField hf t x = f t x := by
  rw [liftPositiveField, dite_eq_left ht]
  exact liftFieldPath_apply hf ⟨t, ht⟩ x

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuousOn_liftPositiveField {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : TimeSpace => f p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (liftPositiveField hf) (Ioc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (liftFieldPath hf).continuous.congr
  intro s
  change _ = liftPositiveField hf (s : ℝ)
  rw [liftPositiveField, dite_eq_left s.property]

private theorem tendsto_flatHeatEvolution_vanishingTrace {κ T t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Ioc 0 (min T 1)) (u : ℝ → C(Torus2, E))
    (W : ℝ → TestDual E) (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (u s))
    (hTrace : Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    Tendsto (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (u s))
      (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  let p := (t / 2) ^ (κ / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos (half_pos ht.1) _
  have hB : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), ENNReal.ofReal p *
      ‖flatHeatEvolution (Real.toNNReal (t - s)) (u s)‖ₑ ≤ negHolderNorm (-κ) (W s) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ht.1))] with s hs hsLag
    change s < t / 2 at hsLag
    have hLag : t - s ∈ Ioc (0 : ℝ) 1 := by
      exact ⟨by linarith only [ht.1, hsLag], (sub_le_self _ hs.1.le).trans
        (ht.2.trans (min_le_right _ _))⟩
    have hpLag : p ≤ (t - s) ^ (κ / 2) :=
      Real.rpow_le_rpow (half_pos ht.1).le (by linarith only [hsLag]) (half_pos hκ).le
    rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [flatHeatEvolution_eq_heatFlow hLag.1 (u s) (hRep s hs)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hpLag) le_rfl).trans ?_
    have hW := (hRep s hs).isDistribution (integrable_of_continuous_torus (u s).continuous)
    simpa only [neg_neg] using le_negHolderNorm_of_isDistribution (neg_lt_zero.mpr hκ) hW hLag x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hCut : (0 : ℝ≥0∞) < ENNReal.ofReal (p * ε) := ENNReal.ofReal_pos.mpr (mul_pos hp hε)
  filter_upwards [hB, (tendsto_order.1 hTrace).2 _ hCut] with s hs hSmall
  rw [dist_zero_right]
  have hLt := hs.trans_lt hSmall
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hp.le] at hLt
  exact lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hp hε)).mp hLt) hp.le

end ZeroTrace

section DivergenceDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def divergenceHeatKernel (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem divergenceHeatKernel_none :
    divergenceHeatKernel (E := E) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem divergenceHeatKernel_some (j : Fin 2) :
    divergenceHeatKernel (E := E) (some j) = flatHeatEvolutionPartial j := rfl

private theorem classicalDivergenceHeat_restart {T r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (ht : t ≤ T)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (f : ℝ → Torus2 → E) (hf : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc 0 T) f)
    (u : ℝ → C(Torus2, E)) (P : Option (Fin 2) → ℝ → C(Torus2, E))
    (hu : ∀ s ∈ Ioc 0 T, ∀ x, u s x = f s x)
    (hP : ∀ i s, s ∈ Ioc 0 T → ∀ x, P i s x = (i.elim c B) s x (u s x)) :
    u t = flatHeatEvolution (Real.toNNReal (t - r)) (u r) +
      ∑ i, ∫ s in r..t, divergenceHeatKernel i (t - s) (P i s) := by
  have hSub : Icc r t ⊆ Ioc 0 T := fun _ h => ⟨hr.trans_le h.1, h.2.trans ht⟩
  have hSub₂ : Icc r t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    Set.prod_mono hSub Subset.rfl
  have hf' : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Icc r t) f :=
    ⟨hf.1.mono hSub₂, fun s hs => hf.2 s (interior_mono hSub hs)⟩
  let D (i : Option (Fin 2)) := i.elim c B
  have hD (i : Option (Fin 2)) : ContDiffOn ℝ 1
      (fun p : TimeSpace => D i p.1 (torusProj p.2)) (Icc r t ×ˢ univ) := by
    cases i with
    | none => exact (hc.mono hSub₂).of_le (by simp)
    | some j => exact ((hB j).mono hSub₂).of_le (by simp)
  obtain ⟨U, hU, hMild⟩ := exists_isLiftedDivergenceHeatSlabMild_of_classical hrt B c
    (fun j => (hB j).mono hSub₂) (hc.mono hSub₂) f hf'
  have hEqU (s : Icc r t) : U s = u s := by
    apply ContinuousMap.ext
    intro x
    exact (hU s x).trans (hu s (hSub s.property) x).symm
  let t₀ : Icc r t := ⟨t, hrt.le, le_rfl⟩
  let r₀ : Icc r t := ⟨r, le_rfl, hrt.le⟩
  have hTerm (i : Option (Fin 2)) :
      weightedHeatVolterraIntegral (divergenceHeatKernel i) 0 r
        (IccExtend hrt.le (heatSlabCoefficientCLM
          (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hD i))) U)) t₀ =
      ∫ s in r..t, divergenceHeatKernel i (t - s) (P i s) := by
    simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul, t₀]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hrt.le] at hs
    apply congrArg (divergenceHeatKernel i (t - s))
    rw [IccExtend_of_mem _ _ hs]
    apply ContinuousMap.ext
    intro x
    rw [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
      torusC1SlabOfContDiffOn_apply, hEqU]
    exact (hP i s (hSub hs) x).symm
  have h0 : weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r)) 0 r
      (IccExtend hrt.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hD none))) U)) t₀ =
      ∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (P none s) := hTerm none
  have h1 (j : Fin 2) : weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) 0 r
      (IccExtend hrt.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hD (some j)))) U)) t₀ =
      ∫ s in r..t, flatHeatEvolutionPartial j (t - s) (P (some j) s) := hTerm (some j)
  have h := hMild t₀
  change U t₀ = weightedHeatSlabRhs hrt.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hD (some j))))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hD none))) 0 (U r₀) U t₀ at h
  rw [Fintype.sum_option]
  simpa only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul,
    h0, h1, hEqU, t₀, r₀, add_assoc, divergenceHeatKernel_none, divergenceHeatKernel_some] using h

private theorem norm_divergenceHeatKernels (i : Option (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ r, 0 < r →
        ‖divergenceHeatKernel (E := E) i r‖ ≤ C * r ^ (-(i.elim 0 fun _ => 1 / 2 : ℝ))) ∧
      Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, E) => divergenceHeatKernel i p.1 p.2) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r _ => ?_, ?_⟩
    · simpa only [divergenceHeatKernel_none, Option.elim_none, neg_zero, Real.rpow_zero, mul_one]
        using norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)
    · exact continuous_flatHeatEvolution_apply.comp
        ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd)
  | some j =>
    obtain ⟨C, hC, hB⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
    exact ⟨C, hC, hB, continuous_flatHeatEvolutionPartial_apply j⟩

omit [CompleteSpace E] in
private theorem tendsto_restartedDivergenceIntegral {T t : ℝ} (ht : 0 < t)
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) (P : ℝ → C(Torus2, E))
    (hI : IntervalIntegrable (fun s => K (t - s) (P s)) volume 0 t) :
    Tendsto (fun r => ∫ s in r..t, K (t - s) (P s)) (𝓝[Ioc 0 T] 0)
      (𝓝 (roughHeatVolterraIntegral K P t)) := by
  have hC : ContinuousOn (fun r => ∫ s in r..t, K (t - s) (P s)) (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le ht.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hI.1
  have he : Icc (0 : ℝ) t ∈ 𝓝[Ioc 0 T] (0 : ℝ) := by
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrt
    exact ⟨hr.1.le, hrt.le⟩
  exact (hC 0 ⟨le_rfl, ht.le⟩).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he))

end DivergenceDuhamel

section HomogeneousVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem product_bound_of_weighted_norm {C M b γ s : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (P u : C(Torus2, E)) (hP : ‖P‖ ≤ (C * s ^ (-b)) * ‖u‖)
    (hu : s ^ γ * ‖u‖ ≤ M) : ‖P‖ ≤ (C * M) * s ^ (-(b + γ)) := by
  have hMul : s ^ (-γ) * s ^ γ = 1 := by rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  have hU := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hs.le (-γ))
  rw [← mul_assoc, hMul, one_mul] at hU
  calc
    ‖P‖ ≤ (C * s ^ (-b)) * (s ^ (-γ) * M) :=
      hP.trans (mul_le_mul_of_nonneg_left hU (mul_nonneg hC (Real.rpow_nonneg hs.le _)))
    _ = (C * M) * (s ^ (-b) * s ^ (-γ)) := by ring
    _ = _ := by rw [← Real.rpow_add hs, ← neg_add]

private theorem tendsto_const_of_zeroTraceDuhamel {κ T t : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (ht : t ∈ Ioc 0 (min T 1)) (u : ℝ → C(Torus2, E)) (W : ℝ → TestDual E)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (u s))
    (hTrace : Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[Ioc 0 T] 0) (𝓝 0))
    (P : Option (Fin 2) → ℝ → C(Torus2, E))
    (hI : ∀ i, IntervalIntegrable (fun s => divergenceHeatKernel i (t - s) (P i s)) volume 0 t)
    (hEq : ∀ r, 0 < r → r < t → u t = flatHeatEvolution (Real.toNNReal (t - r)) (u r) +
      ∑ i, ∫ s in r..t, divergenceHeatKernel i (t - s) (P i s)) :
    u t = ∑ i, roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t := by
  let l := 𝓝[Ioc (0 : ℝ) T] 0
  have : NeBot l := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩
  have hR (i : Option (Fin 2)) := tendsto_restartedDivergenceIntegral
    (T := T) ht.1 (divergenceHeatKernel i) (P i) (hI i)
  have hTd := (tendsto_flatHeatEvolution_vanishingTrace hκ ht u W hRep hTrace).add
    (tendsto_finsetSum Finset.univ fun i _ => hR i)
  have hLimit : Tendsto (fun _ : ℝ => u t) l
      (𝓝 (∑ i, roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t)) := by
    simp only [zero_add] at hTd
    apply hTd.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with r hr hrt
    exact (hEq r hr.1 hrt).symm
  exact tendsto_nhds_unique tendsto_const_nhds hLimit

private theorem weighted_roughVolterra_term_le {a b γ C D M τ t q : ℝ} (ht : t ∈ Ioc 0 τ)
    (hγ : 0 ≤ γ) (hab : a + (b + γ) < 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (h : q ≤ D * (C * M) * t ^ (1 - a - (b + γ)) * roughVolterraConstant a (b + γ)) :
    t ^ γ * q ≤ M * (D * C * roughVolterraConstant a (b + γ) * τ ^ (1 - a - b)) := by
  have hExp : 0 ≤ 1 - a - b := by linarith only [hab, hγ]
  let β := roughVolterraConstant a (b + γ)
  have hβ : 0 ≤ β := roughVolterraConstant_nonneg _ _
  calc
    t ^ γ * q ≤ t ^ γ * (D * (C * M) * t ^ (1 - a - (b + γ)) * β) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht.1.le _)
    _ = (M * (D * C * β)) * (t ^ γ * t ^ (1 - a - (b + γ))) := by ring
    _ ≤ (M * (D * C * β)) * τ ^ (1 - a - b) := by
      rw [← Real.rpow_add ht.1, show γ + (1 - a - (b + γ)) = 1 - a - b by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hExp)
        (mul_nonneg hM (mul_nonneg (mul_nonneg hD hC) hβ))
    _ = _ := by ring

private theorem eq_zero_of_short_homogeneousVolterra
    {γ τ C M₀ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (a b D : Option (Fin 2) → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i + (b i + γ) < 1) (hD : ∀ i, 0 ≤ D i)
    (hKernel : ∀ i, Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, E) =>
      divergenceHeatKernel i p.1 p.2))
    (hKD : ∀ i r, 0 < r → ‖divergenceHeatKernel (E := E) i r‖ ≤ D i * r ^ (-a i))
    (hShort : (∑ i, D i * C * roughVolterraConstant (a i) (b i + γ) *
      τ ^ (1 - a i - b i)) ≤ 1 / 2)
    (u : ℝ → C(Torus2, E)) (P : Option (Fin 2) → ℝ → C(Torus2, E))
    (hP : ∀ i, ContinuousOn (P i) (Ioc 0 τ))
    (hBoundP : ∀ i s, s ∈ Ioc 0 τ → ‖P i s‖ ≤ (C * s ^ (-b i)) * ‖u s‖)
    (hBoundu : ∀ s ∈ Ioc 0 τ, s ^ γ * ‖u s‖ ≤ M₀)
    (hEq : ∀ t ∈ Ioc 0 τ, u t = ∑ i, roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t) :
    ∀ t ∈ Ioc 0 τ, u t = 0 := by
  let q (s : ℝ) := s ^ γ * ‖u s‖
  let A : Set ℝ := q '' Ioc 0 τ
  let M := sSup A
  have hA : A.Nonempty := ⟨q τ, ⟨τ, ⟨hτ, le_rfl⟩, rfl⟩⟩
  have hBdd : BddAbove A := ⟨M₀, by rintro _ ⟨s, hs, rfl⟩; exact hBoundu s hs⟩
  have hM (s : ℝ) (hs : s ∈ Ioc 0 τ) : q s ≤ M := le_csSup hBdd ⟨s, hs, rfl⟩
  have hM₀ : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hτ.le _) (norm_nonneg _)).trans
    (hM τ ⟨hτ, le_rfl⟩)
  have hQ (t : ℝ) (ht : t ∈ Ioc 0 τ) : q t ≤ M / 2 := by
    have hTerm (i : Option (Fin 2)) :
        t ^ γ * ‖roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t‖ ≤
          M * (D i * C * roughVolterraConstant (a i) (b i + γ) * τ ^ (1 - a i - b i)) := by
      have hSource (s : ℝ) (hs : s ∈ Ioc 0 τ) : ‖P i s‖ ≤ (C * M) * s ^ (-(b i + γ)) :=
        product_bound_of_weighted_norm hs.1 hC (P i s) (u s) (hBoundP i s hs) (hM s hs)
      have h := continuousOn_norm_roughHeatVolterraIntegral
        (X := C(Torus2, E)) (a := a i) (b := b i + γ) (C := D i) (M := C * M) (T := τ)
        (divergenceHeatKernel i) (P i)
        (ha i) (add_nonneg (hb i) hγ) (hab i) (hD i) (mul_nonneg hC hM₀)
        (hKernel i) (hP i) (hKD i) hSource
      exact weighted_roughVolterra_term_le ht hγ (hab i) hC (hD i) hM₀
        (h.2 t (Ioc_subset_Icc_self ht)).2
    calc
      q t = t ^ γ * ‖∑ i, roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t‖ :=
        congrArg (fun u : C(Torus2, E) => t ^ γ * ‖u‖) (hEq t ht)
      _ ≤ ∑ i, t ^ γ * ‖roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg ht.1.le _)
      _ ≤ M * ∑ i, D i * C * roughVolterraConstant (a i) (b i + γ) * τ ^ (1 - a i - b i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hTerm i
      _ ≤ M / 2 := by simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hShort hM₀)
  have hHalf : M ≤ M / 2 := csSup_le hA (by rintro _ ⟨s, hs, rfl⟩; exact hQ s hs)
  have hZero : M = 0 := by linarith only [hHalf, hM₀]
  intro t ht
  apply norm_eq_zero.mp
  have hN := hM t ht
  rw [hZero] at hN
  exact le_antisymm (nonpos_of_mul_nonpos_right hN (Real.rpow_pos_of_pos ht.1 _))
    (norm_nonneg _)

end HomogeneousVolterra

section ClassicalUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_short_eq_zero_of_classical_vanishingTrace
    {κ δ T C M : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ∀ x, ‖B j t x‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t, t ∈ Ioc 0 T → ∀ x, ‖c t x‖ ≤ C * t ^ (-δ))
    (f : ℝ → Torus2 → E) (hf : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc 0 T) f)
    (u : ℝ → C(Torus2, E)) (hu : ∀ s ∈ Ioc 0 T, ∀ x, u s x = f s x)
    (hNorm : ∀ s ∈ Ioc 0 T, s ^ (κ / 2) * ‖u s‖ ≤ M)
    (W : ℝ → TestDual E) (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (u s))
    (hTrace : Tendsto (fun s => negHolderNorm (-κ) (W s)) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 τ, u t = 0 := by
  let a (i : Option (Fin 2)) : ℝ := i.elim 0 fun _ => 1 / 2
  let b (i : Option (Fin 2)) : ℝ := i.elim δ fun _ => κ / 2
  let Q (i : Option (Fin 2)) := i.elim c B
  have hγ := (half_pos hκ).le
  have ha (i : Option (Fin 2)) : 0 ≤ a i := by cases i <;> norm_num [a]
  have hb (i : Option (Fin 2)) : 0 ≤ b i := by
    cases i <;> simp only [b, Option.elim_none, Option.elim_some, hδ, hγ]
  have hab (i : Option (Fin 2)) : a i + (b i + κ / 2) < 1 := by
    cases i with
    | none => simpa only [a, b, Option.elim_none, zero_add] using hδκ
    | some j => dsimp only [a, b, Option.elim_some]; linarith only [hκ']
  have hQ (i : Option (Fin 2)) : ContinuousOn
      (fun p : TimeSpace => Q i p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ) := by
    cases i with
    | none => exact hc.continuousOn
    | some j => exact (hB j).continuousOn
  have hQBound (i : Option (Fin 2)) (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      ‖Q i s x‖ ≤ C * s ^ (-b i) := by
    cases i with
    | none => exact hNormc s hs x
    | some j => exact hNormB j s hs x
  let hProd (i : Option (Fin 2)) := (hQ i).clm_apply hf.1.continuousOn
  let P (i : Option (Fin 2)) := liftPositiveField (f := fun s x => Q i s x (f s x)) (hProd i)
  have hP (i : Option (Fin 2)) (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) :
      P i s x = Q i s x (u s x) :=
    (liftPositiveField_apply (hProd i) hs x).trans (congrArg (Q i s x) (hu s hs x).symm)
  have hCont (i : Option (Fin 2)) : ContinuousOn (P i) (Ioc 0 T) :=
    continuousOn_liftPositiveField (hProd i)
  have hNormP (i : Option (Fin 2)) (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ‖P i s‖ ≤ (C * s ^ (-b i)) * ‖u s‖ := by
    have hFactor := mul_nonneg hC (Real.rpow_nonneg hs.1.le (-b i))
    refine (ContinuousMap.norm_le _ (mul_nonneg hFactor (norm_nonneg _))).mpr fun x => ?_
    rw [hP i s hs x]
    exact ((Q i s x).le_opNorm (u s x)).trans
      (mul_le_mul (hQBound i s hs x) ((u s).norm_coe_le_norm x) (norm_nonneg _) hFactor)
  choose D hD hKD hKernel using fun i : Option (Fin 2) => norm_divergenceHeatKernels (E := E) i
  have hI (i : Option (Fin 2)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => divergenceHeatKernel i (t - s) (P i s)) volume 0 t := by
    have hN := continuousOn_norm_roughHeatVolterraIntegral
      (X := C(Torus2, E)) (a := a i) (b := b i + κ / 2) (C := D i) (M := C * M) (T := T)
      (divergenceHeatKernel i) (P i)
      (ha i) (add_nonneg (hb i) hγ) (hab i) (hD i) (mul_nonneg hC hM)
      (hKernel i) (hCont i) (hKD i)
      (fun s hs => product_bound_of_weighted_norm hs.1 hC (P i s) (u s)
        (hNormP i s hs) (hNorm s hs))
    exact (hN.2 t ht).1
  have hT₀ : 0 < min T 1 := lt_min hT zero_lt_one
  have hDuhamel (t : ℝ) (ht : t ∈ Ioc 0 (min T 1)) :
      u t = ∑ i, roughHeatVolterraIntegral (divergenceHeatKernel i) (P i) t :=
    tendsto_const_of_zeroTraceDuhamel hκ hT ht u W hRep hTrace P
      (fun i => hI i t ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩)
      (fun r hr hrt => classicalDivergenceHeat_restart hr hrt (ht.2.trans (min_le_left _ _))
        B c hB hc f hf u P hu hP)
  obtain ⟨τ, hτ, hShort⟩ := exists_short_roughHeatSlab hT₀ hγ a b D (fun _ => C) hab
  have hSub₀ : Ioc 0 τ ⊆ Ioc 0 (min T 1) := Ioc_subset_Ioc_right hτ.2
  have hτT := hτ.2.trans (min_le_left T 1)
  have hSub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτT
  exact ⟨τ, ⟨hτ.1, hτT⟩, eq_zero_of_short_homogeneousVolterra hγ hτ.1 hC a b D ha hb hab hD
    hKernel hKD hShort u P (fun i => (hCont i).mono hSub)
    (fun i s hs => hNormP i s (hSub hs)) (fun s hs => hNorm s (hSub hs))
    (fun t ht => hDuhamel t (hSub₀ ht))⟩

private theorem negHolderNorm_sub_tendsto_of_sameTrace {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (W V : ℝ → TestDual E)
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W) (hV : IsContNegHolderOn (-κ) (Icc 0 T) V)
    (hEq : W 0 = V 0) :
    Tendsto (fun s => negHolderNorm (-κ) (W s - V s)) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  have hα := neg_lt_zero.mpr hκ
  have hZ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hMono : 𝓝[Ioc (0 : ℝ) T] 0 ≤ 𝓝[Icc 0 T] 0 := nhdsWithin_mono _ Ioc_subset_Icc_self
  have hAdd := ((hW.2 0 hZ).mono_left hMono).add ((hV.2 0 hZ).mono_left hMono)
  simp only [zero_add] at hAdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin (s := Ioc (0 : ℝ) T)] with s hs
  have hA := (hW.1 s (Ioc_subset_Icc_self hs)).1.sub (hW.1 0 hZ).1
  have hB := (hV.1 s (Ioc_subset_Icc_self hs)).1.sub (hV.1 0 hZ).1
  rw [show W s - V s = (W s - W 0) + -(V s - V 0) by rw [hEq]; abel]
  exact (negHolderNorm_add_le_of_isDistribution hα hA hB.neg).trans_eq
    (by rw [negHolderNorm_neg])

private theorem eq_zero_of_classical_of_eq_zero_at {T r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (ht : t ≤ T)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : TimeSpace => B j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : TimeSpace => c p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (f : ℝ → Torus2 → E) (hf : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc 0 T) f)
    (hf₀ : f r = 0) : f t = 0 := by
  have hSub : Icc r t ⊆ Ioc 0 T := fun _ h => ⟨hr.trans_le h.1, h.2.trans ht⟩
  have hSub₂ : Icc r t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    Set.prod_mono hSub Subset.rfl
  let hB' (j : Fin 2) := (hB j).mono hSub₂
  let hc' := hc.mono hSub₂
  have hf' : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Icc r t) f :=
    ⟨hf.1.mono hSub₂, fun s hs => hf.2 s (interior_mono hSub hs)⟩
  obtain ⟨U, hU, hMild⟩ := exists_isLiftedDivergenceHeatSlabMild_of_classical hrt B c hB' hc' f hf'
  have hInit : U ⟨r, le_rfl, hrt.le⟩ = 0 := by
    apply ContinuousMap.ext
    intro x
    rw [hU, hf₀, Pi.zero_apply, ContinuousMap.zero_apply]
  rw [hInit] at hMild
  have hZero : U = 0 := by
    apply heatSlabMild_unique hrt.le
      (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt
        ((hB' j).of_le (by simp))))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hrt (hc'.of_le (by simp)))) 0 hMild
    intro s
    simp only [weightedHeatSlabRhs, map_zero, smul_zero, weightedHeatVolterraIntegral, IccExtend,
      Function.comp_apply, ContinuousMap.zero_apply, intervalIntegral.integral_zero,
      Finset.sum_const_zero, zero_add]
  funext x
  rw [← hU ⟨t, hrt.le, le_rfl⟩ x, hZero, ContinuousMap.zero_apply, ContinuousMap.zero_apply,
    Pi.zero_apply]

/-- Uniqueness on the positive-time domain in the exact frozen propagation
class, from the negative Hölder initial trace and weighted supremum norm. -/
theorem eqOn_isPropagationFrom_torusDivergenceHeatOperator
    {κ δ T C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ∀ x, ‖B j t x‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t, t ∈ Ioc 0 T → ∀ x, ‖c t x‖ ≤ C * t ^ (-δ))
    {u₀ : TestDual E} {v v' : ℝ → Torus2 → E}
    (hv : IsPropagationFrom (torusDivergenceHeatOperator B c) κ T u₀ v)
    (hv' : IsPropagationFrom (torusDivergenceHeatOperator B c) κ T u₀ v') :
    EqOn v v' (Ioc 0 T) := by
  obtain ⟨hClass, ⟨W, hW, hW₀, hWRep⟩, ⟨M, hM⟩⟩ := hv
  obtain ⟨hClass', ⟨W', hW', hW₀', hWRep'⟩, ⟨M', hM'⟩⟩ := hv'
  let f (t : ℝ) (x : Torus2) := v t x - v' t x
  have hf : IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc 0 T) f :=
    isClassicalSolOn_sub B c hClass hClass'
  let u := liftPositiveField hf.1.continuousOn
  have hu (s : ℝ) (hs : s ∈ Ioc 0 T) (x : Torus2) : u s x = f s x :=
    liftPositiveField_apply hf.1.continuousOn hs x
  have hM₀ : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hM T ⟨hT, le_rfl⟩ 0)
  have hM₀' : 0 ≤ M' := (mul_nonneg (Real.rpow_nonneg hT.le _) (norm_nonneg _)).trans
    (hM' T ⟨hT, le_rfl⟩ 0)
  have hNorm (s : ℝ) (hs : s ∈ Ioc 0 T) : s ^ (κ / 2) * ‖u s‖ ≤ M + M' := by
    have h := Real.rpow_nonneg hs.1.le (κ / 2)
    rw [← Real.norm_of_nonneg h, ← norm_smul]
    refine (ContinuousMap.norm_le _ (add_nonneg hM₀ hM₀')).mpr fun x => ?_
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg h, hu s hs x]
    calc
      _ ≤ s ^ (κ / 2) * (‖v s x‖ + ‖v' s x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) h
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hM s hs x) (hM' s hs x)
  let Z (t : ℝ) := W t - W' t
  have hRep (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (Z s) (u s) := by
    have hVs := (liftPositiveField (f := v) hClass.1.continuousOn s).continuous
    have hV's := (liftPositiveField (f := v') hClass'.1.continuousOn s).continuous
    have hVe : (liftPositiveField (f := v) hClass.1.continuousOn s : Torus2 → E) = v s :=
      funext (liftPositiveField_apply hClass.1.continuousOn hs)
    have hV'e : (liftPositiveField (f := v') hClass'.1.continuousOn s : Torus2 → E) = v' s :=
      funext (liftPositiveField_apply hClass'.1.continuousOn hs)
    rw [hVe] at hVs
    rw [hV'e] at hV's
    rw [show (u s : Torus2 → E) = f s from funext (hu s hs)]
    exact (hWRep s hs).sub (hWRep' s hs) (integrable_of_continuous_torus hVs)
      (integrable_of_continuous_torus hV's)
  have hTrace : Tendsto (fun s => negHolderNorm (-κ) (Z s)) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
    negHolderNorm_sub_tendsto_of_sameTrace hκ hT.le W W' hW hW' (hW₀.trans hW₀'.symm)
  obtain ⟨τ, hτ, hZero⟩ := exists_short_eq_zero_of_classical_vanishingTrace hκ hκ' hT
    hδ hδκ hC (add_nonneg hM₀ hM₀') B c hB hc hNormB hNormc f hf u hu hNorm Z hRep hTrace
  have hZ (t : ℝ) (ht : t ∈ Ioc 0 τ) : f t = 0 := by
    funext x
    rw [← hu t (Ioc_subset_Ioc_right hτ.2 ht) x, hZero t ht,
      ContinuousMap.zero_apply, Pi.zero_apply]
  intro t ht
  have ht0 : f t = 0 := by
    by_cases h : t ≤ τ
    · exact hZ t ⟨ht.1, h⟩
    · exact eq_zero_of_classical_of_eq_zero_at hτ.1 (lt_of_not_ge h) ht.2 B c hB hc f hf
        (hZ τ ⟨hτ.1, le_rfl⟩)
  funext x
  exact sub_eq_zero.mp (congrFun ht0 x)

end ClassicalUniqueness

end YangMillsGlobal

end
