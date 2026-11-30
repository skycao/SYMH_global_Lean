/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeParametrix
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.MetricSpace.Contracting

/-! # Spatial regularity of the positive-time mild evolution

The periodic \(C^1\) graph is preserved by scalar convolution and by multiplication by
a \(C^1\) coefficient. The same weakly singular time estimate can therefore be applied
in the graph norm. Uniqueness identifies the graph evolution with the corresponding continuous
mild paths, which can also be restarted at any time of a closed slab.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace YangMillsGlobal

private abbrev HeatDirection := Fin 2 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable instance instNormedAddCommGroupTorusC1Submodule :
    NormedAddCommGroup (torusC1Submodule E) :=
  AddSubgroupClass.normedAddCommGroup (torusC1Submodule E)

noncomputable instance instNormedSpaceTorusC1Submodule : NormedSpace ℝ (torusC1Submodule E) :=
  let A := C(Torus2, E) × C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := A) (torusC1Submodule E)

noncomputable instance instNormedAddCommGroupTorusC1End :
    NormedAddCommGroup (torusC1Submodule E →L[ℝ] torusC1Submodule E) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (E := torusC1Submodule E) (F := torusC1Submodule E) (σ₁₂ := RingHom.id ℝ)

noncomputable instance instNormedSpaceTorusC1End :
    NormedSpace ℝ (torusC1Submodule E →L[ℝ] torusC1Submodule E) := by
  exact ContinuousLinearMap.toNormedSpace
    (E := torusC1Submodule E) (F := torusC1Submodule E) (σ₁₂ := RingHom.id ℝ)

private theorem torusProj_sub_positiveTime (x y : HeatDirection) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext j
  exact AddCircle.coe_sub (2 * Real.pi) (x j) (y j)

/-- Projection from the periodic \(C^1\) graph onto its continuous value. -/
noncomputable def torusC1ValueCLM : torusC1Submodule E →L[ℝ] C(Torus2, E) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (torusC1Submodule E).subtypeL

theorem torusC1ValueCLM_apply (f : torusC1Submodule E) :
    torusC1ValueCLM f = f.1.1 := by unfold torusC1ValueCLM; rfl

theorem torusC1ValueCLM_injective :
    Function.Injective (torusC1ValueCLM (E := E)) := by
  intro f g h
  simp only [torusC1ValueCLM_apply] at h
  apply Subtype.ext
  refine Prod.ext h ?_
  apply ContinuousMap.ext
  intro x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hf := f.2 y
  rw [h] at hf
  exact hf.unique (g.2 y)

/-- Membership of the graph gives continuous differentiability of the periodic lift. -/
theorem contDiff_torusC1Value (f : torusC1Submodule E) :
    ContDiff ℝ 1 (f.1.1 ∘ torusProj) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (f.2 x).differentiableAt, ?_⟩
  have hd : fderiv ℝ (f.1.1 ∘ torusProj) = f.1.2 ∘ torusProj :=
    funext fun x => (f.2 x).fderiv
  rw [hd]
  exact f.1.2.continuous.comp torusProj_isOpenQuotientMap.continuous

section Convolution

variable [CompleteSpace E]

private theorem torusConvolution_mem_torusC1 (k : C(Torus2, ℝ)) (f : torusC1Submodule E) :
    (torusConvolutionCLM k f.1.1, torusConvolutionCLM k f.1.2) ∈ torusC1Submodule E := by
  change ∀ x : HeatDirection, HasFDerivAt
    (torusConvolutionCLM k f.1.1 ∘ torusProj) (torusConvolutionCLM k f.1.2 (torusProj x)) x
  intro x
  let F (z : HeatDirection) (y : Torus2) : E := k y • f.1.1 (torusProj z - y)
  let F' (z : HeatDirection) (y : Torus2) : HeatDirection →L[ℝ] E :=
    k y • f.1.2 (torusProj z - y)
  have hShift (z : HeatDirection) : Continuous (fun y : Torus2 => torusProj z - y) := by
    have hc : Continuous (fun _ : Torus2 => torusProj z) := continuous_const
    simpa only [Pi.sub_def, id_eq] using hc.sub continuous_id
  have hF (z : HeatDirection) : Continuous (F z) :=
    k.continuous.smul (f.1.1.continuous.comp (hShift z))
  have hF' (z : HeatDirection) : Continuous (F' z) :=
    k.continuous.smul (f.1.2.continuous.comp (hShift z))
  have hDeriv (z : HeatDirection) (y : Torus2) : HasFDerivAt (F · y) (F' z y) z := by
    obtain ⟨w, rfl⟩ := torusProj_surjective y
    have hz : HasFDerivAt (fun q : HeatDirection => q - w) (.id ℝ HeatDirection) z :=
      (hasFDerivAt_id z).sub_const w
    have h := ((f.2 (z - w)).comp z hz).const_smul (k (torusProj w))
    simpa only [F, F', Function.comp_def, Pi.smul_def, torusProj_sub_positiveTime,
      ContinuousLinearMap.comp_id] using h
  have hbound (z : HeatDirection) (y : Torus2) : ‖F' z y‖ ≤ ‖k‖ * ‖f.1.2‖ := by
    change ‖k y • f.1.2 (torusProj z - y)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (k.norm_coe_le_norm y) (f.1.2.norm_coe_le_norm _) (norm_nonneg _)
      (norm_nonneg k)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Torus2)) (s := univ) (x₀ := x) (F := F) (F' := F')
    (bound := fun _ => ‖k‖ * ‖f.1.2‖)
    univ_mem (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    ((hF x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF' x).aestronglyMeasurable)
    (Eventually.of_forall fun y z _ => hbound z y) (integrable_const _)
    (Eventually.of_forall fun y z _ => hDeriv z y)
  simp only [Function.comp_def, torusConvolutionCLM_apply, torusConvolution]
  exact h

private noncomputable def torusC1PairMap
    (A : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (D : C(Torus2, HeatDirection →L[ℝ] E) →L[ℝ] C(Torus2, HeatDirection →L[ℝ] E))
    (h : ∀ f : torusC1Submodule E, (A f.1.1, D f.1.2) ∈ torusC1Submodule E) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  ((A.prodMap D).comp (torusC1Submodule E).subtypeL).codRestrict (torusC1Submodule E) h

omit [CompleteSpace E] in
private theorem torusC1PairMap_apply
    (A : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (D : C(Torus2, HeatDirection →L[ℝ] E) →L[ℝ] C(Torus2, HeatDirection →L[ℝ] E))
    (h : ∀ f : torusC1Submodule E, (A f.1.1, D f.1.2) ∈ torusC1Submodule E)
    (f : torusC1Submodule E) :
    (torusC1PairMap A D h f).1 = (A f.1.1, D f.1.2) := rfl

omit [CompleteSpace E] in
private theorem norm_torusC1PairMap_le
    {A : C(Torus2, E) →L[ℝ] C(Torus2, E)}
    {D : C(Torus2, HeatDirection →L[ℝ] E) →L[ℝ] C(Torus2, HeatDirection →L[ℝ] E)}
    (h : ∀ f : torusC1Submodule E, (A f.1.1, D f.1.2) ∈ torusC1Submodule E)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ f, ‖A f‖ ≤ M * ‖f‖) (hD : ∀ f, ‖D f‖ ≤ M * ‖f‖) :
    ‖torusC1PairMap A D h‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  change max ‖A f.1.1‖ ‖D f.1.2‖ ≤ M * ‖f‖
  apply max_le
  · calc
      _ ≤ M * ‖f.1.1‖ := hA _
      _ ≤ M * ‖f‖ :=
        mul_le_mul_of_nonneg_left (le_max_left ‖f.1.1‖ ‖f.1.2‖) hM
  · calc
      _ ≤ M * ‖f.1.2‖ := hD _
      _ ≤ M * ‖f‖ :=
        mul_le_mul_of_nonneg_left (le_max_right ‖f.1.1‖ ‖f.1.2‖) hM

private theorem flatHeatEvolution_mem_torusC1 (t : ℝ≥0) (f : torusC1Submodule E) :
    (flatHeatEvolution t f.1.1, flatHeatEvolution t f.1.2) ∈ torusC1Submodule E := by
  by_cases ht : (0 : ℝ) < t
  · simp only [flatHeatEvolution, dite_eq_left ht]
    exact torusConvolution_mem_torusC1 _ f
  · have ht0 : t = 0 := by
      apply NNReal.eq
      exact le_antisymm (le_of_not_gt ht) t.2
    subst t
    simpa only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply, Prod.mk.eta] using f.2

/-- Flat heat acting in the periodic \(C^1\) graph, including zero delay. -/
noncomputable def flatHeatEvolutionOnTorusC1 (t : ℝ≥0) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  torusC1PairMap (flatHeatEvolution t) (flatHeatEvolution t) (flatHeatEvolution_mem_torusC1 t)

theorem flatHeatEvolutionOnTorusC1_apply (t : ℝ≥0) (f : torusC1Submodule E) :
    (flatHeatEvolutionOnTorusC1 t f).1 =
      (flatHeatEvolution t f.1.1, flatHeatEvolution t f.1.2) := by
  unfold flatHeatEvolutionOnTorusC1
  exact torusC1PairMap_apply _ _ _ _

private theorem norm_flatHeatEvolution_apply_le (t : ℝ≥0) (f : C(Torus2, E)) :
    ‖flatHeatEvolution t f‖ ≤ 1 * ‖f‖ :=
  ((flatHeatEvolution t).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one t) (norm_nonneg f))

theorem norm_flatHeatEvolutionOnTorusC1_le_one (t : ℝ≥0) :
    ‖flatHeatEvolutionOnTorusC1 (E := E) t‖ ≤ 1 := by
  unfold flatHeatEvolutionOnTorusC1
  exact norm_torusC1PairMap_le _ zero_le_one (norm_flatHeatEvolution_apply_le (E := E) t)
    (norm_flatHeatEvolution_apply_le (E := HeatDirection →L[ℝ] E) t)

theorem continuous_flatHeatEvolutionOnTorusC1_apply :
    Continuous (fun q : ℝ≥0 × torusC1Submodule E => flatHeatEvolutionOnTorusC1 q.1 q.2) := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have h₀ : Continuous (fun q : ℝ≥0 × torusC1Submodule E =>
      (q.1, q.2.1.1) : ℝ≥0 × torusC1Submodule E → ℝ≥0 × C(Torus2, E)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h₁ : Continuous (fun q : ℝ≥0 × torusC1Submodule E => (q.1, q.2.1.2)) :=
    continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  simpa only [Function.comp_def, flatHeatEvolutionOnTorusC1_apply] using
    (continuous_flatHeatEvolution_apply.comp h₀).prodMk
      (continuous_flatHeatEvolution_apply.comp h₁)

private theorem contDiff_torusHeatKernel_lift_one {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (torusHeatKernel t ∘ torusProj) := by
  have h : ContDiff ℝ 1 (fun x : HeatDirection => (t, x)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp
    ((contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp h.contDiffOn fun _ _ =>
      ⟨ht, mem_univ _⟩)

private theorem flatHeatEvolutionPartial_torusConvolutionCLM (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    flatHeatEvolutionPartial (E := E) j t =
      torusConvolutionCLM
        ⟨torusPartial j (torusHeatKernel t),
          continuous_torusPartial (contDiff_torusHeatKernel_lift_one ht) j⟩ := by
  ext f x
  rw [flatHeatEvolutionPartial_apply_pos j ht, torusConvolutionCLM_apply]
  change (∫ y : Torus2, torusPartial j (torusHeatKernel t) (x - y) • f y) =
    ∫ y : Torus2, torusPartial j (torusHeatKernel t) y • f (x - y)
  rw [← integral_sub_left_eq_self
    (fun y : Torus2 => torusPartial j (torusHeatKernel t) y • f (x - y)) volume x]
  simp only [sub_sub_cancel]

private theorem flatHeatEvolutionPartial_mem_torusC1 (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (f : torusC1Submodule E) :
    (flatHeatEvolutionPartial j t f.1.1, flatHeatEvolutionPartial j t f.1.2) ∈
      torusC1Submodule E := by
  rw [flatHeatEvolutionPartial_torusConvolutionCLM j ht,
    flatHeatEvolutionPartial_torusConvolutionCLM j ht]
  exact torusConvolution_mem_torusC1 _ f

/-- Differentiated flat heat acting in the periodic \(C^1\) graph at positive delay. -/
noncomputable def flatHeatEvolutionPartialOnTorusC1 (j : Fin 2) (t : ℝ) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  if ht : 0 < t then
    torusC1PairMap (flatHeatEvolutionPartial j t) (flatHeatEvolutionPartial j t)
      (flatHeatEvolutionPartial_mem_torusC1 j ht)
  else 0

theorem flatHeatEvolutionPartialOnTorusC1_apply (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (f : torusC1Submodule E) :
    (flatHeatEvolutionPartialOnTorusC1 j t f).1 =
      (flatHeatEvolutionPartial j t f.1.1, flatHeatEvolutionPartial j t f.1.2) := by
  unfold flatHeatEvolutionPartialOnTorusC1
  rw [dite_eq_left ht]
  exact torusC1PairMap_apply _ _ _ _

private theorem exists_norm_flatHeatEvolutionPartial_apply_le (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ f : C(Torus2, E),
      ‖flatHeatEvolutionPartial j t f‖ ≤ (C * t ^ (-(1 / 2 : ℝ))) * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
  exact ⟨C, hC, fun t ht f => ((flatHeatEvolutionPartial j t).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg f))⟩

theorem exists_norm_flatHeatEvolutionPartialOnTorusC1_le (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖flatHeatEvolutionPartialOnTorusC1 (E := E) j t‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_flatHeatEvolutionPartial_apply_le (E := E) j
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_norm_flatHeatEvolutionPartial_apply_le (E := HeatDirection →L[ℝ] E) j
  refine ⟨max C₀ C₁, hC₀.trans (le_max_left ..), fun t ht => ?_⟩
  have hpow := Real.rpow_nonneg ht.le (-(1 / 2 : ℝ))
  unfold flatHeatEvolutionPartialOnTorusC1
  rw [dite_eq_left ht]
  apply norm_torusC1PairMap_le _ (mul_nonneg (hC₀.trans (le_max_left ..)) hpow)
  · intro f
    exact (h₀ t ht f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hpow) (norm_nonneg f))
  · intro f
    exact (h₁ t ht f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hpow) (norm_nonneg f))

theorem continuous_flatHeatEvolutionPartialOnTorusC1_apply (j : Fin 2) :
    Continuous (fun q : Ioi (0 : ℝ) × torusC1Submodule E =>
      flatHeatEvolutionPartialOnTorusC1 j q.1 q.2) := by
  apply (IsEmbedding.subtypeVal).continuous_iff.mpr
  have h₀ : Continuous (fun q : Ioi (0 : ℝ) × torusC1Submodule E => (q.1, q.2.1.1)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h₁ : Continuous (fun q : Ioi (0 : ℝ) × torusC1Submodule E => (q.1, q.2.1.2)) :=
    continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have h := ((continuous_flatHeatEvolutionPartial_apply j).comp h₀).prodMk
    ((continuous_flatHeatEvolutionPartial_apply j).comp h₁)
  exact h.congr fun q => (flatHeatEvolutionPartialOnTorusC1_apply j q.1.property q.2).symm

end Convolution

section Coefficients

private theorem norm_torusC1_value_le (f : torusC1Submodule E) (x : Torus2) :
    ‖f.1.1 x‖ ≤ ‖f‖ :=
  (f.1.1.norm_coe_le_norm x).trans (le_max_left ..)

private theorem norm_torusC1_deriv_le (f : torusC1Submodule E) (x : Torus2) :
    ‖f.1.2 x‖ ≤ ‖f‖ :=
  (f.1.2.norm_coe_le_norm x).trans (le_max_right ..)

private noncomputable def torusC1CoefficientProduct
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) : torusC1Submodule E := by
  let v : C(Torus2, E) := ⟨fun x => B.1.1 x (f.1.1 x), B.1.1.continuous.clm_apply f.1.1.continuous⟩
  let D (x : Torus2) := (B.1.1 x).comp (f.1.2 x) + (B.1.2 x).flip (f.1.1 x)
  have hflip : Continuous (fun x : Torus2 => (B.1.2 x).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ HeatDirection E E).continuous.comp B.1.2.continuous
  have hD : Continuous D := (B.1.1.continuous.clm_comp f.1.2.continuous).add
    (hflip.clm_apply f.1.1.continuous)
  exact ⟨(v, ⟨D, hD⟩), fun x => (B.2 x).clm_apply (f.2 x)⟩

private theorem torusC1CoefficientProduct_fst
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) (x : Torus2) :
    (torusC1CoefficientProduct B f).1.1 x = B.1.1 x (f.1.1 x) := rfl

private theorem torusC1CoefficientProduct_snd
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) (x : Torus2) :
    (torusC1CoefficientProduct B f).1.2 x =
      (B.1.1 x).comp (f.1.2 x) + (B.1.2 x).flip (f.1.1 x) := rfl

private theorem norm_torusC1CoefficientProduct_le
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) :
    ‖torusC1CoefficientProduct B f‖ ≤ 2 * ‖B‖ * ‖f‖ := by
  let g := torusC1CoefficientProduct B f
  have hZ : 0 ≤ 2 * ‖B‖ * ‖f‖ := by positivity
  have hMul (x : Torus2) :
      ‖B.1.1 x (f.1.1 x)‖ ≤ ‖B‖ * ‖f‖ :=
    ((B.1.1 x).le_opNorm _).trans
      (mul_le_mul (norm_torusC1_value_le B x) (norm_torusC1_value_le f x)
        (norm_nonneg _) (norm_nonneg B))
  have hD (x : Torus2) :
      ‖(B.1.1 x).comp (f.1.2 x)‖ ≤ ‖B‖ * ‖f‖ :=
    ((B.1.1 x).opNorm_comp_le _).trans
      (mul_le_mul (norm_torusC1_value_le B x) (norm_torusC1_deriv_le f x)
        (norm_nonneg _) (norm_nonneg B))
  have hDb (x : Torus2) : ‖(B.1.2 x).flip (f.1.1 x)‖ ≤ ‖B‖ * ‖f‖ := by
    refine ((B.1.2 x).flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul (norm_torusC1_deriv_le B x) (norm_torusC1_value_le f x)
      (norm_nonneg _) (norm_nonneg B)
  change max ‖g.1.1‖ ‖g.1.2‖ ≤ _
  apply max_le
  · apply (ContinuousMap.norm_le _ hZ).mpr
    intro x
    rw [torusC1CoefficientProduct_fst]
    exact (hMul x).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg B) (by norm_num)) (norm_nonneg f))
  · apply (ContinuousMap.norm_le _ hZ).mpr
    intro x
    rw [torusC1CoefficientProduct_snd]
    refine (norm_add_le _ _).trans ((add_le_add (hD x) (hDb x)).trans_eq ?_)
    ring

/-- Multiplication by a periodic \(C^1\) coefficient is a bounded bilinear map in the graph
norm. Its derivative is the ordinary product derivative. -/
noncomputable def torusC1CoefficientCLM :
    torusC1Submodule (E →L[ℝ] E) →L[ℝ] torusC1Submodule E →L[ℝ] torusC1Submodule E := by
  let L : torusC1Submodule (E →L[ℝ] E) →ₗ[ℝ] torusC1Submodule E →ₗ[ℝ] torusC1Submodule E :=
    LinearMap.mk₂ ℝ (torusC1CoefficientProduct (E := E))
    (by
      intro B D f
      apply Subtype.ext
      apply Prod.ext
      · ext x
        simp only [Submodule.coe_add, Prod.fst_add, ContinuousMap.add_apply,
          torusC1CoefficientProduct_fst, add_apply]
      · ext x v
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, torusC1CoefficientProduct_snd,
          ContinuousMap.add_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
        abel)
    (by
      intro r B f
      apply Subtype.ext
      apply Prod.ext
      · ext x
        simp only [Submodule.coe_smul, Prod.smul_fst, ContinuousMap.smul_apply,
          torusC1CoefficientProduct_fst, smul_apply]
      · ext x v
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, torusC1CoefficientProduct_snd,
          ContinuousMap.smul_apply, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.flip_smul, smul_apply, smul_add])
    (by
      intro B f g
      apply Subtype.ext
      apply Prod.ext
      · ext x
        simp only [Submodule.coe_add, Prod.fst_add, ContinuousMap.add_apply,
          torusC1CoefficientProduct_fst, map_add]
      · ext x v
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, torusC1CoefficientProduct_snd,
          ContinuousMap.add_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, map_add]
        abel)
    (by
      intro r B f
      apply Subtype.ext
      apply Prod.ext
      · ext x
        simp only [Submodule.coe_smul, Prod.smul_fst, ContinuousMap.smul_apply,
          torusC1CoefficientProduct_fst, map_smul]
      · ext x v
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, torusC1CoefficientProduct_snd,
          ContinuousMap.smul_apply, ContinuousLinearMap.comp_smul, map_smul, smul_add])
  refine LinearMap.mkContinuous₂ (E := torusC1Submodule (E →L[ℝ] E))
    (F := torusC1Submodule E) (G := torusC1Submodule E) (σ₁₃ := RingHom.id ℝ)
    (σ₂₃ := RingHom.id ℝ) L 2 fun B f => ?_
  exact norm_torusC1CoefficientProduct_le B f

theorem torusC1CoefficientCLM_apply
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) (x : Torus2) :
    (torusC1CoefficientCLM B f).1.1 x = B.1.1 x (f.1.1 x) := by
  unfold torusC1CoefficientCLM
  exact torusC1CoefficientProduct_fst B f x

theorem norm_torusC1CoefficientCLM_apply_le
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) :
    ‖torusC1CoefficientCLM B f‖ ≤ 2 * ‖B‖ * ‖f‖ := by
  unfold torusC1CoefficientCLM
  exact norm_torusC1CoefficientProduct_le B f

end Coefficients

/-- A jointly \(C^1\) lifted field is continuous in the spatial graph norm on the
closed time slab. The derivative in this graph is the spatial derivative. -/
noncomputable def torusC1SlabOfContDiffOn {a b : ℝ} (hab : a < b)
    {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) :
    C(Icc a b, torusC1Submodule E) := by
  have hValue : Continuous (fun q : Icc a b × Torus2 => f q.1 q.2) :=
    continuous_torusLift_slab (f := f) hf.continuousOn
  let v := (⟨_, hValue⟩ : C(Icc a b × Torus2, E)).curry
  let D (t : Icc a b) (x : Torus2) : HeatDirection →L[ℝ] E :=
    ∑ j : Fin 2, (ContinuousLinearMap.proj j).smulRight (torusPartial j (f t) x)
  have hPartial (j : Fin 2) :
      Continuous (fun q : Icc a b × Torus2 => torusPartial j (f q.1) q.2) := by
    apply continuous_torusLift_slab (f := fun t x => torusPartial j (f t) x)
    have hh : ContDiffOn ℝ (0 + 1) (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
        (Icc a b ×ˢ univ) := by simpa only [zero_add] using hf
    exact (contDiffOn_torusPartial_lift hab hh j).continuousOn
  have hD : Continuous (fun q : Icc a b × Torus2 => D q.1 q.2) := by
    unfold D
    exact continuous_finsetSum _ fun j _ =>
      ((ContinuousLinearMap.smulRightL ℝ HeatDirection E)
        (ContinuousLinearMap.proj j)).continuous.comp (hPartial j)
  let d := (⟨_, hD⟩ : C(Icc a b × Torus2, HeatDirection →L[ℝ] E)).curry
  have hGraph (t : Icc a b) : (v t, d t) ∈ torusC1Submodule E := by
    intro x
    have hs := contDiff_torusLift_slice hf t.property
    have hd := hs.differentiable (by simp) x
    change HasFDerivAt (f t ∘ torusProj) (D t (torusProj x)) x
    apply hd.hasFDerivAt.congr_fderiv
    ext z
    simp only [D, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      torusPartial_torusProj hd, ← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  exact ⟨fun t => ⟨(v t, d t), hGraph t⟩,
    (v.continuous.prodMk d.continuous).subtype_mk hGraph⟩

theorem torusC1SlabOfContDiffOn_apply {a b : ℝ} (hab : a < b) {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => f q.1 (torusProj q.2))
      (Icc a b ×ˢ univ)) (t : Icc a b) (x : Torus2) :
    (torusC1SlabOfContDiffOn hab hf t).1.1 x = f t x := by
  unfold torusC1SlabOfContDiffOn
  rfl

section SlabVolterra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private noncomputable def slabOperatorApply {a b : ℝ}
    (P : C(Icc a b, V →L[ℝ] V)) : C(Icc a b, V) →L[ℝ] C(Icc a b, V) := by
  let W (u : C(Icc a b, V)) : C(Icc a b, V) :=
    ⟨fun t => P t (u t), P.continuous.clm_apply u.continuous⟩
  let L : C(Icc a b, V) →ₗ[ℝ] C(Icc a b, V) :=
    { toFun := W
      map_add' := by
        intro u v
        ext t
        change P t ((u + v) t) = P t (u t) + P t (v t)
        simp only [ContinuousMap.add_apply, map_add]
      map_smul' := by
        intro r u
        ext t
        change P t ((r • u : C(Icc a b, V)) t) = r • P t (u t)
        simp only [ContinuousMap.smul_apply, map_smul] }
  refine L.mkContinuous ‖P‖ fun u => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg P) (norm_nonneg u))).mpr
  intro t
  change ‖P t (u t)‖ ≤ _
  exact ((P t).le_opNorm _).trans
    (mul_le_mul (P.norm_coe_le_norm t) (u.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg P))

omit [CompleteSpace V] in
private theorem slabOperatorApply_apply {a b : ℝ}
    (P : C(Icc a b, V →L[ℝ] V)) (u : C(Icc a b, V)) (t : Icc a b) :
    slabOperatorApply P u t = P t (u t) := by unfold slabOperatorApply; rfl

private theorem norm_sum_comp_slab_le {ι : Type*} [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q P : ι → W →L[ℝ] W) {ε : ℝ} {M : ι → ℝ}
    (hε : 0 ≤ ε) (hQ : ∀ i, ‖Q i‖ ≤ ε) (hP : ∀ i, ‖P i‖ ≤ M i) :
    ‖∑ i, (Q i).comp (P i)‖ ≤ ε * ∑ i, M i := by
  have hqi (i : ι) : ‖(Q i).comp (P i)‖ ≤ ε * M i :=
    ((Q i).opNorm_comp_le _).trans (mul_le_mul (hQ i) (hP i) (norm_nonneg (P i)) hε)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hqi i)

omit [CompleteSpace V] in
private theorem weightedVolterra_remove_weight
    (K : ℝ → V →L[ℝ] V) {rate a t : ℝ} {f g : ℝ → V}
    (hfg : ∀ s ∈ uIcc a t, g s = Real.exp (rate * (s - a)) • f s) :
    Real.exp (rate * (t - a)) • weightedHeatVolterraIntegral K rate a f t =
      weightedHeatVolterraIntegral K 0 a g t := by
  simp only [weightedHeatVolterraIntegral, ← intervalIntegral.integral_smul, zero_mul, neg_zero,
    Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [hfg s hs, map_smul, smul_smul, ← Real.exp_add]
  rw [show rate * (t - a) + -(rate * (t - s)) = rate * (s - a) by ring]

private theorem exists_closedSlabVolterraOperator {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ≤ b) (K : ι → ℝ → V →L[ℝ] V)
    (hK : ∀ i, Continuous (fun z : Ioi (0 : ℝ) × V => K i z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ i r, 0 < r → ‖K i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    (P : ι → C(Icc a b, V) →L[ℝ] C(Icc a b, V)) :
    ∃ rate : ℝ, 0 < rate ∧
      ∃ A : C(Icc a b, V) →L[ℝ] C(Icc a b, V), ‖A‖ ≤ (1 / 2 : ℝ) ∧
        ∀ (u : C(Icc a b, V)) (t : Icc a b),
          A u t = ∑ i, weightedHeatVolterraIntegral (K i) rate a
            (IccExtend hab (P i u)) t := by
  let N := ∑ i, ‖P i‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => norm_nonneg (P i)
  let ε := (1 / 2 : ℝ) / (1 + N)
  have hden : 0 < 1 + N := by linarith only [hN]
  have hε : 0 < ε := div_pos (by norm_num) hden
  have hSmall : ε * N ≤ 1 / 2 := by
    calc
      ε * N ≤ ε * (1 + N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.le
      _ = 1 / 2 := div_mul_cancel₀ _ hden.ne'
  obtain ⟨rate, hRate, hQ⟩ := exists_weightedHeatVolterraCLM (V := V) hC hε
  choose Q hQnorm hQeval using fun i => hQ (K := K i) (hK i) (hBound i) hab
  let A := ∑ i, (Q i).comp (P i)
  have hA : ‖A‖ ≤ (1 / 2 : ℝ) :=
    (norm_sum_comp_slab_le Q P hε.le hQnorm (fun _ => le_rfl)).trans hSmall
  refine ⟨rate, hRate, A, hA, fun u t => ?_⟩
  have eQ (i : ι) := hQeval i (P i u) t
  simp only [A, sum_apply, ContinuousMap.sum_apply, ContinuousLinearMap.comp_apply, eQ]

private theorem exists_closedSlabVolterra {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ≤ b) (K : ι → ℝ → V →L[ℝ] V)
    (hK : ∀ i, Continuous (fun z : Ioi (0 : ℝ) × V => K i z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ i r, 0 < r → ‖K i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    (P : ι → C(Icc a b, V →L[ℝ] V)) (F : C(Icc a b, V)) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ u : C(Icc a b, V),
      ∀ t : Icc a b, ‖u t‖ ≤ Real.exp (rate * ((t : ℝ) - a)) * (2 * ‖F‖) ∧
        u t = F t + ∑ i, weightedHeatVolterraIntegral (K i) 0 a
          (IccExtend hab (slabOperatorApply (P i) u)) t := by
  obtain ⟨rate, hRate, A, hA, eA⟩ := exists_closedSlabVolterraOperator hab K hK hC hBound
    (fun i => slabOperatorApply (P i))
  have ht : Continuous (fun t : Icc a b => (t : ℝ) - a) :=
    continuous_subtype_val.sub continuous_const
  have hNeg : Continuous (fun t : Icc a b => Real.exp (-(rate * ((t : ℝ) - a)))) := by
    simpa only [Function.comp_def, Pi.neg_def, Pi.mul_def] using
      Real.continuous_exp.comp (((continuous_const (y := rate)).mul ht).neg)
  let F₀ : C(Icc a b, V) := ⟨fun t => Real.exp (-(rate * ((t : ℝ) - a))) • F t,
    hNeg.smul F.continuous⟩
  let Φ (w : C(Icc a b, V)) := F₀ + A w
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hd : Φ u - Φ v = A (u - v) := by dsimp [Φ]; rw [map_sub]; abel
    rw [hd]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  let w := hΦ.fixedPoint Φ
  have hfix : Φ w = w := hΦ.fixedPoint_isFixedPt
  have hF₀ : ‖F₀‖ ≤ ‖F‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg F)).mpr
    intro t
    change ‖Real.exp (-(rate * ((t : ℝ) - a))) • F t‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hw : Real.exp (-(rate * ((t : ℝ) - a))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hRate.le (sub_nonneg.mpr t.property.1)))
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (F.norm_coe_le_norm t)
  have hSize : ‖w‖ ≤ 2 * ‖F‖ := by
    have h := calc
      ‖w‖ = ‖F₀ + A w‖ := congrArg norm hfix.symm
      _ ≤ ‖F₀‖ + ‖A w‖ := norm_add_le _ _
      _ ≤ ‖F‖ + (1 / 2 : ℝ) * ‖w‖ :=
        add_le_add hF₀ ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w)))
    linarith only [h]
  have hwEq (t : Icc a b) : w t = F₀ t + ∑ i, weightedHeatVolterraIntegral (K i) rate a
      (IccExtend hab (slabOperatorApply (P i) w)) t := by
    have h : w t = (Φ w) t := congrArg (fun v : C(Icc a b, V) => v t) hfix.symm
    change w t = F₀ t + A w t at h
    rwa [eA] at h
  have hPos : Continuous (fun t : Icc a b => Real.exp (rate * ((t : ℝ) - a))) :=
    Real.continuous_exp.comp ((continuous_const (y := rate)).mul ht)
  let u : C(Icc a b, V) :=
    ⟨fun t => Real.exp (rate * ((t : ℝ) - a)) • w t, hPos.smul w.continuous⟩
  have hu (t : Icc a b) : u t = Real.exp (rate * ((t : ℝ) - a)) • w t := rfl
  refine ⟨rate, hRate, u, fun t => ⟨?_, ?_⟩⟩
  · rw [hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((w.norm_coe_le_norm t).trans hSize) (Real.exp_pos _).le
  · have hScale (i : ι) :
        Real.exp (rate * ((t : ℝ) - a)) • weightedHeatVolterraIntegral (K i) rate a
            (IccExtend hab (slabOperatorApply (P i) w)) t =
          weightedHeatVolterraIntegral (K i) 0 a
            (IccExtend hab (slabOperatorApply (P i) u)) t := by
      apply weightedVolterra_remove_weight
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
      simp only [slabOperatorApply_apply, hu, map_smul]
    rw [hu, hwEq, smul_add, Finset.smul_sum]
    simp_rw [hScale]
    change Real.exp (rate * ((t : ℝ) - a)) •
        (Real.exp (-(rate * ((t : ℝ) - a))) • F t) + _ = _
    simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

end SlabVolterra

section Projection

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private theorem intervalIntegrable_unweightedVolterra
    {K : ℝ → V →L[ℝ] V}
    (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ r, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    {a t M : ℝ} (hat : a ≤ t) (hM : 0 ≤ M)
    {f : ℝ → V} (hf : Continuous f) (hfBound : ∀ s ∈ Ioo a t, ‖f s‖ ≤ M) :
    IntervalIntegrable (fun s => K (t - s) (f s)) volume a t := by
  obtain ⟨rate, _, hI⟩ :=
    exists_rate_weightedHeatVolterraIntegral_le (V := V) hC (ε := 1) zero_lt_one
  have h := (hI hK hBound hat hM hf hfBound).1
  have hShift : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have hExp : Continuous (fun s : ℝ => Real.exp (rate * (t - s))) :=
    Real.continuous_exp.comp ((continuous_const (y := rate)).mul hShift)
  simpa only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] using
    h.continuousOn_smul hExp.continuousOn

private theorem map_unweightedVolterra (P : V →L[ℝ] W) {K : ℝ → V →L[ℝ] V}
    {L : ℝ → W →L[ℝ] W}
    (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ r, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    (hComm : ∀ r : ℝ, 0 < r → ∀ v : V, P (K r v) = L r (P v))
    {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, V)) (t : Icc a b) :
    P (weightedHeatVolterraIntegral K 0 a (IccExtend hab f) t) =
      weightedHeatVolterraIntegral L 0 a (fun s => P (IccExtend hab f s)) t := by
  have hI := intervalIntegrable_unweightedVolterra hK hC hBound t.property.1
    (norm_nonneg f) f.continuous.Icc_extend' (fun s _ =>
      f.norm_coe_le_norm (projIcc a b hab s))
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← P.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  exact hComm ((t : ℝ) - s) (sub_pos.mpr hs.2) _

end Projection

/-- The continuous value of a path in the spatial \(C^1\) graph. -/
noncomputable def torusC1SlabValue {a b : ℝ} (u : C(Icc a b, torusC1Submodule E)) :
    C(Icc a b, C(Torus2, E)) :=
  ⟨fun t => torusC1ValueCLM (u t), torusC1ValueCLM.continuous.comp u.continuous⟩

theorem torusC1SlabValue_apply {a b : ℝ} (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1SlabValue u t = (u t).1.1 := by
  unfold torusC1SlabValue
  exact torusC1ValueCLM_apply _

/-- Forget the spatial derivative of a coefficient path, in the representation
used by the continuous mild equation. -/
noncomputable def torusC1SlabCoefficientValue {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    C(Icc a b × Torus2, E →L[ℝ] E) := by
  have h : Continuous (fun q : C(Torus2, E →L[ℝ] E) × Torus2 => q.1 q.2) := continuous_eval
  refine ⟨fun p => (torusC1SlabValue B p.1) p.2, ?_⟩
  exact h.comp (((torusC1SlabValue B).continuous.comp continuous_fst).prodMk continuous_snd)

theorem torusC1SlabCoefficientValue_apply {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (t : Icc a b) (x : Torus2) :
    torusC1SlabCoefficientValue B (t, x) = (B t).1.1 x := by
  unfold torusC1SlabCoefficientValue
  change (torusC1SlabValue B t) x = _
  rw [torusC1SlabValue_apply]

section C1Evolution

variable [CompleteSpace E]

private noncomputable def graphHeatKernel (i : Option (Fin 2)) (r : ℝ) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  i.elim (flatHeatEvolutionOnTorusC1 (Real.toNNReal r))
    (fun j => flatHeatEvolutionPartialOnTorusC1 j r)

private noncomputable def valueHeatKernel (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem graphHeatKernel_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × torusC1Submodule E => graphHeatKernel i z.1 z.2) := by
  cases i with
  | none =>
      have ht : Continuous (fun z : Ioi (0 : ℝ) × torusC1Submodule E =>
          Real.toNNReal (z.1 : ℝ)) :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
      simpa only [graphHeatKernel, Option.elim_none, Function.comp_def] using
        (continuous_flatHeatEvolutionOnTorusC1_apply (E := E)).comp (ht.prodMk continuous_snd)
  | some j =>
      simpa only [graphHeatKernel, Option.elim_some] using
        (continuous_flatHeatEvolutionPartialOnTorusC1_apply (E := E) j)

private theorem exists_graphHeatKernel_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option (Fin 2)) r, 0 < r →
      ‖graphHeatKernel (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
  choose κ hκ hDeriv using exists_norm_flatHeatEvolutionPartialOnTorusC1_le (E := E)
  let C := 1 + ∑ j : Fin 2, κ j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hκ j)
  have hκC (j : Fin 2) : κ j ≤ C :=
    (Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, zero_le_one.trans hC, fun i r hr => ?_⟩
  have hp := Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))
  cases i with
  | none =>
      refine (norm_flatHeatEvolutionOnTorusC1_le_one (E := E) _).trans ?_
      simpa only [one_mul] using mul_le_mul hC (le_add_of_nonneg_right hp)
        zero_le_one (zero_le_one.trans hC)
  | some j =>
      exact (hDeriv j r hr).trans
        (mul_le_mul (hκC j) (le_add_of_nonneg_left zero_le_one) hp (zero_le_one.trans hC))

private theorem graphHeatKernel_value (i : Option (Fin 2)) {r : ℝ} (hr : 0 < r)
    (f : torusC1Submodule E) :
    torusC1ValueCLM (graphHeatKernel i r f) = valueHeatKernel i r (torusC1ValueCLM f) := by
  simp only [torusC1ValueCLM_apply]
  cases i with
  | none => exact congrArg Prod.fst (flatHeatEvolutionOnTorusC1_apply _ f)
  | some j => exact congrArg Prod.fst (flatHeatEvolutionPartialOnTorusC1_apply j hr f)

private noncomputable def graphCoefficientPath {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    C(Icc a b, torusC1Submodule E →L[ℝ] torusC1Submodule E) :=
  ⟨fun t => torusC1CoefficientCLM (B t),
    (torusC1CoefficientCLM (E := E)).continuous.comp B.continuous⟩

private noncomputable def graphFreePath (a b : ℝ) (f : torusC1Submodule E) :
    C(Icc a b, torusC1Submodule E) := by
  have ht : Continuous (fun t : Icc a b => Real.toNNReal ((t : ℝ) - a)) :=
    continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)
  have hConst : Continuous (fun _ : Icc a b => f) := continuous_const
  refine ⟨fun t => flatHeatEvolutionOnTorusC1 (Real.toNNReal ((t : ℝ) - a)) f, ?_⟩
  simpa only [Function.comp_def] using
    (continuous_flatHeatEvolutionOnTorusC1_apply (E := E)).comp (ht.prodMk hConst)

private theorem graphFreePath_apply {a b : ℝ} (f : torusC1Submodule E) (t : Icc a b) :
    graphFreePath a b f t = flatHeatEvolutionOnTorusC1 (Real.toNNReal ((t : ℝ) - a)) f := rfl

private theorem norm_apply_le_of_opNorm_le_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : V →L[ℝ] V) (hK : ‖K‖ ≤ 1) (f : V) :
    ‖K f‖ ≤ ‖f‖ :=
  (K.le_opNorm f).trans ((mul_le_mul_of_nonneg_right hK (norm_nonneg f)).trans_eq (one_mul _))

private theorem norm_graphFreePath_le (a b : ℝ) (f : torusC1Submodule E) :
    ‖graphFreePath a b f‖ ≤ ‖f‖ := by
  have hx (t : Icc a b) : ‖graphFreePath a b f t‖ ≤ ‖f‖ := by
    rw [graphFreePath_apply]
    let τ := Real.toNNReal ((t : ℝ) - a)
    exact norm_apply_le_of_opNorm_le_one (V := torusC1Submodule E)
      (flatHeatEvolutionOnTorusC1 (E := E) τ) (norm_flatHeatEvolutionOnTorusC1_le_one (E := E) τ) f
  exact (ContinuousMap.norm_le (graphFreePath a b f) (norm_nonneg f)).mpr hx

private noncomputable def graphSlabMildRhs {a b : ℝ} (hab : a ≤ b)
    (coef : Option (Fin 2) → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1Submodule E :=
  graphFreePath a b f t + ∑ i, weightedHeatVolterraIntegral (graphHeatKernel i) 0 a
    (IccExtend hab (slabOperatorApply (graphCoefficientPath (coef i)) u)) t

private theorem exists_graphSlabMild {a b : ℝ} (hab : a ≤ b)
    (coef : Option (Fin 2) → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ u : C(Icc a b, torusC1Submodule E),
      ∀ t : Icc a b, ‖u t‖ ≤ Real.exp (rate * ((t : ℝ) - a)) * (2 * ‖graphFreePath a b f‖) ∧
        u t = graphSlabMildRhs hab coef f u t := by
  obtain ⟨C, hC, hBound⟩ := exists_graphHeatKernel_bound (E := E)
  have h := exists_closedSlabVolterra
    (V := torusC1Submodule E) (ι := Option (Fin 2)) hab (graphHeatKernel (E := E))
    (graphHeatKernel_continuous (E := E)) hC hBound
    (fun i => graphCoefficientPath (coef i)) (graphFreePath a b f)
  exact h

private theorem graphSlabMild_initial {a b : ℝ} (hab : a ≤ b)
    (coef : Option (Fin 2) → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E))
    (hu : ∀ t : Icc a b, u t = graphSlabMildRhs hab coef f u t) :
    u ⟨a, le_rfl, hab⟩ = f := by
  rw [hu]
  apply Subtype.ext
  simp [graphSlabMildRhs, graphFreePath_apply, flatHeatEvolutionOnTorusC1_apply]

omit [CompleteSpace E] in
private theorem graphSlabCoefficient_project {a b : ℝ} (hab : a ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, torusC1Submodule E)) :
    (fun s => torusC1ValueCLM
        (IccExtend hab (slabOperatorApply (graphCoefficientPath B) u) s)) =
      IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B)
        (torusC1SlabValue u)) := by
  funext s
  simp only [IccExtend, Function.comp_apply, slabOperatorApply_apply, torusC1ValueCLM_apply]
  ext x
  simp only [graphCoefficientPath, ContinuousMap.coe_mk, torusC1CoefficientCLM_apply,
    heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply, torusC1SlabValue_apply]

private theorem graphVolterra_value (i : Option (Fin 2)) {a b : ℝ} (hab : a ≤ b)
    (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1ValueCLM (weightedHeatVolterraIntegral (graphHeatKernel i) 0 a
        (IccExtend hab v) t) =
      weightedHeatVolterraIntegral (valueHeatKernel i) 0 a
        (fun s => torusC1ValueCLM (IccExtend hab v s)) t := by
  obtain ⟨C, hC, hBound⟩ := exists_graphHeatKernel_bound (E := E)
  exact map_unweightedVolterra (V := torusC1Submodule E) (W := C(Torus2, E))
    (torusC1ValueCLM (E := E)) (K := graphHeatKernel (E := E) i)
      (L := valueHeatKernel (E := E) i) (graphHeatKernel_continuous (E := E) i)
    hC (hBound i) (fun r hr => graphHeatKernel_value (E := E) i hr) hab v t

private theorem graphSlabVolterra_project (i : Option (Fin 2)) {a b : ℝ} (hab : a ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1ValueCLM (weightedHeatVolterraIntegral (graphHeatKernel i) 0 a
        (IccExtend hab (slabOperatorApply (graphCoefficientPath B) u)) t) =
      weightedHeatVolterraIntegral (valueHeatKernel i) 0 a
        (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B)
          (torusC1SlabValue u))) t := by
  have h := graphVolterra_value (E := E) i hab
    (slabOperatorApply (graphCoefficientPath B) u) t
  have hPath := graphSlabCoefficient_project (E := E) hab B u
  exact h.trans (congrArg
    (fun g : ℝ → C(Torus2, E) =>
      weightedHeatVolterraIntegral (valueHeatKernel (E := E) i) 0 a g t) hPath)

private theorem graphSlabMild_project {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (f : torusC1Submodule E)
    (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b)
    (hu : u t = graphSlabMildRhs hab (fun i => i.elim c B) f u t) :
    torusC1SlabValue u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
      0 f.1.1 (torusC1SlabValue u) t := by
  have hNone : valueHeatKernel (E := E) none =
      (fun r => flatHeatEvolution (Real.toNNReal r)) := rfl
  have hSome (j : Fin 2) : valueHeatKernel (E := E) (some j) = flatHeatEvolutionPartial j := rfl
  have h := congrArg (torusC1ValueCLM (E := E)) hu
  simp only [graphSlabMildRhs, map_add, map_sum, graphSlabVolterra_project,
    Fintype.sum_option, Option.elim_none, Option.elim_some] at h
  simpa only [torusC1SlabValue_apply, torusC1ValueCLM_apply, graphFreePath_apply,
    flatHeatEvolutionOnTorusC1_apply, weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero,
    one_smul, add_assoc, hNone, hSome] using h

/-- A \(C^1\) datum and continuous paths of \(C^1\) coefficients give a mild path
continuous in the spatial \(C^1\) norm, including at both time endpoints.
Its projection is the unweighted divergence-form equation on continuous values. -/
theorem exists_torusC1_heatSlabMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (f : torusC1Submodule E) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ u : C(Icc a b, torusC1Submodule E),
      u ⟨a, le_rfl, hab⟩ = f ∧ ∀ t : Icc a b,
        ‖u t‖ ≤ Real.exp (rate * ((t : ℝ) - a)) * (2 * ‖f‖) ∧
        torusC1SlabValue u t = weightedHeatSlabRhs hab
          (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
          0 f.1.1 (torusC1SlabValue u) t := by
  let coef : Option (Fin 2) → C(Icc a b, torusC1Submodule (E →L[ℝ] E)) :=
    fun i => i.elim c B
  obtain ⟨rate, hRate, u, hu⟩ := exists_graphSlabMild hab coef f
  have hf := norm_graphFreePath_le a b f
  refine ⟨rate, hRate, u, graphSlabMild_initial hab coef f u (fun t => (hu t).2), ?_⟩
  intro t
  refine ⟨(hu t).1.trans ?_, graphSlabMild_project hab B c f u t (hu t).2⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf zero_le_two)
    (Real.exp_pos _).le

end C1Evolution

section ValueUniqueness

variable [CompleteSpace E]

private theorem valueHeatKernel_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => valueHeatKernel i z.1 z.2) := by
  cases i with
  | none =>
      have ht : Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) =>
          Real.toNNReal (z.1 : ℝ)) :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
      simpa only [valueHeatKernel, Option.elim_none, Function.comp_def] using
        (continuous_flatHeatEvolution_apply (E := E)).comp (ht.prodMk continuous_snd)
  | some j =>
      simpa only [valueHeatKernel, Option.elim_some] using
        (continuous_flatHeatEvolutionPartial_apply (E := E) j)

private theorem exists_valueHeatKernel_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option (Fin 2)) r, 0 < r →
      ‖valueHeatKernel (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
  choose κ hκ hDeriv using exists_norm_flatHeatEvolutionPartial_le (E := E)
  let C := 1 + ∑ j : Fin 2, κ j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hκ j)
  have hκC (j : Fin 2) : κ j ≤ C :=
    (Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, zero_le_one.trans hC, fun i r hr => ?_⟩
  have hp := Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))
  cases i with
  | none =>
      refine (norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)).trans ?_
      simpa only [one_mul] using mul_le_mul hC (le_add_of_nonneg_right hp)
        zero_le_one (zero_le_one.trans hC)
  | some j =>
      exact (hDeriv j r hr).trans
        (mul_le_mul (hκC j) (le_add_of_nonneg_left zero_le_one) hp (zero_le_one.trans hC))

private theorem valueHeatKernel_none :
    valueHeatKernel (E := E) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem valueHeatKernel_some (j : Fin 2) :
    valueHeatKernel (E := E) (some j) = flatHeatEvolutionPartial j := rfl

private theorem exists_valueSlabVolterraOperator {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ rate : ℝ, 0 < rate ∧
      ∃ A : C(Icc a b, C(Torus2, E)) →L[ℝ] C(Icc a b, C(Torus2, E)), ‖A‖ ≤ (1 / 2 : ℝ) ∧
        ∀ (u : C(Icc a b, C(Torus2, E))) (t : Icc a b),
          A u t = weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
            rate a (IccExtend hab (heatSlabCoefficientCLM c u)) t +
            ∑ j : Fin 2, weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) rate a
              (IccExtend hab (heatSlabCoefficientCLM (B j) u)) t := by
  obtain ⟨C, hC, hBound⟩ := exists_valueHeatKernel_bound (E := E)
  let P (i : Option (Fin 2)) := heatSlabCoefficientCLM (i.elim c B)
  obtain ⟨rate, hRate, A, hA, hEval⟩ := exists_closedSlabVolterraOperator
    (V := C(Torus2, E)) (ι := Option (Fin 2)) hab (valueHeatKernel (E := E))
    (valueHeatKernel_continuous (E := E)) hC hBound P
  refine ⟨rate, hRate, A, hA, fun u t => ?_⟩
  simpa only [Fintype.sum_option, valueHeatKernel_none, valueHeatKernel_some, P,
    Option.elim_none, Option.elim_some] using hEval u t

private noncomputable def weightHeatSlabPath {a b : ℝ} (rate : ℝ)
    (u : C(Icc a b, C(Torus2, E))) : C(Icc a b, C(Torus2, E)) := by
  have ht : Continuous (fun t : Icc a b => (t : ℝ) - a) :=
    continuous_subtype_val.sub continuous_const
  have h : Continuous (fun t : Icc a b => Real.exp (-(rate * ((t : ℝ) - a)))) := by
    simpa only [Function.comp_def, Pi.neg_def, Pi.mul_def] using
      Real.continuous_exp.comp (((continuous_const (y := rate)).mul ht).neg)
  exact ⟨fun t => Real.exp (-(rate * ((t : ℝ) - a))) • u t, h.smul u.continuous⟩

omit [CompleteSpace E] in
private theorem weightHeatSlabPath_apply {a b : ℝ} (rate : ℝ)
    (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    weightHeatSlabPath rate u t = Real.exp (-(rate * ((t : ℝ) - a))) • u t := rfl

omit [CompleteSpace E] in
private theorem weightHeatSlabPath_injective {a b : ℝ} (rate : ℝ) :
    Function.Injective (weightHeatSlabPath (E := E) (a := a) (b := b) rate) := by
  intro u v heq
  apply ContinuousMap.ext
  intro t
  have h := congrArg (fun w : C(Icc a b, C(Torus2, E)) =>
    Real.exp (rate * ((t : ℝ) - a)) • w t) heq
  simpa only [weightHeatSlabPath_apply, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul] using h

omit [CompleteSpace E] in
private theorem weightHeatSlabPath_volterra {a b : ℝ} (hab : a ≤ b)
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) (rate : ℝ)
    (B : C(Icc a b × Torus2, E →L[ℝ] E)) (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    Real.exp (-(rate * ((t : ℝ) - a))) •
      weightedHeatVolterraIntegral K 0 a (IccExtend hab (heatSlabCoefficientCLM B u)) t =
    weightedHeatVolterraIntegral K rate a
      (IccExtend hab (heatSlabCoefficientCLM B (weightHeatSlabPath rate u))) t := by
  have h := weightedVolterra_remove_weight K
    (rate := rate) (a := a) (t := (t : ℝ))
    (f := IccExtend hab (heatSlabCoefficientCLM B (weightHeatSlabPath rate u)))
    (g := IccExtend hab (heatSlabCoefficientCLM B u))
    (by
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
      ext x
      simp only [heatSlabCoefficientCLM_apply, weightHeatSlabPath_apply, ContinuousMap.smul_apply,
        map_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul])
  have hh := congrArg (fun v : C(Torus2, E) => Real.exp (-(rate * ((t : ℝ) - a))) • v) h.symm
  simpa only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] using hh

private theorem weightHeatSlabPath_mild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (rate : ℝ) (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) (t : Icc a b) :
    weightHeatSlabPath rate u t =
      weightedHeatSlabRhs hab B c rate f (weightHeatSlabPath rate u) t := by
  rw [weightHeatSlabPath_apply, hu t]
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, smul_add,
    Finset.smul_sum, weightHeatSlabPath_volterra]

private theorem eq_of_two_contractive_affine_paths {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] V) (hA : ‖A‖ ≤ (1 / 2 : ℝ))
    {f u v : V} (hu : u = f + A u) (hv : v = f + A v) : u = v := by
  have hsub : u - v = A (u - v) := calc
    _ = (f + A u) - (f + A v) := congrArg₂ (· - ·) hu hv
    _ = _ := by rw [map_sub]; abel
  have hn : ‖u - v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := calc
    _ = ‖A (u - v)‖ := congrArg norm hsub
    _ ≤ ‖A‖ * ‖u - v‖ := A.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg (u - v)]))

/-- The continuous divergence-form mild equation on a closed slab determines its path from the
datum and coefficients. The exponential weighting applies to any continuous mild path. -/
theorem heatSlabMild_unique {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (f : C(Torus2, E)) {u v : C(Icc a b, C(Torus2, E))}
    (hu : ∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t)
    (hv : ∀ t, v t = weightedHeatSlabRhs hab B c 0 f v t) :
    u = v := by
  obtain ⟨rate, _, A, hA, eA⟩ := exists_valueSlabVolterraOperator hab B c
  have ht : Continuous (fun t : Icc a b => Real.toNNReal ((t : ℝ) - a)) :=
    continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)
  let F : C(Icc a b, C(Torus2, E)) :=
    ⟨fun t => flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f,
      continuous_flatHeatEvolution_apply.comp (ht.prodMk (continuous_const (y := f)))⟩
  have hEq (w : C(Icc a b, C(Torus2, E)))
      (hw : ∀ t, w t = weightedHeatSlabRhs hab B c 0 f w t) :
      weightHeatSlabPath rate w = weightHeatSlabPath rate F + A (weightHeatSlabPath rate w) := by
    apply ContinuousMap.ext
    intro t
    rw [weightHeatSlabPath_mild hab B c rate f w hw t, ContinuousMap.add_apply,
      weightHeatSlabPath_apply, eA]
    simp only [weightedHeatSlabRhs, add_assoc]
    rfl
  exact weightHeatSlabPath_injective rate (eq_of_two_contractive_affine_paths A hA
    (hEq u hu) (hEq v hv))

/-- Any unweighted continuous mild solution with \(C^1\) datum and \(C^1\) coefficients
is the continuous-value projection of the \(C^1\) solution on the same slab. -/
theorem exists_torusC1_of_heatSlabMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (f : torusC1Submodule E)
    (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f.1.1 u t) :
    ∃ rate : ℝ, 0 < rate ∧ ∃ v : C(Icc a b, torusC1Submodule E),
      torusC1SlabValue v = u ∧ v ⟨a, le_rfl, hab⟩ = f ∧
        ∀ t : Icc a b, ‖v t‖ ≤ Real.exp (rate * ((t : ℝ) - a)) * (2 * ‖f‖) := by
  obtain ⟨rate, hRate, v, hInit, hv⟩ := exists_torusC1_heatSlabMild hab B c f
  refine ⟨rate, hRate, v, ?_, hInit, fun t => (hv t).1⟩
  exact heatSlabMild_unique hab
    (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
      f.1.1 (fun t => (hv t).2) hu

end ValueUniqueness

section Restart

variable [CompleteSpace E]

private theorem toNNReal_sub_add_sub {s m t : ℝ} (hsm : s ≤ m) (hmt : m ≤ t) :
    Real.toNNReal (t - m) + Real.toNNReal (m - s) = Real.toNNReal (t - s) := by
  rw [Real.toNNReal_add_toNNReal (sub_nonneg.mpr hmt) (sub_nonneg.mpr hsm),
    show t - m + (m - s) = t - s by ring]

private theorem flatHeatEvolution_apply_partial (s t : ℝ≥0) (ht : (0 : ℝ) < t)
    (j : Fin 2) (f : C(Torus2, E)) :
    flatHeatEvolution s (flatHeatEvolutionPartial j t f) =
      flatHeatEvolutionPartial j (↑(s + t) : ℝ) f := by
  by_cases hs : (0 : ℝ) < s
  · have hC1 : ContDiff ℝ 1 (flatHeatEvolution t f ∘ torusProj) := by
      rw [← flatHeatEvolutionC1_fst t ht f]
      exact contDiff_torusC1Value _
    have hD : flatHeatEvolutionPartial j t f =
        ⟨torusPartial j (flatHeatEvolution t f), continuous_torusPartial hC1 j⟩ := by
      ext x
      exact flatHeatEvolutionPartial_eq_torusPartial j ht f x
    have hst : (0 : ℝ) < (↑(s + t) : ℝ) := by
      rw [NNReal.coe_add]
      exact add_pos hs ht
    rw [hD, flatHeatEvolution_torusPartial_eq j hs _ hC1]
    ext x
    rw [flatHeatEvolutionPartial_eq_torusPartial j hs,
      flatHeatEvolutionPartial_eq_torusPartial j hst, flatHeatEvolution_add]
  · have hs₀ : s = 0 := by
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt hs) s.property
    simp only [hs₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, zero_add]

private theorem flatHeatEvolution_apply_valueHeatKernel (i : Option (Fin 2))
    {s m t : ℝ} (hsm : s < m) (hmt : m ≤ t) (f : C(Torus2, E)) :
    flatHeatEvolution (Real.toNNReal (t - m)) (valueHeatKernel i (m - s) f) =
      valueHeatKernel i (t - s) f := by
  have hDelays := toNNReal_sub_add_sub hsm.le hmt
  cases i with
  | none =>
      rw [valueHeatKernel_none, ← flatHeatEvolution_add, hDelays]
  | some j =>
      have hp : (0 : ℝ) < (Real.toNNReal (m - s) : ℝ) := by
        rw [Real.toNNReal_of_nonneg (sub_nonneg.mpr hsm.le)]
        exact sub_pos.mpr hsm
      have h := flatHeatEvolution_apply_partial (Real.toNNReal (t - m))
        (Real.toNNReal (m - s)) hp j f
      rw [hDelays, Real.toNNReal_of_nonneg (sub_nonneg.mpr (hsm.le.trans hmt)),
        Real.toNNReal_of_nonneg (sub_nonneg.mpr hsm.le)] at h
      exact h

private theorem intervalIntegrable_valueHeatKernel {a b : ℝ} (hab : a ≤ b)
    (i : Option (Fin 2)) (f : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    IntervalIntegrable (fun s => valueHeatKernel i ((t : ℝ) - s) (IccExtend hab f s))
      volume a t := by
  obtain ⟨C, hC, hBound⟩ := exists_valueHeatKernel_bound (E := E)
  exact intervalIntegrable_unweightedVolterra (valueHeatKernel_continuous i) hC (hBound i)
    t.property.1 (norm_nonneg f) f.continuous.Icc_extend'
    (fun s _ => f.norm_coe_le_norm (projIcc a b hab s))

private theorem valueHeatVolterra_restart {a b : ℝ} (hab : a ≤ b) (i : Option (Fin 2))
    (f : C(Icc a b, C(Torus2, E))) (m t : Icc a b) (hmt : m ≤ t) :
    weightedHeatVolterraIntegral (valueHeatKernel i) 0 a (IccExtend hab f) t =
      flatHeatEvolution (Real.toNNReal ((t : ℝ) - m))
        (weightedHeatVolterraIntegral (valueHeatKernel i) 0 a (IccExtend hab f) m) +
      weightedHeatVolterraIntegral (valueHeatKernel i) 0 m (IccExtend hab f) t := by
  have hma := m.property.1
  have hta := t.property.1
  have hmt' : (m : ℝ) ≤ (t : ℝ) := hmt
  have hFull := intervalIntegrable_valueHeatKernel hab i f t
  have hEarly := hFull.mono_set (c := a) (d := (m : ℝ)) (by
    rw [uIcc_of_le hma, uIcc_of_le hta]
    exact Icc_subset_Icc le_rfl hmt)
  have hLate := hFull.mono_set (c := (m : ℝ)) (d := (t : ℝ)) (by
    rw [uIcc_of_le hmt', uIcc_of_le hta]
    exact Icc_subset_Icc hma le_rfl)
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hEarly hLate,
    ← (flatHeatEvolution (E := E) (Real.toNNReal ((t : ℝ) - m))).intervalIntegral_comp_comm
      (intervalIntegrable_valueHeatKernel hab i f m)]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hma (fun s hs =>
    (flatHeatEvolution_apply_valueHeatKernel i hs.2 hmt (IccExtend hab f s)).symm)

private theorem heatSlabMild_restart_sum {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t)
    (m t : Icc a b) (hmt : m ≤ t) :
    u t = flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) (u m) +
      ∑ i : Option (Fin 2), weightedHeatVolterraIntegral (valueHeatKernel i) 0 m
        (IccExtend hab (heatSlabCoefficientCLM (i.elim c B) u)) t := by
  have hEval (s : Icc a b) :
      u s = flatHeatEvolution (Real.toNNReal ((s : ℝ) - a)) f +
        ∑ i : Option (Fin 2), weightedHeatVolterraIntegral (valueHeatKernel i) 0 a
          (IccExtend hab (heatSlabCoefficientCLM (i.elim c B) u)) s := by
    simpa only [weightedHeatSlabRhs, Fintype.sum_option, valueHeatKernel_none, valueHeatKernel_some,
      Option.elim_none, Option.elim_some, zero_mul, neg_zero, Real.exp_zero, one_smul, add_assoc]
      using hu s
  let P (i : Option (Fin 2)) := heatSlabCoefficientCLM (i.elim c B) u
  let H := flatHeatEvolution (E := E) (Real.toNNReal ((t : ℝ) - m))
  have hFree : flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f =
      H (flatHeatEvolution (Real.toNNReal ((m : ℝ) - a)) f) := by
    dsimp only [H]
    rw [← flatHeatEvolution_add, toNNReal_sub_add_sub m.property.1 hmt]
  have hSplit (i : Option (Fin 2)) :
      weightedHeatVolterraIntegral (valueHeatKernel i) 0 a (IccExtend hab (P i)) t =
        H (weightedHeatVolterraIntegral (valueHeatKernel i) 0 a (IccExtend hab (P i)) m) +
          weightedHeatVolterraIntegral (valueHeatKernel i) 0 m (IccExtend hab (P i)) t :=
    valueHeatVolterra_restart hab i (P i) m t hmt
  change u t = H (u m) + ∑ i, weightedHeatVolterraIntegral (valueHeatKernel i) 0 m
    (IccExtend hab (P i)) t
  rw [hEval t, hEval m, hFree, map_add, map_sum]
  change H _ + ∑ i, weightedHeatVolterraIntegral (valueHeatKernel i) 0 a
    (IccExtend hab (P i)) t = _
  simp only [hSplit, Finset.sum_add_distrib, add_assoc, P]

/-- Restart a continuous mild path at any time in the original slab. The two Volterra terms
only use the coefficient products from that time onward. -/
theorem heatSlabMild_restart {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t)
    (m t : Icc a b) (hmt : m ≤ t) :
    u t = flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) (u m) +
      weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        0 m (IccExtend hab (heatSlabCoefficientCLM c u)) t +
      ∑ j : Fin 2, weightedHeatVolterraIntegral (flatHeatEvolutionPartial j)
        0 m (IccExtend hab (heatSlabCoefficientCLM (B j) u)) t := by
  simpa only [Fintype.sum_option, valueHeatKernel_none, valueHeatKernel_some,
    Option.elim_none, Option.elim_some, add_assoc]
    using heatSlabMild_restart_sum hab B c f u hu m t hmt

private theorem norm_valueHeatVolterra_le {a b : ℝ} (hab : a ≤ b) (i : Option (Fin 2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ r, 0 < r →
      ‖valueHeatKernel (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    (g : C(Icc a b, C(Torus2, E))) (m t : Icc a b) (hmt : m ≤ t) :
    ‖weightedHeatVolterraIntegral (valueHeatKernel i) 0 m (IccExtend hab g) t‖ ≤
      (C * ‖g‖) * (((t : ℝ) - m) + 2 * Real.sqrt ((t : ℝ) - m)) := by
  let δ : ℝ := (t : ℝ) - m
  let h : ℝ → ℝ := fun r => 1 + r ^ (-(1 / 2 : ℝ))
  let M : ℝ := C * ‖g‖
  have hPow := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 δ := intervalIntegrable_const
  have hI : IntervalIntegrable (fun r => M * h r) volume 0 δ := (hOne.add hPow).const_mul M
  have hShift : IntervalIntegrable (fun s => M * h ((t : ℝ) - s)) volume m t := by
    simpa only [δ, sub_zero, sub_sub_cancel] using (hI.comp_sub_left (t : ℝ)).symm
  have hNorm : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc (m : ℝ) (t : ℝ) →
      ‖valueHeatKernel i ((t : ℝ) - s) (IccExtend hab g s)‖ ≤ M * h ((t : ℝ) - s) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (t : ℝ)] with s hs hmem
    have hs' : 0 < (t : ℝ) - s := sub_pos.mpr (lt_of_le_of_ne hmem.2 hs)
    let y := IccExtend hab g s
    have hy : ‖y‖ ≤ ‖g‖ := g.norm_coe_le_norm (projIcc a b hab s)
    calc
      ‖valueHeatKernel i ((t : ℝ) - s) y‖ ≤ ‖valueHeatKernel i ((t : ℝ) - s)‖ * ‖y‖ :=
        (valueHeatKernel i ((t : ℝ) - s)).le_opNorm y
      _ ≤ (C * h ((t : ℝ) - s)) * ‖g‖ :=
        mul_le_mul (hBound _ hs') hy (norm_nonneg y)
          (mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg hs'.le _)))
      _ = _ := mul_right_comm C _ _
  have hIntegral : (∫ r in 0..δ, h r) = δ + 2 * Real.sqrt δ := by
    have hHalf : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    have hPowInt : (∫ r in 0..δ, r ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt δ := by
      rw [integral_rpow (Or.inl (by norm_num)), hHalf, Real.zero_rpow (by norm_num),
        sub_zero, Real.sqrt_eq_rpow]
      ring
    rw [show (∫ r in 0..δ, h r) = (∫ r in 0..δ, (1 : ℝ) + r ^ (-(1 / 2 : ℝ))) by rfl,
      intervalIntegral.integral_add hOne hPow, intervalIntegral.integral_const, hPowInt,
      sub_zero, smul_eq_mul, mul_one]
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  refine (intervalIntegral.norm_integral_le_of_norm_le hmt hNorm hShift).trans_eq ?_
  rw [intervalIntegral.integral_comp_sub_left (fun r => M * h r), sub_self,
    intervalIntegral.integral_const_mul]
  exact congrArg (M * ·) hIntegral

/-- A single heat-kernel constant controls the Duhamel remainder on every slab,
with the dependence on the coefficient supremum norms explicit. -/
theorem exists_norm_heatSlabMild_restart_le_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (hab : a ≤ b)
      (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
      (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
      (∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) →
      ∀ (m t : Icc a b), m ≤ t →
        ‖u t - flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) (u m)‖ ≤
          (C * (‖c‖ + ∑ j, ‖B j‖)) * ‖u‖ * (((t : ℝ) - m) + 2 * Real.sqrt ((t : ℝ) - m)) := by
  obtain ⟨C, hC, hBound⟩ := exists_valueHeatKernel_bound (E := E)
  refine ⟨C, hC, ?_⟩
  intro a b hab B c f u hu m t hmt
  let A (i : Option (Fin 2)) := i.elim c B
  let N := ∑ i, ‖A i‖
  have hN : N = ‖c‖ + ∑ j, ‖B j‖ := by
    simp only [N, A, Fintype.sum_option, Option.elim_none, Option.elim_some]
  let P (i : Option (Fin 2)) := heatSlabCoefficientCLM (A i) u
  let K (i : Option (Fin 2)) := weightedHeatVolterraIntegral (valueHeatKernel i) 0 m
    (IccExtend hab (P i)) t
  let d := ((t : ℝ) - m) + 2 * Real.sqrt ((t : ℝ) - m)
  have hd : 0 ≤ d := add_nonneg (sub_nonneg.mpr hmt) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hEq : u t - flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) (u m) = ∑ i, K i := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact heatSlabMild_restart_sum hab B c f u hu m t hmt
  have hCoeff (i : Option (Fin 2)) : ‖P i‖ ≤ ‖A i‖ * ‖u‖ :=
    ((heatSlabCoefficientCLM (A i)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_heatSlabCoefficientCLM_le _) (norm_nonneg _))
  rw [hEq]
  calc
    ‖∑ i, K i‖ ≤ ∑ i, ‖K i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (C * (‖A i‖ * ‖u‖)) * d := Finset.sum_le_sum fun i _ =>
      (norm_valueHeatVolterra_le hab i hC (hBound i) (P i) m t hmt).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCoeff i) hC) hd)
    _ = (C * N) * ‖u‖ * d := by
      simp only [N, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [hN]

/-- The restarted Duhamel remainder for continuous data decays as the slab length
plus its square root. The constant depends on the torus heat kernel and the coefficient
supremum norms. -/
theorem exists_norm_heatSlabMild_restart_le {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
      (∀ t, u t = weightedHeatSlabRhs hab B c 0 f u t) →
      ∀ (m t : Icc a b), m ≤ t →
        ‖u t - flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) (u m)‖ ≤
          L * ‖u‖ * (((t : ℝ) - m) + 2 * Real.sqrt ((t : ℝ) - m)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_heatSlabMild_restart_le_uniform (E := E)
  exact ⟨C * (‖c‖ + ∑ j, ‖B j‖),
    mul_nonneg hC (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)),
    h hab B c⟩

end Restart

end YangMillsGlobal

end
