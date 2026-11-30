/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The differentiated mild heat equation on a closed slab

The first jet solves a divergence-form mild system whose coefficients come from the
spatial product rule. Smoothing this system on a restarted slab gives the second
spatial derivative at positive times.
-/

public section

open MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

/-- The value and spatial Fréchet derivative of a two-torus field. -/
abbrev TorusFirstJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × ((Fin 2 → ℝ) →L[ℝ] E)

private abbrev Direction := Fin 2 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Use the canonical spatial graph instance in generic continuous linear maps.
private noncomputable local instance differentiatedGraphNormedSpace :
    NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1Submodule (E := E)

private noncomputable def continuousMap_pairCLM {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    C(Torus2, V) × C(Torus2, W) →L[ℝ] C(Torus2, V × W) := by
  let L : C(Torus2, V) × C(Torus2, W) →ₗ[ℝ] C(Torus2, V × W) :=
    { toFun := fun q => q.1.prodMk q.2
      map_add' := by intro q r; ext x <;> rfl
      map_smul' := by intro a q; ext x <;> rfl }
  refine L.mkContinuous 1 fun q => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg q)).mpr fun x => ?_
  change max ‖q.1 x‖ ‖q.2 x‖ ≤ max ‖q.1‖ ‖q.2‖
  exact max_le_max (q.1.norm_coe_le_norm x) (q.2.norm_coe_le_norm x)

private theorem continuousMap_pairCLM_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : C(Torus2, V) × C(Torus2, W)) (x : Torus2) :
    continuousMap_pairCLM f x = (f.1 x, f.2 x) := rfl

/-- View a spatial graph as a continuous field of first jets. -/
noncomputable def torusC1JetCLM : torusC1Submodule E →L[ℝ] C(Torus2, TorusFirstJet E) :=
  continuousMap_pairCLM.comp (torusC1Submodule E).subtypeL

theorem torusC1JetCLM_apply (f : torusC1Submodule E) (x : Torus2) :
    torusC1JetCLM f x = (f.1.1 x, f.1.2 x) := by
  unfold torusC1JetCLM
  exact continuousMap_pairCLM_apply f.1 x

private noncomputable def applyJetCoefficient (A : TorusFirstJet (E →L[ℝ] E))
    (z : TorusFirstJet E) : TorusFirstJet E :=
  (A.1 z.1, A.1.comp z.2 + A.2.flip z.1)

private theorem norm_applyJetCoefficient_le (A : TorusFirstJet (E →L[ℝ] E))
    (z : TorusFirstJet E) : ‖applyJetCoefficient A z‖ ≤ 2 * ‖A‖ * ‖z‖ := by
  have hA₀ : ‖A.1‖ ≤ ‖A‖ := le_max_left ..
  have hA₁ : ‖A.2‖ ≤ ‖A‖ := le_max_right ..
  have hz₀ : ‖z.1‖ ≤ ‖z‖ := le_max_left ..
  have hz₁ : ‖z.2‖ ≤ ‖z‖ := le_max_right ..
  have h₀ : ‖A.1 z.1‖ ≤ ‖A‖ * ‖z‖ :=
    (A.1.le_opNorm z.1).trans (mul_le_mul hA₀ hz₀ (norm_nonneg _) (norm_nonneg _))
  have h₁ : ‖A.1.comp z.2‖ ≤ ‖A‖ * ‖z‖ :=
    (A.1.opNorm_comp_le z.2).trans (mul_le_mul hA₀ hz₁ (norm_nonneg _) (norm_nonneg _))
  have h₂ : ‖A.2.flip z.1‖ ≤ ‖A‖ * ‖z‖ := by
    refine (A.2.flip.le_opNorm z.1).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul hA₁ hz₀ (norm_nonneg _) (norm_nonneg _)
  change max ‖A.1 z.1‖ ‖A.1.comp z.2 + A.2.flip z.1‖ ≤ _
  apply max_le
  · refine h₀.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  · refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring

/-- The coefficient action on the value and spatial derivative simultaneously. -/
noncomputable def torusFirstJetCoefficientCLM :
    TorusFirstJet (E →L[ℝ] E) →L[ℝ] TorusFirstJet E →L[ℝ] TorusFirstJet E := by
  let L : TorusFirstJet (E →L[ℝ] E) →ₗ[ℝ] TorusFirstJet E →ₗ[ℝ] TorusFirstJet E :=
    LinearMap.mk₂ ℝ applyJetCoefficient
      (by
        intro A B z
        apply Prod.ext
        · simp only [applyJetCoefficient, Prod.fst_add, add_apply]
        · ext d
          simp only [applyJetCoefficient, Prod.snd_add, Prod.fst_add, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
          abel)
      (by
        intro r A z
        apply Prod.ext
        · simp only [applyJetCoefficient, Prod.smul_fst, smul_apply]
        · ext d
          simp only [applyJetCoefficient, Prod.smul_snd, Prod.smul_fst, smul_apply, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_add])
      (by
        intro A z w
        apply Prod.ext
        · simp only [applyJetCoefficient, Prod.fst_add, map_add]
        · ext d
          simp only [applyJetCoefficient, Prod.snd_add, Prod.fst_add, add_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
          abel)
      (by
        intro r A z
        apply Prod.ext
        · simp only [applyJetCoefficient, Prod.smul_fst, map_smul]
        · ext d
          simp only [applyJetCoefficient, Prod.smul_snd, Prod.smul_fst, smul_apply,
            add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            map_smul, smul_add])
  exact LinearMap.mkContinuous₂ L 2 norm_applyJetCoefficient_le

theorem torusFirstJetCoefficientCLM_apply (A : TorusFirstJet (E →L[ℝ] E)) (z : TorusFirstJet E) :
    torusFirstJetCoefficientCLM A z = (A.1 z.1, A.1.comp z.2 + A.2.flip z.1) := by
  unfold torusFirstJetCoefficientCLM
  rfl

theorem torusC1CoefficientCLM_gradient_apply
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) (x : Torus2) :
    (torusC1CoefficientCLM B f).1.2 x =
      (B.1.1 x).comp (f.1.2 x) + (B.1.2 x).flip (f.1.1 x) := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  let v := torusC1CoefficientCLM B f
  have h : ∀ y : Direction, (v.1.1 ∘ torusProj) y =
      (B.1.1 ∘ torusProj) y ((f.1.1 ∘ torusProj) y) := by
    intro y
    exact torusC1CoefficientCLM_apply B f (torusProj y)
  exact (v.2 z).unique
    ((HasFDerivAt.clm_apply (B.2 z) (f.2 z)).congr_of_eventuallyEq (.of_forall h))

theorem torusC1JetCLM_coefficient_apply
    (B : torusC1Submodule (E →L[ℝ] E)) (f : torusC1Submodule E) (x : Torus2) :
    torusC1JetCLM (torusC1CoefficientCLM B f) x =
      torusFirstJetCoefficientCLM (torusC1JetCLM B x) (torusC1JetCLM f x) := by
  simp only [torusC1JetCLM_apply, torusFirstJetCoefficientCLM_apply, torusC1CoefficientCLM_apply,
    torusC1CoefficientCLM_gradient_apply]

section Convolution

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
private noncomputable def postcompose (L : V →L[ℝ] W) :
    C(Torus2, V) →L[ℝ] C(Torus2, W) :=
  ContinuousLinearMap.compLeftContinuous ℝ Torus2 L

omit [CompleteSpace V] [CompleteSpace W] in
private theorem postcompose_apply (L : V →L[ℝ] W) (f : C(Torus2, V)) (x : Torus2) :
    postcompose L f x = L (f x) := rfl

private theorem apply_integral_scalar_smul (L : V →L[ℝ] W) (k : C(Torus2, ℝ))
    (f : C(Torus2, V)) :
    L (∫ y : Torus2, k y • f y) = ∫ y : Torus2, k y • L (f y) := by
  have hI : Integrable (fun y : Torus2 => k y • f y) volume :=
    (k.continuous.smul f.continuous).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [← L.integral_comp_comm hI]
  simp only [map_smul]

private theorem postcompose_flatHeatEvolution (L : V →L[ℝ] W) (t : ℝ≥0)
    (f : C(Torus2, V)) :
    postcompose L (flatHeatEvolution t f) = flatHeatEvolution t (postcompose L f) := by
  by_cases ht : (0 : ℝ) < t
  · apply ContinuousMap.ext
    intro x
    rw [postcompose_apply, flatHeatEvolution_apply_pos_kernel_sub ht,
      flatHeatEvolution_apply_pos_kernel_sub ht]
    let k : C(Torus2, ℝ) := ⟨fun y => torusHeatKernel t (x - y),
      (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)⟩
    simpa only [postcompose_apply, k, ContinuousMap.coe_mk]
      using apply_integral_scalar_smul L k f
  · have ht₀ : t = 0 := by
      apply NNReal.eq
      exact le_antisymm (le_of_not_gt ht) t.property
    simp only [ht₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply]

private theorem contDiff_torusHeatKernel_spatial {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (torusHeatKernel t ∘ torusProj) := by
  have h : ContDiff ℝ 1 (fun x : Direction => (t, x)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp
    ((contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp h.contDiffOn fun _ _ =>
      ⟨ht, mem_univ _⟩)

private theorem postcompose_flatHeatEvolutionPartial (L : V →L[ℝ] W) (j : Fin 2)
    {t : ℝ} (ht : 0 < t) (f : C(Torus2, V)) :
    postcompose L (flatHeatEvolutionPartial j t f) =
      flatHeatEvolutionPartial j t (postcompose L f) := by
  apply ContinuousMap.ext
  intro x
  rw [postcompose_apply, flatHeatEvolutionPartial_apply_pos j ht,
    flatHeatEvolutionPartial_apply_pos j ht]
  let k : C(Torus2, ℝ) := ⟨fun y => torusPartial j (torusHeatKernel t) (x - y),
    (continuous_torusPartial (contDiff_torusHeatKernel_spatial ht) j).comp
      (continuous_const.sub continuous_id)⟩
  simpa only [postcompose_apply, k, ContinuousMap.coe_mk] using apply_integral_scalar_smul L k f

end Convolution

section Graph

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem torusC1JetCLM_fst (f : torusC1Submodule E) :
    postcompose (ContinuousLinearMap.fst ℝ E (Direction →L[ℝ] E)) (torusC1JetCLM f) = f.1.1 := by
  apply ContinuousMap.ext
  intro x
  rw [postcompose_apply, torusC1JetCLM_apply]
  rfl

omit [CompleteSpace E] in
private theorem torusC1JetCLM_snd (f : torusC1Submodule E) :
    postcompose (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)) (torusC1JetCLM f) = f.1.2 := by
  apply ContinuousMap.ext
  intro x
  rw [postcompose_apply, torusC1JetCLM_apply]
  rfl

theorem torusC1JetCLM_flatHeatEvolution (t : ℝ≥0) (f : torusC1Submodule E) :
    torusC1JetCLM (flatHeatEvolutionOnTorusC1 t f) =
      flatHeatEvolution t (torusC1JetCLM f) := by
  apply ContinuousMap.ext
  intro x
  have h₀ := postcompose_flatHeatEvolution
    (ContinuousLinearMap.fst ℝ E (Direction →L[ℝ] E)) t (torusC1JetCLM f)
  have h₁ := postcompose_flatHeatEvolution
    (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)) t (torusC1JetCLM f)
  rw [torusC1JetCLM_fst] at h₀
  rw [torusC1JetCLM_snd] at h₁
  rw [torusC1JetCLM_apply, flatHeatEvolutionOnTorusC1_apply]
  apply Prod.ext
  · exact (congrArg (fun g : C(Torus2, E) => g x) h₀).symm
  · exact (congrArg (fun g : C(Torus2, Direction →L[ℝ] E) => g x) h₁).symm

theorem torusC1JetCLM_flatHeatEvolutionPartial (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (f : torusC1Submodule E) :
    torusC1JetCLM (flatHeatEvolutionPartialOnTorusC1 j t f) =
      flatHeatEvolutionPartial j t (torusC1JetCLM f) := by
  apply ContinuousMap.ext
  intro x
  have h₀ := postcompose_flatHeatEvolutionPartial
    (ContinuousLinearMap.fst ℝ E (Direction →L[ℝ] E)) j ht (torusC1JetCLM f)
  have h₁ := postcompose_flatHeatEvolutionPartial
    (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)) j ht (torusC1JetCLM f)
  rw [torusC1JetCLM_fst] at h₀
  rw [torusC1JetCLM_snd] at h₁
  rw [torusC1JetCLM_apply, flatHeatEvolutionPartialOnTorusC1_apply j ht]
  apply Prod.ext
  · exact (congrArg (fun g : C(Torus2, E) => g x) h₀).symm
  · exact (congrArg (fun g : C(Torus2, Direction →L[ℝ] E) => g x) h₁).symm

end Graph

section Mild

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The first jet of a continuous spatial graph path. -/
@[expose] noncomputable def torusC1JetSlab {a b : ℝ}
    (u : C(Icc a b, torusC1Submodule E)) : C(Icc a b, C(Torus2, TorusFirstJet E)) :=
  ⟨fun t => torusC1JetCLM (u t), (torusC1JetCLM (E := E)).continuous.comp u.continuous⟩

omit [CompleteSpace E] in
theorem torusC1JetSlab_apply {a b : ℝ} (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1JetSlab u t = torusC1JetCLM (u t) := rfl

omit [CompleteSpace E] in
/-- The coefficient of the first-jet system, obtained by the spatial product rule. -/
@[expose] noncomputable def torusC1JetSlabCoefficient {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    C(Icc a b × Torus2, TorusFirstJet E →L[ℝ] TorusFirstJet E) :=
  ⟨fun p => torusFirstJetCoefficientCLM (torusC1JetSlab B p.1 p.2),
    (torusFirstJetCoefficientCLM (E := E)).continuous.comp
      (continuous_eval.comp (((torusC1JetSlab B).continuous.comp continuous_fst).prodMk
        continuous_snd))⟩

omit [CompleteSpace E] in
theorem torusC1JetSlabCoefficient_apply {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (t : Icc a b) (x : Torus2) :
    torusC1JetSlabCoefficient B (t, x) =
      torusFirstJetCoefficientCLM (torusC1JetCLM (B t) x) := rfl

private noncomputable def graphHeatTerm (i : Option (Fin 2)) (r : ℝ) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  i.elim (flatHeatEvolutionOnTorusC1 (Real.toNNReal r))
    (fun j => flatHeatEvolutionPartialOnTorusC1 j r)

private noncomputable def heatTerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (i : Option (Fin 2)) (r : ℝ) : C(Torus2, W) →L[ℝ] C(Torus2, W) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem heatTerm_none {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] :
    heatTerm (W := W) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem heatTerm_some {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (j : Fin 2) :
    heatTerm (W := W) (some j) = flatHeatEvolutionPartial j := rfl

private theorem graphHeatTerm_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × torusC1Submodule E => graphHeatTerm i z.1 z.2) := by
  cases i with
  | none =>
      have ht : Continuous
          (fun z : Ioi (0 : ℝ) × torusC1Submodule E => Real.toNNReal (z.1 : ℝ)) :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
      exact (continuous_flatHeatEvolutionOnTorusC1_apply (E := E)).comp
        (ht.prodMk continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartialOnTorusC1_apply (E := E) j

private theorem exists_norm_graphHeatTerm_le (i : Option (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ‖graphHeatTerm (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
  cases i with
  | none =>
      refine ⟨1, zero_le_one, fun r hr => ?_⟩
      change ‖flatHeatEvolutionOnTorusC1 (E := E) (Real.toNNReal r)‖ ≤
        1 * (1 + r ^ (-(1 / 2 : ℝ)))
      rw [one_mul]
      exact (norm_flatHeatEvolutionOnTorusC1_le_one (E := E) (Real.toNNReal r)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))
  | some j =>
      obtain ⟨C, hC, h⟩ := exists_norm_flatHeatEvolutionPartialOnTorusC1_le (E := E) j
      exact ⟨C, hC, fun r hr => (h r hr).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)⟩

private theorem graphHeatTerm_value (i : Option (Fin 2)) {r : ℝ} (hr : 0 < r)
    (f : torusC1Submodule E) :
    torusC1ValueCLM (graphHeatTerm i r f) = heatTerm i r (torusC1ValueCLM f) := by
  simp only [torusC1ValueCLM_apply]
  cases i with
  | none => exact congrArg Prod.fst (flatHeatEvolutionOnTorusC1_apply _ f)
  | some j => exact congrArg Prod.fst (flatHeatEvolutionPartialOnTorusC1_apply j hr f)

private theorem graphHeatTerm_jet (i : Option (Fin 2)) {r : ℝ} (hr : 0 < r)
    (f : torusC1Submodule E) :
    torusC1JetCLM (graphHeatTerm i r f) = heatTerm i r (torusC1JetCLM f) := by
  cases i with
  | none => exact torusC1JetCLM_flatHeatEvolution _ f
  | some j => exact torusC1JetCLM_flatHeatEvolutionPartial j hr f

omit [CompleteSpace E] in
private noncomputable def graphCoefficientPath {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    C(Icc a b, torusC1Submodule E →L[ℝ] torusC1Submodule E) :=
  ⟨fun t => torusC1CoefficientCLM (B t),
    (torusC1CoefficientCLM (E := E)).continuous.comp B.continuous⟩

private theorem map_graphHeatVolterra {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (P : torusC1Submodule E →L[ℝ] C(Torus2, W)) (i : Option (Fin 2))
    (hP : ∀ r : ℝ, 0 < r → ∀ g : torusC1Submodule E,
      P (graphHeatTerm i r g) = heatTerm i r (P g))
    {a b : ℝ} (hab : a ≤ b) (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    P (weightedHeatVolterraIntegral (graphHeatTerm i) 0 a (IccExtend hab v) t) =
      weightedHeatVolterraIntegral (heatTerm i) 0 a (fun s => P (IccExtend hab v s)) t := by
  obtain ⟨C, hC, hBound⟩ := exists_norm_graphHeatTerm_le (E := E) i
  have hSize (s : ℝ) (hs : s ∈ Ioo a (t : ℝ)) :
      Real.sqrt (s - a) * ‖IccExtend hab v s‖ ≤ Real.sqrt ((t : ℝ) - a) * ‖v‖ :=
    mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hs.2.le a))
      (v.norm_coe_le_norm (projIcc a b hab s)) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hI := (sqrtWeight_heatVolterraIntegral_le (V := torusC1Submodule E)
    (graphHeatTerm_continuous (E := E) i) hC
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)) t.property.1 hBound
    v.continuous.Icc_extend' hSize).1
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← P.intervalIntegral_comp_comm hI]
  exact intervalIntegral.integral_congr_Ioo_of_le t.property.1 (fun s hs =>
    hP ((t : ℝ) - s) (sub_pos.mpr hs.2) (IccExtend hab v s))

omit [CompleteSpace E] in
private theorem project_graphCoefficient_value {a b : ℝ} (hab : a ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) :
    (fun s => torusC1ValueCLM (IccExtend hab
      (heatSlabCoefficientProduct (graphCoefficientPath B) v) s)) =
    IccExtend hab (heatSlabCoefficientCLM
      (torusC1SlabCoefficientValue B) (torusC1SlabValue v)) := by
  funext s
  simp only [IccExtend, Function.comp_apply, heatSlabCoefficientProduct_apply,
    torusC1ValueCLM_apply]
  apply ContinuousMap.ext
  intro x
  simp only [graphCoefficientPath, ContinuousMap.coe_mk, torusC1CoefficientCLM_apply,
    heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply, torusC1SlabValue_apply]

omit [CompleteSpace E] in
private theorem project_graphCoefficient_jet {a b : ℝ} (hab : a ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (v : C(Icc a b, torusC1Submodule E)) :
    (fun s => torusC1JetCLM (IccExtend hab
      (heatSlabCoefficientProduct (graphCoefficientPath B) v) s)) =
    IccExtend hab (heatSlabCoefficientCLM (torusC1JetSlabCoefficient B) (torusC1JetSlab v)) := by
  funext s
  simp only [IccExtend, Function.comp_apply, heatSlabCoefficientProduct_apply]
  apply ContinuousMap.ext
  intro x
  simp only [graphCoefficientPath, ContinuousMap.coe_mk, torusC1JetCLM_coefficient_apply,
    heatSlabCoefficientCLM_apply, torusC1JetSlabCoefficient_apply, torusC1JetSlab_apply]

private noncomputable def graphMildRhs {a b : ℝ} (hab : a ≤ b)
    (coef : Option (Fin 2) → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1Submodule E :=
  flatHeatEvolutionOnTorusC1 (Real.toNNReal ((t : ℝ) - a)) f +
    ∑ i, weightedHeatVolterraIntegral (graphHeatTerm i) 0 a
      (IccExtend hab (heatSlabCoefficientProduct (graphCoefficientPath (coef i)) u)) t

private theorem graphMildRhs_value {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1ValueCLM (graphMildRhs hab (fun i => i.elim c B) f u t) =
      weightedHeatSlabRhs hab (fun j => torusC1SlabCoefficientValue (B j))
        (torusC1SlabCoefficientValue c) 0 f.1.1 (torusC1SlabValue u) t := by
  have hVol (i : Option (Fin 2)) := map_graphHeatVolterra (torusC1ValueCLM (E := E)) i
    (fun r hr => graphHeatTerm_value i hr) hab
    (heatSlabCoefficientProduct (graphCoefficientPath (i.elim c B)) u) t
  simp only [graphMildRhs, map_add, map_sum, hVol, project_graphCoefficient_value]
  simp only [torusC1ValueCLM_apply, flatHeatEvolutionOnTorusC1_apply, Fintype.sum_option,
    heatTerm_none, heatTerm_some, Option.elim_none, Option.elim_some, weightedHeatSlabRhs,
    zero_mul, neg_zero, Real.exp_zero, one_smul, add_assoc]

private theorem graphMildRhs_jet {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1JetCLM (graphMildRhs hab (fun i => i.elim c B) f u t) =
      weightedHeatSlabRhs hab (fun j => torusC1JetSlabCoefficient (B j))
        (torusC1JetSlabCoefficient c) 0 (torusC1JetCLM f) (torusC1JetSlab u) t := by
  have hVol (i : Option (Fin 2)) := map_graphHeatVolterra (torusC1JetCLM (E := E)) i
    (fun r hr => graphHeatTerm_jet i hr) hab
    (heatSlabCoefficientProduct (graphCoefficientPath (i.elim c B)) u) t
  simp only [graphMildRhs, map_add, map_sum, hVol, project_graphCoefficient_jet]
  simp only [torusC1JetCLM_flatHeatEvolution, Fintype.sum_option, heatTerm_none, heatTerm_some,
    Option.elim_none, Option.elim_some, weightedHeatSlabRhs, zero_mul, neg_zero,
    Real.exp_zero, one_smul, add_assoc]

/-- The exact differentiated divergence-form mild equation. Its coefficients act on
the value and Fréchet derivative by the spatial product rule. -/
theorem torusC1JetSlab_mild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (u : C(Icc a b, torusC1Submodule E))
    (hu : ∀ t, torusC1SlabValue u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
        0 f.1.1 (torusC1SlabValue u) t) (t : Icc a b) :
    torusC1JetSlab u t = weightedHeatSlabRhs hab
      (fun j => torusC1JetSlabCoefficient (B j)) (torusC1JetSlabCoefficient c)
        0 (torusC1JetCLM f) (torusC1JetSlab u) t := by
  have h : u t = graphMildRhs hab (fun i => i.elim c B) f u t := by
    apply torusC1ValueCLM_injective
    rw [graphMildRhs_value hab B c, torusC1ValueCLM_apply, ← torusC1SlabValue_apply]
    exact hu t
  rw [torusC1JetSlab_apply, h, graphMildRhs_jet hab B c]

end Mild

section Coefficients

private noncomputable def spatialDerivativeField (F : ℝ → Torus2 → E)
    (t : ℝ) (x : Torus2) : Direction →L[ℝ] E :=
  ∑ j : Fin 2, (ContinuousLinearMap.proj j).smulRight (torusPartial j (F t) x)

private theorem spatialDerivativeField_apply (F : ℝ → Torus2 → E)
    (t : ℝ) (x : Torus2) (z : Direction) :
    spatialDerivativeField F t x z = ∑ j : Fin 2, z j • torusPartial j (F t) x := by
  simp only [spatialDerivativeField, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

private theorem contDiffOn_spatialDerivativeField {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E}
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × Direction => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × Direction => spatialDerivativeField F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  have h (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × Direction =>
        (ContinuousLinearMap.proj j : Direction →L[ℝ] ℝ).smulRight
          (torusPartial j (F p.1) (torusProj p.2)))
      (Icc a b ×ˢ univ) := by
    have hj := contDiffOn_torusPartial_lift (m := 1) hab (f := F)
      (by simpa only [one_add_one_eq_two] using hF) j
    exact ((ContinuousLinearMap.smulRightL ℝ Direction E)
      (ContinuousLinearMap.proj j)).contDiff.comp_contDiffOn hj
  simpa only [spatialDerivativeField, Fin.sum_univ_two] using (h 0).add (h 1)

private theorem torusC1SlabOfContDiffOn_gradient_apply {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Direction => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (t : Icc a b) (x : Torus2) :
    (torusC1SlabOfContDiffOn hab hF t).1.2 x = spatialDerivativeField F t x := by
  let g := torusC1SlabOfContDiffOn hab hF t
  have hg : (g.1.1 : Torus2 → E) = F t := funext fun y =>
    torusC1SlabOfContDiffOn_apply hab hF t y
  apply ContinuousLinearMap.ext
  intro z
  have hz : (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) = z := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    g.1.2 x z = g.1.2 x (∑ j : Fin 2, z j • Pi.single j (1 : ℝ)) :=
      congrArg (g.1.2 x) hz.symm
    _ = ∑ j : Fin 2, z j • g.1.2 x (Pi.single j 1) := by rw [map_sum]; simp only [map_smul]
    _ = spatialDerivativeField F t x z := by
      simp only [spatialDerivativeField_apply, ← torusPartial_eq_torusC1Submodule_snd, hg]

/-- For jointly \(C^2\) lifted coefficients the first-jet coefficient is a
continuous path of spatial \(C^1\) coefficients on the same closed slab. -/
theorem exists_torusC1JetSlabCoefficient_graph {a b : ℝ} (hab : a < b)
    {F : ℝ → Torus2 → E →L[ℝ] E}
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ Q : C(Icc a b, torusC1Submodule (TorusFirstJet E →L[ℝ] TorusFirstJet E)),
      torusC1SlabCoefficientValue Q =
        torusC1JetSlabCoefficient (torusC1SlabOfContDiffOn hab (hF.of_le (by norm_num))) := by
  let G (t : ℝ) (x : Torus2) := torusFirstJetCoefficientCLM
    (F t x, spatialDerivativeField F t x)
  have hF₁ := hF.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hD := contDiffOn_spatialDerivativeField hab hF
  have hQ : ContDiff ℝ 1 (⇑(torusFirstJetCoefficientCLM (E := E))) :=
    ContinuousLinearMap.contDiff _
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × Direction => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := hQ.comp_contDiffOn (hF₁.prodMk hD)
  refine ⟨torusC1SlabOfContDiffOn hab hG, ?_⟩
  apply ContinuousMap.ext
  rintro ⟨t, x⟩
  rw [torusC1SlabCoefficientValue_apply, torusC1SlabOfContDiffOn_apply,
    torusC1JetSlabCoefficient_apply, torusC1JetCLM_apply, torusC1SlabOfContDiffOn_apply,
    torusC1SlabOfContDiffOn_gradient_apply]

/-- A spatial graph whose first jet is spatially \(C^1\) has a \(C^2\) value. -/
theorem contDiff_two_of_torusC1JetCLM {u : torusC1Submodule E}
    (h : ContDiff ℝ 1 (torusC1JetCLM u ∘ torusProj)) :
    ContDiff ℝ 2 (u.1.1 ∘ torusProj) := by
  have hD : fderiv ℝ (u.1.1 ∘ torusProj) = u.1.2 ∘ torusProj :=
    funext fun z => (u.2 z).fderiv
  have h₁ := (ContinuousLinearMap.snd ℝ E (Direction →L[ℝ] E)).contDiff.comp h
  change ContDiff ℝ (1 + 1) (u.1.1 ∘ torusProj)
  rw [contDiff_succ_iff_fderiv, hD]
  refine ⟨(contDiff_torusC1Value u).differentiable (by simp), by simp, ?_⟩
  simpa only [Function.comp_def, torusC1JetCLM_apply, ContinuousLinearMap.coe_snd'] using h₁

end Coefficients

section Restart

variable [CompleteSpace E]

/-- Restrict a time path to the closed subslab with the same terminal time. -/
@[expose] def restrictHeatSlabTail {W : Type*} [TopologicalSpace W] {a m b : ℝ} (ham : a ≤ m)
    (u : C(Icc a b, W)) : C(Icc m b, W) :=
  ⟨fun t => u ⟨t, ham.trans t.property.1, t.property.2⟩,
    u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem restrictHeatSlabTail_apply {W : Type*} [TopologicalSpace W] {a m b : ℝ} (ham : a ≤ m)
    (u : C(Icc a b, W)) (t : Icc m b) :
    restrictHeatSlabTail ham u t = u ⟨t, ham.trans t.property.1, t.property.2⟩ := rfl

omit [CompleteSpace E] in
private theorem restrict_valueVolterra {a m b : ℝ} (hab : a ≤ b) (ham : a ≤ m) (hmb : m ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, C(Torus2, E))) (v : C(Icc m b, torusC1Submodule E))
    (hv : ∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham u t)
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) (t : Icc m b) :
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hmb (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (restrictHeatSlabTail ham B)) (torusC1SlabValue v))) t =
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hab (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B) u)) t := by
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hs₁ : s ∈ Icc m b := ⟨hs.1, hs.2.trans t.property.2⟩
  have hs₀ : s ∈ Icc a b := ⟨ham.trans hs₁.1, hs₁.2⟩
  dsimp only
  rw [IccExtend_of_mem hmb _ hs₁, IccExtend_of_mem hab _ hs₀]
  apply congrArg (K ((t : ℝ) - s))
  apply ContinuousMap.ext
  intro x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    hv, restrictHeatSlabTail_apply]

/-- Restarting a continuous mild path at a positive time gives a spatial graph path
whose first jet solves the differentiated equation up to the original terminal time. -/
theorem exists_torusC1Jet_mild_on_tail {a m b : ℝ} (hab : a ≤ b) (ham : a < m) (hmb : m ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) :
    ∃ v : C(Icc m b, torusC1Submodule E),
      (∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham.le u t) ∧
      ∀ t, torusC1JetSlab v t = weightedHeatSlabRhs hmb
        (fun j => torusC1JetSlabCoefficient (restrictHeatSlabTail ham.le (B j)))
        (torusC1JetSlabCoefficient (restrictHeatSlabTail ham.le c))
        0 (torusC1JetCLM (v ⟨m, le_rfl, hmb⟩)) (torusC1JetSlab v) t := by
  obtain ⟨g, hg⟩ := exists_torusC1_positive_heatSlabMild hab B c f u hu
  let i (t : Icc m b) : Ioc a b := ⟨t, ham.trans_le t.property.1, t.property.2⟩
  let v : C(Icc m b, torusC1Submodule E) :=
    ⟨fun t => g (i t), g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hv (t : Icc m b) : torusC1SlabValue v t = restrictHeatSlabTail ham.le u t := by
    rw [torusC1SlabValue_apply, ← torusC1ValueCLM_apply, restrictHeatSlabTail_apply]
    exact hg (i t)
  let g₀ := v ⟨m, le_rfl, hmb⟩
  have hg₀ : g₀.1.1 = u ⟨m, ham.le, hmb⟩ := by
    simpa only [g₀, torusC1SlabValue_apply, restrictHeatSlabTail_apply] using hv ⟨m, le_rfl, hmb⟩
  have hMild (t : Icc m b) :
      torusC1SlabValue v t = weightedHeatSlabRhs hmb
        (fun j => torusC1SlabCoefficientValue (restrictHeatSlabTail ham.le (B j)))
        (torusC1SlabCoefficientValue (restrictHeatSlabTail ham.le c))
          0 g₀.1.1 (torusC1SlabValue v) t := by
    rw [hv, restrictHeatSlabTail_apply, hg₀]
    simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul,
      restrict_valueVolterra hab ham.le hmb _ u v hv]
    exact heatSlabMild_restart hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
      f u hu ⟨m, ham.le, hmb⟩ ⟨t, ham.le.trans t.property.1, t.property.2⟩ t.property.1
  exact ⟨v, hv, torusC1JetSlab_mild hmb
    (fun j => restrictHeatSlabTail ham.le (B j)) (restrictHeatSlabTail ham.le c) g₀ v hMild⟩

end Restart

section SecondDerivative

variable [CompleteSpace E]

private theorem IccTail_prod_univ_subset {a m b : ℝ} (ham : a ≤ m) :
    Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
  Set.prod_mono (Icc_subset_Icc ham le_rfl) (Subset.rfl)

omit [CompleteSpace E] in
private theorem restrict_torusC1SlabOfContDiffOn {a m b : ℝ} (hab : a < b) (ham : a ≤ m)
    (hmb : m < b) {F : ℝ → Torus2 → E}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Direction => F p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    restrictHeatSlabTail ham (torusC1SlabOfContDiffOn hab hF) =
      torusC1SlabOfContDiffOn hmb (hF.mono (IccTail_prod_univ_subset ham)) := by
  apply ContinuousMap.ext
  intro t
  apply torusC1ValueCLM_injective
  apply ContinuousMap.ext
  intro x
  simp only [restrictHeatSlabTail_apply, torusC1ValueCLM_apply, torusC1SlabOfContDiffOn_apply]

/-- With jointly \(C^2\) lifted coefficients, the first jet itself gains a spatial
derivative on the positive-time part of every restarted slab. -/
theorem exists_torusC1Jet_positive_on_tail {a m b : ℝ} (hab : a < b) (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab.le
      (fun j => torusC1SlabCoefficientValue
        (torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))))
      0 f u t) :
    ∃ v : C(Icc m b, torusC1Submodule E),
      (∀ t, torusC1SlabValue v t = restrictHeatSlabTail ham.le u t) ∧
      ∃ w : C(Ioc m b, torusC1Submodule (TorusFirstJet E)),
        ∀ t : Ioc m b, torusC1ValueCLM (w t) =
          torusC1JetSlab v ⟨t, t.property.1.le, t.property.2⟩ := by
  let B₀ (j : Fin 2) := torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))
  let c₀ := torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))
  obtain ⟨v, hv, hJet⟩ := exists_torusC1Jet_mild_on_tail hab.le ham hmb.le B₀ c₀ f u hu
  have hSub := IccTail_prod_univ_subset (b := b) ham.le
  choose B₁ hB₁ using fun j => exists_torusC1JetSlabCoefficient_graph
    hmb ((hB j).mono hSub)
  obtain ⟨c₁, hc₁⟩ := exists_torusC1JetSlabCoefficient_graph hmb (hc.mono hSub)
  have hB₂ (j : Fin 2) : torusC1SlabCoefficientValue (B₁ j) =
      torusC1JetSlabCoefficient (restrictHeatSlabTail ham.le (B₀ j)) := by
    rw [hB₁ j]
    dsimp only [B₀]
    rw [restrict_torusC1SlabOfContDiffOn hab ham.le hmb]
  have hc₂ : torusC1SlabCoefficientValue c₁ =
      torusC1JetSlabCoefficient (restrictHeatSlabTail ham.le c₀) := by
    rw [hc₁]
    dsimp only [c₀]
    rw [restrict_torusC1SlabOfContDiffOn hab ham.le hmb]
  refine ⟨v, hv, ?_⟩
  apply exists_torusC1_positive_heatSlabMild hmb.le B₁ c₁
    (torusC1JetCLM (v ⟨m, le_rfl, hmb.le⟩)) (torusC1JetSlab v)
  intro t
  simpa only [hB₂, hc₂] using hJet t

/-- A continuous mild path with jointly \(C^2\) lifted coefficients is spatially
\(C^2\) at each positive time, including the original terminal time. -/
theorem contDiff_two_of_heatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab.le
      (fun j => torusC1SlabCoefficientValue
        (torusC1SlabOfContDiffOn hab ((hB j).of_le (by norm_num))))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hc.of_le (by norm_num))))
      0 f u t) (t : Ioc a b) :
    ContDiff ℝ 2 ((u ⟨t, t.property.1.le, t.property.2⟩) ∘ torusProj) := by
  let m : ℝ := (a + (t : ℝ)) / 2
  have ham : a < m := by dsimp only [m]; linarith only [t.property.1]
  have hmt : m < (t : ℝ) := by dsimp only [m]; linarith only [t.property.1]
  obtain ⟨v, hv, w, hw⟩ := exists_torusC1Jet_positive_on_tail
    hab ham (hmt.trans_le t.property.2) B c hB hc f u hu
  let t₁ : Ioc m b := ⟨t, hmt, t.property.2⟩
  let t₀ : Icc m b := ⟨t, hmt.le, t.property.2⟩
  have hVal : (v t₀).1.1 = u ⟨t, t.property.1.le, t.property.2⟩ := by
    simpa only [torusC1SlabValue_apply, restrictHeatSlabTail_apply] using hv t₀
  rw [← hVal]
  apply contDiff_two_of_torusC1JetCLM
  rw [← torusC1JetSlab_apply v t₀, ← hw t₁, torusC1ValueCLM_apply]
  exact contDiff_torusC1Value _

end SecondDerivative

end YangMillsGlobal

end
