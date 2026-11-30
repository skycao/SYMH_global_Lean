/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.Bracket

/-!
# Uniqueness of the positive-time covariant heat kernels

An energy estimate gives uniqueness of the classical Cauchy problem on compact
positive-time slabs. Testing against smooth initial data determines the scalar
and curvature kernels pointwise.
-/

public section

namespace YangMillsGlobal

open MeasureTheory Set
open scoped ContDiff Topology

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The derivative of the orthogonal representation is skew-adjoint. -/
theorem YMHSetting.inner_rhoStar_left (S : YMHSetting n 𝔤 V) (X : 𝔤) (u v : V) :
    inner ℝ (S.ρStar X u) v = -inner ℝ u (S.ρStar X v) := by
  let curve (w : V) (t : ℝ) := NormedSpace.exp (t • S.ρStar X) w
  have hCurve (w : V) : HasDerivAt (curve w) (S.ρStar X w) 0 := by
    have hExp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S.ρStar X)) (S.ρStar X) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (S.ρStar X) (0 : ℝ)
    exact (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp_hasDerivAt 0 hExp
  have hCurveZero (w : V) : curve w 0 = w := by
    simp only [curve, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hInner (t : ℝ) : inner ℝ (curve u t) (curve v t) = inner ℝ u v := by
    obtain ⟨g, hg, hgExp⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
    have hρ := S.ρ_exp X t ⟨g, hg⟩ hgExp
    simp only [curve, ← hρ]
    exact (S.ρ ⟨g, hg⟩).toLinearIsometry.inner_map_map u v
  have hDeriv := (hCurve u).inner ℝ (hCurve v)
  have hConst : HasDerivAt (fun t => inner ℝ (curve u t) (curve v t)) 0 0 := by
    rw [show (fun t => inner ℝ (curve u t) (curve v t)) = fun _ => inner ℝ u v from funext hInner]
    exact hasDerivAt_const _ _
  have hSum := hDeriv.unique hConst
  rw [hCurveZero, hCurveZero] at hSum
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hSum)

/-- Covariant integration by parts on the torus for a skew-adjoint action. -/
theorem integral_inner_covD_eq_neg_of_skew (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hAct : ∀ (X : 𝔤) (u v : V), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    ∫ x, inner ℝ (covD act A j u x) (v x) = -∫ x, inner ℝ (u x) (covD act A j v x) := by
  let f : Torus2 → ℝ := fun x => inner ℝ (u x) (v x)
  have hf : ContDiff ℝ 1 (f ∘ torusProj) := hu.inner ℝ hv
  have hPartial (x : Torus2) :
      torusPartial j f x = inner ℝ (covD act A j u x) (v x) +
        inner ℝ (u x) (covD act A j v x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hu' := hu.differentiable (by simp) y
    have hv' := hv.differentiable (by simp) y
    rw [torusPartial_torusProj (hf.differentiable (by simp) y), covD, covD,
      torusPartial_torusProj hu', torusPartial_torusProj hv']
    have hp := fderiv_inner_apply ℝ hu' hv' (Pi.single j 1)
    change fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) = _ at hp
    rw [hp, inner_add_left, inner_add_right, hAct]
    simp only [Function.comp_apply]
    abel
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hAc
  have hCov (w : Torus2 → V) (hw : ContDiff ℝ 1 (w ∘ torusProj)) :
      Continuous (covD act A j w) := by
    apply (continuous_torusPartial hw j).add
    exact (act.toContinuousBilinearMap.continuous.comp hAj).clm_apply
      (continuous_of_continuous_comp_torusProj hw.continuous)
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hlc : Continuous (fun x => inner ℝ (covD act A j u x) (v x)) :=
    (hCov u hu).inner hvc
  have hrc : Continuous (fun x => inner ℝ (u x) (covD act A j v x)) :=
    huc.inner (hCov v hv)
  have hLeft := hlc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hRight := hrc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hZero := integral_torusPartial_eq_zero hf j
  rw [show torusPartial j f = _ from funext hPartial, integral_add hLeft hRight] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

/-- A covariant derivative costs one spatial derivative on the lift. -/
theorem contDiff_covD_comp_torusProj (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V} {m : ℕ∞ω}
    (hA : ContDiff ℝ m (A ∘ torusProj))
    (hu : ContDiff ℝ (m + 1) (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (covD act A j u ∘ torusProj) := by
  have hDeriv : ContDiff ℝ m (fderiv ℝ (u ∘ torusProj)) :=
    hu.fderiv_right le_rfl
  have hEval := (ContinuousLinearMap.apply ℝ V (Pi.single j 1)).contDiff.comp hDeriv
  have hPartial : ContDiff ℝ m (torusPartial j u ∘ torusProj) := by
    rw [show torusPartial j u ∘ torusProj =
        (ContinuousLinearMap.apply ℝ V (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
      funext fun x => torusPartial_torusProj (hu.differentiable (by simp) x) j]
    exact hEval
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hAct := act.toContinuousBilinearMap.contDiff.comp hAj
  exact hPartial.add (hAct.clm_apply (hu.of_le (by simp)))

/-- The covariant Laplacian makes a nonpositive contribution to the energy. -/
theorem integral_inner_covLap_nonpos (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hAct : ∀ (X : 𝔤) (u v : V), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
    (∫ x, inner ℝ (covLap act A u x) (u x)) ≤ 0 := by
  have hGrad (j : Fin 2) : ContDiff ℝ 1 (covD act A j u ∘ torusProj) :=
    contDiff_covD_comp_torusProj act hA (by simpa only [one_add_one_eq_two] using hu) j
  have hu1 : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by simp)
  have hLaplacianTerm (j : Fin 2) :
      Continuous (covD act A j (covD act A j u)) := by
    apply continuous_of_continuous_comp_torusProj
    apply (contDiff_covD_comp_torusProj act (m := 0) (hA.of_le (by simp)) ?_ j).continuous
    simpa only [zero_add] using hGrad j
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hInt (j : Fin 2) :
      Integrable (fun x => inner ℝ (covD act A j (covD act A j u) x) (u x)) volume :=
    ((hLaplacianTerm j).inner huc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hNonneg (j : Fin 2) :
      0 ≤ ∫ x, inner ℝ (covD act A j u x) (covD act A j u x) :=
    integral_nonneg fun _ => real_inner_self_nonneg
  simp only [covLap, Fin.sum_univ_two, inner_add_left]
  rw [integral_add (hInt 0) (hInt 1),
    integral_inner_covD_eq_neg_of_skew act hAct hA (hGrad 0) hu1 0,
    integral_inner_covD_eq_neg_of_skew act hAct hA (hGrad 1) hu1 1]
  exact add_nonpos (neg_nonpos.mpr (hNonneg 0)) (neg_nonpos.mpr (hNonneg 1))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
theorem covD_sub_of_contDiff (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → V}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    covD act A j (u - v) = covD act A j u - covD act A j v := by
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have hd : DifferentiableAt ℝ ((u - v) ∘ torusProj) y := hu'.sub hv'
  simp only [covD, Pi.sub_apply, map_sub]
  rw [torusPartial_torusProj hd, torusPartial_torusProj hu', torusPartial_torusProj hv']
  change fderiv ℝ (fun z => (u ∘ torusProj) z - (v ∘ torusProj) z) y (Pi.single j 1) +
      _ = _
  rw [fderiv_fun_sub hu' hv']
  simp only [sub_apply]
  abel

theorem covLap_sub_of_contDiff (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    covLap act A (u - v) = covLap act A u - covLap act A v := by
  funext x
  simp only [covLap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hu1 : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by simp)
  have hv1 : ContDiff ℝ 1 (v ∘ torusProj) := hv.of_le (by simp)
  have hu2 : ContDiff ℝ (1 + 1) (u ∘ torusProj) := by simpa only [one_add_one_eq_two] using hu
  have hv2 : ContDiff ℝ (1 + 1) (v ∘ torusProj) := by simpa only [one_add_one_eq_two] using hv
  rw [covD_sub_of_contDiff act A hu1 hv1,
    covD_sub_of_contDiff act A (contDiff_covD_comp_torusProj act hA hu2 j)
      (contDiff_covD_comp_torusProj act hA hv2 j) j]
  rfl

private noncomputable def heat_lift {E : Type*} (f : ℝ → Torus2 → E)
    (q : ℝ × (Fin 2 → ℝ)) : E :=
  f q.1 (torusProj q.2)

private theorem heat_continuous_slab {E : Type*} [TopologicalSpace E]
    {f : ℝ → Torus2 → E} {I : Set ℝ}
    (hf : ContinuousOn (heat_lift f) (I ×ˢ univ)) :
    Continuous (fun q : I × Torus2 => f q.1 q.2) := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact hf.comp_continuous (continuous_subtype_val.prodMap continuous_id)
    (fun q => ⟨q.1.property, mem_univ _⟩)

private theorem heat_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (heat_lift f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

private theorem heat_partial_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (heat_lift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (heat_lift (fun t => torusPartial j (f t))) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ (heat_lift f) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (heat_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hsp := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hsp
  rw [show heat_lift (fun s => torusPartial j (f s)) (t, y) =
    torusPartial j (f t) (torusProj y) from rfl, torusPartial_torusProj hs, hsp.fderiv]
  rfl

private theorem heat_comp_lift {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → Torus2 → E} {m : ℕ∞ω} {I : Set ℝ}
    (hf : ContDiffOn ℝ m (heat_lift f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (heat_lift (fun t x => L (f t x))) (I ×ˢ univ) :=
  L.contDiff.comp_contDiffOn hf

private theorem heat_continuous_integral {I : Set ℝ} [LocallyCompactSpace I]
    {f : ℝ → Torus2 → ℝ} (hf : Continuous (fun q : I × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun t => ∫ x, f t x) I := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : I => ∫ x, f t x)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (t : I) x => f t x) hf isCompact_univ

private theorem heat_integral_derivative {I : Set ℝ} [CompactSpace I]
    {f df : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun q : I × Torus2 => f q.1 q.2))
    (hdf : Continuous (fun q : I × Torus2 => df q.1 q.2))
    (hd : ∀ t ∈ interior I, ∀ x, HasDerivAt (fun s => f s x) (df t x) t)
    {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, df t x) t := by
  have hcont (g : ℝ → Torus2 → ℝ) (hg : Continuous (fun q : I × Torus2 => g q.1 q.2))
      (s : ℝ) (hs : s ∈ I) : Continuous (g s) :=
    hg.comp (continuous_const (y := (⟨s, hs⟩ : I)) |>.prodMk continuous_id)
  obtain ⟨L, hL⟩ := isCompact_univ.bddAbove_image hdf.norm.continuousOn
  have hneigh : ∀ᶠ s in 𝓝 t, s ∈ interior I := isOpen_interior.mem_nhds ht
  have htI := interior_subset ht
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s) (volume : Measure Torus2) :=
    hneigh.mono fun s hs => (hcont f hf s (interior_subset hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hneigh hm
    ((hcont f hf t htI).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hcont df hdf t htI).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs =>
      hL ⟨(⟨s, interior_subset hs⟩, x), mem_univ _, rfl⟩)
    (integrable_const L)
    (Filter.Eventually.of_forall fun x s hs => hd s hs x)).2

private theorem heat_covD_lift (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (heat_lift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (heat_lift u) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (heat_lift (fun t => covD act (B t) j (u t))) (Icc a b ×ˢ univ) := by
  let project := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hBcomponent := heat_comp_lift project hB
  have hAction := act.toContinuousBilinearMap.contDiff.comp_contDiffOn hBcomponent
  exact (heat_partial_lift hab hu j).add (hAction.clm_apply (hu.of_le (by simp)))

private theorem eq_zero_of_isClassicalSolOn_covLap (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hAct : ∀ (X : 𝔤) (u v : V), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift B) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun t => covLap act (B t)) (Icc a b) u)
    (hu0 : u a = 0) : ∀ t ∈ Icc a b, u t = 0 := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let density (t : ℝ) (x : Torus2) := inner ℝ (u t x) (u t x)
  let rate (t : ℝ) (x : Torus2) := 2 * inner ℝ (covLap act (B t) (u t) x) (u t x)
  let energy (t : ℝ) := ∫ x, density t x
  have hULift : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift u) (I ×ˢ univ) := hu.1
  have hUC := heat_continuous_slab hULift.continuousOn
  have hDensity : Continuous (fun q : I × Torus2 => density q.1 q.2) :=
    hUC.inner hUC
  have hLapLift : ContDiffOn ℝ 0 (heat_lift (fun t => covLap act (B t) (u t))) (I ×ˢ univ) := by
    have hSecond (j : Fin 2) : ContDiffOn ℝ 0
        (heat_lift (fun t => covD act (B t) j (covD act (B t) j (u t)))) (I ×ˢ univ) := by
      apply heat_covD_lift act hab (hB.of_le (by simp))
      simpa only [zero_add] using
        heat_covD_lift act hab (m := 1) (hB.of_le (by simp)) (hULift.of_le (by simp)) j
    change ContDiffOn ℝ 0
      (fun q : ℝ × (Fin 2 → ℝ) => covLap act (B q.1) (u q.1) (torusProj q.2)) (I ×ˢ univ)
    simp only [covLap, Fin.sum_univ_two]
    exact (hSecond 0).add (hSecond 1)
  have hRate : Continuous (fun q : I × Torus2 => rate q.1 q.2) :=
    continuous_const.mul ((heat_continuous_slab hLapLift.continuousOn).inner hUC)
  have hPointwise (t : ℝ) (ht : t ∈ interior I) (x : Torus2) :
      HasDerivAt (fun s => density s x) (rate t x) t := by
    have h := (hu.2 t ht x).inner ℝ (hu.2 t ht x)
    convert h using 1
    simp only [rate, two_mul]
    rw [real_inner_comm (u t x) (covLap act (B t) (u t) x)]
  have hEDeriv (t : ℝ) (ht : t ∈ interior I) :
      HasDerivAt energy (∫ x, rate t x) t :=
    heat_integral_derivative hDensity hRate hPointwise ht
  have hEnergy : AntitoneOn energy I := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (heat_continuous_integral hDensity)
    · intro t ht
      exact (hEDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hEDeriv t ht).deriv]
      simp only [rate, integral_const_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (integral_inner_covLap_nonpos act hAct
          (heat_slice (hB.of_le (by simp)) (interior_subset ht))
          (heat_slice (hULift.of_le (by simp)) (interior_subset ht)))
  have hEInitial : energy a = 0 := by
    simp only [energy, density, hu0, Pi.zero_apply, inner_zero_left, integral_zero]
  intro t ht
  have hEnonneg : 0 ≤ energy t := integral_nonneg fun _ => real_inner_self_nonneg
  have hEle := hEnergy (left_mem_Icc.mpr hab.le) ht ht.1
  rw [hEInitial] at hEle
  have hEz := le_antisymm hEle hEnonneg
  have hDc : Continuous (density t) :=
    hDensity.comp ((continuous_const (y := (⟨t, ht⟩ : I))).prodMk continuous_id)
  have hDz := (integral_eq_zero_iff_of_nonneg
    (fun _ => real_inner_self_nonneg)
    (hDc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hEz
  have hEq := (hDc.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hDz
  funext x
  exact inner_self_eq_zero.mp (congrFun hEq x)

/-- Classical solutions of the covariant scalar heat equation agree on a closed positive-time
slab. -/
theorem eqOn_isClassicalSolOn_covLap (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hAct : ∀ (X : 𝔤) (u v : V), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u v : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun t => covLap act (B t)) (Icc a b) u)
    (hv : IsClassicalSolOn (fun t => covLap act (B t)) (Icc a b) v)
    (huv : u a = v a) : EqOn u v (Icc a b) := by
  have hw : IsClassicalSolOn (fun t => covLap act (B t)) (Icc a b) (u - v) := by
    refine ⟨hu.1.sub hv.1, ?_⟩
    intro t ht x
    have htI := interior_subset ht
    have hUlift : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift u) (Icc a b ×ˢ univ) := hu.1
    have hVlift : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift v) (Icc a b ×ˢ univ) := hv.1
    have hsub := covLap_sub_of_contDiff act
      (heat_slice (hB.of_le (by simp)) htI)
      (heat_slice (hUlift.of_le (by simp)) htI)
      (heat_slice (hVlift.of_le (by simp)) htI)
    change HasDerivAt (fun r => u r x - v r x) (covLap act (B t) (u t - v t) x) t
    rw [hsub, Pi.sub_apply]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  have hw0 : (u - v) a = 0 := by simp only [Pi.sub_apply, huv, sub_self]
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_isClassicalSolOn_covLap act hAct hab hB hw hw0 t ht)

/-- Smooth operator kernels on the torus are determined by their integrals against smooth test
data. -/
theorem eq_of_integral_kernel_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K K' : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (hK' : ContDiff ℝ (⊤ : ℕ∞) (K' ∘ torusProj))
    (h : ∀ φ : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) →
      (∫ x, K x (φ x)) = ∫ x, K' x (φ x)) :
    K = K' := by
  funext y
  apply ContinuousLinearMap.ext
  intro u
  let v := K y u - K' y u
  let f (x : Torus2) := inner ℝ v ((K x - K' x) u)
  let φ (x : Torus2) := f x • u
  have hu : ContDiff ℝ (⊤ : ℕ∞) ((fun x => (K x - K' x) u) ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ E u).contDiff.comp (hK.sub hK')
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (innerSL ℝ v).contDiff.comp hu
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) :=
    hf.smul_const u
  have hfc : Continuous f := continuous_of_continuous_comp_torusProj hf.continuous
  have hφc : Continuous φ := continuous_of_continuous_comp_torusProj hφ.continuous
  have hKc : Continuous K := continuous_of_continuous_comp_torusProj hK.continuous
  have hK'c : Continuous K' := continuous_of_continuous_comp_torusProj hK'.continuous
  have hI : Integrable (fun x => K x (φ x)) volume :=
    (hKc.clm_apply hφc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI' : Integrable (fun x => K' x (φ x)) volume :=
    (hK'c.clm_apply hφc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hIdiff : Integrable (fun x => (K x - K' x) (φ x)) volume :=
    (hI.sub hI').congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, sub_apply])
  have hzero : (∫ x, (K x - K' x) (φ x)) = 0 := by
    simp_rw [sub_apply, integral_sub hI hI', h φ hφ, sub_self]
  have hsq : (∫ x, f x ^ 2) = 0 := by
    calc
      (∫ x, f x ^ 2) = ∫ x, innerSL ℝ v ((K x - K' x) (φ x)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          simp only [φ, map_smul, innerSL_apply_apply, smul_eq_mul, pow_two, f]
      _ = innerSL ℝ v (∫ x, (K x - K' x) (φ x)) :=
        (innerSL ℝ v).integral_comp_comm hIdiff
      _ = 0 := by rw [hzero, map_zero]
  have hsqc : Continuous (fun x => f x ^ 2) := hfc.pow 2
  have hsqae := (integral_eq_zero_iff_of_nonneg
    (fun x => show 0 ≤ f x ^ 2 from sq_nonneg _)
    (hsqc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hsq
  have hsqy : f y ^ 2 = 0 :=
    congrFun ((hsqc.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hsqae) y
  have hinner : inner ℝ v v = 0 := by
    simpa only [f, v, sub_apply] using sq_eq_zero_iff.mp hsqy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Classical uniqueness on positive-time slabs identifies their fundamental solutions. -/
theorem IsFundamentalSolOn.eqOn_of_classical_unique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T : ℝ}
    {p p' : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hp' : IsFundamentalSolOn L T p')
    (hUnique : ∀ s ∈ Set.Ioo 0 T, ∀ u v,
      IsClassicalSolOn L (Set.Icc s T) u → IsClassicalSolOn L (Set.Icc s T) v →
        u s = v s → ∀ t ∈ Set.Ioc s T, u t = v t)
    (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    p s y t x = p' s y t x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let q (η : Fin 2 → ℝ) := (s, η, t, ξ)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
  have hmaps : Set.MapsTo q Set.univ
      {q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T} :=
    fun _ _ => ⟨hs, hst, ht⟩
  have hpSlice : ContDiff ℝ (⊤ : ℕ∞) ((fun y => p s y t (torusProj ξ)) ∘ torusProj) :=
    contDiffOn_univ.mp (hp.1.comp hq.contDiffOn hmaps)
  have hp'Slice : ContDiff ℝ (⊤ : ℕ∞) ((fun y => p' s y t (torusProj ξ)) ∘ torusProj) :=
    contDiffOn_univ.mp (hp'.1.comp hq.contDiffOn hmaps)
  have hTest : ∀ φ : Torus2 → E, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj) →
      (∫ z, p s z t (torusProj ξ) (φ z)) = ∫ z, p' s z t (torusProj ξ) (φ z) := by
    intro φ hφ
    have hsT : s ∈ Set.Ioo 0 T := ⟨hs, hst.trans_le ht⟩
    have htT : t ∈ Set.Ioc s T := ⟨hst, ht⟩
    obtain ⟨u, hu, hu0, huRep⟩ := hp.2 s hsT φ hφ
    obtain ⟨v, hv, hv0, hvRep⟩ := hp'.2 s hsT φ hφ
    calc
      (∫ z, p s z t (torusProj ξ) (φ z)) = u t (torusProj ξ) := (huRep t htT _).symm
      _ = v t (torusProj ξ) := congrFun (hUnique s hsT u v hu hv (hu0.trans hv0.symm) t htT) _
      _ = ∫ z, p' s z t (torusProj ξ) (φ z) := hvRep t htT _
  exact congrFun (eq_of_integral_kernel_apply_eq hpSlice hp'Slice hTest) y

/-- The scalar covariant heat kernel is unique on its positive-time domain. -/
theorem isCovHeatKernel_unique_on (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    ∀ p p', IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p' →
      ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
        p s y t x = p' s y t x := by
  intro p p' hp hp' s y t x hs hst ht
  let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  have hskew (X : 𝔤) (u v : V) : inner ℝ (act X u) v = -inner ℝ u (act X v) :=
    S.inner_rhoStar_left X u v
  have hClassical (r : ℝ) (hr : r ∈ Ioo 0 T) (u v : ℝ → Torus2 → V)
      (hu : IsClassicalSolOn (fun t => covLap act (B t)) (Icc r T) u)
      (hv : IsClassicalSolOn (fun t => covLap act (B t)) (Icc r T) v) (h0 : u r = v r)
      (z : ℝ) (hz : z ∈ Ioc r T) : u z = v z := by
    have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc r T ×ˢ univ) :=
      hB.1.mono fun _ hq => ⟨⟨hr.1.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
    exact eqOn_isClassicalSolOn_covLap act hskew hr.2 hSmooth hu hv h0 ⟨hz.1.le, hz.2⟩
  exact IsFundamentalSolOn.eqOn_of_classical_unique hp hp' hClassical s y t x hs hst ht

/-- Spatial regularity for the sum of two covariant second derivatives. -/
theorem contDiff_covLap_comp_torusProj (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → V} {m : ℕ∞ω}
    (hA : ContDiff ℝ (m + 1) (A ∘ torusProj))
    (hu : ContDiff ℝ (m + 1 + 1) (u ∘ torusProj)) :
    ContDiff ℝ m (covLap act A u ∘ torusProj) := by
  have hTerm (j : Fin 2) : ContDiff ℝ m (covD act A j (covD act A j u) ∘ torusProj) :=
    contDiff_covD_comp_torusProj act (hA.of_le (by simp))
      (contDiff_covD_comp_torusProj act hA hu j) j
  change ContDiff ℝ m (fun x => covLap act A u (torusProj x))
  simp only [covLap, Fin.sum_univ_two]
  exact (hTerm 0).add (hTerm 1)

/-- The componentwise covariant Laplacian is dissipative on one-forms. -/
theorem integral_inner_covLapOneForm_nonpos (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    (hAct : ∀ (X : 𝔤) (u v : V), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj)) :
    (∫ x, inner ℝ (covLapOneForm act A u x) (u x)) ≤ 0 := by
  let component (j : Fin 2) (x : Torus2) := u x j
  have hComponent (j : Fin 2) : ContDiff ℝ 2 (component j ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => V) j).contDiff.comp hu
  have hTermContinuous (j : Fin 2) : Continuous (covLap act A (component j)) := by
    apply continuous_of_continuous_comp_torusProj
    apply (contDiff_covLap_comp_torusProj act (m := 0)
      (by simpa only [zero_add] using hA) ?_).continuous
    simpa only [zero_add, one_add_one_eq_two] using hComponent j
  have hInt (j : Fin 2) :
      Integrable (fun x => inner ℝ (covLap act A (component j) x) (component j x)) volume := by
    have hc : Continuous (fun x => inner ℝ (covLap act A (component j) x) (component j x)) :=
      (hTermContinuous j).inner (continuous_of_continuous_comp_torusProj (hComponent j).continuous)
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hNonpos (j : Fin 2) :
      (∫ x, inner ℝ (covLap act A (component j) x) (component j x)) ≤ 0 :=
    integral_inner_covLap_nonpos act hAct hA (hComponent j)
  simp only [PiLp.inner_apply, covLapOneForm, Fin.sum_univ_two]
  rw [integral_add (hInt 0) (hInt 1)]
  exact add_nonpos (hNonpos 0) (hNonpos 1)

private noncomputable def curvatureActionCLM (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) :
    (Fin 2 → Fin 2 → 𝔤) →L[ℝ] OneFormVal V →L[ℝ] OneFormVal V :=
  (LinearMap.mk₂ ℝ (fun F u => WithLp.toLp 2 (fun j => ∑ l : Fin 2, act (F j l) (u l)))
    (fun F G u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l + G j l) (u l)) =
        (∑ l : Fin 2, act (F j l) (u l)) + ∑ l : Fin 2, act (G j l) (u l)
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib])
    (fun c F u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (c • F j l) (u l)) = c • ∑ l : Fin 2, act (F j l) (u l)
      simp only [map_smul, LinearMap.smul_apply, Finset.smul_sum])
    (fun F u v => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l) (u l + v l)) =
        (∑ l : Fin 2, act (F j l) (u l)) + ∑ l : Fin 2, act (F j l) (v l)
      simp only [map_add, Finset.sum_add_distrib])
    (fun c F u => by
      apply PiLp.ext
      intro j
      change (∑ l : Fin 2, act (F j l) (c • u l)) = c • ∑ l : Fin 2, act (F j l) (u l)
      simp only [map_smul, Finset.smul_sum])).toContinuousBilinearMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem curvatureActionCLM_apply (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (u : OneFormVal W) :
    curvatureActionCLM act (curvature S A x) u = curvAct S act A x u :=
  rfl

private theorem heat_curvature_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (heat_lift B) (Icc a b ×ˢ univ)) (j k : Fin 2) :
    ContDiffOn ℝ 0 (heat_lift (fun t x => curvature S (B t) x j k)) (Icc a b ×ˢ univ) := by
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hPart (j : Fin 2) :=
    heat_comp_lift (proj j) hB
  have hBracket : ContDiffOn ℝ 0
      (heat_lift (fun t x => S.bracket (B t x j) (B t x k))) (Icc a b ×ˢ univ) :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hPart j).of_le (by simp))).clm_apply ((hPart k).of_le (by simp))
  exact ((heat_partial_lift hab (hPart k) j).sub
    (heat_partial_lift hab (hPart j) k)).add hBracket

private theorem heat_covLap_lift (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (heat_lift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1 + 1) (heat_lift u) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (heat_lift (fun t => covLap act (B t) (u t))) (Icc a b ×ˢ univ) := by
  have hTerm (j : Fin 2) : ContDiffOn ℝ m
      (heat_lift (fun t => covD act (B t) j (covD act (B t) j (u t)))) (Icc a b ×ˢ univ) :=
    heat_covD_lift act hab (hB.of_le (by simp)) (heat_covD_lift act hab hB hu j) j
  change ContDiffOn ℝ m
    (fun q : ℝ × (Fin 2 → ℝ) => covLap act (B q.1) (u q.1) (torusProj q.2)) (Icc a b ×ˢ univ)
  simp only [covLap, Fin.sum_univ_two]
  exact (hTerm 0).add (hTerm 1)

private theorem heat_covLapOneForm_continuous (act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal V}
    (hB : ContDiffOn ℝ 1 (heat_lift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (heat_lift u) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => covLapOneForm act (B q.1) (u q.1) q.2) := by
  have hComponent (j : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      covLap act (B q.1) (fun x => u q.1 x j) q.2) := by
    let projection := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => V) j
    have hProj : ContDiffOn ℝ 2 (heat_lift (fun t x => u t x j)) (Icc a b ×ˢ univ) :=
      heat_comp_lift projection hu
    apply heat_continuous_slab (I := Icc a b)
      (f := fun t => covLap act (B t) (fun x => u t x j))
    apply (heat_covLap_lift act hab (m := 0) (by simpa only [zero_add] using hB) ?_).continuousOn
    simpa only [zero_add, one_add_one_eq_two] using hProj
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => V)).comp (continuous_pi hComponent)

private theorem heat_curvature_continuous (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (heat_lift B) (Icc a b ×ˢ univ)) :
    Continuous (fun q : Icc a b × Torus2 => curvature S (B q.1) q.2) := by
  have hCurv (j k : Fin 2) : Continuous (fun q : Icc a b × Torus2 =>
      curvature S (B q.1) q.2 j k) :=
    heat_continuous_slab (heat_curvature_lift S hab hB j k).continuousOn
  exact continuous_pi fun j => continuous_pi (hCurv j)

private theorem heat_covLapCurv_energy_bound (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    (hAct : ∀ (X : 𝔤) (u v : W), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → OneFormVal W}
    (hB : ContDiffOn ℝ 1 (heat_lift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ 2 (heat_lift u) (Icc a b ×ˢ univ)) :
    ∃ C : ℝ,
      Continuous (fun q : Icc a b × Torus2 => covLapCurv S act (B q.1) (u q.1) q.2) ∧
      ∀ t ∈ Icc a b, (∫ x, inner ℝ (covLapCurv S act (B t) (u t) x) (u t x))
        ≤ C * ∫ x, inner ℝ (u t x) (u t x) := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (q : I × Torus2) := curvature S (B q.1) q.2
  let R (q : I × Torus2) := curvatureActionCLM act (F q)
  have hF : Continuous F := heat_curvature_continuous S hab hB
  have hR : Continuous R := (curvatureActionCLM act).continuous.comp hF
  have hUC := heat_continuous_slab hu.continuousOn
  have hLap := heat_covLapOneForm_continuous act hab hB hu
  have hLower0 : Continuous (fun q : I × Torus2 =>
      curvAct S act (B q.1) q.2 (u q.1 q.2)) := by
    simpa only [R, F, curvatureActionCLM_apply] using hR.clm_apply hUC
  have hLower : Continuous (fun q : I × Torus2 =>
      (2 : ℝ) • curvAct S act (B q.1) q.2 (u q.1 q.2)) :=
    (continuous_const (y := (2 : ℝ))).smul hLower0
  let Sphere := Metric.sphere (0 : OneFormVal W) 1
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hOnSphere : Continuous (fun z : (I × Torus2) × Sphere => ‖R z.1 (z.2 : OneFormVal W)‖) :=
    ((hR.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)).norm
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hOnSphere.continuousOn
  let K := max M 0
  have hOpBound (q : I × Torus2) (w : OneFormVal W) : ‖R q w‖ ≤ K * ‖w‖ := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, norm_zero, mul_zero, le_refl]
    let e : Sphere := ⟨‖w‖⁻¹ • w, by
      simp only [Sphere, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg (norm_nonneg w)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)⟩
    have hUnit : ‖R q (e : OneFormVal W)‖ ≤ K :=
      (hM ⟨(q, e), mem_univ _, rfl⟩).trans (le_max_left _ _)
    have hScale : ‖w‖ • (e : OneFormVal W) = w := by
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    calc
      ‖R q w‖ = ‖R q (‖w‖ • (e : OneFormVal W))‖ := by rw [hScale]
      _ = ‖w‖ * ‖R q (e : OneFormVal W)‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
      _ ≤ K * ‖w‖ := by
        rw [mul_comm ‖w‖]
        exact mul_le_mul_of_nonneg_right hUnit (norm_nonneg w)
  refine ⟨2 * K, ?_, ?_⟩
  · exact hLap.add hLower
  intro t ht
  let q (x : Torus2) : I × Torus2 := (⟨t, ht⟩, x)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  have hLapInt : Integrable (fun x => inner ℝ (covLapOneForm act (B t) (u t) x) (u t x)) volume :=
    ((hLap.comp hq).inner (hUC.comp hq)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPotInt : Integrable (fun x => inner ℝ ((2 : ℝ) • curvAct S act (B t) x (u t x)) (u t x))
      volume :=
    ((hLower.comp hq).inner (hUC.comp hq)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hDensity : Continuous (fun x => inner ℝ (u t x) (u t x)) :=
    (hUC.comp hq).inner (hUC.comp hq)
  have hBoundInt : Integrable (fun x => (2 * K) * inner ℝ (u t x) (u t x)) volume :=
    (continuous_const.mul hDensity).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPointwise (x : Torus2) :
      inner ℝ ((2 : ℝ) • curvAct S act (B t) x (u t x)) (u t x) ≤
        (2 * K) * inner ℝ (u t x) (u t x) := by
    have hV := hOpBound (q x) (u t x)
    have hInner := (le_abs_self (inner ℝ (R (q x) (u t x)) (u t x))).trans
      (abs_real_inner_le_norm (R (q x) (u t x)) (u t x))
    rw [← curvatureActionCLM_apply]
    change inner ℝ ((2 : ℝ) • R (q x) (u t x)) (u t x) ≤ _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    calc
      (2 : ℝ) * inner ℝ (R (q x) (u t x)) (u t x) ≤
          2 * (‖R (q x) (u t x)‖ * ‖u t x‖) := mul_le_mul_of_nonneg_left hInner (by norm_num)
      _ ≤ 2 * ((K * ‖u t x‖) * ‖u t x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (norm_nonneg _)) (by norm_num)
      _ = (2 * K) * ‖u t x‖ ^ 2 := by ring
  have hLapNonpos :=
    integral_inner_covLapOneForm_nonpos act hAct (heat_slice hB ht) (heat_slice hu ht)
  have hPotBound := integral_mono hPotInt hBoundInt hPointwise
  simp only [covLapCurv, inner_add_left]
  rw [integral_add hLapInt hPotInt, ← zero_add ((2 * K) * ∫ x, inner ℝ (u t x) (u t x)),
    ← integral_const_mul]
  exact add_le_add hLapNonpos hPotBound

private theorem heat_zero_energy {E : ℝ → ℝ} {a b C : ℝ}
    (hE : ContinuousOn E (Icc a b)) (ha : E a = 0) (hab : a ≤ b)
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hderiv : ∀ t ∈ interior (Icc a b), ∃ v, HasDerivAt E v t ∧ v ≤ C * E t) :
    ∀ t ∈ Icc a b, E t = 0 := by
  let w : ℝ → ℝ := fun t => Real.exp (-C * t)
  have hw (t : ℝ) : HasDerivAt w (-C * w t) t := by
    have hd := (Real.hasDerivAt_exp (-C * t)).comp t ((hasDerivAt_id t).const_mul (-C))
    change HasDerivAt w (w t * (-C * 1)) t at hd
    simpa only [mul_one, mul_comm] using hd
  have hd (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      ∃ v, HasDerivAt (fun s => w s * E s) v t ∧ v ≤ 0 := by
    obtain ⟨v, hv, hle⟩ := hderiv t ht
    refine ⟨_, (hw t).mul hv, ?_⟩
    have hp : 0 ≤ w t := (Real.exp_pos _).le
    have hm := mul_le_mul_of_nonneg_left hle hp
    linarith only [hm, show -C * w t * E t + w t * (C * E t) = 0 by ring]
  have hanti : AntitoneOn (fun s => w s * E s) (Icc a b) := by
    have hwc : Continuous w := by fun_prop
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hwc.continuousOn.mul hE)
    · intro t ht
      obtain ⟨_, hv, _⟩ := hd t ht
      exact hv.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hv, hle⟩ := hd t ht
      change deriv (fun s => w s * E s) t ≤ 0
      rwa [hv.deriv]
  intro t ht
  have hle := hanti (left_mem_Icc.mpr hab) ht ht.1
  change w t * E t ≤ w a * E a at hle
  rw [ha, mul_zero] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (Real.exp_pos _)) (hnonneg t ht)

private theorem eq_zero_of_isClassicalSolOn_energy_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b C : ℝ} (hab : a ≤ b)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn L (Icc a b) u)
    (hOp : Continuous (fun q : Icc a b × Torus2 => L q.1 (u q.1) q.2))
    (hEnergyLe : ∀ t ∈ Icc a b, (∫ x, inner ℝ (L t (u t) x) (u t x))
      ≤ C * ∫ x, inner ℝ (u t x) (u t x))
    (hu0 : u a = 0) : ∀ t ∈ Icc a b, u t = 0 := by
  let I := Icc a b
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let density (t : ℝ) (x : Torus2) := inner ℝ (u t x) (u t x)
  let rate (t : ℝ) (x : Torus2) := 2 * inner ℝ (L t (u t) x) (u t x)
  let energy (t : ℝ) := ∫ x, density t x
  have hUC := heat_continuous_slab (f := u) hu.1.continuousOn
  have hDensity : Continuous (fun q : I × Torus2 => density q.1 q.2) :=
    hUC.inner hUC
  have hRate : Continuous (fun q : I × Torus2 => rate q.1 q.2) :=
    continuous_const.mul (hOp.inner hUC)
  have hPointwise (t : ℝ) (ht : t ∈ interior I) (x : Torus2) :
      HasDerivAt (fun s => density s x) (rate t x) t := by
    have h := (hu.2 t ht x).inner ℝ (hu.2 t ht x)
    convert h using 1
    simp only [rate, two_mul]
    rw [real_inner_comm (u t x) (L t (u t) x)]
  have hEDeriv (t : ℝ) (ht : t ∈ interior I) :
      HasDerivAt energy (∫ x, rate t x) t :=
    heat_integral_derivative hDensity hRate hPointwise ht
  have hEInitial : energy a = 0 := by
    simp only [energy, density, hu0, Pi.zero_apply, inner_zero_left, integral_zero]
  have hENonneg (t : ℝ) (_ : t ∈ I) : 0 ≤ energy t :=
    integral_nonneg fun _ => real_inner_self_nonneg
  have hEz := heat_zero_energy (C := 2 * C) (heat_continuous_integral hDensity)
    hEInitial hab hENonneg (fun t ht => ⟨_, hEDeriv t ht, by
      simp only [rate, integral_const_mul]
      calc
        (2 : ℝ) * (∫ x, inner ℝ (L t (u t) x) (u t x)) ≤ 2 * (C * energy t) :=
          mul_le_mul_of_nonneg_left (hEnergyLe t (interior_subset ht)) (by norm_num)
        _ = (2 * C) * energy t := by ring⟩)
  intro t ht
  have hDc : Continuous (density t) :=
    hDensity.comp ((continuous_const (y := (⟨t, ht⟩ : I))).prodMk continuous_id)
  have hDz := (integral_eq_zero_iff_of_nonneg
    (fun _ => real_inner_self_nonneg)
    (hDc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp (hEz t ht)
  have hEq := (hDc.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp hDz
  funext x
  exact inner_self_eq_zero.mp (congrFun hEq x)

private theorem covLapCurv_sub_of_contDiff (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    {A : Torus2 → OneFormVal 𝔤} {u v : Torus2 → OneFormVal W}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (hv : ContDiff ℝ 2 (v ∘ torusProj)) :
    covLapCurv S act A (u - v) = covLapCurv S act A u - covLapCurv S act A v := by
  funext x
  have hLap : covLapOneForm act A (u - v) x =
      covLapOneForm act A u x - covLapOneForm act A v x := by
    apply PiLp.ext
    intro j
    let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) j
    have huj : ContDiff ℝ 2 ((fun y => u y j) ∘ torusProj) := proj.contDiff.comp hu
    have hvj : ContDiff ℝ 2 ((fun y => v y j) ∘ torusProj) := proj.contDiff.comp hv
    exact congrFun (covLap_sub_of_contDiff act hA huj hvj) x
  simp only [covLapCurv, hLap, Pi.sub_apply, ← curvatureActionCLM_apply, map_sub, smul_sub]
  abel

/-- Classical solutions for the covariant one-form heat equation agree on a closed time slab. -/
theorem eqOn_isClassicalSolOn_covLapCurv (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] W →ₗ[ℝ] W)
    (hAct : ∀ (X : 𝔤) (u v : W), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u v : ℝ → Torus2 → OneFormVal W}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc a b ×ˢ univ))
    (hu : IsClassicalSolOn (fun t => covLapCurv S act (B t)) (Icc a b) u)
    (hv : IsClassicalSolOn (fun t => covLapCurv S act (B t)) (Icc a b) v)
    (huv : u a = v a) : EqOn u v (Icc a b) := by
  have hw : IsClassicalSolOn (fun t => covLapCurv S act (B t)) (Icc a b) (u - v) := by
    refine ⟨hu.1.sub hv.1, ?_⟩
    intro t ht x
    have htI := interior_subset ht
    have hUlift : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift u) (Icc a b ×ˢ univ) := hu.1
    have hVlift : ContDiffOn ℝ (⊤ : ℕ∞) (heat_lift v) (Icc a b ×ˢ univ) := hv.1
    have hsub := covLapCurv_sub_of_contDiff S act
      (heat_slice (hB.of_le (by simp)) htI)
      (heat_slice (hUlift.of_le (by simp)) htI)
      (heat_slice (hVlift.of_le (by simp)) htI)
    change HasDerivAt (fun r => u r x - v r x) (covLapCurv S act (B t) (u t - v t) x) t
    rw [hsub, Pi.sub_apply]
    exact (hu.2 t ht x).sub (hv.2 t ht x)
  have hw0 : (u - v) a = 0 := by simp only [Pi.sub_apply, huv, sub_self]
  obtain ⟨C, hOp, hEnergy⟩ := heat_covLapCurv_energy_bound S act hAct hab
    (hB.of_le (by simp)) (u := u - v) (hw.1.of_le (by simp))
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_isClassicalSolOn_energy_le hab.le hw hOp hEnergy hw0 t ht)

/-- The curvature heat kernel is unique on its positive-time domain. -/
theorem isCovHeatKernelCurv_unique_on (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    ∀ q q', IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernelCurv S S.bracket T B q' →
      ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
        q s y t x = q' s y t x := by
  intro q q' hq hq' s y t x hs hst ht
  have hClassical (r : ℝ) (hr : r ∈ Ioo 0 T) (u v : ℝ → Torus2 → OneFormVal 𝔤)
      (hu : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc r T) u)
      (hv : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Icc r T) v) (h0 : u r = v r)
      (z : ℝ) (hz : z ∈ Ioc r T) : u z = v z := by
    have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc r T ×ˢ univ) :=
      hB.1.mono fun _ hq => ⟨⟨hr.1.trans_le hq.1.1, hq.1.2⟩, hq.2⟩
    exact eqOn_isClassicalSolOn_covLapCurv S S.bracket S.inner_bracket_left hr.2 hSmooth
      hu hv h0 ⟨hz.1.le, hz.2⟩
  exact IsFundamentalSolOn.eqOn_of_classical_unique hq hq' hClassical s y t x hs hst ht

end YangMillsGlobal

end
