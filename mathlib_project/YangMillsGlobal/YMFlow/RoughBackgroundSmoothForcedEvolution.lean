/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet

import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernel
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.YMFlow.FlatHeat.MildSolution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Smooth approximation of the spatial force and its forced heat evolution -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology unitInterval

namespace YangMillsGlobal

section ForceApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance : NormedAddCommGroup (torusC1Submodule E) :=
  AddSubgroupClass.normedAddCommGroup (torusC1Submodule E)
noncomputable local instance : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

private theorem exists_smooth_flatHeatC1_approx (u : torusC1Submodule E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ‖flatHeatC1 r u - u‖ < ε := by
  have hLim : Tendsto (fun s : ℝ => flatHeatC1 s u) (𝓝[>] 0) (𝓝 u) := by
    have h := (continuousOn_flatHeatC1 u).continuousWithinAt (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    rw [ContinuousWithinAt, flatHeatC1_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hLimVal : Tendsto (fun r : ℝ => (flatHeatC1 r u).val) (𝓝[>] 0) (𝓝 u.val) :=
    (continuous_subtype_val.tendsto u).comp hLim
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (flatHeatC1 r u).val u.val < ε :=
    (Metric.tendsto_nhds.mp hLimVal) ε hε
  have h := hn.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0)
  obtain ⟨r, hr, hr₀⟩ := h.exists
  refine ⟨r, hr₀, ?_⟩
  change ‖(flatHeatC1 r u).val - u.val‖ < ε
  simpa only [dist_eq_norm] using hr

/-- Continuous time paths of torus first jets are uniformly approximated
in their genuine graph norm by jointly smooth fields. This controls
both values and spatial derivatives on the full closed unit slab. -/
theorem exists_jointSmooth_torusFirstJet_approx (J : C(I, torusC1Submodule E))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → torusC1Submodule E,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (G p.1).1.1 (torusProj p.2)) ∧
      ∀ t : I, ‖G t - J t‖ < ε := by
  have hn : ∀ᶠ n in atTop, dist (bernsteinApproximation n J) J < ε / 2 :=
    (Metric.tendsto_nhds.mp (bernsteinApproximation_uniform J)) (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hn.exists
  have hN : ‖bernsteinApproximation n J - J‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hn
  have hs (k : Fin (n + 1)) := exists_smooth_flatHeatC1_approx (J (bernstein.z k)) (half_pos hε)
  choose r hr hR using hs
  let q (k : Fin (n + 1)) := flatHeatC1 (r k) (J (bernstein.z k))
  let w (k : Fin (n + 1)) (s : ℝ) :=
    (n.choose k : ℝ) * s ^ k.val * (1 - s) ^ (n - k.val)
  let G (s : ℝ) := ∑ k, w k s • q k
  refine ⟨G, ?_, ?_⟩
  · have e (s : ℝ) : (G s).1.1 = ∑ k, w k s • (q k).1.1 := by
      rw [← torusC1ValueCLM_apply]
      change torusC1ValueCLM (∑ k, w k s • q k) = _
      simp only [map_sum, map_smul, torusC1ValueCLM_apply]
    simp only [e, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    apply ContDiff.sum
    intro k _
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => p.1) := contDiff_fst
    have hn : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ × (Fin 2 → ℝ) => (n.choose k : ℝ)) :=
      contDiff_const
    have hwt : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => w k p.1) :=
      (hn.mul (hx.pow k.val)).mul ((contDiff_const.sub hx).pow (n - k.val))
    have hqx : ContDiff ℝ (⊤ : ℕ∞) ((q k).1.1 ∘ torusProj) := by
      change ContDiff ℝ (⊤ : ℕ∞) ((flatHeatC1 (r k) (J (bernstein.z k))).1.1 ∘ torusProj)
      rw [flatHeatC1_value]
      exact contDiff_flatHeatOperator_apply (hr k) (J (bernstein.z k)).1.1
    exact hwt.smul (hqx.comp contDiff_snd)
  · intro t
    have hw (k : Fin (n + 1)) : w k t = bernstein n k t := (bernstein_apply n k t).symm
    have hG : G t - bernsteinApproximation n J t =
        ∑ k : Fin (n + 1), bernstein n k t • (q k - J (bernstein.z k)) := by
      simp only [G, hw, bernsteinApproximation.apply, smul_sub, Finset.sum_sub_distrib]
    have hG' : ‖G t - bernsteinApproximation n J t‖ ≤ ε / 2 := calc
      _ ≤ ∑ k : Fin (n + 1), ‖bernstein n k t • (q k - J (bernstein.z k))‖ := by
        rw [hG]
        exact norm_sum_le _ _
      _ ≤ ∑ k : Fin (n + 1), bernstein n k t * (ε / 2) := by
        apply Finset.sum_le_sum
        intro k _
        change ‖bernstein n k t • (q k - J (bernstein.z k)).val‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (hR k).le bernstein_nonneg
      _ = ε / 2 := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
    have ht : ‖bernsteinApproximation n J t - J t‖ < ε / 2 :=
      ((bernsteinApproximation n J - J).norm_coe_le_norm t).trans_lt hN
    calc
      _ ≤ ‖G t - bernsteinApproximation n J t‖ + ‖bernsteinApproximation n J t - J t‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hG' ht
      _ = ε := by ring

/-- The same graph-norm approximation on any nontrivial closed real slab. -/
theorem exists_jointSmooth_torusFirstJet_approx_on_slab {a b : ℝ} (hab : a < b)
    (J : C(Icc a b, torusC1Submodule E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → torusC1Submodule E,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (G p.1).1.1 (torusProj p.2)) ∧
      ∀ t : Icc a b, ‖G t - J t‖ < ε := by
  let e := iccHomeoI a b hab
  let J' : C(I, torusC1Submodule E) := J.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨G, hG, hClose⟩ := exists_jointSmooth_torusFirstJet_approx J' hε
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      ((p.1 - a) / (b - a), p.2)) :=
    ((contDiff_fst.sub contDiff_const).div_const _).prodMk contDiff_snd
  refine ⟨fun s => G ((s - a) / (b - a)), hG.comp hφ, ?_⟩
  intro t
  have h := hClose (e t)
  have ht : (e t : ℝ) = ((t : ℝ) - a) / (b - a) := iccHomeoI_apply_coe a b hab t
  have hJ : J' (e t) = J t := by
    change J (e.symm (e t)) = J t
    rw [e.symm_apply_apply]
  simpa only [ht, hJ] using h

end ForceApproximation

section SmoothForcedEvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev AffineHeatState (E : Type*) := WithLp 2 (E × ℝ)

private noncomputable local instance affineHeatEndGroup (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : NormedAddCommGroup (F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

private noncomputable local instance affineHeatEndSpace (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] : NormedSpace ℝ (F →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

private noncomputable def affineHeatCoordinates :
    AffineHeatState E ≃L[ℝ] E × ℝ :=
  WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ

private noncomputable def affineHeatFirst : AffineHeatState E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp (affineHeatCoordinates (E := E)).toContinuousLinearMap

private noncomputable def affineHeatSecond : AffineHeatState E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (affineHeatCoordinates (E := E)).toContinuousLinearMap

private noncomputable def affineHeatInclusion : E →L[ℝ] AffineHeatState E :=
  (affineHeatCoordinates (E := E)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)

private noncomputable def affineHeatEmbedEnd :
    (E →L[ℝ] E) →L[ℝ] AffineHeatState E →L[ℝ] AffineHeatState E :=
  (ContinuousLinearMap.compL ℝ (AffineHeatState E) E (AffineHeatState E) affineHeatInclusion).comp
    ((ContinuousLinearMap.compL ℝ (AffineHeatState E) E E).flip affineHeatFirst)

private noncomputable def affineHeatEmbedForce :
    E →L[ℝ] AffineHeatState E →L[ℝ] AffineHeatState E :=
  (ContinuousLinearMap.compL ℝ (AffineHeatState E) E (AffineHeatState E) affineHeatInclusion).comp
    ((ContinuousLinearMap.smulRightL ℝ (AffineHeatState E) E) affineHeatSecond)

omit [FiniteDimensional ℝ E] in
private theorem affineHeatFirst_embedEnd (A : E →L[ℝ] E) (v : AffineHeatState E) :
    affineHeatFirst (affineHeatEmbedEnd A v) = A (affineHeatFirst v) :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem affineHeatSecond_embedEnd (A : E →L[ℝ] E) (v : AffineHeatState E) :
    affineHeatSecond (affineHeatEmbedEnd A v) = 0 :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem affineHeatFirst_embedForce (g : E) (v : AffineHeatState E) :
    affineHeatFirst (affineHeatEmbedForce g v) = affineHeatSecond v • g :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem affineHeatSecond_embedForce (g : E) (v : AffineHeatState E) :
    affineHeatSecond (affineHeatEmbedForce g v) = 0 :=
  rfl

private theorem torusPartial_affineCLM {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : Torus2 → V} (hf : Differentiable ℝ (f ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    torusPartial i (fun y => L (f y)) x = L (torusPartial i f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have h := L.hasFDerivAt.comp y (hf y).hasFDerivAt
  change HasFDerivAt ((fun z => L (f z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj (hf y), h.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem affineHeatOperator_second
    (B : Fin 2 → Torus2 → E →L[ℝ] E) (c : Torus2 → E →L[ℝ] E) (G : Torus2 → E)
    (hB : ∀ j, Differentiable ℝ (B j ∘ torusProj))
    {u : Torus2 → AffineHeatState E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    affineHeatSecond (torusDivergenceHeatOperator
      (fun j _ y => affineHeatEmbedEnd (B j y))
      (fun _ y => affineHeatEmbedEnd (c y) + affineHeatEmbedForce (G y)) 0 u x) =
      ∑ j, torusPartial j (torusPartial j (fun y => affineHeatSecond (u y))) x := by
  unfold torusDivergenceHeatOperator
  rw [map_add, map_add, ← torusLaplacian_continuousLinearMap affineHeatSecond hu]
  have hPartial (j : Fin 2) :
      torusPartial j (fun y => affineHeatEmbedEnd (B j y)) x =
        affineHeatEmbedEnd (torusPartial j (B j) x) :=
    torusPartial_affineCLM (V := E →L[ℝ] E) (W := AffineHeatState E →L[ℝ] AffineHeatState E)
      (affineHeatEmbedEnd (E := E)) (f := B j) (hB j) j x
  simp only [hPartial, map_sum, add_apply, sum_apply, map_add, affineHeatSecond_embedEnd,
    affineHeatSecond_embedForce, Finset.sum_const_zero, add_zero]

omit [FiniteDimensional ℝ E] in
private theorem affineHeatOperator_first
    (B : Fin 2 → Torus2 → E →L[ℝ] E) (c : Torus2 → E →L[ℝ] E) (G : Torus2 → E)
    (hB : ∀ j, Differentiable ℝ (B j ∘ torusProj))
    {u : Torus2 → AffineHeatState E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (x : Torus2) :
    affineHeatFirst (torusDivergenceHeatOperator
      (fun j _ y => affineHeatEmbedEnd (B j y))
      (fun _ y => affineHeatEmbedEnd (c y) + affineHeatEmbedForce (G y)) 0 u x) =
      torusDivergenceHeatOperator (fun j _ => B j) (fun _ => c) 0
        (fun y => affineHeatFirst (u y)) x + affineHeatSecond (u x) • G x := by
  unfold torusDivergenceHeatOperator
  rw [map_add, map_add, ← torusLaplacian_continuousLinearMap affineHeatFirst hu]
  have hPartial (j : Fin 2) :
      torusPartial j (fun y => affineHeatEmbedEnd (B j y)) x =
        affineHeatEmbedEnd (torusPartial j (B j) x) :=
    torusPartial_affineCLM (V := E →L[ℝ] E) (W := AffineHeatState E →L[ℝ] AffineHeatState E)
      (affineHeatEmbedEnd (E := E)) (f := B j) (hB j) j x
  simp only [hPartial, torusPartial_affineCLM (affineHeatFirst (E := E))
      (hu.differentiable (by norm_num)), map_sum,
    add_apply, sum_apply, map_add, affineHeatFirst_embedEnd,
    affineHeatFirst_embedForce]
  abel

/-- Smooth spatial coefficients and force on a closed slab give a genuine
smooth forced evolution with zero initial data. Its norm derivative at the
terminal face is taken within the interval. -/
theorem exists_smooth_forcedDivergenceHeatSlab_zero
    {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (G : ℝ → Torus2 → E)
    (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      B j p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ u : ℝ → C(Torus2, E), ∃ V : ℝ → C(Torus2, E),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) ∧ u a = 0 ∧ ContinuousOn V (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (V t) (Icc a b) t ∧
        ∀ x, V t x = torusDivergenceHeatOperator B c t (u t) x + G t x := by
  let F := AffineHeatState E
  let : FiniteDimensional ℝ F := Module.Finite.of_surjective
    (affineHeatCoordinates (E := E)).symm.toLinearEquiv.toLinearMap
    (affineHeatCoordinates (E := E)).symm.surjective
  let B' (j : Fin 2) (t : ℝ) (x : Torus2) := affineHeatEmbedEnd (B j t x)
  let c' (t : ℝ) (x : Torus2) := affineHeatEmbedEnd (c t x) + affineHeatEmbedForce (G t x)
  have hL : ContDiff ℝ (⊤ : ℕ∞) (affineHeatEmbedEnd (E := E)) :=
    ContinuousLinearMap.contDiff (E := E →L[ℝ] E) (F := AffineHeatState E →L[ℝ] AffineHeatState E) _
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (affineHeatEmbedForce (E := E)) :=
    ContinuousLinearMap.contDiff (E := E) (F := AffineHeatState E →L[ℝ] AffineHeatState E) _
  have hB' (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      B' j p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    hL.comp_contDiffOn (hB j)
  have hc' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => c' p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) :=
    (hL.comp_contDiffOn hc).add (hQ.comp_contDiffOn hG)
  let f : C(Torus2, F) := ContinuousMap.const Torus2 (WithLp.toLp 2 (0, 1))
  let w := liftedHeatPathCLM hab B' c'
    (fun j => (hB' j).of_le (by simp)) (hc'.of_le (by simp)) f
  have hw := isLiftedHeatSlabMild_liftedHeatPathCLM hab B' c'
    (fun j => (hB' j).of_le (by simp)) (hc'.of_le (by simp)) f
  have hw' : IsLiftedDivergenceHeatSlabMild hab B' c'
    (fun j => (hB' j).of_le (by simp)) (hc'.of_le (by simp)) f w := hw
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := contDiff_const
  have hW := contDiffOn_infty_liftedDivergenceHeatSlabMild hab B' c' hB' hc' f w hw' hf
  obtain ⟨P, hP, hD⟩ := exists_hasDerivWithinAt_liftedDivergenceHeatSlabMild
    hab B' c' hB' hc' f w hw' hf
  let w₀ := IccExtend hab.le w
  let p₀ := IccExtend hab.le P
  let π₁ : C(Torus2, F) →L[ℝ] C(Torus2, E) :=
    affineHeatFirst.compLeftContinuous ℝ Torus2
  let π₂ : C(Torus2, F) →L[ℝ] C(Torus2, ℝ) :=
    affineHeatSecond.compLeftContinuous ℝ Torus2
  have hWslice (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 2 (w₀ t ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun s x => w₀ s x) (hW.of_le (by simp)) ht
  have hBslice (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 2) :
      Differentiable ℝ (B j t ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B j) ((hB j).of_le (by simp)) ht :
      ContDiff ℝ 1 (B j t ∘ torusProj)).differentiable (by simp)
  have hW₀ : w₀ a = f := by
    rw [show w₀ a = w ⟨a, le_rfl, hab.le⟩ from IccExtend_of_mem hab.le w ⟨le_rfl, hab.le⟩]
    exact hw.initial
  have hConstant (t : ℝ) (ht : t ∈ Icc a b) : π₂ (w₀ t) = ContinuousMap.const Torus2 1 := by
    have hc₂ : Continuous (fun s => π₂ (w₀ s)) :=
      π₂.continuous.comp w.continuous.Icc_extend'
    have hTime (s : ℝ) (hs : s ∈ Ioo a t) :
        HasDerivAt (fun r => π₂ (w₀ r)) (π₂ (p₀ s)) s := by
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hd := (hD ⟨s, hs'⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      rw [show p₀ s = P ⟨s, hs'⟩ from IccExtend_of_mem hab.le P hs']
      exact π₂.hasFDerivAt.comp_hasDerivAt s hd
    have hSol (s : ℝ) (hs : s ∈ Ioo a t) (x : Torus2) :
        π₂ (p₀ s) x = (∑ j, torusPartial j
          (torusPartial j (π₂ (w₀ s))) x) + (0 : C(Torus2, ℝ)) x := by
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hp : p₀ s = P ⟨s, hs'⟩ := IccExtend_of_mem hab.le P hs'
      have hwc : w₀ s = w ⟨s, hs'⟩ := IccExtend_of_mem hab.le w hs'
      change affineHeatSecond (p₀ s x) = _
      rw [hp, hP, ← hwc, ContinuousMap.zero_apply, add_zero]
      exact affineHeatOperator_second (fun j => B j s) (c s) (G s) (hBslice s hs') (hWslice s hs') x
    have hRep := flatHeatEvolution_duhamel (u := fun s => π₂ (w₀ s))
      (v := fun s => π₂ (p₀ s)) (F := fun _ => 0) ht.1 hc₂.continuousOn continuousOn_const
      hTime (fun s hs => (affineHeatSecond (E := E)).contDiff.comp
        (hWslice s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) hSol
    rw [hW₀] at hRep
    have hF₀ : π₂ f = ContinuousMap.const Torus2 1 := rfl
    simpa only [hF₀, flatHeatEvolution_const, map_zero, intervalIntegral.integral_zero, add_zero]
      using hRep
  refine ⟨fun t => π₁ (w₀ t), fun t => π₁ (p₀ t),
    (affineHeatFirst (E := E)).contDiff.comp_contDiffOn hW, ?_,
    (π₁.continuous.comp P.continuous.Icc_extend').continuousOn, ?_⟩
  · change π₁ (w₀ a) = 0
    rw [hW₀]
    apply ContinuousMap.ext
    intro x
    rfl
  · intro t ht
    have hp : p₀ t = P ⟨t, ht⟩ := IccExtend_of_mem hab.le P ht
    have hwc : w₀ t = w ⟨t, ht⟩ := IccExtend_of_mem hab.le w ht
    constructor
    · change HasDerivWithinAt (fun r => π₁ (w₀ r)) (π₁ (p₀ t)) (Icc a b) t
      rw [hp]
      exact π₁.hasFDerivAt.comp_hasDerivWithinAt t (hD ⟨t, ht⟩)
    · intro x
      change affineHeatFirst (p₀ t x) = _
      rw [hp, hP, ← hwc]
      have h := affineHeatOperator_first (fun j => B j t) (c t) (G t)
        (hBslice t ht) (hWslice t ht) x
      have hscalar := congrArg (fun g : C(Torus2, ℝ) => g x) (hConstant t ht)
      change affineHeatSecond (w₀ t x) = 1 at hscalar
      rw [hscalar, one_smul] at h
      exact h

section CurvedSmoothForcing

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth approximating forces have actual smooth zero-initial-data
curvature-coupled solutions, with the exact curved operator on both slab
faces and the classical equation in the interior. -/
theorem exists_smooth_forcedCovLapCurvSlab_zero (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {G : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ u : ℝ → C(Torus2, OneFormVal E), ∃ P : ℝ → C(Torus2, OneFormVal E),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
        (Icc a b ×ˢ univ) ∧ u a = 0 ∧ ContinuousOn P (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (P t) (Icc a b) t ∧
        ∀ x, P t x = covLapCurv S act (B t) (u t) x + G t x := by
  let D (j : Fin 2) (s : ℝ) := covLapCurvFirstOrder act.toContinuousBilinearMap (B s) j
  let c (s : ℝ) := covLapCurvDivergencePotential S act.toContinuousBilinearMap (B s)
  have hD (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      D j p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    contDiffOn_covLapCurvFirstOrder_lift act.toContinuousBilinearMap hB j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      c p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hZ := contDiffOn_covLapCurvZerothOrder_lift S act.toContinuousBilinearMap hab
      (m := (k : ℕ∞ω)) (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
    have hd (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, D, covLapCurvDivergencePotential, Fin.sum_univ_two]
      using hZ.sub ((hd 0).add (hd 1))
  obtain ⟨u, P, hu, hu₀, hP, hEq⟩ :=
    exists_smooth_forcedDivergenceHeatSlab_zero hab D c G hD hc hG
  refine ⟨u, P, hu, hu₀, hP, fun t ht => ⟨(hEq t ht).1, fun x => ?_⟩⟩
  rw [(hEq t ht).2]
  apply congrArg (fun z : OneFormVal E => z + G t x)
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toContinuousBilinearMap.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  have hBs : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) (hB.of_le (by simp)) ht
  have hus : ContDiff ℝ 2 (u t ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r x => u r x) (hu.of_le (by simp)) ht
  simpa only [torusDivergenceHeatOperator, D, c, covLapCurvDivergencePotential,
    sub_add_cancel, Finset.sum_add_distrib, add_assoc, hAct] using
    (covLapCurv_eq_sum_torusPartial_add S act.toContinuousBilinearMap hBs hus x).symm

end CurvedSmoothForcing

end SmoothForcedEvolution

end YangMillsGlobal

end
