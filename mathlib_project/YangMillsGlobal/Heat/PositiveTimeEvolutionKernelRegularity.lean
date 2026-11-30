/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelComposition
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Output spatial regularity of the fixed-gap kernel -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_torusC1LiftCLM (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hS : ∀ f, ∃ v : torusC1Submodule E, torusC1ValueCLM v = S f) :
    ∃ G : C(Torus2, E) →L[ℝ] torusC1Submodule E, ∀ f, torusC1ValueCLM (G f) = S f := by
  let : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1Submodule (E := E)
  choose g hg using hS
  let L : C(Torus2, E) →ₗ[ℝ] torusC1Submodule E :=
    { toFun := g
      map_add' := fun f h => torusC1ValueCLM_injective (by
        change torusC1ValueCLM (g (f + h)) = torusC1ValueCLM (g f + g h)
        simp only [map_add, hg])
      map_smul' := fun s f => torusC1ValueCLM_injective (by
        change torusC1ValueCLM (g (s • f)) = torusC1ValueCLM (s • g f)
        simp only [map_smul, hg]) }
  have hGraph : IsClosed (L.graph : Set (C(Torus2, E) × torusC1Submodule E)) := by
    have heq : (L.graph : Set (C(Torus2, E) × torusC1Submodule E)) =
        {p | torusC1ValueCLM p.2 = S p.1} := by
      ext p
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
      change p.2 = g p.1 ↔ torusC1ValueCLM p.2 = S p.1
      rw [← hg p.1, torusC1ValueCLM_injective.eq_iff]
    rw [heq]
    exact isClosed_eq (torusC1ValueCLM.continuous.comp continuous_snd)
      (S.continuous.comp continuous_fst)
  have hCont := LinearMap.continuous_of_isClosed_graph (𝕜 := ℝ)
    (E := C(Torus2, E)) (F := torusC1Submodule E) L hGraph
  let G : C(Torus2, E) →L[ℝ] torusC1Submodule E :=
    { toLinearMap := L
      cont := hCont }
  refine ⟨G, fun f => ?_⟩
  change torusC1ValueCLM (g f) = S f
  exact hg f

end Graph

section EndpointGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The terminal value of the actual lifted evolution depends continuously
and linearly on the initial field in the spatial graph norm. -/
theorem exists_liftedHeatEndpointC1CLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ G : C(Torus2, E) →L[ℝ] torusC1Submodule E,
      ∀ f, torusC1ValueCLM (G f) = liftedHeatEndpointCLM hab B c hB hc f := by
  apply exists_torusC1LiftCLM
  intro f
  let u := liftedHeatPathCLM hab B c hB hc f
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB hc f
  obtain ⟨v, hv⟩ := exists_torusC1_positive_heatSlabMild hab.le
    (fun j => torusC1SlabOfContDiffOn hab (hB j)) (torusC1SlabOfContDiffOn hab hc) f u hu
  refine ⟨v ⟨b, hab, le_rfl⟩, ?_⟩
  rw [liftedHeatEndpointCLM_apply]
  exact hv ⟨b, hab, le_rfl⟩

end EndpointGraph

section Postcompose

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private noncomputable def torusC1Postcompose (L : V →L[ℝ] W) :
    torusC1Submodule V →L[ℝ] torusC1Submodule W := by
  let A := ContinuousLinearMap.compLeftContinuous ℝ Torus2 L
  let D := ContinuousLinearMap.compLeftContinuous ℝ Torus2
    (ContinuousLinearMap.compL ℝ Direction V W L)
  let P := (A.prodMap D).comp (torusC1Submodule V).subtypeL
  refine P.codRestrict (torusC1Submodule W) fun f x => ?_
  change HasFDerivAt (fun y => L (f.1.1 (torusProj y))) (L.comp (f.1.2 (torusProj x))) x
  exact L.hasFDerivAt.comp x (f.2 x)

private theorem torusC1ValueCLM_postcompose (L : V →L[ℝ] W) (f : torusC1Submodule V)
    (x : Torus2) :
    torusC1ValueCLM (torusC1Postcompose L f) x = L (torusC1ValueCLM f x) := by
  rw [torusC1ValueCLM_apply, torusC1ValueCLM_apply]
  rfl

end Postcompose

section Output

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_kernelComp_outputC1
    (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (G : C(Torus2, E) →L[ℝ] torusC1Submodule E)
    (hG : ∀ f, torusC1ValueCLM (G f) = S f)
    (K Q : C(Torus2 × Torus2, E →L[ℝ] E)) (hQ : IsTorusIntegralKernel S Q) :
    ∃ H : C(Torus2, torusC1Submodule (E →L[ℝ] E)),
      ∀ y x : Torus2, torusC1ValueCLM (H y) x = torusKernelComp Q K (y, x) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let coord (i : I) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let ev (i : I) := ContinuousLinearMap.apply ℝ E (b i)
  let column (i : I) : C(Torus2, C(Torus2, E)) :=
    ⟨fun y => ContinuousLinearMap.compLeftContinuous ℝ Torus2 (ev i) (K.curry y),
      (ContinuousLinearMap.compLeftContinuous ℝ Torus2 (ev i)).continuous.comp K.curry.continuous⟩
  let rank (i : I) := ContinuousLinearMap.smulRightL ℝ E E (coord i)
  let H (i : I) : C(Torus2, torusC1Submodule (E →L[ℝ] E)) :=
    ⟨fun y => torusC1Postcompose (rank i) (G (column i y)),
      (torusC1Postcompose (rank i)).continuous.comp (G.continuous.comp (column i).continuous)⟩
  refine ⟨∑ i, H i, fun y x => ?_⟩
  let A := torusKernelComp Q K (y, x)
  have hCol (i : I) : torusC1ValueCLM (G (column i y)) x = A (b i) := by
    have hInt : Integrable (fun z => (Q (z, x)).comp (K (y, z))) volume := by
      have h : Continuous (fun z => (Q (z, x)).comp (K (y, z))) :=
        (Q.continuous.comp (continuous_id.prodMk continuous_const)).clm_comp
          (K.continuous.comp (continuous_const.prodMk continuous_id))
      exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hG, hQ (column i y) x]
    change (∫ z, Q (z, x) (K (y, z) (b i))) = torusKernelComp Q K (y, x) (b i)
    rw [torusKernelComp_apply, ContinuousLinearMap.integral_apply hInt]
    rfl
  apply ContinuousLinearMap.ext
  intro e
  let T : torusC1Submodule (E →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E e).comp
      ((ContinuousMap.evalCLM ℝ x).comp (torusC1ValueCLM (E := E →L[ℝ] E)))
  change T ((∑ i, H i) y) = A e
  rw [ContinuousMap.sum_apply]
  have hSum := map_sum (T.toLinearMap.toAddMonoidHom) (fun i : I => H i y) Finset.univ
  change T (∑ i, H i y) = ∑ i, T (H i y) at hSum
  rw [hSum]
  change (∑ i, torusC1ValueCLM (torusC1Postcompose (rank i) (G (column i y))) x e) = A e
  simp only [torusC1ValueCLM_postcompose, hCol, rank, ContinuousLinearMap.smulRightL_apply_apply]
  calc
    _ = A (∑ i, coord i e • b i) := by
      simp only [map_sum, map_smul, ContinuousLinearMap.smulRight_apply]
    _ = _ := congrArg A (b.sum_repr e)

/-- With a strict interior split, the canonical kernel has a spatial graph in
the output variable which varies continuously with the input point. -/
theorem exists_liftedHeatKernel_outputC1 {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ H : C(Torus2, torusC1Submodule (E →L[ℝ] E)),
      ∀ y x : Torus2, torusC1ValueCLM (H y) x =
        liftedHeatKernel (ham.trans hmb) B c hB hc (y, x) := by
  let hB₁ (j : Fin 2) :=
    (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl))
  let hc₁ := hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl))
  let hB₂ (j : Fin 2) :=
    (hB j).mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl))
  let hc₂ := hc.mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl))
  let K := liftedHeatKernel ham B c hB₁ hc₁
  let Q := liftedHeatKernel hmb B c hB₂ hc₂
  let S := liftedHeatEndpointCLM hmb B c
    (fun j => (hB₂ j).of_le (by norm_num)) (hc₂.of_le (by norm_num))
  obtain ⟨G, hG⟩ := exists_liftedHeatEndpointC1CLM hmb B c
    (fun j => (hB₂ j).of_le (by norm_num)) (hc₂.of_le (by norm_num))
  obtain ⟨H, hH⟩ := exists_kernelComp_outputC1 S G hG K Q
    (isTorusIntegralKernel_liftedHeatKernel hmb B c hB₂ hc₂)
  refine ⟨H, fun y x => ?_⟩
  rw [liftedHeatKernel_eq_comp ham hmb B c hB hc]
  exact hH y x

/-- Every fixed strict gap has an output Fréchet derivative on the periodic
lift, represented by the derivative component of a continuous graph family. -/
theorem exists_hasFDerivAt_liftedHeatKernel_output {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ H : C(Torus2, torusC1Submodule (E →L[ℝ] E)),
      (∀ y x : Torus2, torusC1ValueCLM (H y) x = liftedHeatKernel hab B c hB hc (y, x)) ∧
      ∀ (y : Torus2) (x : Fin 2 → ℝ), HasFDerivAt
        (fun z => liftedHeatKernel hab B c hB hc (y, torusProj z)) ((H y).1.2 (torusProj x)) x := by
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  obtain ⟨H, hH⟩ := exists_liftedHeatKernel_outputC1 ham hmb B c hB hc
  refine ⟨H, hH, fun y x => ?_⟩
  have h : (fun z => liftedHeatKernel hab B c hB hc (y, torusProj z)) =
      (H y).1.1 ∘ torusProj :=
    funext fun z => by
      rw [Function.comp_apply, ← torusC1ValueCLM_apply]
      exact (hH y (torusProj z)).symm
  rw [h]
  exact (H y).2 x

end Output

section KernelAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Swap the input and output points and take the Hilbert-space adjoint. -/
@[expose] noncomputable def torusKernelAdjoint (K : C(Torus2 × Torus2, E →L[ℝ] E)) :
    C(Torus2 × Torus2, E →L[ℝ] E) :=
  ⟨fun p => ContinuousLinearMap.adjoint (K (p.2, p.1)),
    ContinuousLinearMap.adjoint.continuous.comp
      (K.continuous.comp (continuous_snd.prodMk continuous_fst))⟩

omit [CompleteSpace E] in
private theorem torusInnerPairing_right_injective {u v : C(Torus2, E)}
    (h : ∀ f, torusInnerPairing f u = torusInnerPairing f v) : u = v := by
  let w := u - v
  have hInt₁ : Integrable (fun x => inner ℝ (w x) (u x)) volume :=
    (w.continuous.inner u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInt₂ : Integrable (fun x => inner ℝ (w x) (v x)) volume :=
    (w.continuous.inner v.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : torusInnerPairing w w = 0 := by
    change (∫ x, inner ℝ (w x) (u x - v x)) = 0
    simp only [inner_sub_right, integral_sub hInt₁ hInt₂]
    exact sub_eq_zero.mpr (h w)
  have hCont : Continuous (fun x : Torus2 => ‖w x‖ ^ 2) := w.continuous.norm.pow 2
  have hI := hCont.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hZero : (∫ x, ‖w x‖ ^ 2) = 0 := by
    simpa only [torusInnerPairing, real_inner_self_eq_norm_sq] using hw
  have hAE := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖w x‖) hI).mp hZero
  have hEq := (hCont.ae_eq_iff_eq volume continuous_const).mp hAE
  have hz : w = 0 := by
    apply ContinuousMap.ext
    intro x
    have hx : ‖w x‖ ^ 2 = 0 := congrFun hEq x
    rw [pow_two, mul_eq_zero] at hx
    exact norm_eq_zero.mp (hx.elim id id)
  exact sub_eq_zero.mp hz

/-- Exact transpose of an integral kernel under the real torus pairing. -/
theorem IsTorusIntegralKernel.adjoint {S T : C(Torus2, E) →L[ℝ] C(Torus2, E)}
    {K : C(Torus2 × Torus2, E →L[ℝ] E)}
    (hK : IsTorusIntegralKernel S K)
    (hAdj : ∀ f g, torusInnerPairing (S f) g = torusInnerPairing f (T g)) :
    IsTorusIntegralKernel T (torusKernelAdjoint K) := by
  intro g y
  let Q := torusKernelAdjoint K
  let W : C(Torus2 × Torus2, E) :=
    ⟨fun p => Q (p.2, p.1) (g p.2),
      (Q.continuous.comp (continuous_snd.prodMk continuous_fst)).clm_apply
        (g.continuous.comp continuous_snd)⟩
  let v : C(Torus2, E) :=
    ⟨fun y => ∫ x, W.curry y x, continuous_torusFieldIntegral.comp W.curry.continuous⟩
  have hv (y : Torus2) : v y = ∫ x, Q (x, y) (g x) := rfl
  have hRight (y : Torus2) : Integrable (fun x => Q (x, y) (g x)) volume := by
    have h : Continuous (fun x => Q (x, y) (g x)) :=
      (Q.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply g.continuous
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPair (f : C(Torus2, E)) : torusInnerPairing f (T g) = torusInnerPairing f v := by
    let P (x y : Torus2) := inner ℝ (K (y, x) (f y)) (g x)
    have hP : Continuous (Function.uncurry P) :=
      ((K.continuous.comp (continuous_snd.prodMk continuous_fst)).clm_apply
        (f.continuous.comp continuous_snd)).inner (g.continuous.comp continuous_fst)
    have hPInt : Integrable (Function.uncurry P)
        ((volume : Measure Torus2).prod (volume : Measure Torus2)) :=
      hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLeft (x : Torus2) : Integrable (fun y => K (y, x) (f y)) volume := by
      have h : Continuous (fun y => K (y, x) (f y)) :=
        (K.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply f.continuous
      exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = torusInnerPairing (S f) g := (hAdj f g).symm
      _ = ∫ x, ∫ y, P x y := by
        change (∫ x, inner ℝ (S f x) (g x)) = _
        apply integral_congr_ae
        filter_upwards with x
        rw [hK f x, real_inner_comm, ← innerSL_apply_apply ℝ (g x),
          ← (innerSL ℝ (g x)).integral_comp_comm (hLeft x)]
        simp only [innerSL_apply_apply, P]
        exact integral_congr_ae (Eventually.of_forall (fun y => real_inner_comm _ _))
      _ = ∫ y, ∫ x, P x y := integral_integral_swap hPInt
      _ = _ := by
        change _ = ∫ y, inner ℝ (f y) (v y)
        apply integral_congr_ae
        filter_upwards with y
        rw [hv y, ← innerSL_apply_apply ℝ (f y), ← (innerSL ℝ (f y)).integral_comp_comm (hRight y)]
        apply integral_congr_ae
        filter_upwards with x
        rw [innerSL_apply_apply]
        exact (ContinuousLinearMap.adjoint_inner_right (K (y, x)) (f y) (g x)).symm
  have h := torusInnerPairing_right_injective hPair
  change T g y = _
  rw [h]
  exact hv y

end KernelAdjoint

section BothSpatialVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The canonical reversed-adjoint kernel is the adjoint of the canonical
forward kernel with its spatial points interchanged. -/
theorem liftedHeatKernel_reversedAdjoint {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    liftedHeatKernel (neg_lt_neg hab) (reversedAdjointDrift B) (reversedAdjointPotential B c)
      (contDiffOn_reversedAdjointDrift hB) (contDiffOn_reversedAdjointPotential (k := 2) hab
        (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc) =
    torusKernelAdjoint (liftedHeatKernel hab B c hB hc) := by
  have hK := isTorusIntegralKernel_liftedHeatKernel hab B c hB hc
  have hAdj := hK.adjoint (torusInnerPairing_liftedHeatEndpointCLM hab B c hB hc)
  have hQ := isTorusIntegralKernel_liftedHeatKernel (neg_lt_neg hab)
    (reversedAdjointDrift B) (reversedAdjointPotential B c)
    (contDiffOn_reversedAdjointDrift hB)
    (contDiffOn_reversedAdjointPotential (k := 2) hab
      (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc)
  exact hQ.unique hAdj

/-- The spatial graph in the input variable varies continuously with the output
point. It comes from the output graph of the reversed-adjoint evolution. -/
theorem exists_liftedHeatKernel_inputC1 {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ H : C(Torus2, torusC1Submodule (E →L[ℝ] E)),
      ∀ y x : Torus2, torusC1ValueCLM (H x) y = liftedHeatKernel hab B c hB hc (y, x) := by
  obtain ⟨H, hH, _⟩ := exists_hasFDerivAt_liftedHeatKernel_output (neg_lt_neg hab)
    (reversedAdjointDrift B) (reversedAdjointPotential B c) (contDiffOn_reversedAdjointDrift hB)
    (contDiffOn_reversedAdjointPotential (k := 2) hab
      (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc)
  let A : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  refine ⟨⟨fun x => torusC1Postcompose A (H x),
    (torusC1Postcompose A).continuous.comp H.continuous⟩, fun y x => ?_⟩
  change torusC1ValueCLM (torusC1Postcompose A (H x)) y = _
  rw [torusC1ValueCLM_postcompose, hH x y, liftedHeatKernel_reversedAdjoint hab B c hB hc]
  exact ContinuousLinearMap.adjoint_adjoint _

/-- The canonical kernel at a strict positive gap is jointly continuously
differentiable in both lifted spatial points. -/
theorem contDiff_liftedHeatKernel_spatial {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      liftedHeatKernel hab B c hB hc (torusProj p.1, torusProj p.2)) := by
  obtain ⟨H₁, hH₁⟩ := exists_liftedHeatKernel_inputC1 hab B c hB hc
  obtain ⟨H₂, _, hH₂⟩ := exists_hasFDerivAt_liftedHeatKernel_output hab B c hB hc
  let F (u v : Direction) := liftedHeatKernel hab B c hB hc (torusProj u, torusProj v)
  let D : torusC1Submodule (E →L[ℝ] E) →L[ℝ] C(Torus2, Direction →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule (E →L[ℝ] E)).subtypeL
  let D₁ (u v : Direction) := D (H₁ (torusProj v)) (torusProj u)
  let D₂ (u v : Direction) := D (H₂ (torusProj u)) (torusProj v)
  have hP := torusProj_isOpenQuotientMap.continuous
  have hD₁ : Continuous (Function.uncurry D₁) :=
    continuous_eval.comp ((D.continuous.comp (H₁.continuous.comp (hP.comp continuous_snd))).prodMk
      (hP.comp continuous_fst))
  have hD₂ : Continuous (Function.uncurry D₂) :=
    continuous_eval.comp ((D.continuous.comp (H₂.continuous.comp (hP.comp continuous_fst))).prodMk
      (hP.comp continuous_snd))
  have h₁ (p : Direction × Direction) : HasFDerivAt (fun u => F u p.2) (D₁ p.1 p.2) p.1 := by
    have hF : (fun u => F u p.2) = (H₁ (torusProj p.2)).1.1 ∘ torusProj := by
      funext u
      rw [Function.comp_apply, ← torusC1ValueCLM_apply]
      exact (hH₁ (torusProj u) (torusProj p.2)).symm
    rw [hF]
    exact (H₁ (torusProj p.2)).2 p.1
  have h₂ (p : Direction × Direction) : HasFDerivAt (F p.1) (D₂ p.1 p.2) p.2 :=
    hH₂ (torusProj p.1) p.2
  have hDeriv (p : Direction × Direction) : HasFDerivAt (Function.uncurry F)
      ((D₁ p.1 p.2).coprod (D₂ p.1 p.2)) p :=
    (hasStrictFDerivAt_uncurry_coprod (u := p) (f := F) (f₁ := D₁) (f₂ := D₂)
      (Eventually.of_forall h₁) (Eventually.of_forall h₂)
      hD₁.continuousAt hD₂.continuousAt).hasFDerivAt
  change ContDiff ℝ 1 (Function.uncurry F)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hDeriv p).differentiableAt, ?_⟩
  have heq : fderiv ℝ (Function.uncurry F) =
      fun p => (D₁ p.1 p.2).coprod (D₂ p.1 p.2) := funext fun p => (hDeriv p).fderiv
  rw [heq]
  exact hD₁.continuousLinearMapCoprod hD₂

end BothSpatialVariables

end YangMillsGlobal

end
