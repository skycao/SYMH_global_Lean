/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelJoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Joint first derivatives of positive-gap kernels -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem exists_clm_of_observations {X Y Z I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : I → X →L[ℝ] Z) (B : I → Y →L[ℝ] Z)
    (hInjective : Function.Injective (fun y : Y => fun i => B i y))
    (hExists : ∀ x : X, ∃ y : Y, ∀ i, B i y = A i x) :
    ∃ L : X →L[ℝ] Y, ∀ x i, B i (L x) = A i x := by
  choose l hl using hExists
  let L : X →ₗ[ℝ] Y :=
    { toFun := l
      map_add' := fun x y => hInjective (funext fun i => by
        change B i (l (x + y)) = B i (l x + l y)
        simp only [map_add, hl])
      map_smul' := fun r x => hInjective (funext fun i => by
        change B i (l (r • x)) = B i (r • l x)
        simp only [map_smul, hl]) }
  have hGraph : IsClosed (L.graph : Set (X × Y)) := by
    have hEq : (L.graph : Set (X × Y)) = ⋂ i, {p | B i p.2 = A i p.1} := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      change p.2 = l p.1 ↔ ∀ i, B i p.2 = A i p.1
      constructor
      · intro hp i
        rw [hp]
        exact hl p.1 i
      · intro h
        exact hInjective (funext fun i => (h i).trans (hl p.1 i).symm)
    rw [hEq]
    exact isClosed_iInter fun i =>
      isClosed_eq ((B i).continuous.comp continuous_snd) ((A i).continuous.comp continuous_fst)
  have hL := LinearMap.continuous_of_isClosed_graph (𝕜 := ℝ) (E := X) (F := Y) L hGraph
  exact ⟨⟨L, hL⟩, hl⟩

section PathIntegral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem intervalIntegrable_IccExtend {n b : ℝ} (hnb : n ≤ b) (p : C(Icc n b, V))
    (s t : ℝ) : IntervalIntegrable (IccExtend hnb p) volume s t :=
  (p.continuous.Icc_extend' (h := hnb)).intervalIntegrable s t

private noncomputable def heatPathIntegralCLM {n b : ℝ} (hnb : n ≤ b) (t : Icc n b) :
    C(Icc n b, V) →L[ℝ] V := by
  let L : C(Icc n b, V) →ₗ[ℝ] V :=
    { toFun := fun p => ∫ s in n..(t : ℝ), IccExtend hnb p s
      map_add' := fun p q => by
        change (∫ s in n..(t : ℝ), IccExtend hnb p s + IccExtend hnb q s) = _
        exact intervalIntegral.integral_add (intervalIntegrable_IccExtend hnb p n t)
          (intervalIntegrable_IccExtend hnb q n t)
      map_smul' := fun r p => by
        change (∫ s in n..(t : ℝ), r • IccExtend hnb p s) =
          r • ∫ s in n..(t : ℝ), IccExtend hnb p s
        exact intervalIntegral.integral_smul r _ }
  refine L.mkContinuous ((t : ℝ) - n) (fun p => ?_)
  have hBound (s : ℝ) : ‖IccExtend hnb p s‖ ≤ ‖p‖ := p.norm_coe_le_norm (projIcc n b hnb s)
  change ‖∫ s in n..(t : ℝ), IccExtend hnb p s‖ ≤ ((t : ℝ) - n) * ‖p‖
  calc
    _ ≤ ‖p‖ * |(t : ℝ) - n| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hBound s)
    _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_comm]

private theorem heatPathIntegralCLM_injective {n b : ℝ} (hnb : n < b) :
    Function.Injective (fun p : C(Icc n b, V) => fun t => heatPathIntegralCLM hnb.le t p) := by
  intro p q h
  let P := IccExtend hnb.le p
  let Q := IccExtend hnb.le q
  have hP : Continuous P := p.continuous.Icc_extend' (h := hnb.le)
  have hQ : Continuous Q := q.continuous.Icc_extend' (h := hnb.le)
  have hEq : EqOn P Q (Ioo n b) := by
    intro s hs
    have hPD := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_IccExtend hnb.le p n s) hP.stronglyMeasurable.stronglyMeasurableAtFilter
      hP.continuousAt
    have hQD := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_IccExtend hnb.le q n s) hQ.stronglyMeasurable.stronglyMeasurableAtFilter
      hQ.continuousAt
    have hSame : (fun t => ∫ r in n..t, P r) =ᶠ[𝓝 s] (fun t => ∫ r in n..t, Q r) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact congrFun h (⟨t, ht.1.le, ht.2.le⟩ : Icc n b)
    exact hPD.unique (hQD.congr_of_eventuallyEq hSame)
  have hClosed := hEq.closure hP hQ
  rw [closure_Ioo hnb.ne] at hClosed
  apply ContinuousMap.ext
  intro t
  have h := hClosed t.property
  change IccExtend hnb.le p t = IccExtend hnb.le q t at h
  simpa only [IccExtend_of_mem hnb.le _ t.property] using h

end PathIntegral

section ActualTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual value evolution maps continuous data boundedly and linearly
into spatial graph trajectories on any closed positive-time tail. -/
theorem exists_liftedHeatPathC1CLM_on_tail {a n b : ℝ} (han : a < n) (hnb : n ≤ b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ G : C(Torus2, E) →L[ℝ] C(Icc n b, torusC1Submodule E),
      ∀ f (t : Icc n b), torusC1ValueCLM (G f t) =
        liftedHeatPathCLM (han.trans_le hnb) B c hB hc f
          ⟨t, han.le.trans t.property.1, t.property.2⟩ := by
  let : NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1Submodule (E := E)
  let : NormedSpace ℝ C(Icc n b, torusC1Submodule E) := ContinuousMap.normedSpace
  let hab := han.trans_le hnb
  let U := liftedHeatPathCLM hab B c hB hc
  let i (t : Icc n b) : Icc a b := ⟨t, han.le.trans t.property.1, t.property.2⟩
  let A (t : Icc n b) := (ContinuousMap.evalCLM (R := ℝ) (M := C(Torus2, E)) (i t)).comp U
  let D (t : Icc n b) := (torusC1ValueCLM (E := E)).comp (ContinuousMap.evalCLM ℝ t)
  change ∃ G : C(Torus2, E) →L[ℝ] C(Icc n b, torusC1Submodule E), ∀ f t, D t (G f) = A t f
  apply exists_clm_of_observations A D
  · intro v w h
    apply ContinuousMap.ext
    intro t
    apply torusC1ValueCLM_injective
    exact congrFun h t
  · intro f
    obtain ⟨v, hv⟩ := exists_torusC1_positive_heatSlabMild hab.le
      (fun j => torusC1SlabOfContDiffOn hab (hB j)) (torusC1SlabOfContDiffOn hab hc)
      f (U f) (isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB hc f)
    let k (t : Icc n b) : Ioc a b := ⟨t, han.trans_le t.property.1, t.property.2⟩
    refine ⟨⟨fun t => v (k t), v.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun t => ?_⟩
    exact hv (k t)

/-- The actual norm derivative on a closed positive-time tail depends boundedly
and linearly on the datum. The derivative is classical at interior times and
its exact spatial expression extends to both faces of the tail. -/
theorem exists_liftedHeatPath_derivativeCLM_on_tail {a n b : ℝ} (han : a < n) (hnb : n < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    let hab := han.trans hnb
    let S := liftedHeatPathCLM hab B c (fun j => (hB j).of_le (by norm_num))
      (hc.of_le (by norm_num))
    ∃ D : C(Torus2, E) →L[ℝ] C(Icc n b, C(Torus2, E)),
      (∀ f (t : ℝ) (ht : t ∈ Ioo n b), HasDerivAt (IccExtend hab.le (S f))
        (D f ⟨t, ht.1.le, ht.2.le⟩) t) ∧
      ∀ f (t : Icc n b) (x : Torus2),
        let U := S f ⟨t, han.le.trans t.property.1, t.property.2⟩
        D f t x = (∑ j, torusPartial j (torusPartial j U) x) +
          ((∑ j, B j t x (torusPartial j U x)) +
            (c t x + ∑ j, torusPartial j (B j t) x) (U x)) := by
  let hab := han.trans hnb
  let hB₁ (j : Fin 2) := (hB j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let S := liftedHeatPathCLM hab B c hB₁ hc₁
  let n₀ : Icc a b := ⟨n, han.le, hnb.le⟩
  let i (t : Icc n b) : Icc a b := ⟨t, han.le.trans t.property.1, t.property.2⟩
  let A (t : Icc n b) := ((ContinuousMap.evalCLM (R := ℝ) (M := C(Torus2, E)) (i t)) -
    ContinuousMap.evalCLM ℝ n₀).comp S
  let I (t : Icc n b) := heatPathIntegralCLM (V := C(Torus2, E)) hnb.le t
  have hData (f : C(Torus2, E)) :
      ∃ P : C(Icc n b, C(Torus2, E)),
        (∀ t, I t P = A t f) ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo n b),
          HasDerivAt (IccExtend hab.le (S f)) (P ⟨t, ht.1.le, ht.2.le⟩) t) ∧
        ∀ (t : Icc n b) (x : Torus2),
          let U := S f (i t)
          P t x = (∑ j, torusPartial j (torusPartial j U) x) +
            ((∑ j, B j t x (torusPartial j U x)) +
              (c t x + ∑ j, torusPartial j (B j t) x) (U x)) := by
    obtain ⟨P, hEq, hD⟩ := exists_heatSlab_timeDerivative_on_tail hab han hnb.le B c hB hc f (S f)
      (isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB₁ hc₁ f)
    refine ⟨P, ?_, hD, fun t x => ?_⟩
    · intro t
      have hfd (s : ℝ) (hs : s ∈ Ioo n (t : ℝ)) :
          HasDerivAt (IccExtend hab.le (S f)) (IccExtend hnb.le P s) s := by
        rw [IccExtend_of_mem hnb.le P ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        exact hD s ⟨hs.1, hs.2.trans_le t.property.2⟩
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        t.property.1 (((S f).continuous.Icc_extend' (h := hab.le)).continuousOn)
        hfd (intervalIntegrable_IccExtend hnb.le P n t)
      change (∫ s in n..(t : ℝ), IccExtend hnb.le P s) = S f (i t) - S f n₀
      rw [IccExtend_of_mem hab.le (S f) (i t).property,
        IccExtend_of_mem hab.le (S f) n₀.property] at hInt
      exact hInt
    · simpa only [restrictHeatSlabTail_apply, i] using hEq t x
  have hInj := heatPathIntegralCLM_injective (V := C(Torus2, E)) hnb
  obtain ⟨D, hD⟩ := exists_clm_of_observations A I hInj
    (fun f => (hData f).imp fun P hP => hP.1)
  have hEq (f : C(Torus2, E)) :
      ∃ P : C(Icc n b, C(Torus2, E)), D f = P ∧
        (∀ (t : ℝ) (ht : t ∈ Ioo n b),
          HasDerivAt (IccExtend hab.le (S f)) (P ⟨t, ht.1.le, ht.2.le⟩) t) ∧
        ∀ (t : Icc n b) (x : Torus2),
          let U := S f (i t)
          P t x = (∑ j, torusPartial j (torusPartial j U) x) +
            ((∑ j, B j t x (torusPartial j U x)) +
              (c t x + ∑ j, torusPartial j (B j t) x) (U x)) := by
    obtain ⟨P, hP, hPD, hPEq⟩ := hData f
    exact ⟨P, hInj (funext fun t => (hD f t).trans (hP t).symm), hPD, hPEq⟩
  refine ⟨D, fun f t ht => ?_, fun f t x => ?_⟩
  · obtain ⟨P, h, hP, _⟩ := hEq f
    change HasDerivAt (IccExtend hab.le (S f)) (D f ⟨t, ht.1.le, ht.2.le⟩) t
    rw [h]
    exact hP t ht
  · obtain ⟨P, h, _, hP⟩ := hEq f
    change D f t x = _
    rw [h]
    exact hP t x

end ActualTrajectories

/-- Source times before the split, output times in a closed positive tail,
and the two independent torus points. -/
abbrev LiftedHeatDerivativePatch (a m n b : ℝ) :=
  (Ico a m × Icc n b) × (Torus2 × Torus2)

section OutputDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The operator-valued output trajectory at fixed input time and spatial
points. The value outside the positive part of the slab is set to zero. -/
@[expose] noncomputable def liftedHeatKernelOutputAtRealTime {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y x : Torus2) (t : ℝ) : E →L[ℝ] E :=
  if ht : t ∈ Ioc a b then liftedHeatKernelAtOutputTime B c hB hc ⟨t, ht⟩ (y, x) else 0

private theorem liftedHeatKernelOutputAtRealTime_apply {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y x : Torus2) (t : ℝ) (e : E) :
    liftedHeatKernelOutputAtRealTime B c hB hc y x t e =
      liftedHeatKernelTimeColumn B c hB hc y e t x := by
  by_cases ht : t ∈ Ioc a b
  · rw [liftedHeatKernelOutputAtRealTime, dite_eq_left ht,
      liftedHeatKernelTimeColumn_of_mem B c hB hc y e ht]
    rfl
  · simp only [liftedHeatKernelOutputAtRealTime, liftedHeatKernelTimeColumn, dite_eq_right ht,
      zero_apply, ContinuousMap.zero_apply]

private theorem continuous_incoming_kernelColumn {a m : ℝ} (ham : a < m)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a m ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a m ×ˢ univ)) (e : E) :
    Continuous (fun p : Ico a m × Torus2 =>
      torusKernelInputColumn (liftedHeatKernelAtSourceTime B c hB hc p.1) p.2 e) := by
  let K (p : (Ico a m × Torus2) × Torus2) :=
    liftedHeatKernelAtSourceTime B c hB hc p.1.1 (p.1.2, p.2) e
  have hK : Continuous K :=
    ((continuous_liftedHeatKernelAtSourceTime ham B c hB hc).comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).clm_apply
      continuous_const
  let G : C((Ico a m × Torus2) × Torus2, E) := ⟨K, hK⟩
  have h : (fun p : Ico a m × Torus2 =>
      torusKernelInputColumn (liftedHeatKernelAtSourceTime B c hB hc p.1) p.2 e) = G.curry := by
    funext p
    apply ContinuousMap.ext
    intro x
    rfl
  rw [h]
  exact G.curry.continuous

private noncomputable def rankBasisCLM (i : Fin (Module.finrank ℝ E)) :
    E →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ E E ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

private theorem rank_sum_basis_eq (A : E →L[ℝ] E) :
    (∑ i : Fin (Module.finrank ℝ E), rankBasisCLM i (A (Module.finBasis ℝ E i))) = A := by
  classical
  let b := Module.finBasis ℝ E
  apply ContinuousLinearMap.ext
  intro v
  simp only [rankBasisCLM, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap']
  calc
    _ = A (∑ i, b.repr v i • b i) := by simp only [map_sum, map_smul, Module.Basis.coord_apply, b]
    _ = _ := congrArg A (b.sum_repr v)

private theorem hasDerivAt_end_of_basis_columns
    {F : ℝ → E →L[ℝ] E} {t : ℝ} {D : Fin (Module.finrank ℝ E) → E}
    (h : ∀ i, HasDerivAt (fun r => F r (Module.finBasis ℝ E i)) (D i) t) :
    HasDerivAt F (∑ i, rankBasisCLM i (D i)) t := by
  have hDeriv : HasDerivAt
      (fun r => ∑ i, rankBasisCLM i (F r (Module.finBasis ℝ E i)))
      (∑ i, rankBasisCLM i (D i)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (rankBasisCLM i).hasFDerivAt.comp_hasDerivAt t (h i)
  have heq : (fun r => ∑ i, rankBasisCLM i (F r (Module.finBasis ℝ E i))) = F :=
    funext fun r => rank_sum_basis_eq (F r)
  rwa [heq] at hDeriv

private theorem hasFDerivAt_end_of_basis_columns {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Y → E →L[ℝ] E} {t : Y}
    {D : Fin (Module.finrank ℝ E) → Y →L[ℝ] E}
    (h : ∀ i, HasFDerivAt (fun r => F r (Module.finBasis ℝ E i)) (D i) t) :
    HasFDerivAt F (∑ i, (rankBasisCLM i).comp (D i)) t := by
  have hDeriv : HasFDerivAt
      (fun r => ∑ i, rankBasisCLM i (F r (Module.finBasis ℝ E i)))
      (∑ i, (rankBasisCLM i).comp (D i)) t :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (rankBasisCLM i).hasFDerivAt.comp t (h i)
  have heq : (fun r => ∑ i, rankBasisCLM i (F r (Module.finBasis ℝ E i))) = F :=
    funext fun r => rank_sum_basis_eq (F r)
  rwa [heq] at hDeriv

/-- On a fixed split, the output-time and output-space derivatives of the
canonical kernel are continuous operator fields in all the remaining arguments.
The ambient time derivative is asserted at every interior output time. -/
theorem exists_liftedHeatKernel_outputDerivatives_on_patch {a m n b : ℝ}
    (ham : a < m) (hmn : m < n) (hnb : n < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    let X := LiftedHeatDerivativePatch a m n b
    ∃ Dt : C(X, E →L[ℝ] E), ∃ Dx : C(X, (Fin 2 → ℝ) →L[ℝ] E →L[ℝ] E),
      ∀ p : X,
        let s := (p.1.1 : ℝ)
        let t := (p.1.2 : ℝ)
        let hSub : Icc s b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
          Set.prod_mono (Icc_subset_Icc p.1.1.property.1 le_rfl) Subset.rfl
        let F := liftedHeatKernelOutputAtRealTime B c (fun j => (hB j).mono hSub) (hc.mono hSub)
        (n < t → t < b → HasDerivAt (F p.2.1 p.2.2) (Dt p) t) ∧
        ∀ x : Fin 2 → ℝ, torusProj x = p.2.2 →
          HasFDerivAt (fun z => F p.2.1 (torusProj z) t) (Dx p) x := by
  classical
  let X := LiftedHeatDerivativePatch a m n b
  let hmb := hmn.trans hnb
  let hSub₁ : Icc a m ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) Subset.rfl
  let hSub₂ : Icc m b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let hB₁ (j : Fin 2) := (hB j).mono hSub₁
  let hc₁ := hc.mono hSub₁
  let hB₂ (j : Fin 2) := ((hB j).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).mono hSub₂
  let hc₂ := hc.mono hSub₂
  let hB₃ (j : Fin 2) := (hB₂ j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let hc₃ := hc₂.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let S := liftedHeatPathCLM hmb B c hB₃ hc₃
  obtain ⟨P, hPD, _⟩ := exists_liftedHeatPath_derivativeCLM_on_tail hmn hnb B c hB₂ hc₂
  obtain ⟨G, hG⟩ := exists_liftedHeatPathC1CLM_on_tail hmn hnb.le B c hB₃ hc₃
  let I := Fin (Module.finrank ℝ E)
  let b₀ : Module.Basis I ℝ E := Module.finBasis ℝ E
  let rank (i : I) := rankBasisCLM (E := E) i
  let incoming (p : X) : Ico a m × Torus2 := (p.1.1, p.2.1)
  have hIncoming : Continuous incoming := continuous_fst.fst.prodMk continuous_snd.fst
  let column (i : I) (q : Ico a m × Torus2) : C(Torus2, E) :=
    torusKernelInputColumn (liftedHeatKernelAtSourceTime B c hB₁ hc₁ q.1) q.2 (b₀ i)
  have hColumn (i : I) : Continuous (column i) :=
    continuous_incoming_kernelColumn ham B c hB₁ hc₁ (b₀ i)
  let f (i : I) := column i ∘ incoming
  have hf (i : I) : Continuous (f i) := (hColumn i).comp hIncoming
  let d (i : I) (p : X) : E := P (f i p) p.1.2 p.2.2
  have hd (i : I) : Continuous (d i) :=
    ((P.continuous.comp (hf i)).eval continuous_fst.snd).eval continuous_snd.snd
  let D := (ContinuousLinearMap.snd ℝ
    C(Torus2, E) C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)).comp (torusC1Submodule E).subtypeL
  let g (i : I) (p : X) : (Fin 2 → ℝ) →L[ℝ] E := D (G (f i p) p.1.2) p.2.2
  have hg (i : I) : Continuous (g i) :=
    (D.continuous.comp ((G.continuous.comp (hf i)).eval continuous_fst.snd)).eval continuous_snd.snd
  let Dt : C(X, E →L[ℝ] E) :=
    ⟨fun p => ∑ i, rank i (d i p),
      continuous_finsetSum _ fun i _ => (rank i).continuous.comp (hd i)⟩
  let Dx : C(X, (Fin 2 → ℝ) →L[ℝ] E →L[ℝ] E) :=
    ⟨fun p => ∑ i, (rank i).comp (g i p),
      continuous_finsetSum _ fun i _ => (hg i).const_clm_comp (rank i)⟩
  refine ⟨Dt, Dx, fun p => ?_⟩
  let s := (p.1.1 : ℝ)
  let t := (p.1.2 : ℝ)
  let y := p.2.1
  let x := p.2.2
  let hSub : Icc s b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc p.1.1.property.1 le_rfl) Subset.rfl
  let hBs (j : Fin 2) := (hB j).mono hSub
  let hcs := hc.mono hSub
  let F := liftedHeatKernelOutputAtRealTime B c hBs hcs y
  have hValue (i : I) (r : Ioc m b) (z : Torus2) :
      F z r (b₀ i) = S (f i p) ⟨r, r.property.1.le, r.property.2⟩ z := by
    have h := liftedHeatKernelTimeColumn_eq_outgoing p.1.1.property.2 hmb B c hBs hcs y (b₀ i) r
    rw [liftedHeatKernelTimeColumn_of_mem B c hBs hcs y (b₀ i)
      ⟨p.1.1.property.2, hmb.le⟩] at h
    rw [liftedHeatKernelOutputAtRealTime_apply]
    exact congrArg (fun u : C(Torus2, E) => u z) h
  change (n < t → t < b → HasDerivAt (F x) (Dt p) t) ∧
    ∀ z : Fin 2 → ℝ, torusProj z = x →
      HasFDerivAt (fun w => F (torusProj w) t) (Dx p) z
  constructor
  · intro hnt htb
    change HasDerivAt (F x) (∑ i, rankBasisCLM i (d i p)) t
    apply hasDerivAt_end_of_basis_columns
    intro i
    have hU : HasDerivAt (fun r => IccExtend hmb.le (S (f i p)) r x) (d i p) t :=
      (ContinuousMap.evalCLM (R := ℝ) (M := E) x).hasFDerivAt.comp_hasDerivAt t
        (hPD (f i p) t ⟨hnt, htb⟩)
    apply hU.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hmn.trans hnt) htb] with r hr
    change F x r (b₀ i) = IccExtend hmb.le (S (f i p)) r x
    rw [IccExtend_of_mem hmb.le _ ⟨hr.1.le, hr.2.le⟩]
    exact hValue i ⟨r, hr.1, hr.2.le⟩ x
  · intro z hz
    change HasFDerivAt (fun w => F (torusProj w) t)
      (∑ i, (rankBasisCLM i).comp (g i p)) z
    apply hasFDerivAt_end_of_basis_columns
    intro i
    let U := G (f i p) p.1.2
    have hEq : (fun w => U.1.1 (torusProj w)) = fun w => F (torusProj w) t (b₀ i) := by
      funext w
      rw [← torusC1ValueCLM_apply]
      have h := congrArg (fun u : C(Torus2, E) => u (torusProj w)) (hG (f i p) p.1.2)
      exact h.trans (hValue i ⟨t, hmn.trans_le p.1.2.property.1, p.1.2.property.2⟩
        (torusProj w)).symm
    change HasFDerivAt (fun w => F (torusProj w) t (b₀ i)) (U.1.2 x) z
    rw [← hEq, ← hz]
    exact U.2 z

end OutputDerivatives

section LocalCalculus

private noncomputable def extendPartial {X Y : Type*} [Zero Y] (W : Set X) (D : W → Y) :
    X → Y := by
  classical
  exact fun x => if hx : x ∈ W then D ⟨x, hx⟩ else 0

private theorem extendPartial_of_mem {X Y : Type*} [Zero Y] {W : Set X} {x : X}
    (D : W → Y) (hx : x ∈ W) : extendPartial W D x = D ⟨x, hx⟩ := by
  classical
  rw [extendPartial, dite_eq_left hx]

private theorem continuousOn_extendPartial {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Zero Y] {W : Set X} {D : W → Y}
    (hD : Continuous D) : ContinuousOn (extendPartial W D) W := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have h : W.domRestrict (extendPartial W D) = D :=
    funext fun x => extendPartial_of_mem D x.property
  rw [h]
  exact hD

private theorem hasFDerivAt_uncurry_on_open {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X → Y → Z) {W : Set (X × Y)} (hW : IsOpen W) {p : X × Y} (hp : p ∈ W)
    (D₁ : X × Y → X →L[ℝ] Z) (D₂ : X × Y → Y →L[ℝ] Z)
    (hC₁ : ContinuousOn D₁ W) (hC₂ : ContinuousOn D₂ W)
    (hD₁ : ∀ q ∈ W, HasFDerivAt (fun x => F x q.2) (D₁ q) q.1)
    (hD₂ : ∀ q ∈ W, HasFDerivAt (F q.1) (D₂ q) q.2) :
    HasFDerivAt (Function.uncurry F) ((D₁ p).coprod (D₂ p)) p := by
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hp
  exact (hasStrictFDerivAt_uncurry_coprod (u := p) (f := F)
    (f₁ := fun x y => D₁ (x, y)) (f₂ := fun x y => D₂ (x, y))
    (hNear.mono fun _ hq => hD₁ _ hq) (hNear.mono fun _ hq => hD₂ _ hq)
    ((hC₁ p hp).continuousAt hNear) ((hC₂ p hp).continuousAt hNear)).hasFDerivAt

end LocalCalculus

section OutputBlock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The output-time function for a fixed source point in a split slab. -/
@[expose] noncomputable def liftedHeatKernelPatchOutputAtRealTime {a m b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (s : Ico a m) : Torus2 → Torus2 → ℝ → E →L[ℝ] E :=
  liftedHeatKernelOutputAtRealTime B c
    (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc s.property.1 le_rfl) Subset.rfl))
    (hc.mono (Set.prod_mono (Icc_subset_Icc s.property.1 le_rfl) Subset.rfl))

/-- The derivative in the output time and lifted output position together,
as a continuous operator family on a fixed positive-gap patch. -/
theorem exists_liftedHeatKernel_outputBlockDerivative_on_patch {a m n b : ℝ}
    (ham : a < m) (hmn : m < n) (hnb : n < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ D : C(LiftedHeatDerivativePatch a m n b, (ℝ × (Fin 2 → ℝ)) →L[ℝ] E →L[ℝ] E),
      ∀ (s : Ico a m) (t : Icc n b) (y : Torus2) (x : Fin 2 → ℝ), n < (t : ℝ) → (t : ℝ) < b →
        HasFDerivAt (fun q : ℝ × (Fin 2 → ℝ) =>
          liftedHeatKernelPatchOutputAtRealTime B c hB hc s y (torusProj q.2) q.1)
          (D ((s, t), (y, torusProj x))) ((t : ℝ), x) := by
  obtain ⟨Dt, Dx, hD⟩ := exists_liftedHeatKernel_outputDerivatives_on_patch ham hmn hnb B c hB hc
  let L : (E →L[ℝ] E) →L[ℝ] ℝ →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] E) (ContinuousLinearMap.id ℝ ℝ)
  let D : C(LiftedHeatDerivativePatch a m n b, (ℝ × (Fin 2 → ℝ)) →L[ℝ] E →L[ℝ] E) :=
    ⟨fun p => (L (Dt p)).coprod (Dx p),
      (L.continuous.comp Dt.continuous).continuousLinearMapCoprod Dx.continuous⟩
  refine ⟨D, fun s t y x hnt htb => ?_⟩
  let W : Set (ℝ × (Fin 2 → ℝ)) := Ioo n b ×ˢ univ
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hp : ((t : ℝ), x) ∈ W := ⟨⟨hnt, htb⟩, mem_univ _⟩
  let map (q : W) : LiftedHeatDerivativePatch a m n b :=
    ((s, ⟨q.val.1, q.property.1.1.le, q.property.1.2.le⟩), (y, torusProj q.val.2))
  have hmap : Continuous map :=
    (continuous_const.prodMk ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_const.prodMk (torusProj_isOpenQuotientMap.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))
  let D₁ := extendPartial W (fun q => L (Dt (map q)))
  let D₂ := extendPartial W (fun q => Dx (map q))
  have hC₁ : ContinuousOn D₁ W := continuousOn_extendPartial
    (L.continuous.comp (Dt.continuous.comp hmap))
  have hC₂ : ContinuousOn D₂ W := continuousOn_extendPartial (Dx.continuous.comp hmap)
  let F (r : ℝ) (z : Fin 2 → ℝ) :=
    liftedHeatKernelPatchOutputAtRealTime B c hB hc s y (torusProj z) r
  have h₁ (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ W) :
      HasFDerivAt (fun r => F r q.2) (D₁ q) q.1 := by
    have h := (hD (map ⟨q, hq⟩)).1 hq.1.1 hq.1.2
    change HasFDerivAt (fun r => F r q.2) (extendPartial W _ q) q.1
    rw [extendPartial_of_mem _ hq]
    exact h.hasFDerivAt
  have h₂ (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ W) :
      HasFDerivAt (F q.1) (D₂ q) q.2 := by
    have h := (hD (map ⟨q, hq⟩)).2 q.2 rfl
    change HasFDerivAt (F q.1) (extendPartial W _ q) q.2
    rw [extendPartial_of_mem _ hq]
    exact h
  have h := hasFDerivAt_uncurry_on_open F hW hp D₁ D₂ hC₁ hC₂ h₁ h₂
  have hFirst : D₁ ((t : ℝ), x) = L (Dt ((s, t), (y, torusProj x))) :=
    extendPartial_of_mem _ hp
  have hSecond : D₂ ((t : ℝ), x) = Dx ((s, t), (y, torusProj x)) :=
    extendPartial_of_mem _ hp
  rw [hFirst, hSecond] at h
  exact h

end OutputBlock

/-- Time and a lifted spatial point. The kernel arguments use the source
pair first and the output pair second. -/
abbrev LiftedHeatSpaceTime := ℝ × (Fin 2 → ℝ)

section JointDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The canonical kernel on real time and lifted space, set to zero outside
the admissible positive-gap time pairs of the slab. -/
@[expose] noncomputable def liftedHeatKernelOnRealTimeSpace {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (p : LiftedHeatSpaceTime × LiftedHeatSpaceTime) : E →L[ℝ] E :=
  if hp : a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b then
    liftedHeatKernelAtTimeGap B c hB hc ⟨(p.1.1, p.2.1), hp⟩
      (torusProj p.1.2, torusProj p.2.2)
  else 0

private theorem liftedHeatKernelOnRealTimeSpace_eq_output {a m b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (s : Ico a m) (y : Fin 2 → ℝ) (q : LiftedHeatSpaceTime) :
    liftedHeatKernelOnRealTimeSpace B c hB hc (((s : ℝ), y), q) =
      liftedHeatKernelPatchOutputAtRealTime B c hB hc s (torusProj y) (torusProj q.2) q.1 := by
  by_cases h : q.1 ∈ Ioc (s : ℝ) b
  · have hp : a ≤ (s : ℝ) ∧ (s : ℝ) < q.1 ∧ q.1 ≤ b := ⟨s.property.1, h.1, h.2⟩
    rw [liftedHeatKernelOnRealTimeSpace, dite_eq_left hp, liftedHeatKernelPatchOutputAtRealTime,
      liftedHeatKernelOutputAtRealTime, dite_eq_left h]
    rfl
  · have hp : ¬ (a ≤ (s : ℝ) ∧ (s : ℝ) < q.1 ∧ q.1 ≤ b) := fun hp => h hp.2
    rw [liftedHeatKernelOnRealTimeSpace, dite_eq_right hp, liftedHeatKernelPatchOutputAtRealTime,
      liftedHeatKernelOutputAtRealTime, dite_eq_right h]

private noncomputable def reflectHeatSpaceTime : LiftedHeatSpaceTime →L[ℝ] LiftedHeatSpaceTime :=
  (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))

private theorem reflectHeatSpaceTime_apply (p : LiftedHeatSpaceTime) :
    reflectHeatSpaceTime p = (-p.1, p.2) := rfl

private theorem liftedHeatKernelOnRealTimeSpace_adjoint_reflect {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (p : LiftedHeatSpaceTime × LiftedHeatSpaceTime) :
    liftedHeatKernelOnRealTimeSpace B c hB hc p =
      ContinuousLinearMap.adjoint
        (liftedHeatKernelOnRealTimeSpace (reversedAdjointDrift B) (reversedAdjointPotential B c)
          (contDiffOn_reversedAdjointDrift hB)
          (contDiffOn_reversedAdjointPotential (k := 2) hab
            (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc)
          (reflectHeatSpaceTime p.2, reflectHeatSpaceTime p.1)) := by
  let s := p.1.1
  let t := p.2.1
  let hBr := contDiffOn_reversedAdjointDrift hB
  let hCr := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc
  rw [reflectHeatSpaceTime_apply, reflectHeatSpaceTime_apply]
  by_cases hp : a ≤ s ∧ s < t ∧ t ≤ b
  · have hq : -b ≤ -t ∧ -t < -s ∧ -s ≤ -a :=
      ⟨neg_le_neg hp.2.2, neg_lt_neg hp.2.1, neg_le_neg hp.1⟩
    rw [liftedHeatKernelOnRealTimeSpace, dite_eq_left hp,
      liftedHeatKernelOnRealTimeSpace, dite_eq_left hq]
    let hSub : Icc s t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc hp.1 hp.2.2) Subset.rfl
    have h := liftedHeatKernel_reversedAdjoint hp.2.1 B c
      (fun j => (hB j).mono hSub) (hc.mono hSub)
    have hEval := congrArg
      (fun K : C(Torus2 × Torus2, E →L[ℝ] E) => K (torusProj p.2.2, torusProj p.1.2)) h
    have heq :
        liftedHeatKernelAtTimeGap (reversedAdjointDrift B) (reversedAdjointPotential B c)
          hBr hCr ⟨(-t, -s), hq⟩ (torusProj p.2.2, torusProj p.1.2) =
        ContinuousLinearMap.adjoint (liftedHeatKernelAtTimeGap B c hB hc ⟨(s, t), hp⟩
          (torusProj p.1.2, torusProj p.2.2)) :=
      hEval
    change _ = ContinuousLinearMap.adjoint
      (liftedHeatKernelAtTimeGap (reversedAdjointDrift B) (reversedAdjointPotential B c)
        hBr hCr ⟨(-t, -s), hq⟩ (torusProj p.2.2, torusProj p.1.2))
    rw [heq, ContinuousLinearMap.adjoint_adjoint]
  · have hq : ¬ (-b ≤ -t ∧ -t < -s ∧ -s ≤ -a) := fun h =>
      hp ⟨neg_le_neg_iff.mp h.2.2, neg_lt_neg_iff.mp h.2.1, neg_le_neg_iff.mp h.1⟩
    rw [liftedHeatKernelOnRealTimeSpace, dite_eq_right hp,
      liftedHeatKernelOnRealTimeSpace, dite_eq_right hq, map_zero]

private theorem contDiffOn_one_closure_of_derivative {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Z} {D : X → X →L[ℝ] Z} {W : Set X}
    (hW : IsOpen W) (hConv : Convex ℝ W) (hNonempty : W.Nonempty)
    (hF : ContinuousOn F (closure W)) (hD : ContinuousOn D (closure W))
    (hInterior : ∀ q ∈ W, HasFDerivAt F (D q) q) :
    ContDiffOn ℝ 1 F (closure W) := by
  have hDiff : DifferentiableOn ℝ F W :=
    fun q hq => (hInterior q hq).differentiableAt.differentiableWithinAt
  have h (q : X) (hq : q ∈ closure W) : HasFDerivWithinAt F (D q) (closure W) q := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff hConv hW
      (fun v hv => (hF v hv).mono subset_closure)
    have hlim : Tendsto D (𝓝[W] q) (𝓝 (D q)) := (hD q hq).mono subset_closure
    apply hlim.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := W) (a := q)] with v hv
    exact (hInterior v hv).fderiv.symm
  have hUnique : UniqueDiffOn ℝ (closure W) :=
    uniqueDiffOn_convex hConv.closure (hNonempty.mono (interior_maximal subset_closure hW))
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin hUnique]
  refine ⟨fun q hq => (h q hq).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hD.congr (fun q hq => (h q hq).fderivWithin (hUnique q hq))

/-- Continuity of the real-time lifted kernel on the admissible time pairs. -/
theorem continuousOn_liftedHeatKernelOnRealTimeSpace {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContinuousOn (liftedHeatKernelOnRealTimeSpace B c hB hc)
      {p | a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b} := by
  let W : Set (LiftedHeatSpaceTime × LiftedHeatSpaceTime) :=
    {p | a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b}
  change ContinuousOn _ W
  apply continuousOn_iff_continuous_domRestrict.mpr
  let v (p : W) := p.val
  have hv : Continuous v := continuous_subtype_val
  let i (p : W) : LiftedHeatTimeGap a b × (Torus2 × Torus2) :=
    (⟨((v p).1.1, (v p).2.1), p.property⟩, (torusProj (v p).1.2, torusProj (v p).2.2))
  have hπ := torusProj_isOpenQuotientMap.continuous
  have hi : Continuous i :=
    ((hv.fst.fst.prodMk hv.snd.fst).subtype_mk _).prodMk
      ((hπ.comp hv.fst.snd).prodMk (hπ.comp hv.snd.snd))
  let F (q : LiftedHeatTimeGap a b × (Torus2 × Torus2)) :=
    liftedHeatKernelAtTimeGap B c hB hc q.1 q.2
  have hF : Continuous F := continuous_liftedHeatKernelAtTimeGap_eval B c hB hc
  have hEq : W.domRestrict (liftedHeatKernelOnRealTimeSpace B c hB hc) = F ∘ i := by
    funext p
    change liftedHeatKernelOnRealTimeSpace B c hB hc p.val = _
    have hp : a ≤ p.val.1.1 ∧ p.val.1.1 < p.val.2.1 ∧ p.val.2.1 ≤ b := p.property
    rw [liftedHeatKernelOnRealTimeSpace, dite_eq_left hp]
    rfl
  rw [hEq]
  exact hF.comp hi

/-- The canonical positive-gap kernel is jointly continuously differentiable
in both times and both lifted spatial variables, with within derivatives at
the closed time faces. -/
theorem contDiffOn_liftedHeatKernelOnRealTimeSpace {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1 (liftedHeatKernelOnRealTimeSpace B c hB hc)
      {p | a ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b} := by
  intro p hp
  obtain ⟨m, hsm, hmt⟩ := exists_between hp.2.1
  obtain ⟨l, hsl, hlm⟩ := exists_between hsm
  obtain ⟨n, hmn, hnt⟩ := exists_between hmt
  have ham := hp.1.trans_lt hsm
  have hnb := hnt.trans_le hp.2.2
  have hab := ham.trans (hmn.trans hnb)
  have hal : a < l := hp.1.trans_lt hsl
  have hmb : m < b := hmn.trans hnb
  let hBr := contDiffOn_reversedAdjointDrift hB
  let hCr := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc
  obtain ⟨Do, hDo⟩ := exists_liftedHeatKernel_outputBlockDerivative_on_patch ham hmn hnb B c hB hc
  obtain ⟨Dr, hDr⟩ := exists_liftedHeatKernel_outputBlockDerivative_on_patch
    (neg_lt_neg hmb) (neg_lt_neg hlm) (neg_lt_neg hal)
    (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr
  let X := LiftedHeatSpaceTime × LiftedHeatSpaceTime
  let W : Set X := {q | a < q.1.1 ∧ q.1.1 < l ∧ n < q.2.1 ∧ q.2.1 < b}
  let V : Set X := {q | a ≤ q.1.1 ∧ q.1.1 ≤ l ∧ n ≤ q.2.1 ∧ q.2.1 ≤ b}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_fst.fst).inter
    ((isOpen_lt continuous_fst.fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd.fst).inter
        (isOpen_lt continuous_snd.fst continuous_const)))
  have hpV : p ∈ V := ⟨hp.1, hsl.le, hnt.le, hp.2.2⟩
  have hWV : W ⊆ V := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hwProd : W =
      (Ioo a l ×ˢ (univ : Set (Fin 2 → ℝ))) ×ˢ (Ioo n b ×ˢ univ) := by
    ext q
    change (a < q.1.1 ∧ q.1.1 < l ∧ n < q.2.1 ∧ q.2.1 < b) ↔
      ((a < q.1.1 ∧ q.1.1 < l) ∧ True) ∧ ((n < q.2.1 ∧ q.2.1 < b) ∧ True)
    simp only [and_true, and_assoc]
  have hvProd : V =
      (Icc a l ×ˢ (univ : Set (Fin 2 → ℝ))) ×ˢ (Icc n b ×ˢ univ) := by
    ext q
    change (a ≤ q.1.1 ∧ q.1.1 ≤ l ∧ n ≤ q.2.1 ∧ q.2.1 ≤ b) ↔
      ((a ≤ q.1.1 ∧ q.1.1 ≤ l) ∧ True) ∧ ((n ≤ q.2.1 ∧ q.2.1 ≤ b) ∧ True)
    simp only [and_true, and_assoc]
  have hClosure : closure W = V := by
    have h₁ : closure (Ioo a l ×ˢ (univ : Set (Fin 2 → ℝ))) = Icc a l ×ˢ univ := by
      rw [closure_prod_eq, closure_Ioo hal.ne, closure_univ]
    have h₂ : closure (Ioo n b ×ˢ (univ : Set (Fin 2 → ℝ))) = Icc n b ×ˢ univ := by
      rw [closure_prod_eq, closure_Ioo hnb.ne, closure_univ]
    calc
      closure W = closure ((Ioo a l ×ˢ (univ : Set (Fin 2 → ℝ))) ×ˢ (Ioo n b ×ˢ univ)) :=
        congrArg (closure : Set X → Set X) hwProd
      _ = closure (Ioo a l ×ˢ univ) ×ˢ closure (Ioo n b ×ˢ univ) := closure_prod_eq
      _ = V := by rw [h₁, h₂, hvProd]
  have hConv : Convex ℝ W := by
    rw [hwProd]
    exact ((convex_Ioo a l).prod convex_univ).prod ((convex_Ioo n b).prod convex_univ)
  have hNonempty : W.Nonempty := by
    obtain ⟨s, has, hsl⟩ := exists_between hal
    obtain ⟨t, hnt, htb⟩ := exists_between hnb
    exact ⟨((s, 0), (t, 0)), has, hsl, hnt, htb⟩
  let z (q : V) : X := q.val
  have hz : Continuous z := continuous_subtype_val
  let ys (q : V) := torusProj (z q).1.2
  let xs (q : V) := torusProj (z q).2.2
  have hys : Continuous ys := torusProj_isOpenQuotientMap.continuous.comp hz.fst.snd
  have hxs : Continuous xs := torusProj_isOpenQuotientMap.continuous.comp hz.snd.snd
  let out (q : V) : LiftedHeatDerivativePatch a m n b :=
    ((⟨(z q).1.1, q.property.1, q.property.2.1.trans_lt hlm⟩,
      ⟨(z q).2.1, q.property.2.2.1, q.property.2.2.2⟩), (ys q, xs q))
  let rev (q : V) : LiftedHeatDerivativePatch (-b) (-m) (-l) (-a) :=
    ((⟨-(z q).2.1, neg_le_neg q.property.2.2.2, neg_lt_neg (hmn.trans_le q.property.2.2.1)⟩,
      ⟨-(z q).1.1, neg_le_neg q.property.2.1, neg_le_neg q.property.1⟩), (xs q, ys q))
  have hout : Continuous out :=
    ((hz.fst.fst.subtype_mk _).prodMk (hz.snd.fst.subtype_mk _)).prodMk (hys.prodMk hxs)
  have hrev : Continuous rev :=
    ((hz.snd.fst.neg.subtype_mk _).prodMk (hz.fst.fst.neg.subtype_mk _)).prodMk (hxs.prodMk hys)
  let R := reflectHeatSpaceTime
  let A : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let F (q r : LiftedHeatSpaceTime) := liftedHeatKernelOnRealTimeSpace B c hB hc (q, r)
  let Fr (q r : LiftedHeatSpaceTime) := liftedHeatKernelOnRealTimeSpace
    (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr (q, r)
  let Ds := extendPartial V (fun q => A.comp ((Dr (rev q)).comp R))
  let Dt := extendPartial V (fun q => Do (out q))
  have hCs : ContinuousOn Ds V :=
    continuousOn_extendPartial (((Dr.continuous.comp hrev).clm_comp_const R).const_clm_comp A)
  have hCt : ContinuousOn Dt V := continuousOn_extendPartial (Do.continuous.comp hout)
  have hDt (q : X) (hq : q ∈ W) : HasFDerivAt (F q.1) (Dt q) q.2 := by
    let q' : V := ⟨q, hWV hq⟩
    rw [show Dt q = Do (out q') from extendPartial_of_mem _ (hWV hq)]
    have h := hDo (out q').1.1 (out q').1.2 (torusProj q.1.2) q.2.2
      hq.2.2.1 hq.2.2.2
    have heq : F q.1 = fun u : LiftedHeatSpaceTime =>
        liftedHeatKernelPatchOutputAtRealTime B c hB hc (out q').1.1
          (torusProj q.1.2) (torusProj u.2) u.1 :=
      funext fun u => liftedHeatKernelOnRealTimeSpace_eq_output B c hB hc
        (out q').1.1 q.1.2 u
    rw [heq]
    exact h
  have hDs (q : X) (hq : q ∈ W) : HasFDerivAt (fun u => F u q.2) (Ds q) q.1 := by
    let q' : V := ⟨q, hWV hq⟩
    rw [show Ds q = A.comp ((Dr (rev q')).comp R) from extendPartial_of_mem _ (hWV hq)]
    have h := hDr (rev q').1.1 (rev q').1.2 (torusProj q.2.2) q.1.2
      (neg_lt_neg hq.2.1) (neg_lt_neg hq.1)
    have heq : Fr (R q.2) = fun u : LiftedHeatSpaceTime =>
        liftedHeatKernelPatchOutputAtRealTime
          (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr
          (rev q').1.1 (torusProj q.2.2) (torusProj u.2) u.1 :=
      funext fun u => liftedHeatKernelOnRealTimeSpace_eq_output
        (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr
        (rev q').1.1 q.2.2 u
    have hRev : HasFDerivAt (Fr (R q.2)) (Dr (rev q')) (R q.1) := by
      rw [heq]
      exact h
    have hFun : (fun u => F u q.2) = fun u => A (Fr (R q.2) (R u)) :=
      funext fun u => liftedHeatKernelOnRealTimeSpace_adjoint_reflect hab B c hB hc (u, q.2)
    rw [hFun]
    exact A.hasFDerivAt.comp q.1 (hRev.comp q.1 R.hasFDerivAt)
  let D (q : X) := (Ds q).coprod (Dt q)
  have hD : ContinuousOn D V := hCs.continuousLinearMapCoprod hCt
  have hInterior (q : X) (hq : q ∈ W) :
      HasFDerivAt (Function.uncurry F) (D q) q :=
    hasFDerivAt_uncurry_on_open F hW hq Ds Dt (hCs.mono hWV) (hCt.mono hWV) hDs hDt
  let Gap : Set X := {q | a ≤ q.1.1 ∧ q.1.1 < q.2.1 ∧ q.2.1 ≤ b}
  have hVGap : V ⊆ Gap := fun _ h =>
    ⟨h.1, h.2.1.trans_lt (hlm.trans (hmn.trans_le h.2.2.1)), h.2.2.2⟩
  have hF : ContinuousOn (Function.uncurry F) V :=
    (continuousOn_liftedHeatKernelOnRealTimeSpace B c hB hc).mono hVGap
  have hBoth : ContDiffOn ℝ 1 (Function.uncurry F) V := by
    rw [← hClosure]
    exact contDiffOn_one_closure_of_derivative hW hConv hNonempty
      (hClosure.symm ▸ hF) (hClosure.symm ▸ hD) hInterior
  let O : Set X := {q | q.1.1 < l ∧ n < q.2.1}
  have hOpen : IsOpen O :=
    (isOpen_lt continuous_fst.fst continuous_const).inter
      (isOpen_lt continuous_const continuous_snd.fst)
  have hSub : Gap ∩ O ⊆ V := fun _ h => ⟨h.1.1, h.2.1.le, h.2.2.le, h.1.2.2⟩
  change ContDiffWithinAt ℝ 1 (Function.uncurry F) Gap p
  exact (contDiffWithinAt_inter (hOpen.mem_nhds ⟨hsl, hnt⟩)).mp ((hBoth p hpV).mono hSub)

/-- The joint kernel is continuously differentiable on the open time gap. -/
theorem contDiffOn_liftedHeatKernelOnRealTimeSpace_interior {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1 (liftedHeatKernelOnRealTimeSpace B c hB hc)
      {p | a < p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 < b} :=
  (contDiffOn_liftedHeatKernelOnRealTimeSpace B c hB hc).mono
    fun _ h => ⟨h.1.le, h.2.1, h.2.2.le⟩

end JointDerivatives

end YangMillsGlobal

end
