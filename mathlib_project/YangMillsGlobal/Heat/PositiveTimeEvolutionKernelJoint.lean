/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelTime

/-! # Joint continuity of canonical kernels at positive gaps -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private theorem continuous_of_open_restrictions {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (h : ∀ p, ∃ U : Set X, p ∈ U ∧ IsOpen U ∧ Continuous (U.domRestrict f)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨U, hp, hOpen, hU⟩ := h p
  exact ((continuousOn_iff_continuous_domRestrict.mpr hU) p hp).continuousAt (hOpen.mem_nhds hp)

section FixedEnd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem continuous_torusKernelInputColumn
    (K : C(Torus2 × Torus2, E →L[ℝ] E)) (e : E) :
    Continuous (fun y => torusKernelInputColumn K y e) := by
  let L := ContinuousLinearMap.compLeftContinuous ℝ Torus2 (ContinuousLinearMap.apply ℝ E e)
  have h : (fun y => torusKernelInputColumn K y e) = fun y => L (K.curry y) := by
    funext y
    apply ContinuousMap.ext
    intro x
    rfl
  rw [h]
  exact L.continuous.comp K.curry.continuous

private theorem continuous_end_of_basis_columns {X : Type*} [TopologicalSpace X]
    (K : X → E →L[ℝ] E)
    (h : ∀ i : Fin (Module.finrank ℝ E), Continuous (fun p => K p (Module.finBasis ℝ E i))) :
    Continuous K := by
  classical
  let b := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let R (i : Fin (Module.finrank ℝ E)) := ContinuousLinearMap.smulRightL ℝ E E (c i)
  have hSum : (fun p => ∑ i, R i (K p (b i))) = K := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply, R, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    calc
      _ = K p (∑ i, c i v • b i) := by simp only [map_sum, map_smul]
      _ = _ := congrArg (K p) (b.sum_repr v)
  rw [← hSum]
  exact continuous_finsetSum _ (fun i _ => (R i).continuous.comp (h i))

/-- The kernel with the input time fixed at the lower slab face. -/
@[expose] noncomputable def liftedHeatKernelAtOutputTime {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (t : Ioc a b) : C(Torus2 × Torus2, E →L[ℝ] E) :=
  liftedHeatKernel t.property.1 B c
    (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl t.property.2) Subset.rfl))
    (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl t.property.2) Subset.rfl))

private theorem continuous_liftedHeatKernelAtOutputTime_on_tail {a m b : ℝ}
    (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : Ioc m b × (Torus2 × Torus2) =>
      liftedHeatKernelAtOutputTime B c hB hc
        ⟨p.1, ham.trans p.1.property.1, p.1.property.2⟩ p.2) := by
  let hSub : Icc m b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let hB₁ (j : Fin 2) := ((hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)).mono hSub
  let hc₁ := (hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).mono hSub
  let S := liftedHeatPathCLM hmb B c hB₁ hc₁
  let K := liftedHeatKernelAtOutputTime B c hB hc ⟨m, ham, hmb.le⟩
  let T (p : Ioc m b × (Torus2 × Torus2)) : Icc m b :=
    ⟨p.1, p.1.property.1.le, p.1.property.2⟩
  have hT : Continuous T := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  apply continuous_end_of_basis_columns
  intro i
  let e := Module.finBasis ℝ E i
  let f (p : Ioc m b × (Torus2 × Torus2)) := torusKernelInputColumn K p.2.1 e
  have hf : Continuous f := (continuous_torusKernelInputColumn K e).comp continuous_snd.fst
  have hCont : Continuous (fun p : Ioc m b × (Torus2 × Torus2) => S (f p) (T p) p.2.2) :=
    ((S.continuous.comp hf).eval hT).eval continuous_snd.snd
  have hEq (p : Ioc m b × (Torus2 × Torus2)) :
      S (f p) (T p) p.2.2 = liftedHeatKernelAtOutputTime B c hB hc
        ⟨p.1, ham.trans p.1.property.1, p.1.property.2⟩ p.2 e := by
    have h := liftedHeatKernelTimeColumn_eq_outgoing ham hmb B c hB hc p.2.1 e p.1
    rw [liftedHeatKernelTimeColumn_of_mem B c hB hc p.2.1 e ⟨ham, hmb.le⟩,
      liftedHeatKernelTimeColumn_of_mem B c hB hc p.2.1 e
        ⟨ham.trans p.1.property.1, p.1.property.2⟩] at h
    exact (congrArg (fun u : C(Torus2, E) => u p.2.2) h).symm
  have he := funext hEq
  rw [he] at hCont
  exact hCont

/-- With input time fixed, the kernel is jointly continuous in its output
time and both spatial points, including the top time face. -/
theorem continuous_liftedHeatKernelAtOutputTime {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : Ioc a b × (Torus2 × Torus2) =>
      liftedHeatKernelAtOutputTime B c hB hc p.1 p.2) := by
  let X := Ioc a b × (Torus2 × Torus2)
  let F (q : X) := liftedHeatKernelAtOutputTime B c hB hc q.1 q.2
  change Continuous F
  apply continuous_of_open_restrictions
  intro p
  obtain ⟨m, ham, hmp⟩ := exists_between p.1.property.1
  have hmb : m < b := hmp.trans_le p.1.property.2
  let W : Set X := {q | m < (q.1 : ℝ)}
  have hOpen : IsOpen W :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  let i (q : W) : Ioc m b × (Torus2 × Torus2) :=
    (⟨q.1.1, q.property, q.1.1.property.2⟩, q.1.2)
  have hi : Continuous i :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let G (q : Ioc m b × (Torus2 × Torus2)) :=
    liftedHeatKernelAtOutputTime B c hB hc ⟨q.1, ham.trans q.1.property.1, q.1.property.2⟩ q.2
  have hG : Continuous G := continuous_liftedHeatKernelAtOutputTime_on_tail ham hmb B c hB hc
  refine ⟨W, hmp, hOpen, ?_⟩
  have hEq : W.domRestrict F = G ∘ i := funext fun q => rfl
  rw [hEq]
  exact hG.comp hi

/-- The kernel with the output time fixed at the upper slab face. -/
@[expose] noncomputable def liftedHeatKernelAtSourceTime {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (s : Ico a b) : C(Torus2 × Torus2, E →L[ℝ] E) :=
  liftedHeatKernel s.property.2 B c
    (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc s.property.1 le_rfl) Subset.rfl))
    (hc.mono (Set.prod_mono (Icc_subset_Icc s.property.1 le_rfl) Subset.rfl))

/-- With output time fixed, the kernel is jointly continuous in its input
time and both spatial points, including the lower time face. -/
theorem continuous_liftedHeatKernelAtSourceTime {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : Ico a b × (Torus2 × Torus2) =>
      liftedHeatKernelAtSourceTime B c hB hc p.1 p.2) := by
  let hBr := contDiffOn_reversedAdjointDrift hB
  let hCr := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc
  let R (p : Ico a b × (Torus2 × Torus2)) : Ioc (-b) (-a) × (Torus2 × Torus2) :=
    (⟨-(p.1 : ℝ), neg_lt_neg p.1.property.2, neg_le_neg p.1.property.1⟩, (p.2.2, p.2.1))
  have hR : Continuous R :=
    ((continuous_subtype_val.comp continuous_fst).neg.subtype_mk _).prodMk
      (continuous_snd.snd.prodMk continuous_snd.fst)
  have hCont : Continuous (fun p : Ico a b × (Torus2 × Torus2) =>
      ContinuousLinearMap.adjoint
        (liftedHeatKernelAtOutputTime (reversedAdjointDrift B) (reversedAdjointPotential B c)
          hBr hCr (R p).1 (R p).2)) :=
    ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_liftedHeatKernelAtOutputTime
        (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr).comp hR)
  have he (p : Ico a b × (Torus2 × Torus2)) :
      ContinuousLinearMap.adjoint
        (liftedHeatKernelAtOutputTime (reversedAdjointDrift B) (reversedAdjointPotential B c)
          hBr hCr (R p).1 (R p).2) = liftedHeatKernelAtSourceTime B c hB hc p.1 p.2 := by
    let hSub : Icc (p.1 : ℝ) b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc p.1.property.1 le_rfl) Subset.rfl
    let hB₁ (j : Fin 2) := (hB j).mono hSub
    let hc₁ := hc.mono hSub
    have hEq := congrArg (fun K : C(Torus2 × Torus2, E →L[ℝ] E) => K (p.2.2, p.2.1))
      (liftedHeatKernel_reversedAdjoint p.1.property.2 B c hB₁ hc₁)
    change liftedHeatKernelAtOutputTime (reversedAdjointDrift B) (reversedAdjointPotential B c)
      hBr hCr (R p).1 (R p).2 =
      ContinuousLinearMap.adjoint (liftedHeatKernelAtSourceTime B c hB hc p.1 p.2) at hEq
    rw [hEq, ContinuousLinearMap.adjoint_adjoint]
  rwa [funext he] at hCont

end FixedEnd

/-- A strictly ordered pair of times in a closed slab. -/
abbrev LiftedHeatTimeGap (a b : ℝ) :=
  {p : ℝ × ℝ // a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}

section BothTimes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Evaluate the canonical kernel at the prescribed positive time gap. -/
@[expose] noncomputable def liftedHeatKernelAtTimeGap {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (p : LiftedHeatTimeGap a b) : C(Torus2 × Torus2, E →L[ℝ] E) :=
  liftedHeatKernel p.property.2.1 B c
    (fun j => (hB j).mono (Set.prod_mono
      (Icc_subset_Icc p.property.1 p.property.2.2) Subset.rfl))
    (hc.mono (Set.prod_mono (Icc_subset_Icc p.property.1 p.property.2.2) Subset.rfl))

/-- Joint continuity of the canonical kernel in both times and both spatial
points, with the closed time faces included whenever the lag is positive. -/
theorem continuous_liftedHeatKernelAtTimeGap_eval {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (fun p : LiftedHeatTimeGap a b × (Torus2 × Torus2) =>
      liftedHeatKernelAtTimeGap B c hB hc p.1 p.2) := by
  let X := LiftedHeatTimeGap a b × (Torus2 × Torus2)
  let F (p : X) := liftedHeatKernelAtTimeGap B c hB hc p.1 p.2
  let s (p : X) : ℝ := p.1.val.1
  let t (p : X) : ℝ := p.1.val.2
  have hs : Continuous s := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous t := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  change Continuous F
  apply continuous_of_open_restrictions
  intro p
  have hGap : s p < t p := p.1.property.2.1
  obtain ⟨m, hsm, hmt⟩ := exists_between hGap
  have ham : a < m := p.1.property.1.trans_lt hsm
  have hmb : m < b := hmt.trans_le p.1.property.2.2
  let W : Set X := {q | s q < m ∧ m < t q}
  have hOpen : IsOpen W := (isOpen_lt hs continuous_const).inter (isOpen_lt continuous_const ht)
  have hp : p ∈ W := ⟨hsm, hmt⟩
  let hSub₁ : Icc a m ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) Subset.rfl
  let hSub₂ : Icc m b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let hB₁ (j : Fin 2) := (hB j).mono hSub₁
  let hc₁ := hc.mono hSub₁
  let hB₂ (j : Fin 2) := (hB j).mono hSub₂
  let hc₂ := hc.mono hSub₂
  let q₀ (q : W × Torus2) : X := q.1.val
  have hq₀ : Continuous q₀ := continuous_subtype_val.comp continuous_fst
  let source (q : W × Torus2) : Ico a m × (Torus2 × Torus2) :=
    (⟨s (q₀ q), (q₀ q).1.property.1, q.1.property.1⟩, ((q₀ q).2.1, q.2))
  let target (q : W × Torus2) : Ioc m b × (Torus2 × Torus2) :=
    (⟨t (q₀ q), q.1.property.2, (q₀ q).1.property.2.2⟩, (q.2, (q₀ q).2.2))
  have hSource : Continuous source :=
    ((hs.comp hq₀).subtype_mk _).prodMk ((continuous_snd.comp hq₀).fst.prodMk continuous_snd)
  have hTarget : Continuous target :=
    ((ht.comp hq₀).subtype_mk _).prodMk (continuous_snd.prodMk (continuous_snd.comp hq₀).snd)
  let incoming (q : W × Torus2) :=
    liftedHeatKernelAtSourceTime B c hB₁ hc₁ (source q).1 (source q).2
  let outgoing (q : W × Torus2) :=
    liftedHeatKernelAtOutputTime B c hB₂ hc₂ (target q).1 (target q).2
  have hIncoming : Continuous incoming :=
    (continuous_liftedHeatKernelAtSourceTime ham B c hB₁ hc₁).comp hSource
  have hOutgoing : Continuous outgoing :=
    (continuous_liftedHeatKernelAtOutputTime B c hB₂ hc₂).comp hTarget
  let J : C(W × Torus2, E →L[ℝ] E) :=
    ⟨fun q => (outgoing q).comp (incoming q), hOutgoing.clm_comp hIncoming⟩
  have hIntegral : Continuous (fun q : W => ∫ z : Torus2, J (q, z)) :=
    continuous_torusFieldIntegral.comp J.curry.continuous
  have hPatch (q : W) : F q = ∫ z : Torus2, J (q, z) := by
    let hSub : Icc (s q) (t q) ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc q.val.1.property.1 q.val.1.property.2.2) Subset.rfl
    let hBq (j : Fin 2) := (hB j).mono hSub
    let hcq := hc.mono hSub
    have hSplit := liftedHeatKernel_eq_comp q.property.1 q.property.2 B c hBq hcq
    have hEval := congrArg
      (fun K : C(Torus2 × Torus2, E →L[ℝ] E) => K (q.val.2.1, q.val.2.2)) hSplit
    rw [torusKernelComp_apply] at hEval
    exact hEval
  refine ⟨W, hp, hOpen, ?_⟩
  have hEq : W.domRestrict F = (fun q : W => ∫ z : Torus2, J (q, z)) := funext hPatch
  rw [hEq]
  exact hIntegral

/-- The canonical kernel depends continuously on the time pair in the
spatial supremum norm of operator-valued kernels. -/
theorem continuous_liftedHeatKernelAtTimeGap {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    Continuous (liftedHeatKernelAtTimeGap B c hB hc) := by
  let K : C(LiftedHeatTimeGap a b × (Torus2 × Torus2), E →L[ℝ] E) :=
    ⟨fun p => liftedHeatKernelAtTimeGap B c hB hc p.1 p.2,
      continuous_liftedHeatKernelAtTimeGap_eval B c hB hc⟩
  have h : (fun p => K.curry p) = liftedHeatKernelAtTimeGap B c hB hc := by
    funext p
    apply ContinuousMap.ext
    intro z
    rfl
  rw [← h]
  exact K.curry.continuous

end BothTimes

end YangMillsGlobal

end
