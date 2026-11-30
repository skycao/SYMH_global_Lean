/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation

/-! # Continuous spatial kernels of positive-gap evolutions -/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

private theorem slab_product_subset {a b m n : ℝ} (ham : a ≤ m) (hnb : n ≤ b) :
    Icc m n ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
  Set.prod_mono (Icc_subset_Icc ham hnb) (Subset.rfl)

private def restrictHeatPath {W : Type*} [TopologicalSpace W] {a b m n : ℝ}
    (ham : a ≤ m) (hnb : n ≤ b) (u : C(Icc a b, W)) : C(Icc m n, W) :=
  ⟨fun t => u ⟨t, ham.trans t.property.1, t.property.2.trans hnb⟩,
    u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

private theorem restrictHeatPath_apply {W : Type*} [TopologicalSpace W] {a b m n : ℝ}
    (ham : a ≤ m) (hnb : n ≤ b) (u : C(Icc a b, W)) (t : Icc m n) :
    restrictHeatPath ham hnb u t = u ⟨t, ham.trans t.property.1, t.property.2.trans hnb⟩ := rfl

private theorem norm_liftedGraph_restrict_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b m n : ℝ}
    (hab : a < b) (hmn : m < n) (ham : a ≤ m) (hnb : n ≤ b)
    {P : ℝ → Torus2 → F}
    (hP : ContDiffOn ℝ 1 (fun p : ℝ × Direction => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ‖torusC1SlabOfContDiffOn hmn (hP.mono (slab_product_subset ham hnb))‖ ≤
      ‖torusC1SlabOfContDiffOn hab hP‖ := by
  let G := torusC1SlabOfContDiffOn hab hP
  let H := torusC1SlabOfContDiffOn hmn (hP.mono (slab_product_subset ham hnb))
  apply (ContinuousMap.norm_le H (norm_nonneg G)).mpr
  intro t
  let s : Icc a b := ⟨t, ham.trans t.property.1, t.property.2.trans hnb⟩
  have hEq : H t = G s := by
    apply torusC1ValueCLM_injective
    apply ContinuousMap.ext
    intro x
    simp only [H, G, s, torusC1ValueCLM_apply, torusC1SlabOfContDiffOn_apply]
  exact hEq ▸ G.norm_coe_le_norm s

private theorem norm_torusC1SlabCoefficientValue_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (P : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    ‖torusC1SlabCoefficientValue P‖ ≤ ‖P‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg P)).mpr
  rintro ⟨t, x⟩
  rw [torusC1SlabCoefficientValue_apply]
  exact (((P t).1.1.norm_coe_le_norm x).trans (norm_fst_le (P t).1)).trans
    (P.norm_coe_le_norm t)

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous mild path on a lifted slab, as a bounded linear function of
the initial field. -/
@[expose] noncomputable def liftedHeatPathCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    C(Torus2, E) →L[ℝ] C(Icc a b, C(Torus2, E)) :=
  Classical.choose (exists_valueEvolutionCLM hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)))

theorem isLiftedHeatSlabMild_liftedHeatPathCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (f : C(Torus2, E)) :
    IsLiftedHeatSlabMild hab B c hB hc f (liftedHeatPathCLM hab B c hB hc f) :=
  Classical.choose_spec (exists_valueEvolutionCLM hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc))) f

/-- Evaluation of the lifted mild evolution at the terminal face. -/
@[expose] noncomputable def liftedHeatEndpointCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  (ContinuousMap.evalCLM ℝ (⟨b, hab.le, le_rfl⟩ : Icc a b)).comp
    (liftedHeatPathCLM hab B c hB hc)

theorem liftedHeatEndpointCLM_apply {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (f : C(Torus2, E)) :
    liftedHeatEndpointCLM hab B c hB hc f = liftedHeatPathCLM hab B c hB hc f ⟨b, hab.le, le_rfl⟩ :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem restrict_liftedVolterra {a b m n : ℝ}
    (hab : a < b) (hmn : m < n) (ham : a ≤ m) (hnb : n ≤ b)
    {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContDiffOn ℝ 1 (fun p : ℝ × Direction => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u : C(Icc a b, C(Torus2, E))) (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (t : Icc m n) :
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hmn.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue
          (torusC1SlabOfContDiffOn hmn (hP.mono (slab_product_subset ham hnb))))
        (restrictHeatPath ham hnb u))) t =
    weightedHeatVolterraIntegral K 0 m
      (IccExtend hab.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hP)) u)) t := by
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hs₁ : s ∈ Icc m n := ⟨hs.1, hs.2.trans t.property.2⟩
  have hs₀ : s ∈ Icc a b := ⟨ham.trans hs₁.1, hs₁.2.trans hnb⟩
  dsimp only
  rw [IccExtend_of_mem hmn.le _ hs₁, IccExtend_of_mem hab.le _ hs₀]
  apply congrArg (K ((t : ℝ) - s))
  apply ContinuousMap.ext
  intro x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    torusC1SlabOfContDiffOn_apply, restrictHeatPath_apply]

private theorem restrict_liftedMild {a b m n : ℝ}
    (hab : a < b) (hmn : m < n) (ham : a ≤ m) (hnb : n ≤ b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Direction => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × Direction => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedHeatSlabMild hab B c hB hc f u) :
    IsLiftedHeatSlabMild hmn B c (fun j => (hB j).mono (slab_product_subset ham hnb))
      (hc.mono (slab_product_subset ham hnb))
      (u ⟨m, ham, hmn.le.trans hnb⟩) (restrictHeatPath ham hnb u) := by
  intro t
  rw [restrictHeatPath_apply]
  have hCInt := restrict_liftedVolterra hab hmn ham hnb hc u
    (fun r => flatHeatEvolution (Real.toNNReal r)) t
  have hBInt (j : Fin 2) := restrict_liftedVolterra hab hmn ham hnb (hB j) u
    (flatHeatEvolutionPartial j) t
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, hCInt, hBInt]
  exact heatSlabMild_restart hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc))
    f u hu ⟨m, ham, hmn.le.trans hnb⟩ ⟨t, ham.trans t.property.1, t.property.2.trans hnb⟩
    t.property.1

private theorem liftedMild_unique {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Direction => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × Direction => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (f : C(Torus2, E))
    {u v : C(Icc a b, C(Torus2, E))}
    (hu : IsLiftedHeatSlabMild hab B c hB hc f u)
    (hv : IsLiftedHeatSlabMild hab B c hB hc f v) :
    u = v :=
  heatSlabMild_unique hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)) f hu hv

/-- Restarting at an interior time gives composition of the endpoint maps. -/
theorem liftedHeatEndpointCLM_comp {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    (liftedHeatEndpointCLM hmb B c
      (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl)))
      (hc.mono (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl)))).comp
        (liftedHeatEndpointCLM ham B c
          (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl)))
          (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl hmb.le) (Subset.rfl)))) =
      liftedHeatEndpointCLM (ham.trans hmb) B c hB hc := by
  apply ContinuousLinearMap.ext
  intro f
  let hab := ham.trans hmb
  let u := liftedHeatPathCLM hab B c hB hc f
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB hc f
  let hB₁ (j : Fin 2) := (hB j).mono (slab_product_subset le_rfl hmb.le)
  let hc₁ := hc.mono (slab_product_subset le_rfl hmb.le)
  let hB₂ (j : Fin 2) := (hB j).mono (slab_product_subset ham.le le_rfl)
  let hc₂ := hc.mono (slab_product_subset ham.le le_rfl)
  have hLeft := restrict_liftedMild hab ham le_rfl hmb.le B c hB hc f u hu
  have hRight := restrict_liftedMild hab hmb ham.le le_rfl B c hB hc f u hu
  have hIni : u ⟨a, le_rfl, hab.le⟩ = f := hu.initial
  have hL : restrictHeatPath le_rfl hmb.le u = liftedHeatPathCLM ham B c hB₁ hc₁ f :=
    liftedMild_unique ham B c hB₁ hc₁ f (by simpa only [hIni] using hLeft)
      (isLiftedHeatSlabMild_liftedHeatPathCLM ham B c hB₁ hc₁ f)
  have hR : restrictHeatPath ham.le le_rfl u =
      liftedHeatPathCLM hmb B c hB₂ hc₂ (u ⟨m, ham.le, hmb.le⟩) :=
    liftedMild_unique hmb B c hB₂ hc₂ _ hRight
      (isLiftedHeatSlabMild_liftedHeatPathCLM hmb B c hB₂ hc₂ _)
  have hInit : liftedHeatEndpointCLM ham B c hB₁ hc₁ f = u ⟨m, ham.le, hmb.le⟩ := by
    rw [liftedHeatEndpointCLM_apply, ← hL, restrictHeatPath_apply]
  change liftedHeatEndpointCLM hmb B c hB₂ hc₂
    (liftedHeatEndpointCLM ham B c hB₁ hc₁ f) = _
  rw [hInit, liftedHeatEndpointCLM_apply, ← hR, restrictHeatPath_apply]
  rfl

end Evolution

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem norm_liftedGraphCoefficients_restrict_le {a b m n : ℝ}
    (hab : a < b) (hmn : m < n) (ham : a ≤ m) (hnb : n ≤ b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × Direction => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × Direction => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ‖torusC1SlabOfContDiffOn hmn (hc.mono (slab_product_subset ham hnb))‖ +
      ∑ j, ‖torusC1SlabOfContDiffOn hmn ((hB j).mono (slab_product_subset ham hnb))‖ ≤
    ‖torusC1SlabOfContDiffOn hab hc‖ + ∑ j, ‖torusC1SlabOfContDiffOn hab (hB j)‖ :=
  add_le_add (norm_liftedGraph_restrict_le hab hmn ham hnb hc)
    (Finset.sum_le_sum fun j _ => norm_liftedGraph_restrict_le hab hmn ham hnb (hB j))

/-- On short subslabs of a fixed coefficient slab, the lifted endpoint differs from
flat heat evolution by a uniformly small operator, with one bound across all small gaps. -/
theorem exists_shortTime_norm_liftedHeatEndpointCLM_sub_flat_le {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ {m n : ℝ} (hmn : m < n) (ham : a ≤ m) (hnb : n ≤ b), n - m ≤ δ →
        ∀ f : C(Torus2, E),
          ‖liftedHeatEndpointCLM hmn B c
              (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc ham hnb) Subset.rfl))
              (hc.mono (Set.prod_mono (Icc_subset_Icc ham hnb) Subset.rfl)) f -
            flatHeatEvolution (Real.toNNReal (n - m)) f‖ ≤
            C * ‖f‖ * ((n - m) + 2 * Real.sqrt (n - m)) := by
  obtain ⟨C₀, hC₀, hDuhamel⟩ := exists_norm_heatSlabMild_restart_le_uniform (E := E)
  let M := ‖torusC1SlabOfContDiffOn hab hc‖ + ∑ j, ‖torusC1SlabOfContDiffOn hab (hB j)‖
  let L := C₀ * M
  have hL : 0 ≤ L := mul_nonneg hC₀ (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hCont : Continuous (fun d : ℝ => L * (d + 2 * Real.sqrt d)) := by fun_prop
  have hSmall : ∀ᶠ d : ℝ in 𝓝 0, L * (d + 2 * Real.sqrt d) < 1 / 2 := by
    have h0 : L * ((0 : ℝ) + 2 * Real.sqrt 0) < 1 / 2 := by norm_num
    exact (hCont.continuousAt (x := 0)).tendsto.eventually (Iio_mem_nhds h0)
  obtain ⟨δ, hδ, hδSmall⟩ := Metric.eventually_nhds_iff.mp hSmall
  refine ⟨δ / 2, 2 * L, half_pos hδ, mul_nonneg zero_le_two hL, ?_⟩
  intro m n hmn ham hnb hStep f
  let hB' j := (hB j).mono (slab_product_subset ham hnb)
  let hc' := hc.mono (slab_product_subset ham hnb)
  let P j := torusC1SlabOfContDiffOn hmn (hB' j)
  let Q := torusC1SlabOfContDiffOn hmn hc'
  let u := liftedHeatPathCLM hmn B c hB' hc' f
  let l : Icc m n := ⟨m, le_rfl, hmn.le⟩
  let r : Icc m n := ⟨n, hmn.le, le_rfl⟩
  have hu : IsLiftedHeatSlabMild hmn B c hB' hc' f u :=
    isLiftedHeatSlabMild_liftedHeatPathCLM hmn B c hB' hc' f
  have hInitial : u l = f := hu.initial
  have hM : ‖torusC1SlabCoefficientValue Q‖ + ∑ j, ‖torusC1SlabCoefficientValue (P j)‖ ≤ M :=
    (add_le_add (norm_torusC1SlabCoefficientValue_le Q)
      (Finset.sum_le_sum fun j _ => norm_torusC1SlabCoefficientValue_le (P j))).trans
      (norm_liftedGraphCoefficients_restrict_le hab hmn ham hnb hB hc)
  have hRemainder (t : Icc m n) :
      ‖u t - flatHeatEvolution (Real.toNNReal ((t : ℝ) - m)) f‖ ≤
        L * ‖u‖ * (((t : ℝ) - m) + 2 * Real.sqrt ((t : ℝ) - m)) := by
    have h := hDuhamel hmn.le (fun j => torusC1SlabCoefficientValue (P j))
      (torusC1SlabCoefficientValue Q) f u hu l t t.property.1
    rw [hInitial] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hC₀) (norm_nonneg _))
      (add_nonneg (sub_nonneg.mpr t.property.1)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))
  have hPath : ‖u‖ ≤ ‖f‖ + ‖u‖ / 2 := by
    apply (ContinuousMap.norm_le u (by positivity)).2
    intro t
    let d := (t : ℝ) - m
    have hd : 0 ≤ d := sub_nonneg.mpr t.property.1
    have hDistance : dist d 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd]
      exact ((sub_le_sub_right t.property.2 m).trans hStep).trans_lt (half_lt_self hδ)
    have hFactor := hδSmall hDistance
    have hTerm : L * ‖u‖ * (d + 2 * Real.sqrt d) ≤ ‖u‖ / 2 := by
      calc
        L * ‖u‖ * (d + 2 * Real.sqrt d) = (L * (d + 2 * Real.sqrt d)) * ‖u‖ :=
          mul_right_comm _ _ _
        _ ≤ (1 / 2 : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right hFactor.le (norm_nonneg _)
        _ = _ := by ring
    let fHeat := flatHeatEvolution (Real.toNNReal d) f
    have hFlat : ‖fHeat‖ ≤ ‖f‖ := ((flatHeatEvolution _).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_flatHeatEvolution_le_one _))
    calc
      ‖u t‖ = ‖(u t - fHeat) + fHeat‖ := by rw [sub_add_cancel]
      _ ≤ ‖u t - fHeat‖ + ‖fHeat‖ := norm_add_le _ _
      _ ≤ ‖u‖ / 2 + ‖f‖ := add_le_add ((hRemainder t).trans hTerm) hFlat
      _ = _ := add_comm _ _
  have hNorm : ‖u‖ ≤ 2 * ‖f‖ := by linarith
  change ‖u r - flatHeatEvolution (Real.toNNReal (n - m)) f‖ ≤ _
  exact (hRemainder r).trans (by
    rw [mul_assoc 2 L, mul_left_comm 2 L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hL)
      (add_nonneg (sub_nonneg.mpr hmn.le) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))

private theorem exists_short_initial_split {a b d : ℝ} (hab : a < b) (hd : 0 < d) :
    ∃ m, a < m ∧ m < b ∧ m - a ≤ d := by
  let δ := min d ((b - a) / 2)
  have hδ : 0 < δ := lt_min hd (half_pos (sub_pos.mpr hab))
  have hLen : δ ≤ (b - a) / 2 := min_le_right _ _
  have hd' : δ ≤ d := min_le_left _ _
  exact ⟨a + δ, by linarith, by linarith, by linarith⟩

private theorem exists_short_terminal_split {a b d : ℝ} (hab : a < b) (hd : 0 < d) :
    ∃ m, a < m ∧ m < b ∧ b - m ≤ d := by
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := exists_short_initial_split (neg_lt_neg hab) hd
  exact ⟨-n, by linarith, by linarith, by linarith⟩

/-- The short-slab integral-to-supremum bound extends to every fixed positive gap
by applying it first on a short initial subslab. -/
theorem exists_norm_liftedHeatEndpointCLM_le_L1 {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(Torus2, E),
      ‖liftedHeatEndpointCLM hab B c hB hc f‖ ≤ C * torusFieldL1Norm f := by
  let M := ‖torusC1SlabOfContDiffOn hab hc‖ + ∑ j, ‖torusC1SlabOfContDiffOn hab (hB j)‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨d, C, hd, hC, hLocal⟩ := exists_norm_heatSlabMild_le_L1_short (E := E) M hM
  obtain ⟨m, ham, hmb, hLen⟩ := exists_short_initial_split hab hd
  let hB₁ (j : Fin 2) := (hB j).mono (slab_product_subset le_rfl hmb.le)
  let hc₁ := hc.mono (slab_product_subset le_rfl hmb.le)
  let hB₂ (j : Fin 2) := (hB j).mono (slab_product_subset ham.le le_rfl)
  let hc₂ := hc.mono (slab_product_subset ham.le le_rfl)
  let A := liftedHeatEndpointCLM ham B c hB₁ hc₁
  let D := liftedHeatEndpointCLM hmb B c hB₂ hc₂
  have hComp : D.comp A = liftedHeatEndpointCLM hab B c hB hc :=
    liftedHeatEndpointCLM_comp ham hmb B c hB hc
  let P (j : Fin 2) := torusC1SlabOfContDiffOn ham (hB₁ j)
  let q := torusC1SlabOfContDiffOn ham hc₁
  have hBound : ‖torusC1SlabCoefficientValue q‖ +
      ∑ j, ‖torusC1SlabCoefficientValue (P j)‖ ≤ M :=
    (add_le_add (norm_torusC1SlabCoefficientValue_le q)
      (Finset.sum_le_sum fun j _ => norm_torusC1SlabCoefficientValue_le (P j))).trans
      (norm_liftedGraphCoefficients_restrict_le hab ham le_rfl hmb.le hB hc)
  have hm : 0 < m - a := sub_pos.mpr ham
  have hA (f : C(Torus2, E)) : ‖A f‖ ≤ (C / (m - a)) * torusFieldL1Norm f := by
    obtain h := hLocal ham.le hLen (fun j => torusC1SlabCoefficientValue (P j))
      (torusC1SlabCoefficientValue q) hBound f (liftedHeatPathCLM ham B c hB₁ hc₁ f)
      (isLiftedHeatSlabMild_liftedHeatPathCLM ham B c hB₁ hc₁ f) ⟨m, ham.le, le_rfl⟩
    change (m - a) * ‖A f‖ ≤ C * torusFieldL1Norm f at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm ‖A f‖]
    exact h
  refine ⟨‖D‖ * (C / (m - a)), mul_nonneg D.opNorm_nonneg (div_nonneg hC hm.le), fun f => ?_⟩
  rw [← hComp, ContinuousLinearMap.comp_apply, mul_assoc]
  exact (D.le_opNorm (A f)).trans (mul_le_mul_of_nonneg_left (hA f) D.opNorm_nonneg)

/-- The terminal value of a lifted evolution over any strict positive gap is
Lipschitz with a bound uniform over the unit ball of the initial data. -/
theorem exists_lipschitz_liftedHeatEndpointCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ L : ℝ≥0, ∀ f : C(Torus2, E),
      LipschitzWith (L * ‖f‖₊) (liftedHeatEndpointCLM hab B c hB hc f) := by
  let M := ‖torusC1SlabOfContDiffOn hab hc‖ + ∑ j, ‖torusC1SlabOfContDiffOn hab (hB j)‖
  obtain ⟨d, hd, hLocal⟩ := exists_lipschitz_heatSlabMild_terminal_short (E := E) M
  obtain ⟨m, ham, hmb, hLen⟩ := exists_short_terminal_split hab hd
  let hB₁ (j : Fin 2) := (hB j).mono (slab_product_subset le_rfl hmb.le)
  let hc₁ := hc.mono (slab_product_subset le_rfl hmb.le)
  let hB₂ (j : Fin 2) := (hB j).mono (slab_product_subset ham.le le_rfl)
  let hc₂ := hc.mono (slab_product_subset ham.le le_rfl)
  let A := liftedHeatEndpointCLM ham B c hB₁ hc₁
  let D := liftedHeatEndpointCLM hmb B c hB₂ hc₂
  have hComp : D.comp A = liftedHeatEndpointCLM hab B c hB hc :=
    liftedHeatEndpointCLM_comp ham hmb B c hB hc
  let P (j : Fin 2) := torusC1SlabOfContDiffOn hmb (hB₂ j)
  let q := torusC1SlabOfContDiffOn hmb hc₂
  have hBound : ‖q‖ + ∑ j, ‖P j‖ ≤ M :=
    norm_liftedGraphCoefficients_restrict_le hab hmb ham.le le_rfl hB hc
  obtain ⟨L, hL⟩ := hLocal hmb P q hBound hLen
  refine ⟨L * ‖A‖₊, fun f => ?_⟩
  rw [← hComp, ContinuousLinearMap.comp_apply, mul_assoc]
  have hLip : LipschitzWith (L * ‖A f‖₊) (D (A f)) :=
    hL (A f) (liftedHeatPathCLM hmb B c hB₂ hc₂ (A f))
      (isLiftedHeatSlabMild_liftedHeatPathCLM hmb B c hB₂ hc₂ (A f))
  apply hLip.weaken
  have hA : ‖A f‖₊ ≤ ‖A‖₊ * ‖f‖₊ := A.le_opNorm f
  exact mul_le_mul_of_nonneg_left hA zero_le

end Estimates

section AdjointKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The corrected potential of the reversed adjoint is continuously differentiable
on the reflected slab. -/
theorem contDiffOn_reversedAdjointPotential_one {a b : ℝ} (hab : a < b)
    {B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E} {c : ℝ → Torus2 → E →L[ℝ] E}
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => reversedAdjointPotential B c p.1 (torusProj p.2))
      (Icc (-b) (-a) ×ˢ univ) :=
  (contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc).of_le (by norm_num)

/-- The terminal evaluation of the time-reversed adjoint evolution. -/
@[expose] noncomputable def liftedHeatAdjointEndpointCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  liftedHeatEndpointCLM (neg_lt_neg hab) (reversedAdjointDrift B) (reversedAdjointPotential B c)
    (fun j => (contDiffOn_reversedAdjointDrift hB j).of_le (by norm_num))
    (contDiffOn_reversedAdjointPotential_one hab hB hc)

/-- The endpoint evaluations are transposes for the real torus integral pairing. -/
theorem torusInnerPairing_liftedHeatEndpointCLM {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (f g : C(Torus2, E)) :
    torusInnerPairing (liftedHeatEndpointCLM hab B c
      (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num)) f) g =
      torusInnerPairing f (liftedHeatAdjointEndpointCLM hab B c hB hc g) := by
  let hB₁ (j : Fin 2) := (hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let hBr (j : Fin 2) := (contDiffOn_reversedAdjointDrift hB j).of_le
    (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  let hCr := contDiffOn_reversedAdjointPotential_one hab hB hc
  let u := liftedHeatPathCLM hab B c hB₁ hc₁ f
  let v := liftedHeatPathCLM (neg_lt_neg hab) (reversedAdjointDrift B)
    (reversedAdjointPotential B c) hBr hCr g
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB₁ hc₁ f
  have hv := isLiftedHeatSlabMild_liftedHeatPathCLM (neg_lt_neg hab) (reversedAdjointDrift B)
    (reversedAdjointPotential B c) hBr hCr g
  have h := liftedHeatSlabMild_adjoint_pairing hab B c hB hc f g u v hu hv
    ⟨b, hab.le, le_rfl⟩
  change torusInnerPairing (u ⟨b, hab.le, le_rfl⟩) (v ⟨-b, le_rfl, neg_le_neg hab.le⟩) =
    torusInnerPairing (u ⟨a, le_rfl, hab.le⟩) (v ⟨-a, neg_le_neg hab.le, le_rfl⟩) at h
  have hu₀ : u ⟨a, le_rfl, hab.le⟩ = f := hu.initial
  have hv₀ : v ⟨-b, le_rfl, neg_le_neg hab.le⟩ = g := hv.initial
  rw [hu₀, hv₀] at h
  exact h

/-- The lifted mild evolution over a strict positive gap is represented by a
jointly continuous kernel in its two spatial variables. -/
theorem exists_continuous_liftedHeatEndpointKernel {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ K : C(Torus2 × Torus2, E →L[ℝ] E), ∀ (f : C(Torus2, E)) (x : Torus2),
      liftedHeatEndpointCLM hab B c (fun j => (hB j).of_le (by norm_num))
        (hc.of_le (by norm_num)) f x = ∫ y, K (y, x) (f y) := by
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  let hB₁ (j : Fin 2) := (hB j).mono (slab_product_subset le_rfl hmb.le)
  let hc₁ := hc.mono (slab_product_subset le_rfl hmb.le)
  let hB₂ (j : Fin 2) := ((hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)).mono
    (slab_product_subset ham.le le_rfl)
  let hc₂ := (hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).mono (slab_product_subset ham.le le_rfl)
  let hBr (j : Fin 2) := (contDiffOn_reversedAdjointDrift hB₁ j).of_le
    (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  let hCr := contDiffOn_reversedAdjointPotential_one ham hB₁ hc₁
  let A := liftedHeatEndpointCLM ham B c (fun j => (hB₁ j).of_le (by norm_num))
    (hc₁.of_le (by norm_num))
  let D := liftedHeatEndpointCLM hmb B c hB₂ hc₂
  let Astar := liftedHeatAdjointEndpointCLM ham B c hB₁ hc₁
  obtain ⟨C, hC, hOut⟩ := exists_norm_liftedHeatEndpointCLM_le_L1 hmb B c hB₂ hc₂
  obtain ⟨L, hLip⟩ := exists_lipschitz_liftedHeatEndpointCLM (neg_lt_neg ham)
    (reversedAdjointDrift B) (reversedAdjointPotential B c) hBr hCr
  have hAdj (f g : C(Torus2, E)) :
      torusInnerPairing (A f) g = torusInnerPairing f (Astar g) :=
    torusInnerPairing_liftedHeatEndpointCLM ham B c hB₁ hc₁ f g
  have hLip' (g : C(Torus2, E)) : LipschitzWith (L * ‖g‖₊) (Astar g) := hLip g
  obtain ⟨K, hK⟩ := exists_continuous_kernel_of_split_duality A D Astar hAdj hC hOut L hLip'
  have hComp : D.comp A = liftedHeatEndpointCLM hab B c
      (fun j => (hB j).of_le (by norm_num)) (hc.of_le (by norm_num)) :=
    liftedHeatEndpointCLM_comp ham hmb B c (fun j => (hB j).of_le (by norm_num))
      (hc.of_le (by norm_num))
  refine ⟨K, fun f x => ?_⟩
  rw [← hComp, ContinuousLinearMap.comp_apply]
  exact hK f x

/-- The same fixed-gap kernel represents the terminal value of every continuous
mild path for these coefficients and initial field. -/
theorem exists_continuous_liftedHeatKernel {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ∃ K : C(Torus2 × Torus2, E →L[ℝ] E),
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        IsLiftedHeatSlabMild hab B c (fun j => (hB j).of_le (by norm_num))
          (hc.of_le (by norm_num)) f u →
          ∀ x : Torus2, u ⟨b, hab.le, le_rfl⟩ x = ∫ y, K (y, x) (f y) := by
  obtain ⟨K, hK⟩ := exists_continuous_liftedHeatEndpointKernel hab B c hB hc
  refine ⟨K, fun f u hu x => ?_⟩
  let hB₁ (j : Fin 2) := (hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have h := liftedMild_unique hab B c hB₁ hc₁ f hu
    (isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB₁ hc₁ f)
  rw [h]
  exact hK f x

end AdjointKernel

end YangMillsGlobal

end
