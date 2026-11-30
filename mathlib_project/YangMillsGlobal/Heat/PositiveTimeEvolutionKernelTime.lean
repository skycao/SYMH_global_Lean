/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Time variation of fixed-input canonical kernel columns -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

private abbrev Direction := Fin 2 → ℝ

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem head_slab_subset {a t b : ℝ} (htb : t ≤ b) :
    Icc a t ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
  Set.prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl

private def restrictHeatSlabHead {W : Type*} [TopologicalSpace W] {a t b : ℝ} (htb : t ≤ b)
    (u : C(Icc a b, W)) : C(Icc a t, W) :=
  ⟨fun s => u ⟨s, s.property.1, s.property.2.trans htb⟩,
    u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

private theorem restrictHeatSlabHead_apply {W : Type*} [TopologicalSpace W]
    {a t b : ℝ} (htb : t ≤ b) (u : C(Icc a b, W)) (s : Icc a t) :
    restrictHeatSlabHead htb u s = u ⟨s, s.property.1, s.property.2.trans htb⟩ :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem restrict_headVolterra {a t b : ℝ} (hat : a < t) (htb : t ≤ b)
    {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContDiffOn ℝ 1 (fun p : ℝ × Direction => P p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u : C(Icc a b, C(Torus2, E))) (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (s : Icc a t) :
    weightedHeatVolterraIntegral K 0 a
      (IccExtend hat.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hat (hP.mono (head_slab_subset htb))))
        (restrictHeatSlabHead htb u))) s =
    weightedHeatVolterraIntegral K 0 a
      (IccExtend (hat.le.trans htb) (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn (hat.trans_le htb) hP)) u)) s := by
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le s.property.1] at hr
  have hr₁ : r ∈ Icc a t := ⟨hr.1, hr.2.trans s.property.2⟩
  have hr₂ : r ∈ Icc a b := ⟨hr₁.1, hr₁.2.trans htb⟩
  dsimp only
  rw [IccExtend_of_mem hat.le _ hr₁, IccExtend_of_mem (hat.le.trans htb) _ hr₂]
  apply congrArg (K ((s : ℝ) - r))
  apply ContinuousMap.ext
  intro x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    torusC1SlabOfContDiffOn_apply, restrictHeatSlabHead_apply]

/-- An interior or terminal evaluation of a lifted mild path is exactly the
endpoint operator with the coefficients restricted to that time. -/
theorem liftedHeatPathCLM_apply_eq_endpoint {a t b : ℝ} (hat : a < t) (htb : t ≤ b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) :
    liftedHeatPathCLM (hat.trans_le htb) B c hB hc f ⟨t, hat.le, htb⟩ =
      liftedHeatEndpointCLM hat B c
        (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl))
        (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl htb) Subset.rfl)) f := by
  let hab := hat.trans_le htb
  let u := liftedHeatPathCLM hab B c hB hc f
  let v := restrictHeatSlabHead htb u
  let hB₁ (j : Fin 2) := (hB j).mono (head_slab_subset htb)
  let hc₁ := hc.mono (head_slab_subset htb)
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hab B c hB hc f
  have hv : IsLiftedHeatSlabMild hat B c hB₁ hc₁ f v := by
    intro s
    have hInt := restrict_headVolterra hat htb hc u
      (fun r => flatHeatEvolution (Real.toNNReal r)) s
    have hDrift (j : Fin 2) := restrict_headVolterra hat htb (hB j) u
      (flatHeatEvolutionPartial j) s
    change restrictHeatSlabHead htb u s = _
    simp only [restrictHeatSlabHead_apply, weightedHeatSlabRhs, v, hInt, hDrift,
      zero_mul, neg_zero, Real.exp_zero, one_smul]
    simpa only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul] using
      hu ⟨s, s.property.1, s.property.2.trans htb⟩
  have hEq : v = liftedHeatPathCLM hat B c hB₁ hc₁ f :=
    heatSlabMild_unique hat.le
      (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hat (hB₁ j)))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hat hc₁)) f hv
      (isLiftedHeatSlabMild_liftedHeatPathCLM hat B c hB₁ hc₁ f)
  rw [liftedHeatEndpointCLM_apply, ← hEq]
  rfl

end Restriction

section Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A kernel column acts on a fixed vector at the input point. -/
@[expose] def torusKernelInputColumn (K : C(Torus2 × Torus2, E →L[ℝ] E))
    (y : Torus2) (e : E) : C(Torus2, E) :=
  ⟨fun x => K (y, x) e, (K.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
    continuous_const⟩

/-- With initial time fixed, take the canonical column at times in the
positive part of the slab and extend the resulting function by zero elsewhere. -/
@[expose] noncomputable def liftedHeatKernelTimeColumn {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y : Torus2) (e : E) (t : ℝ) : C(Torus2, E) :=
  if ht : t ∈ Ioc a b then
    torusKernelInputColumn
      (liftedHeatKernel ht.1 B c
        (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
        (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))) y e
  else 0

theorem liftedHeatKernelTimeColumn_of_mem {a t b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y : Torus2) (e : E) (ht : t ∈ Ioc a b) :
    liftedHeatKernelTimeColumn B c hB hc y e t =
      torusKernelInputColumn
        (liftedHeatKernel ht.1 B c
          (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
          (hc.mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))) y e := by
  rw [liftedHeatKernelTimeColumn, dite_eq_left ht]

/-- On the positive-time part of an outgoing subslab, the canonical columns
are the mild evolution from the incoming kernel columns at the split. -/
theorem liftedHeatKernelTimeColumn_eq_outgoing {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y : Torus2) (e : E) (t : Ioc m b) :
    liftedHeatKernelTimeColumn B c hB hc y e t =
      liftedHeatPathCLM hmb B c
        (fun j => ((hB j).of_le (by norm_num)).mono
          (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl))
        ((hc.of_le (by norm_num)).mono
          (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl))
        (liftedHeatKernelTimeColumn B c hB hc y e m) ⟨t, t.property.1.le, t.property.2⟩ := by
  have hat : a < (t : ℝ) := ham.trans t.property.1
  have hmt : m < (t : ℝ) := t.property.1
  have htb : (t : ℝ) ≤ b := t.property.2
  let hBₜ (j : Fin 2) := (hB j).mono (head_slab_subset htb)
  let hcₜ := hc.mono (head_slab_subset htb)
  let hBᵢ (j : Fin 2) := (hB j).mono (head_slab_subset hmb.le)
  let hcᵢ := hc.mono (head_slab_subset hmb.le)
  let hBₒ (j : Fin 2) := (hB j).mono
    (Set.prod_mono (Icc_subset_Icc ham.le htb) (Subset.rfl (s := (univ : Set Direction))))
  let hcₒ := hc.mono
    (Set.prod_mono (Icc_subset_Icc ham.le htb) (Subset.rfl (s := (univ : Set Direction))))
  let K := liftedHeatKernel ham B c hBᵢ hcᵢ
  let Q := liftedHeatKernel hmt B c hBₒ hcₒ
  let f := torusKernelInputColumn K y e
  have hInput : liftedHeatKernelTimeColumn B c hB hc y e m = f :=
    liftedHeatKernelTimeColumn_of_mem B c hB hc y e ⟨ham, hmb.le⟩
  have hComp : liftedHeatKernel hat B c hBₜ hcₜ = torusKernelComp Q K :=
    liftedHeatKernel_eq_comp ham hmt B c hBₜ hcₜ
  have hK : liftedHeatKernelTimeColumn B c hB hc y e t =
      torusKernelInputColumn (torusKernelComp Q K) y e := by
    rw [liftedHeatKernelTimeColumn_of_mem B c hB hc y e ⟨hat, htb⟩, hComp]
  let S := liftedHeatEndpointCLM hmt B c
    (fun j => (hBₒ j).of_le (by norm_num)) (hcₒ.of_le (by norm_num))
  have hOut : IsTorusIntegralKernel S Q :=
    isTorusIntegralKernel_liftedHeatKernel hmt B c hBₒ hcₒ
  let hB₁ (j : Fin 2) := ((hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num)).mono
    (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl (s := (univ : Set Direction))))
  let hc₁ := (hc.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).mono
    (Set.prod_mono (Icc_subset_Icc ham.le le_rfl) (Subset.rfl (s := (univ : Set Direction))))
  have hEval : liftedHeatPathCLM hmb B c hB₁ hc₁ f ⟨t, hmt.le, htb⟩ = S f :=
    liftedHeatPathCLM_apply_eq_endpoint hmt htb B c hB₁ hc₁ f
  rw [hInput, hK]
  change torusKernelInputColumn (torusKernelComp Q K) y e =
    liftedHeatPathCLM hmb B c hB₁ hc₁ f ⟨t, hmt.le, htb⟩
  rw [hEval]
  apply ContinuousMap.ext
  intro x
  have hI : Integrable (fun z => (Q (z, x)).comp (K (y, z))) volume := by
    have h : Continuous (fun z => (Q (z, x)).comp (K (y, z))) :=
      (Q.continuous.comp (continuous_id.prodMk continuous_const)).clm_comp
        (K.continuous.comp (continuous_const.prodMk continuous_id))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change torusKernelComp Q K (y, x) e = S f x
  rw [torusKernelComp_apply, ContinuousLinearMap.integral_apply hI, hOut f x]
  rfl

end Columns

section OutputTimeDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a positive tail, the column has two spatial derivatives and its
supremum-norm time derivative is given by the forward equation. At the final
time the derivative is taken from within the closed tail. -/
theorem exists_liftedHeatKernelTimeColumn_derivative_on_tail {a n b : ℝ}
    (han : a < n) (hnb : n < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y : Torus2) (e : E) :
    ∃ P : C(Icc n b, C(Torus2, E)),
      (∀ t : Icc n b, ContDiff ℝ 2 (liftedHeatKernelTimeColumn B c hB hc y e t ∘ torusProj)) ∧
      (∀ (t : Icc n b) (x : Torus2),
        let U := liftedHeatKernelTimeColumn B c hB hc y e t
        P t x = (∑ j, torusPartial j (torusPartial j U) x) +
          ((∑ j, B j t x (torusPartial j U x)) +
            (c t x + ∑ j, torusPartial j (B j t) x) (U x))) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo n b),
        HasDerivAt (liftedHeatKernelTimeColumn B c hB hc y e) (P ⟨t, ht.1.le, ht.2.le⟩) t) ∧
      HasDerivWithinAt (liftedHeatKernelTimeColumn B c hB hc y e)
        (P ⟨b, hnb.le, le_rfl⟩) (Icc n b) b := by
  let m := (a + n) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmn : m < n := by dsimp only [m]; linarith
  have hmb : m < b := hmn.trans hnb
  have hSub : Icc m b ×ˢ (univ : Set Direction) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc ham.le le_rfl) Subset.rfl
  let hB₂ (j : Fin 2) := ((hB j).of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).mono hSub
  let hc₂ := hc.mono hSub
  let hB₁ (j : Fin 2) := (hB₂ j).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let hc₁ := hc₂.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  let F := liftedHeatKernelTimeColumn B c hB hc y e
  let f := F m
  let u := liftedHeatPathCLM hmb B c hB₁ hc₁ f
  have hu := isLiftedHeatSlabMild_liftedHeatPathCLM hmb B c hB₁ hc₁ f
  have hEq (t : Ioc m b) : F t = u ⟨t, t.property.1.le, t.property.2⟩ :=
    liftedHeatKernelTimeColumn_eq_outgoing ham hmb B c hB hc y e t
  have hTail (t : Icc n b) : F t = restrictHeatSlabTail hmn.le u t := by
    rw [restrictHeatSlabTail_apply]
    exact hEq ⟨t, hmn.trans_le t.property.1, t.property.2⟩
  obtain ⟨P, hP, hDeriv⟩ :=
    exists_heatSlab_timeDerivative_on_tail hmb hmn hnb.le B c hB₂ hc₂ f u hu
  let U := IccExtend hmb.le u
  have hLocal (t : ℝ) (ht : t ∈ Ioc m b) : F t = U t :=
    (hEq ⟨t, ht⟩).trans (IccExtend_of_mem hmb.le u ⟨ht.1.le, ht.2⟩).symm
  refine ⟨P, fun t => ?_, fun t x => ?_, fun t ht => ?_, ?_⟩
  · change ContDiff ℝ 2 (F t ∘ torusProj)
    rw [hTail, restrictHeatSlabTail_apply]
    exact contDiff_two_of_heatSlabMild hmb B c hB₂ hc₂ f u hu ⟨t, hmn.trans_le t.property.1,
      t.property.2⟩
  · change P t x = (∑ j, torusPartial j (torusPartial j (F t)) x) +
      ((∑ j, B j t x (torusPartial j (F t) x)) +
        (c t x + ∑ j, torusPartial j (B j t) x) ((F t) x))
    rw [hTail t]
    exact hP t x
  · change HasDerivAt F _ t
    apply (hDeriv t ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hLocal s ⟨hmn.trans hs.1, hs.2.le⟩
  · change HasDerivWithinAt F _ (Icc n b) b
    have hUCont : Continuous U := u.continuous.Icc_extend' (h := hmb.le)
    let Q := IccExtend hnb.le P
    have hQCont : Continuous Q := P.continuous.Icc_extend' (h := hnb.le)
    have hQb : Q b = P ⟨b, hnb.le, le_rfl⟩ := IccExtend_of_mem hnb.le P ⟨hnb.le, le_rfl⟩
    have hQLim : Tendsto Q (𝓝[<] b) (𝓝 (P ⟨b, hnb.le, le_rfl⟩)) := by
      rw [← hQb]
      exact hQCont.continuousAt.continuousWithinAt
    have hLimit : Tendsto (fun s => deriv U s) (𝓝[<] b) (𝓝 (P ⟨b, hnb.le, le_rfl⟩)) := by
      apply hQLim.congr'
      filter_upwards [Ioo_mem_nhdsLT hnb] with s hs
      change IccExtend hnb.le P s = deriv U s
      rw [IccExtend_of_mem hnb.le P ⟨hs.1.le, hs.2.le⟩]
      exact (hDeriv s hs).deriv.symm
    have hWithin : HasDerivWithinAt U (P ⟨b, hnb.le, le_rfl⟩) (Iic b) b :=
      hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
        hUCont.continuousAt.continuousWithinAt (Ioo_mem_nhdsLT hnb) hLimit
    exact hWithin.congr_mono (fun s hs => hLocal s ⟨hmn.trans_le hs.1, hs.2⟩)
      (hLocal b ⟨hmb, le_rfl⟩) (fun _ hs => hs.2)

/-- At each interior positive lag the forward time derivative is the
classical differential operator applied to the column. -/
theorem exists_hasDerivAt_liftedHeatKernelTimeColumn {a t b : ℝ} (ht : t ∈ Ioo a b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (y : Torus2) (e : E) :
    ∃ P : C(Torus2, E),
      HasDerivAt (liftedHeatKernelTimeColumn B c hB hc y e) P t ∧
      ∀ x : Torus2,
        let U := liftedHeatKernelTimeColumn B c hB hc y e t
        P x = (∑ j, torusPartial j (torusPartial j U) x) +
          ((∑ j, B j t x (torusPartial j U x)) +
            (c t x + ∑ j, torusPartial j (B j t) x) (U x)) := by
  let n := (a + t) / 2
  have han : a < n := by dsimp only [n]; linarith only [ht.1]
  have hnt : n < t := by dsimp only [n]; linarith only [ht.1]
  obtain ⟨P, _, hEq, hD, _⟩ := exists_liftedHeatKernelTimeColumn_derivative_on_tail
    han (hnt.trans ht.2) B c hB hc y e
  let q : Icc n b := ⟨t, hnt.le, ht.2.le⟩
  exact ⟨P q, hD t ⟨hnt, ht.2⟩, hEq q⟩

end OutputTimeDerivative

section SourceTimeDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- With the output time and point fixed, apply the adjoint of the canonical
kernel to a fixed vector, viewed as a field of the input point. -/
@[expose] noncomputable def liftedHeatKernelSourceAdjointColumn {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (x : Torus2) (e : E) (s : ℝ) : C(Torus2, E) :=
  if hs : s ∈ Ico a b then
    torusKernelInputColumn
      (torusKernelAdjoint (liftedHeatKernel hs.2 B c
        (fun j => (hB j).mono (Set.prod_mono (Icc_subset_Icc hs.1 le_rfl) Subset.rfl))
        (hc.mono (Set.prod_mono (Icc_subset_Icc hs.1 le_rfl) Subset.rfl)))) x e
  else 0

/-- Source time in the adjoint column is the negative of output time in the
canonical reversed-adjoint evolution. -/
theorem liftedHeatKernelSourceAdjointColumn_eq_reflected {a b : ℝ}
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (hab : a < b) (x : Torus2) (e : E) (s : ℝ) :
    liftedHeatKernelSourceAdjointColumn B c hB hc x e s =
      liftedHeatKernelTimeColumn (reversedAdjointDrift B) (reversedAdjointPotential B c)
        (contDiffOn_reversedAdjointDrift hB)
        (contDiffOn_reversedAdjointPotential (k := 2) hab
          (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc)
        x e (-s) := by
  have hTime : -s ∈ Ioc (-b) (-a) ↔ s ∈ Ico a b := by
    simp only [mem_Ioc, mem_Ico, neg_lt_neg_iff, neg_le_neg_iff, and_comm]
  by_cases hs : s ∈ Ico a b
  · have hs' := hTime.mpr hs
    let hB₁ (j : Fin 2) := (hB j).mono (Set.prod_mono (Icc_subset_Icc hs.1 le_rfl)
      (Subset.rfl (s := (univ : Set Direction))))
    let hc₁ := hc.mono (Set.prod_mono (Icc_subset_Icc hs.1 le_rfl)
      (Subset.rfl (s := (univ : Set Direction))))
    rw [liftedHeatKernelSourceAdjointColumn, dite_eq_left hs,
      liftedHeatKernelTimeColumn_of_mem _ _ _ _ x e hs']
    have hK := liftedHeatKernel_reversedAdjoint hs.2 B c hB₁ hc₁
    exact congrArg (fun K => torusKernelInputColumn K x e) hK.symm
  · rw [liftedHeatKernelSourceAdjointColumn, liftedHeatKernelTimeColumn, dite_eq_right hs,
      dite_eq_right (fun h => hs (hTime.mp h))]

/-- The interior source-time derivative of the adjoint column is the negative
of the formal adjoint spatial operator applied to the column. -/
theorem exists_hasDerivAt_liftedHeatKernelSourceAdjointColumn {a s b : ℝ} (hs : s ∈ Ioo a b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (x : Torus2) (e : E) :
    ∃ P : C(Torus2, E),
      HasDerivAt (liftedHeatKernelSourceAdjointColumn B c hB hc x e) P s ∧
      ∀ y : Torus2,
        let U := liftedHeatKernelSourceAdjointColumn B c hB hc x e s
        P y = -((∑ j, torusPartial j (torusPartial j U) y) +
          ((∑ j, (-ContinuousLinearMap.adjoint (B j s y)) (torusPartial j U y)) +
            ContinuousLinearMap.adjoint (c s y) (U y))) := by
  have hab := hs.1.trans hs.2
  let hBᵣ := contDiffOn_reversedAdjointDrift hB
  let hcᵣ := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hB j) hc
  let Fr := liftedHeatKernelTimeColumn (reversedAdjointDrift B) (reversedAdjointPotential B c)
    hBᵣ hcᵣ x e
  let Fs := liftedHeatKernelSourceAdjointColumn B c hB hc x e
  have hEq : Fs = fun r => Fr (-r) :=
    funext (liftedHeatKernelSourceAdjointColumn_eq_reflected B c hB hc hab x e)
  have hr : -s ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩
  obtain ⟨P, hD, hP⟩ := exists_hasDerivAt_liftedHeatKernelTimeColumn hr
    (reversedAdjointDrift B) (reversedAdjointPotential B c) hBᵣ hcᵣ x e
  have hDeriv : HasDerivAt Fr P (-s) := hD
  refine ⟨-P, ?_, fun y => ?_⟩
  · change HasDerivAt Fs (-P) s
    rw [hEq]
    simpa only [Function.comp_def, neg_one_smul] using hDeriv.scomp s (hasDerivAt_neg' s)
  · have hSlice (j : Fin 2) : ContDiff ℝ 1 (B j s ∘ torusProj) :=
      contDiff_torusLift_slice ((hB j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num))
        ⟨hs.1.le, hs.2.le⟩
    change -P y = -((∑ j, torusPartial j (torusPartial j (Fs s)) y) +
      ((∑ j, (-ContinuousLinearMap.adjoint (B j s y)) (torusPartial j (Fs s) y)) +
        ContinuousLinearMap.adjoint (c s y) (Fs s y)))
    have h : Fs s = Fr (-s) := congrFun hEq s
    rw [h]
    have hF := hP y
    rw [reversedAdjointPotential_add_divergence c hSlice y] at hF
    simp only [reversedAdjointDrift, neg_neg] at hF
    rw [hF]

end SourceTimeDerivative

end YangMillsGlobal

end
