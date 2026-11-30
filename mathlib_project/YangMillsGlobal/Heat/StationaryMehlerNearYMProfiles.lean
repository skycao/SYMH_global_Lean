/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocalAtTarget
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Continuity and boundedness of the near-Yang–Mills source profiles -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

private theorem contDiffOn_torusLift_timeDerivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Torus2 → E}
    {a b : ℝ} {m : ℕ∞ω} (hab : a < b)
    (hf : ContDiffOn ℝ (m + 1) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (fun p : ℝ × (Fin 2 → ℝ) =>
      derivWithin (fun t => f t (torusProj p.2)) (Icc a b) p.1) (Icc a b ×ˢ univ) := by
  let lift (p : ℝ × (Fin 2 → ℝ)) := f p.1 (torusProj p.2)
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (1, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ lift D) D := hf.fderivWithin hD le_rfl
  refine ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr ?_
  rintro ⟨r, y⟩ hry
  have hr : r ∈ Icc a b := hry.1
  have hLine : HasDerivAt (fun t : ℝ => (t, y)) w r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
  have hMap : MapsTo (fun t : ℝ => (t, y)) (Icc a b) D :=
    fun _ ht => ⟨ht, mem_univ y⟩
  have hf₁ : ContDiffOn ℝ 1 lift D := hf.of_le (by simp)
  have hComp := ((hf₁.differentiableOn (by simp) (r, y) hry).hasFDerivWithinAt)
    |>.comp_hasDerivWithinAt r hLine.hasDerivWithinAt hMap
  exact hComp.derivWithin (uniqueDiffOn_Icc hab r hr)

private theorem contDiffOn_zero_covariantGradient_torusLift
    {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantGradient act (B p.1) (f p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  apply contDiffOn_piLp'
  intro j
  exact contDiffOn_covD_torusLift act hab (u := f) hB (by simpa only [zero_add] using hf) j

private theorem continuousOn_covariantGradientOneForm_torusLift
    {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {f : ℝ → Torus2 → OneFormVal E}
    (hB : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantGradientOneForm act (B p.1) (f p.1) (torusProj p.2)) (Icc a b ×ˢ univ) := by
  apply ContDiffOn.continuousOn (n := 0) (𝕜 := ℝ)
  apply contDiffOn_piLp'
  intro i
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hi : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2) i)
      (Icc a b ×ˢ univ) := proj.contDiff.comp_contDiffOn hf
  exact contDiffOn_zero_covariantGradient_torusLift act hab
    (f := fun t x => f t x i) hB hi

private theorem continuousOn_prod_torus_of_lift {E : Type*} [TopologicalSpace E]
    {U : Set ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (U ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Torus2 => f p.1 p.2) (U ×ˢ univ) := by
  have hProj : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hProj.restrictPreimage (U ×ˢ univ)).continuous_comp_iff.mp
    (continuousOn_iff_continuous_domRestrict.mp hf)

private theorem derivWithin_derivWithin_eq_deriv_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b r : ℝ} (hr : r ∈ Ioo a b) (f : ℝ → E) :
    derivWithin (fun t => derivWithin f (Icc a b) t) (Icc a b) r =
      deriv (deriv f) r := by
  have hTimeNear : ∀ᶠ t in 𝓝 r, t ∈ Ioo a b := Ioo_mem_nhds hr.1 hr.2
  have hDerivNear : (fun t => derivWithin f (Icc a b) t) =ᶠ[𝓝 r] deriv f :=
    hTimeNear.mono fun t ht => derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).trans hDerivNear.deriv_eq

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem continuousOn_torusLift_stationaryMehler_sourceProfilesWithin
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    let D := Icc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))
    let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
    let B₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => B r x) (Icc 0 T) t
    let B₂ (t : ℝ) (x : Torus2) := derivWithin (fun r => B₁ r x) (Icc 0 T) t
    let F₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => F r x) (Icc 0 T) t
    let dB₁ (t : ℝ) := covariantGradientOneForm S.bracket (B t) (B₁ t)
    let dF (t : ℝ) := covariantGradient S.bracket (B t) (F t)
    ContinuousOn (fun p => F p.1 (torusProj p.2)) D ∧
      ContinuousOn (fun p => B₁ p.1 (torusProj p.2)) D ∧
      ContinuousOn (fun p => B₂ p.1 (torusProj p.2)) D ∧
      ContinuousOn (fun p => F₁ p.1 (torusProj p.2)) D ∧
      ContinuousOn (fun p => dB₁ p.1 (torusProj p.2)) D ∧
      ContinuousOn (fun p => dF p.1 (torusProj p.2)) D := by
  intro D F B₁ B₂ F₁ dB₁ dF
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => F p.1 (torusProj p.2)) D :=
    contDiffOn_curvature_torusLift S hT (m := 1) (hB.1.of_le (by simp)) 0 1
  have hB₁ : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B₁ p.1 (torusProj p.2)) D :=
    contDiffOn_torusLift_timeDerivWithin (f := B) (m := 1) hT (hB.1.of_le (by simp))
  have hB₂ : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => B₂ p.1 (torusProj p.2)) D :=
    contDiffOn_torusLift_timeDerivWithin (f := B₁) (m := 0) hT (by simpa only [zero_add] using hB₁)
  have hF₁ : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => F₁ p.1 (torusProj p.2)) D :=
    contDiffOn_torusLift_timeDerivWithin (f := F) (m := 0) hT (by simpa only [zero_add] using hF)
  have hB₀ := hB.1.of_le (show (0 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hdB₁ : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => dB₁ p.1 (torusProj p.2)) D :=
    continuousOn_covariantGradientOneForm_torusLift S.bracket hT (f := B₁) hB₀ hB₁
  have hdF : ContDiffOn ℝ 0 (fun p : ℝ × (Fin 2 → ℝ) => dF p.1 (torusProj p.2)) D :=
    contDiffOn_zero_covariantGradient_torusLift S.bracket hT (f := F) hB₀ hF
  exact ⟨hF.continuousOn, hB₁.continuousOn, hB₂.continuousOn, hF₁.continuousOn,
    hdB₁, hdF.continuousOn⟩

/-- The curvature supremum and all five fields in the near-Yang–Mills norm
of TeX lines 5495–5501 are bounded on a smooth positive slab.
Ordinary time derivatives are read at interior times. -/
theorem exists_bound_stationaryMehler_sourceProfiles
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ r ∈ Icc 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ M) ∧
      (∀ r ∈ Ioo 0 T, ∀ x, ‖deriv (fun t => B t x) r‖ ≤ M ∧
        ‖deriv (fun t => deriv (fun s => B s x) t) r‖ ≤ M ∧
        ‖deriv (fun t => curvature S (B t) x 0 1) r‖ ≤ M ∧
        ‖covariantGradientOneForm S.bracket (B r) (fun y => deriv (fun t => B t y) r) x‖ ≤ M ∧
        ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) x‖ ≤ M) := by
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  let B₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => B r x) (Icc 0 T) t
  let B₂ (t : ℝ) (x : Torus2) := derivWithin (fun r => B₁ r x) (Icc 0 T) t
  let F₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => F r x) (Icc 0 T) t
  let dB₁ (t : ℝ) := covariantGradientOneForm S.bracket (B t) (B₁ t)
  let dF (t : ℝ) := covariantGradient S.bracket (B t) (F t)
  obtain ⟨hF, hB₁, hB₂, hF₁, hdB₁, hdF⟩ :=
    continuousOn_torusLift_stationaryMehler_sourceProfilesWithin S hT hB
  obtain ⟨MF, hMF, hFbound⟩ := exists_bound_torusLift_slab (f := F) hF
  obtain ⟨MB₁, hMB₁, hB₁bound⟩ := exists_bound_torusLift_slab (f := B₁) hB₁
  obtain ⟨MB₂, hMB₂, hB₂bound⟩ := exists_bound_torusLift_slab (f := B₂) hB₂
  obtain ⟨MF₁, hMF₁, hF₁bound⟩ := exists_bound_torusLift_slab (f := F₁) hF₁
  obtain ⟨MdB₁, hMdB₁, hdB₁bound⟩ := exists_bound_torusLift_slab (f := dB₁) hdB₁
  obtain ⟨MdF, hMdF, hdFbound⟩ := exists_bound_torusLift_slab (f := dF) hdF
  let M := MF + MB₁ + MB₂ + MF₁ + MdB₁ + MdF
  refine ⟨M, by dsimp only [M]; linarith, ?_, ?_⟩
  · intro r hr x
    exact (hFbound r hr x).trans (by dsimp only [M]; linarith)
  intro r hr x
  have hr' : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
  have hrN : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hB₁eq (t : ℝ) (ht : t ∈ Ioo 0 T) (y : Torus2) :
      B₁ t y = deriv (fun s => B s y) t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hB₂eq : B₂ r x = deriv (fun t => deriv (fun s => B s x) t) r :=
    derivWithin_derivWithin_eq_deriv_deriv hr (fun s => B s x)
  have hF₁eq : F₁ r x = deriv (fun t => curvature S (B t) x 0 1) r :=
    derivWithin_of_mem_nhds hrN
  have hdB₁eq : dB₁ r x =
      covariantGradientOneForm S.bracket (B r) (fun y => deriv (fun t => B t y) r) x := by
    have heq : B₁ r = fun y => deriv (fun t => B t y) r := funext (hB₁eq r hr)
    simp only [dB₁, heq]
  exact ⟨(hB₁eq r hr x ▸ hB₁bound r hr' x).trans (by dsimp only [M]; linarith),
    (hB₂eq ▸ hB₂bound r hr' x).trans (by dsimp only [M]; linarith),
    (hF₁eq ▸ hF₁bound r hr' x).trans (by dsimp only [M]; linarith),
    (hdB₁eq ▸ hdB₁bound r hr' x).trans (by dsimp only [M]; linarith),
    (hdFbound r hr' x).trans (by dsimp only [M]; linarith)⟩

/-- The curvature profile is jointly continuous on the closed slab. The five
source fields of TeX lines 5495–5501 with ordinary time derivatives are jointly
continuous on the open slab. -/
theorem continuousOn_stationaryMehler_sourceProfiles
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ContinuousOn (fun p : ℝ × Torus2 => curvature S (B p.1) p.2 0 1) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Torus2 => deriv (fun t => B t p.2) p.1) (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Torus2 => deriv (fun t => deriv (fun s => B s p.2) t) p.1)
        (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Torus2 => deriv (fun t => curvature S (B t) p.2 0 1) p.1)
        (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Torus2 =>
        covariantGradientOneForm S.bracket (B p.1) (fun y => deriv (fun t => B t y) p.1) p.2)
        (Ioo 0 T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Torus2 =>
        covariantGradient S.bracket (B p.1) (fun y => curvature S (B p.1) y 0 1) p.2)
        (Ioo 0 T ×ˢ univ) := by
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  let B₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => B r x) (Icc 0 T) t
  let B₂ (t : ℝ) (x : Torus2) := derivWithin (fun r => B₁ r x) (Icc 0 T) t
  let F₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => F r x) (Icc 0 T) t
  let dB₁ (t : ℝ) := covariantGradientOneForm S.bracket (B t) (B₁ t)
  let dF (t : ℝ) := covariantGradient S.bracket (B t) (F t)
  obtain ⟨hF, hB₁, hB₂, hF₁, hdB₁, hdF⟩ :=
    continuousOn_torusLift_stationaryMehler_sourceProfilesWithin S hT hB
  have hSub : Ioo (0 : ℝ) T ×ˢ (univ : Set Torus2) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hB₁eq (r : ℝ) (hr : r ∈ Ioo 0 T) (y : Torus2) :
      B₁ r y = deriv (fun t => B t y) r :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  refine ⟨continuousOn_prod_torus_of_lift (f := F) hF, ?_, ?_, ?_, ?_,
    (continuousOn_prod_torus_of_lift (f := dF) hdF).mono hSub⟩
  · refine ((continuousOn_prod_torus_of_lift (f := B₁) hB₁).mono hSub).congr ?_
    exact fun p hp => (hB₁eq p.1 hp.1 p.2).symm
  · refine ((continuousOn_prod_torus_of_lift (f := B₂) hB₂).mono hSub).congr ?_
    exact fun p hp => (derivWithin_derivWithin_eq_deriv_deriv hp.1 (fun t => B t p.2)).symm
  · refine ((continuousOn_prod_torus_of_lift (f := F₁) hF₁).mono hSub).congr ?_
    exact fun p hp => (derivWithin_of_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)).symm
  · refine ((continuousOn_prod_torus_of_lift (f := dB₁) hdB₁).mono hSub).congr ?_
    intro p hp
    change covariantGradientOneForm S.bracket (B p.1) (fun y => deriv (fun t => B t y) p.1) p.2 =
      covariantGradientOneForm S.bracket (B p.1) (B₁ p.1) p.2
    rw [show B₁ p.1 = fun y => deriv (fun t => B t y) p.1 from funext (hB₁eq p.1 hp.1)]

end YangMillsGlobal.Proofs

end
