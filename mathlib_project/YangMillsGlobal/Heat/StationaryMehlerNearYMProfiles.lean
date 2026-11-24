module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Bounded source profiles for the near-Yang–Mills Mehler estimate -/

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

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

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
  let D := Icc 0 T ×ˢ (univ : Set (Fin 2 → ℝ))
  let F (t : ℝ) (x : Torus2) := curvature S (B t) x 0 1
  let B₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => B r x) (Icc 0 T) t
  let B₂ (t : ℝ) (x : Torus2) := derivWithin (fun r => B₁ r x) (Icc 0 T) t
  let F₁ (t : ℝ) (x : Torus2) := derivWithin (fun r => F r x) (Icc 0 T) t
  let dB₁ (t : ℝ) := covariantGradientOneForm S.bracket (B t) (B₁ t)
  let dF (t : ℝ) := covariantGradient S.bracket (B t) (F t)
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
  obtain ⟨MF, hMF, hFbound⟩ := exists_bound_torusLift_slab (f := F) hF.continuousOn
  obtain ⟨MB₁, hMB₁, hB₁bound⟩ := exists_bound_torusLift_slab (f := B₁) hB₁.continuousOn
  obtain ⟨MB₂, hMB₂, hB₂bound⟩ := exists_bound_torusLift_slab (f := B₂) hB₂.continuousOn
  obtain ⟨MF₁, hMF₁, hF₁bound⟩ := exists_bound_torusLift_slab (f := F₁) hF₁.continuousOn
  obtain ⟨MdB₁, hMdB₁, hdB₁bound⟩ := exists_bound_torusLift_slab (f := dB₁) hdB₁
  obtain ⟨MdF, hMdF, hdFbound⟩ := exists_bound_torusLift_slab (f := dF) hdF.continuousOn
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
  have hB₂eq : B₂ r x = deriv (fun t => deriv (fun s => B s x) t) r := by
    have hTimeNear : ∀ᶠ t in 𝓝 r, t ∈ Ioo 0 T := Ioo_mem_nhds hr.1 hr.2
    have hNear : (fun t => B₁ t x) =ᶠ[𝓝 r] (fun t => deriv (fun s => B s x) t) :=
      hTimeNear.mono fun t ht => hB₁eq t ht x
    exact (derivWithin_of_mem_nhds hrN).trans hNear.deriv_eq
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

end YangMillsGlobal.Proofs

end
