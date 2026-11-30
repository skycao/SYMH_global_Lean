/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalMovingCutoffResponse
public import YangMillsGlobal.Stochastic.TestedWickCutoff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Continuity and time integration of tested cutoff curvature Wick products -/

public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal

section IntegralContinuity

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual Y}

/-- A parameter-dependent spatially tested centered pair is continuous in the parameter
when the rows are jointly continuous in (parameter, point). -/
theorem IsCylindricalWiener.continuous_integral_smul_centeredPairLp_of_continuous
    {A : Type*} [TopologicalSpace A] [FirstCountableTopology A] [LocallyCompactSpace A]
    (hW : IsCylindricalWiener 𝓕 P w)
    {a b : A × Torus2 → cylindricalIntervalClosure Y}
    (ha : Continuous a) (hb : Continuous b) (f : C(Torus2, ℝ)) :
    Continuous (fun s : A => ∫ x, f x • hW.centeredPairLp (a (s, x)) (b (s, x))) := by
  have hV : Continuous (fun q : A × Torus2 =>
      f q.2 • hW.centeredPairLp (a q) (b q)) :=
    (f.continuous.comp continuous_snd).smul (continuous_centeredPairLp_of_continuous hW ha hb)
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2))
    (f := fun (s : A) (x : Torus2) => f x • hW.centeredPairLp (a (s, x)) (b (s, x)))
    hV (isCompact_univ : IsCompact (Set.univ : Set Torus2))
  simpa only [Measure.restrict_univ] using h


/-- Squared `L²` norm of a spatially tested centered pair, from a four-term covariance envelope. -/
theorem IsCylindricalWiener.norm_sq_integral_smul_centeredPairLp_le
    (hW : IsCylindricalWiener 𝓕 P w) {a b : Torus2 → cylindricalIntervalClosure Y}
    (ha : Continuous a) (hb : Continuous b) (f : C(Torus2, ℝ))
    (E : Torus2 × Torus2 → ℝ)
    (hE : Integrable (fun z => E z ^ 2) ((volume : Measure Torus2).prod volume))
    (hbd : ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      |⟪a z.1, a z.2⟫_ℝ| ≤ E z ∧ |⟪b z.1, b z.2⟫_ℝ| ≤ E z ∧
      |⟪a z.1, b z.2⟫_ℝ| ≤ E z ∧ |⟪b z.1, a z.2⟫_ℝ| ≤ E z) :
    ‖∫ x, f x • hW.centeredPairLp (a x) (b x)‖ ^ 2 ≤
      (‖f‖ * ‖f‖ * 2) * ∫ z, E z ^ 2 ∂((volume : Measure Torus2).prod volume) := by
  have hf : ∀ x, |f x| ≤ ‖f‖ := fun x => by simpa using f.norm_coe_le_norm x
  rw [← real_inner_self_eq_norm_sq,
    hW.inner_integral_smul_centeredPairLp_eq ha hb ha hb f f]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hE.const_mul _) ?_
  filter_upwards [hbd] with z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hE0 : 0 ≤ E z := (abs_nonneg _).trans h1
  have hff : |f z.1 * f z.2| ≤ ‖f‖ * ‖f‖ := by
    rw [abs_mul]
    exact mul_le_mul (hf _) (hf _) (abs_nonneg _) (norm_nonneg _)
  have hs : |⟪a z.1, a z.2⟫_ℝ * ⟪b z.1, b z.2⟫_ℝ + ⟪a z.1, b z.2⟫_ℝ * ⟪b z.1, a z.2⟫_ℝ|
      ≤ E z * E z * 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) hE0
    have := mul_le_mul h3 h4 (abs_nonneg _) hE0
    linarith
  calc ‖(f z.1 * f z.2) * (⟪a z.1, a z.2⟫_ℝ * ⟪b z.1, b z.2⟫_ℝ +
          ⟪a z.1, b z.2⟫_ℝ * ⟪b z.1, a z.2⟫_ℝ)‖
      = |f z.1 * f z.2| * |⟪a z.1, a z.2⟫_ℝ * ⟪b z.1, b z.2⟫_ℝ +
          ⟪a z.1, b z.2⟫_ℝ * ⟪b z.1, a z.2⟫_ℝ| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ (‖f‖ * ‖f‖) * (E z * E z * 2) :=
        mul_le_mul hff hs (abs_nonneg _) (by positivity)
    _ = (‖f‖ * ‖f‖ * 2) * E z ^ 2 := by ring

theorem IsCylindricalWiener.centeredPairLp_zero_zero (hW : IsCylindricalWiener 𝓕 P w) :
    hW.centeredPairLp (0 : cylindricalIntervalClosure Y) 0 = 0 := by
  have h := inner_centeredPairLp_eq hW (0 : cylindricalIntervalClosure Y) 0 0 0
  simp only [inner_zero_left, mul_zero, add_zero] at h
  exact inner_self_eq_zero.mp h

theorem cylindricalKernelRowOn_zero_window_ae
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) :
    (0 : ℝ × Torus2 → Y) =ᵐ[(volume : Measure (ℝ × Torus2))] cylindricalKernelRowOn K j 0 0 :=
  Eventually.of_forall fun z => by
    have hz : z ∉ (Prod.fst ⁻¹' Ioc (0 : ℝ) 0 : Set (ℝ × Torus2)) := fun hz' => by
      have h1 : 0 < z.1 := hz'.1
      have h2 : z.1 ≤ 0 := hz'.2
      linarith
    exact (indicator_of_notMem hz _).symm

end IntegralContinuity

section ActualTestedPair

variable {n : ℕ} {𝔤 V Ω : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

theorem IsInitialClassFlow.exists_continuous_testedCutoffCurvatureCenteredPair_closedSlab
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε : ℝ} (hε : 0 < ε) (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    ∃ F : Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ p i, (F p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
          i 0 p.1) ∧
      Continuous (fun s : Icc (0 : ℝ) t₁ =>
        ∫ x, f x • hW.centeredPairLp (F (s, x) j) (F (s, x) k)) ∧
      (∀ s : Icc (0 : ℝ) t₁,
        ∫ x, f x • hW.centeredPairLp (F (s, x) j) (F (s, x) k) ∈ hW.secondChaos) := by
  obtain ⟨F, hFc, hFr⟩ := hI.exists_continuous_cutoffCurvatureResponse_closedSlab hκ ht₁ hq hρ hε
  refine ⟨F, hFr, ?_, fun s => ?_⟩
  · exact hW.continuous_integral_smul_centeredPairLp_of_continuous
      (a := fun p => F p j) (b := fun p => F p k) (hFc j) (hFc k) f
  · exact hW.integral_smul_centeredPairLp_mem_secondChaos
      (a := fun x => F (s, x) j) (b := fun x => F (s, x) k)
      ((hFc j).comp (Continuous.prodMk_right s)) ((hFc k).comp (Continuous.prodMk_right s)) f


theorem IsInitialClassFlow.norm_sq_testedCutoffCurvatureCenteredPair_le_closedSlab
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₀ : 0 ≤ t₁) (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε →
      ∀ F : Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ i, Continuous (fun p => F p i)) →
        (∀ p i, (F p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
            i 0 p.1) →
        ∀ s : Icc (0 : ℝ) t₁,
          ‖∫ x, f x • hW.centeredPairLp (F (s, x) j) (F (s, x) k)‖ ^ 2 ≤
            (‖f‖ * ‖f‖ * 2) * (M ^ 4 * ∫ z : Torus2 × Torus2,
              flatHeatEnvelope t₁ (z.1 - z.2) ^ 2 ∂((volume : Measure Torus2).prod volume)) := by
  have hEnv : Integrable (fun z : Torus2 × Torus2 => flatHeatEnvelope t₁ (z.1 - z.2) ^ 2)
      ((volume : Measure Torus2).prod volume) := by
    simpa only [one_mul] using integrable_sq_const_mul_flatHeatEnvelope_sub ht₀ 1
  obtain ⟨M, hM0, hM⟩ := hI.ae_tendsto_inner_cutoffCurvatureRows_uniform hκ ht₀ ht₁ hq
  refine ⟨M, hM0, fun ε hε F hFc hFr s => ?_⟩
  -- reference rows for every positive cutoff, to apply the cutoff-indexed envelope
  choose Fall _ hFallr using fun ε' (h : 0 < ε') =>
    hI.exists_continuous_cutoffCurvatureResponse_closedSlab hκ ht₁ hq hρ h
  have hid : ∀ x i, Fall ε hε (s, x) i = F (s, x) i := fun x i =>
    Subtype.ext (Lp.ext ((hFallr ε hε (s, x) i).trans (hFr (s, x) i).symm))
  let E : Torus2 × Torus2 → ℝ := fun z => M ^ 2 * flatHeatEnvelope t₁ (z.1 - z.2)
  have hpair : ∀ i l, ∀ᵐ z ∂((volume : Measure Torus2).prod volume),
      |⟪F (s, z.1) i, F (s, z.2) l⟫_ℝ| ≤ E z := by
    intro i l
    filter_upwards [hM i l] with z hz
    let F1 : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤) :=
      fun ε' i => if h : 0 < ε' then Fall ε' h (s, z.1) i else 0
    let F2 : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤) :=
      fun ε' i => if h : 0 < ε' then Fall ε' h (s, z.2) i else 0
    have hF1 : ∀ ε', 0 < ε' → ∀ i, (F1 ε' i : Lp (OneFormVal 𝔤) 2
        (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε' ((s : ℝ) - r) • q r y s z.1) i 0 s :=
      fun ε' h i => by simpa only [F1, dite_eq_left h] using hFallr ε' h (s, z.1) i
    have hF2 : ∀ ε', 0 < ε' → ∀ i, (F2 ε' i : Lp (OneFormVal 𝔤) 2
        (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε' ((s : ℝ) - r) • q r y s z.2) i 0 s :=
      fun ε' h i => by simpa only [F2, dite_eq_left h] using hFallr ε' h (s, z.2) i
    have h := (hz (s : ℝ) s.2 ρ ρ hρ hρ F1 F2 hF1 hF2).2 ε ε hε hε
    simpa only [F1, F2, dite_eq_left hε, hid] using h
  have hE : Integrable (fun z => E z ^ 2) ((volume : Measure Torus2).prod volume) := by
    have : (fun z => E z ^ 2) = fun z => M ^ 4 * flatHeatEnvelope t₁ (z.1 - z.2) ^ 2 :=
      funext fun z => by simp only [E]; ring
    rw [this]
    exact hEnv.const_mul _
  have hA := hW.norm_sq_integral_smul_centeredPairLp_le
    (a := fun x => F (s, x) j) (b := fun x => F (s, x) k)
    ((hFc j).comp (Continuous.prodMk_right s)) ((hFc k).comp (Continuous.prodMk_right s))
    f E hE
    (by filter_upwards [hpair j j, hpair k k, hpair j k, hpair k j] with z h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩)
  have hint : ∫ z : Torus2 × Torus2, E z ^ 2 ∂((volume : Measure Torus2).prod volume) =
      M ^ 4 * ∫ z : Torus2 × Torus2, flatHeatEnvelope t₁ (z.1 - z.2) ^ 2
        ∂((volume : Measure Torus2).prod volume) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [E]; ring)
  rwa [hint] at hA


/-- Internal (#106): finite-horizon time-integrated limit of the fixed-cutoff, spatially tested
curvature Wick pair in `L²(P)`, same noise `W` and actual rows. Pointwise in terminal time
`s ∈ (0, t₁]` the pair converges in `L²(P)`; after integration in time against a bounded
measurable test it converges in `L²(P)` (Bochner). -/
theorem IsInitialClassFlow.exists_timeIntegrated_tendsto_testedCutoffCurvatureCenteredPair
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₀ : 0 < t₁) (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    ∃ (Z₀ : ℝ → Lp ℝ 2 P) (K : ℝ),
      AEStronglyMeasurable Z₀ ((volume : Measure ℝ).restrict (Ioc 0 t₁)) ∧
      (∀ s ∈ Ioc 0 t₁, ‖Z₀ s‖ ≤ K) ∧
      ∀ F : ℝ → Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ ε, 0 < ε → ∀ (p : Icc (0 : ℝ) t₁ × Torus2) i,
          (F ε p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
              i 0 p.1) →
        (∀ s ∈ Ioc 0 t₁,
          Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp
              (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
            (𝓝[>] (0 : ℝ)) (𝓝 (Z₀ s))) ∧
        ∀ (φ : ℝ → ℝ) (Kφ : ℝ),
          AEStronglyMeasurable φ ((volume : Measure ℝ).restrict (Ioc 0 t₁)) →
          (∀ s ∈ Ioc 0 t₁, |φ s| ≤ Kφ) →
          Tendsto (fun ε => ∫ s in Ioc 0 t₁, φ s • ∫ x, f x • hW.centeredPairLp
              (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
            (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioc 0 t₁, φ s • Z₀ s)) := by
  classical
  obtain ⟨M, hM0, hMb⟩ := hI.norm_sq_testedCutoffCurvatureCenteredPair_le_closedSlab
    hκ ht₀.le ht₁ hq hρ hW f j k
  choose Fall hFallc hFallr using fun ε (hε : 0 < ε) =>
    hI.exists_continuous_cutoffCurvatureResponse_closedSlab hκ ht₁ hq hρ hε
  -- Extend the rows by zero away from the positive cutoff domain.
  let R : ℝ → Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤) :=
    fun ε p i => if h : 0 < ε then Fall ε h p i else 0
  have hRc : ∀ ε, 0 < ε → ∀ i, Continuous (fun p => R ε p i) := fun ε hε i => by
    simpa only [R, dite_eq_left hε] using hFallc ε hε i
  have hRr : ∀ ε, 0 < ε → ∀ (p : Icc (0 : ℝ) t₁ × Torus2) i,
      (R ε p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
          i 0 p.1 := fun ε hε p i => by
    simpa only [R, dite_eq_left hε] using hFallr ε hε p i
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε :=
    eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)
  -- actual rows are unique in `L²`
  have hid : ∀ F : ℝ → Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ ε, 0 < ε → ∀ (p : Icc (0 : ℝ) t₁ × Torus2) i,
        (F ε p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
            i 0 p.1) →
      ∀ ε, 0 < ε → ∀ p i, F ε p i = R ε p i := fun F hF ε hε p i =>
    Subtype.ext (Lp.ext ((hF ε hε p i).trans (hRr ε hε p i).symm))
  -- the time process of the canonical rows, clamped to the slab
  let Xc : ℝ → ℝ → Lp ℝ 2 P := fun ε s => ∫ x, f x • hW.centeredPairLp
    (R ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (R ε (Set.projIcc 0 t₁ ht₀.le s, x) k)
  have hXcCont : ∀ ε, 0 < ε → Continuous (Xc ε) := fun ε hε =>
    (hW.continuous_integral_smul_centeredPairLp_of_continuous
      (a := fun p => R ε p j) (b := fun p => R ε p k) (hRc ε hε j) (hRc ε hε k) f).comp
      continuous_projIcc
  -- uniform bound in time and cutoff
  let Cb : ℝ := (‖f‖ * ‖f‖ * 2) * (M ^ 4 * ∫ z : Torus2 × Torus2,
    flatHeatEnvelope t₁ (z.1 - z.2) ^ 2 ∂((volume : Measure Torus2).prod volume))
  have hXbd : ∀ ε, 0 < ε → ∀ s, ‖Xc ε s‖ ≤ Cb + 1 := fun ε hε s => by
    have h : ‖Xc ε s‖ ^ 2 ≤ Cb :=
      hMb ε hε (R ε) (hRc ε hε) (hRr ε hε) (Set.projIcc 0 t₁ ht₀.le s)
    nlinarith [sq_nonneg (‖Xc ε s‖ - 1 / 2)]
  -- fixed-time convergence of the actual rows, for each `s ∈ (0, t₁]`
  have hptw : ∀ s ∈ Ioc 0 t₁, ∃ Zs : Lp ℝ 2 P,
      Tendsto (fun ε => Xc ε s) (𝓝[>] (0 : ℝ)) (𝓝 Zs) := by
    intro s hs
    have hsm : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2⟩
    have h := hI.exists_tendsto_testedCutoffCurvatureCenteredPair hκ
      (b := (⟨s, hs.1.le⟩ : ℝ≥0)) (NNReal.coe_pos.mp hs.1) (hs.2.trans ht₁) hq hρ hW f j k
    dsimp only at h
    obtain ⟨F', Zs, -, hrep', hlim, -, -⟩ := h
    have hFR : ∀ ε, 0 < ε → ∀ x i, F' ε x i = R ε (⟨s, hsm⟩, x) i := fun ε hε x i =>
      Subtype.ext (Lp.ext ((hrep' ε hε x i).trans (hRr ε hε (⟨s, hsm⟩, x) i).symm))
    refine ⟨Zs, hlim.congr' ?_⟩
    filter_upwards [hpos] with ε hε
    simp only [Xc, Set.projIcc_of_mem _ hsm, hFR ε hε]
  -- the limit, defined pointwise; no choice of a family of limits is needed
  let Z₀ : ℝ → Lp ℝ 2 P := fun s => limUnder (𝓝[>] (0 : ℝ)) (fun ε => Xc ε s)
  have hlimXc : ∀ s ∈ Ioc 0 t₁,
      Tendsto (fun ε => Xc ε s) (𝓝[>] (0 : ℝ)) (𝓝 (Z₀ s)) := by
    intro s hs
    obtain ⟨Zs, h⟩ := hptw s hs
    have hZ : Z₀ s = Zs := h.limUnder_eq
    rw [hZ]
    exact h
  -- measurability of the limit: pointwise limit along `ε = 1/(n+1)` of continuous maps
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
  have hmeas : AEStronglyMeasurable Z₀ ((volume : Measure ℝ).restrict (Ioc 0 t₁)) :=
    aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
      (f := fun (n : ℕ) s => Xc (1 / ((n : ℝ) + 1)) s)
      (fun n => (hXcCont _ (by positivity)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hlimXc s hs).comp hseq)
  refine ⟨Z₀, Cb + 1, hmeas, fun s hs => ?_, fun F hF => ?_⟩
  · exact le_of_tendsto (hlimXc s hs).norm (hpos.mono fun ε hε => hXbd ε hε s)
  · have hXY : ∀ ε, 0 < ε → ∀ s, (∫ x, f x • hW.centeredPairLp
        (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k)) =
        Xc ε s := fun ε hε s => by
      simp only [Xc, hid F hF ε hε]
    refine ⟨fun s hs => (hlimXc s hs).congr' ?_, fun φ Kφ hφm hφb => ?_⟩
    · filter_upwards [hpos] with ε hε
      exact (hXY ε hε s).symm
    · have hDCT := tendsto_integral_filter_of_dominated_convergence
        (μ := (volume : Measure ℝ).restrict (Ioc 0 t₁)) (l := 𝓝[>] (0 : ℝ))
        (F := fun ε s => φ s • Xc ε s) (f := fun s => φ s • Z₀ s)
        (fun _ => |Kφ| * (Cb + 1))
        (hpos.mono fun ε hε => hφm.smul (hXcCont ε hε).aestronglyMeasurable)
        (hpos.mono fun ε hε => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hφb s hs).trans (le_abs_self _)) (hXbd ε hε s)
            (norm_nonneg _) (abs_nonneg _))
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (hlimXc s hs).const_smul (φ s))
      refine hDCT.congr' ?_
      filter_upwards [hpos] with ε hε
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [hXY ε hε s]


/-- At terminal time `0` the actual row is zero, so the tested centered pair vanishes. -/
theorem IsCylindricalWiener.testedCutoffCurvatureCenteredPair_closedSlab_zero
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {ρ : ℝ → ℝ} {ε t₁ : ℝ}
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤)))
    {F : Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤)}
    (hF : ∀ (p : Icc (0 : ℝ) t₁ × Torus2) i,
      (F p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2)
          i 0 p.1)
    (s : Icc (0 : ℝ) t₁) (hs : (s : ℝ) = 0) :
    (∀ x i, F (s, x) i = 0) ∧
      ∫ x, f x • hW.centeredPairLp (F (s, x) j) (F (s, x) k) = 0 := by
  have hz : ∀ x i, F (s, x) i = 0 := fun x i => by
    have h := hF (s, x) i
    simp only [hs] at h
    exact Subtype.ext (Lp.ext ((h.trans (cylindricalKernelRowOn_zero_window_ae _ i).symm).trans
      (Lp.coeFn_zero _ _ _).symm))
  exact ⟨hz, by simp [hz, hW.centeredPairLp_zero_zero]⟩

/-- `F` represents the actual `ε`-cutoff curvature rows of profile `ρ` on the closed slab. -/
@[expose] def IsActualCutoffRows
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (ρ : ℝ → ℝ) (t₁ : ℝ)
    (F : ℝ → Icc (0 : ℝ) t₁ × Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
      cylindricalIntervalClosure (OneFormVal 𝔤)) : Prop :=
  ∀ ε, 0 < ε → ∀ (p : Icc (0 : ℝ) t₁ × Torus2) i,
    (F ε p i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun r y => rhoEps ρ ε ((p.1 : ℝ) - r) • q r y p.1 p.2) i 0 p.1

/-- Actual rows exist for every profile and every `ε > 0`. -/
theorem IsInitialClassFlow.exists_actualCutoffRows
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) :
    ∃ F, IsActualCutoffRows q ρ t₁ F := by
  choose Fall _ hFallr using fun ε (hε : 0 < ε) =>
    hI.exists_continuous_cutoffCurvatureResponse_closedSlab hκ ht₁ hq hρ hε
  exact ⟨fun ε p i => if h : 0 < ε then Fall ε h p i else 0, fun ε hε p i => by
    simpa only [dite_eq_left hε] using hFallr ε hε p i⟩

/-- Two profiles' actual-row time processes with limits at time `s ∈ (0, t₁]` have equal limits. -/
theorem IsInitialClassFlow.eq_of_tendsto_actualCutoffRows_profiles
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₀ : 0 < t₁) (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ σ : ℝ → ℝ}
    (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) {F G}
    (hF : IsActualCutoffRows q ρ t₁ F) (hG : IsActualCutoffRows q σ t₁ G)
    {s : ℝ} (hs : s ∈ Ioc 0 t₁) {Z₁ Z₂ : Lp ℝ 2 P}
    (h₁ : Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp
      (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
      (𝓝[>] (0 : ℝ)) (𝓝 Z₁))
    (h₂ : Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp
      (G ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (G ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
      (𝓝[>] (0 : ℝ)) (𝓝 Z₂)) :
    Z₁ = Z₂ := by
  have hsm : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2⟩
  have hp : Set.projIcc 0 t₁ ht₀.le s = ⟨s, hsm⟩ := Set.projIcc_of_mem _ hsm
  simp only [hp] at h₁ h₂
  have h := hI.tendsto_testedCutoffCurvatureCenteredPair_profile_indep hκ
    (b := (⟨s, hs.1.le⟩ : ℝ≥0)) (NNReal.coe_pos.mp hs.1) (hs.2.trans ht₁) hq hρ hσ hW f j k
    (F := fun ε x i => F ε (⟨s, hsm⟩, x) i) (G := fun ε x i => G ε (⟨s, hsm⟩, x) i)
    (fun ε hε x i => hF ε hε (⟨s, hsm⟩, x) i) (fun ε hε x i => hG ε hε (⟨s, hsm⟩, x) i)
  dsimp only at h
  obtain ⟨Z, hZF, hZG, -, -⟩ := h
  exact (tendsto_nhds_unique h₁ hZF).trans (tendsto_nhds_unique h₂ hZG).symm

namespace IsInitialClassFlow

/-- One limit `Z₀` serves every mollifier profile, with the actual same-noise rows,
pointwise in time on `(0, t₁]` and after time integration against bounded tests. -/
theorem exists_timeIntegrated_tendsto_testedCutoffCurvatureCenteredPair_profile_indep
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) {t₁ : ℝ} (ht₀ : 0 < t₁) (ht₁ : t₁ ≤ T)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {ρ₀ : ℝ → ℝ} (hρ₀ : ρ₀ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (f : C(Torus2, ℝ))
    (j k : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
    ∃ (Z₀ : ℝ → Lp ℝ 2 P) (K : ℝ),
      AEStronglyMeasurable Z₀ ((volume : Measure ℝ).restrict (Ioc 0 t₁)) ∧
      (∀ s ∈ Ioc 0 t₁, ‖Z₀ s‖ ≤ K) ∧
      ∀ ρ ∈ mollifierClass, ∀ F, IsActualCutoffRows q ρ t₁ F →
        (∀ s ∈ Ioc 0 t₁,
          Tendsto (fun ε => ∫ x, f x • hW.centeredPairLp
              (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
            (𝓝[>] (0 : ℝ)) (𝓝 (Z₀ s))) ∧
        ∀ (φ : ℝ → ℝ) (Kφ : ℝ),
          AEStronglyMeasurable φ ((volume : Measure ℝ).restrict (Ioc 0 t₁)) →
          (∀ s ∈ Ioc 0 t₁, |φ s| ≤ Kφ) →
          Tendsto (fun ε => ∫ s in Ioc 0 t₁, φ s • ∫ x, f x • hW.centeredPairLp
              (F ε (Set.projIcc 0 t₁ ht₀.le s, x) j) (F ε (Set.projIcc 0 t₁ ht₀.le s, x) k))
            (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioc 0 t₁, φ s • Z₀ s)) := by
  obtain ⟨Z₀, K, hmeas, hK, hmain₀⟩ :=
    hI.exists_timeIntegrated_tendsto_testedCutoffCurvatureCenteredPair hκ ht₀ ht₁ hq hρ₀ hW f j k
  obtain ⟨F₀, hF₀⟩ := hI.exists_actualCutoffRows hκ ht₁ hq hρ₀
  refine ⟨Z₀, K, hmeas, hK, fun ρ hρ F hF => ?_⟩
  obtain ⟨Z₁, -, -, -, hmain₁⟩ :=
    hI.exists_timeIntegrated_tendsto_testedCutoffCurvatureCenteredPair hκ ht₀ ht₁ hq hρ hW f j k
  obtain ⟨hpt₁, hint₁⟩ := hmain₁ F hF
  have hZ : ∀ s ∈ Ioc 0 t₁, Z₁ s = Z₀ s := fun s hs =>
    hI.eq_of_tendsto_actualCutoffRows_profiles hκ ht₀ ht₁ hq hρ hρ₀ hW f j k hF hF₀ hs
      (hpt₁ s hs) ((hmain₀ F₀ hF₀).1 s hs)
  refine ⟨fun s hs => by rw [← hZ s hs]; exact hpt₁ s hs, fun φ Kφ hφm hφb => ?_⟩
  have hE : ∫ s in Ioc 0 t₁, φ s • Z₁ s = ∫ s in Ioc 0 t₁, φ s • Z₀ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp only [hZ s hs]
  rw [← hE]
  exact hint₁ φ Kφ hφm hφb

end IsInitialClassFlow

end ActualTestedPair

end YangMillsGlobal

end
