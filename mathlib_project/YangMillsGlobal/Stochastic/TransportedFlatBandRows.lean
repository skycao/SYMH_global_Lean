/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.FlatBandSigmaDefect

import YangMillsGlobal.Stochastic.FlatBandRayMeasurability
import YangMillsGlobal.Stochastic.CylindricalSlabClosure
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cylindrical rows of the transported flat-band kernel

Square-integrable time-space rows of the parametrix kernel of L11128–11135, with the
same cutoff and transport as in L11059. The proof uses measurability of the actual ray transport. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace YangMillsGlobal

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The transport adjoint preserves the norm of every test vector. -/
private theorem norm_adjoint_flatBandRayTransport
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) (u : Y) :
    ‖(flatBandRayTransport act hSkew hB s y t x).adjoint u‖ = ‖u‖ := by
  have h := inner_flatBandRayTransport_adjoint act hSkew hB s y t x u u
  dsimp only at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

private theorem transportedFlatBandKernel_apply
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ρ χ : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (ε M t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) :
    transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x s y =
      (rhoEps ρ ε (t - s) * χ (M ^ 2 * (t - s))) •
        ((ψ (flatBandRayDisplacement y x) * torusHeatKernel (t - s) (x - y)) •
          flatBandRayTransport act hSkew hB s y t x) := rfl

private theorem norm_adjoint_transportedFlatBandKernel
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ρ χ : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (ε M t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) (u : Y) :
    ‖(transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x s y).adjoint u‖ =
      |rhoEps ρ ε (t - s) * χ (M ^ 2 * (t - s))| *
        |ψ (flatBandRayDisplacement y x) * torusHeatKernel (t - s) (x - y)| * ‖u‖ := by
  rw [transportedFlatBandKernel_apply, adjoint_real_smul_apply, adjoint_real_smul_apply,
    norm_smul, norm_smul, norm_adjoint_flatBandRayTransport]
  simp only [Real.norm_eq_abs]
  ring

/-- The kernel is strongly measurable in `(s, y)`. The heat factor is clamped to a positive
lag, which is harmless because the lag cutoff vanishes below it. -/
private theorem stronglyMeasurable_transportedFlatBandKernel
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass) (hψ : Measurable ψ)
    (ε M t : ℝ) (x : Torus2) :
    StronglyMeasurable (fun z : ℝ × Torus2 =>
      transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x z.1 z.2) := by
  obtain ⟨δ, hδ, hδ0⟩ := exists_pos_forall_lt_chi_eq_zero hχ.2.2.1 M
  have hrho : Continuous (rhoEps ρ ε) := hρ.1.continuous.comp (continuous_const.mul continuous_id)
  have hK : Continuous fun z : Ioi (0 : ℝ) × Torus2 => torusHeatKernel z.1 z.2 :=
    continuous_torusLift_slab contDiffOn_torusHeatKernel_lift.continuousOn
  have hheat : Continuous fun q : ℝ × Torus2 =>
      torusHeatKernel (max (t - q.1) δ) (x - q.2) := by
    have hm : Continuous fun q : ℝ × Torus2 =>
        ((⟨max (t - q.1) δ, lt_max_of_lt_right hδ⟩ : Ioi (0 : ℝ)), x - q.2) :=
      Continuous.prodMk
        (Continuous.subtype_mk ((continuous_const.sub continuous_fst).max continuous_const) _)
        (continuous_const.sub continuous_snd)
    exact hK.comp hm
  have ha : Measurable fun z : ℝ × Torus2 =>
      rhoEps ρ ε (t - z.1) * χ (M ^ 2 * (t - z.1)) :=
    (hrho.measurable.comp (measurable_const.sub measurable_fst)).mul
      (hχ.1.continuous.measurable.comp
        (measurable_const.mul (measurable_const.sub measurable_fst)))
  have hb : Measurable fun z : ℝ × Torus2 =>
      ψ (flatBandRayDisplacement z.2 x) * torusHeatKernel (max (t - z.1) δ) (x - z.2) :=
    (hψ.comp ((measurable_flatBandRayDisplacement x).comp measurable_snd)).mul
      hheat.measurable
  have hmain := ha.stronglyMeasurable.smul
    (hb.stronglyMeasurable.smul (stronglyMeasurable_flatBandRayTransport act hSkew hB t x))
  convert hmain using 1
  funext z
  rw [transportedFlatBandKernel_apply]
  change (rhoEps ρ ε (t - z.1) * χ (M ^ 2 * (t - z.1))) •
      ((ψ (flatBandRayDisplacement z.2 x) * torusHeatKernel (t - z.1) (x - z.2)) •
        flatBandRayTransport act hSkew hB z.1 z.2 t x) =
    (rhoEps ρ ε (t - z.1) * χ (M ^ 2 * (t - z.1))) •
      ((ψ (flatBandRayDisplacement z.2 x) * torusHeatKernel (max (t - z.1) δ) (x - z.2)) •
        flatBandRayTransport act hSkew hB z.1 z.2 t x)
  by_cases h : t - z.1 < δ
  · simp [hδ0 _ h]
  · rw [max_eq_left (not_lt.mp h)]

/-- The squared row norm is the flat-band lag window times `ψ² · heat²`
on the slab, and zero off it. -/
private theorem norm_sq_cylindricalKernelRowOn_transportedFlatBand
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ρ χ : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (ε M t : ℝ) (x : Torus2) (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    ‖cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) j 0 t z‖ ^ 2 =
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        flatBandLagWindow ρ χ ε M M (t - z.1) * ψ (flatBandRayDisplacement z.2 x) ^ 2 *
          torusHeatKernel (t - z.1) (x - z.2) ^ 2) z := by
  by_cases hz : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
  · rw [cylindricalKernelRowOn, indicator_of_mem hz, indicator_of_mem hz,
      cylindricalKernelRow_eq_adjoint, norm_adjoint_transportedFlatBandKernel,
      (stdOrthonormalBasis ℝ Y).norm_eq_one j]
    simp only [mul_one, mul_pow, sq_abs, flatBandLagWindow]
    ring
  · simp [cylindricalKernelRowOn, indicator_of_notMem hz]

/-- The actual flat-band rows in L11128–11135 have representatives in the cylindrical domain. -/
theorem exists_cylindricalClosureRows_transportedFlatBand
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (hψm : Measurable ψ) (hψ01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (ε M t : ℝ) (x : Torus2) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) i 0 t := by
  set K := transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x with hKdef
  have hA : MeasurableSet (Prod.fst ⁻¹' Ioc (0 : ℝ) t : Set (ℝ × Torus2)) :=
    measurableSet_Ioc.preimage measurable_fst
  have hKm : StronglyMeasurable (fun z : ℝ × Torus2 => K z.1 z.2) :=
    stronglyMeasurable_transportedFlatBandKernel act hSkew hB hρ hχ hψm ε M t x
  have hadj : ∀ j : Fin (Module.finrank ℝ Y), Continuous
      (fun A : Y →L[ℝ] Y => A.adjoint (stdOrthonormalBasis ℝ Y j)) := fun j =>
    (ContinuousLinearMap.apply ℝ Y (stdOrthonormalBasis ℝ Y j)).continuous.comp
      ContinuousLinearMap.adjoint.continuous
  have hΨm : Measurable fun y : Torus2 => ψ (flatBandRayDisplacement y x) ^ 2 :=
    (hψm.comp (measurable_flatBandRayDisplacement x)).pow_const 2
  have hΨ01 : ∀ y : Torus2, ψ (flatBandRayDisplacement y x) ^ 2 ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨sq_nonneg _, pow_le_one₀ (hψ01 _).1 (hψ01 _).2⟩
  have hint := integrable_flatBandLagWindow_mul hρ.1.continuous hχ.1.continuous hχ.2.2.1
    ε M M t x (Φ := fun y => ψ (flatBandRayDisplacement y x) ^ 2) hΨm zero_le_one
    (fun y => by rw [abs_of_nonneg (hΨ01 y).1]; exact (hΨ01 y).2)
  have hLp : ∀ j, MemLp (cylindricalKernelRowOn K j 0 t) 2 (volume : Measure (ℝ × Torus2)) := by
    intro j
    have hrow : cylindricalKernelRowOn K j 0 t = (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z : ℝ × Torus2 => (K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)) := by
      have : cylindricalKernelRow K j =
          fun z : ℝ × Torus2 => (K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j) :=
        funext (cylindricalKernelRow_eq_adjoint K j)
      rw [cylindricalKernelRowOn, this]
    have hmeas : AEStronglyMeasurable (cylindricalKernelRowOn K j 0 t)
        (volume : Measure (ℝ × Torus2)) := by
      rw [hrow]
      exact (((hadj j).comp_stronglyMeasurable hKm).indicator hA).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
    have hfun : (fun z => ‖cylindricalKernelRowOn K j 0 t z‖ ^ 2) =
        (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
          flatBandLagWindow ρ χ ε M M (t - z.1) * ψ (flatBandRayDisplacement z.2 x) ^ 2 *
            torusHeatKernel (t - z.1) (x - z.2) ^ 2) :=
      funext (norm_sq_cylindricalKernelRowOn_transportedFlatBand act hSkew hB ρ χ ψ ε M t x j)
    rw [hfun, integrable_indicator_iff hA]
    exact hint
  have hsupp : ∀ j, ∀ z : ℝ × Torus2, z.1 ∉ Ioc (0 : ℝ) t →
      cylindricalKernelRowOn K j 0 t z = 0 := fun j z hz => by
    simp only [cylindricalKernelRowOn]
    exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hz) _
  exact ⟨fun i => ⟨(hLp i).toLp _,
    mem_cylindricalIntervalClosure_of_memLp_slab t (hLp i) (hsupp i)⟩,
    fun i => (hLp i).coeFn_toLp⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- The tested same-noise covariance of the two flat bands in L11128–11135 with the
closure rows constructed above. -/
theorem IsCylindricalWiener.exists_integral_mul_inner_transportedFlatBand
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ}
    (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (hψm : Measurable ψ) (hψ01 : ∀ z, ψ z ∈ Icc (0 : ℝ) 1)
    (ε M N t : ℝ) (x : Torus2) :
    ∃ F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) i 0 t) ∧
      (∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε N t x) i 0 t) ∧
      ∀ u v : Y, (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
        inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) =
      (∫ z in Prod.fst ⁻¹' Ioc 0 t,
        rhoEps ρ ε (t - z.1) ^ 2 * χ (M ^ 2 * (t - z.1)) * χ (N ^ 2 * (t - z.1)) *
          ψ (flatBandRayDisplacement z.2 x) ^ 2 * torusHeatKernel (t - z.1) (x - z.2) ^ 2) *
        inner ℝ u v := by
  obtain ⟨F, hF⟩ := exists_cylindricalClosureRows_transportedFlatBand act hSkew hB hρ hχ hψm
    hψ01 ε M t x
  obtain ⟨G, hG⟩ := exists_cylindricalClosureRows_transportedFlatBand act hSkew hB hρ hχ hψm
    hψ01 ε N t x
  exact ⟨F, G, hF, hG, fun u v =>
    hW.integral_mul_inner_transportedFlatBand act hSkew hB ρ χ ψ ε M N t x F G u v hF hG⟩

open Classical in
/-- The actual same-noise rows obey the covariance cutoff bound for all test vectors,
including exact cancellation for disjoint bands. -/
theorem IsCylindricalWiener.exists_transportedFlatBand_covariance_bound
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ} {ψ : (Fin 2 → ℝ) → ℝ} {ε M N t : ℝ},
      ρ ∈ mollifierClass → χ ∈ dyadicCutoffClass →
      Continuous ψ → (∀ z, ψ z ∈ Icc (0 : ℝ) 1) → (∀ z, ‖z‖ < c → ψ z = 1) →
      1 ≤ M → 1 ≤ N → 0 ≤ t → t ≤ 1 → ∀ x : Torus2,
      ∃ F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
        (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) i 0 t) ∧
        (∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε N t x) i 0 t) ∧
        ∀ u v : Y, |(∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
          inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) -
          flatBandSigmaSq ρ χ ε M N t x * inner ℝ u v| ≤
          (if FlatBandOverlap M N then C / N ^ 10 else 0) * |inner ℝ u v| := by
  obtain ⟨C, hC, hBound⟩ :=
    hW.exists_abs_transportedFlatBand_covariance_sub_sigmaSq_le act hSkew hB hc
  refine ⟨C, hC, ?_⟩
  intro ρ χ ψ ε M N t hρ hχ hψ hψ01 hψp hM hN ht₀ ht₁ x
  obtain ⟨F, hF⟩ := exists_cylindricalClosureRows_transportedFlatBand act hSkew hB hρ hχ
    hψ.measurable hψ01 ε M t x
  obtain ⟨G, hG⟩ := exists_cylindricalClosureRows_transportedFlatBand act hSkew hB hρ hχ
    hψ.measurable hψ01 ε N t x
  exact ⟨F, G, hF, hG, fun u v => hBound hρ hχ hψ hψ01 hψp hM hN ht₀ ht₁ x F G u v hF hG⟩

end YangMillsGlobal

end
