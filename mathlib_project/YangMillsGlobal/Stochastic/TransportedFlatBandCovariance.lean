/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.LocalizedRayTransport
public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import YangMillsGlobal.Heat.TransportInverse
import Mathlib.Tactic.Ring

/-! # Covariance of the transported flat heat rows

The two bands in the parametrix term of L11128–11130 use the same cylindrical
Wiener process and the same transport from each noise source to the target.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace YangMillsGlobal

variable {𝔤 Y : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Ray displacement from a lift of the source point to the centred lift of the target. -/
@[expose] noncomputable def flatBandRayDisplacement (y x : Torus2) : Fin 2 → ℝ :=
  let y₀ := centredCellLift 0 y
  centredCellLift y₀ x - y₀

/-- Transport starting at the actual noise source time and spatial point. -/
@[expose] noncomputable def flatBandRayTransport
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) : Y →L[ℝ] Y :=
  if hs : 0 ≤ s then
    transportAlongRay act hSkew (hB.mono (prod_mono (Icc_subset_Icc_left hs) Subset.rfl))
      (centredCellLift 0 y) (t - s) (flatBandRayDisplacement y x) 1
  else ContinuousLinearMap.id ℝ Y

/-- The adjoint of the flat-band ray transport preserves the fiber inner product. -/
theorem inner_flatBandRayTransport_adjoint
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) (u v : Y) :
    let Q := flatBandRayTransport act hSkew hB s y t x
    inner ℝ (Q.adjoint u) (Q.adjoint v) = inner ℝ u v := by
  have hId : inner ℝ ((ContinuousLinearMap.id ℝ Y).adjoint u)
      ((ContinuousLinearMap.id ℝ Y).adjoint v) = inner ℝ u v := by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply]
  dsimp only
  unfold flatBandRayTransport
  split
  next hs =>
    let hBs := hB.mono (prod_mono (Icc_subset_Icc_left hs) Subset.rfl)
    let Q := transportAlongRay act hSkew hBs (centredCellLift 0 y) (t - s)
      (flatBandRayDisplacement y x) 1
    change inner ℝ (Q.adjoint u) (Q.adjoint v) = inner ℝ u v
    by_cases hLag : t - s ∈ Icc 0 (T - s)
    · have hQ := (transportAlongRay_adjoint_inverse act hSkew hBs (centredCellLift 0 y)
        (flatBandRayDisplacement y x) hLag (r := 1) ⟨zero_le_one, le_rfl⟩).2
      have hv : Q (Q.adjoint v) = v :=
        congrArg (fun L : Y →L[ℝ] Y => L v) hQ
      rw [ContinuousLinearMap.adjoint_inner_left, hv]
    · simpa only [Q, transportAlongRay, dite_eq_right hLag] using hId
  next => exact hId

/-- Applying the adjoint of a real scalar multiple acts by that same scalar. -/
theorem adjoint_real_smul_apply (c : ℝ) (A : Y →L[ℝ] Y) (u : Y) :
    (c • A).adjoint u = c • A.adjoint u := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
    real_inner_smul_right, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- The flat heat parametrix row with the same lag factors as the covariant row. -/
@[expose] noncomputable def transportedFlatBandKernel
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ρ χ : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (ε M t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  lagLocalizedCovariantHeatKernel
    (fun r z b a => (ψ (flatBandRayDisplacement z a) * torusHeatKernel (b - r) (a - z)) •
      flatBandRayTransport act hSkew hB r z b a)
    ρ χ ε M t x s y

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- The tested covariance in L11128–11130, for the two row representatives on the
same time slab. The transport adjoints cancel in the inner product on the noise fiber. -/
theorem IsCylindricalWiener.integral_mul_inner_transportedFlatBand
    (hW : IsCylindricalWiener 𝓕 P W)
    (act : 𝔤 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ρ χ : ℝ → ℝ) (ψ : (Fin 2 → ℝ) → ℝ)
    (ε M N t : ℝ) (x : Torus2)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (u v : Y)
    (hF : ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε M t x) i 0 t)
    (hG : ∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (transportedFlatBandKernel act hSkew hB ρ χ ψ ε N t x) i 0 t) :
    (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
      inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) =
      (∫ z in Prod.fst ⁻¹' Ioc 0 t,
        rhoEps ρ ε (t - z.1) ^ 2 * χ (M ^ 2 * (t - z.1)) * χ (N ^ 2 * (t - z.1)) *
          ψ (flatBandRayDisplacement z.2 x) ^ 2 * torusHeatKernel (t - z.1) (x - z.2) ^ 2) *
        inner ℝ u v := by
  rw [hW.integral_mul_inner_kernelVectorIntegral _ _ 0 t F G u v hF hG, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [transportedFlatBandKernel, lagLocalizedCovariantHeatKernel, smul_smul,
    adjoint_real_smul_apply, real_inner_smul_left, real_inner_smul_right,
    inner_flatBandRayTransport_adjoint]
  ring

end YangMillsGlobal

end
