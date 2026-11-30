/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Vector covariance of deterministic cylindrical kernel integrals

The scalar integrals of the matrix rows assemble in the standard
orthonormal basis used by the frozen pathwise pairing. Testing the
output by a continuous linear functional gives the scalar integral of
the corresponding linear combination of rows. This gives the Gaussian
law and the time-space second moment used in L10795–10811.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- Assemble the vector integral from the scalar integrals of its matrix
rows, using the standard orthonormal basis. -/
@[expose] noncomputable def IsCylindricalWiener.cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (ω : Ω) : Y :=
  ∑ j, hW.cylindricalIntegration (F j) ω • stdOrthonormalBasis ℝ Y j

/-- The deterministic scalar test obtained by applying a linear functional
to the output of the vector integral. -/
@[expose] noncomputable def cylindricalVectorTest
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (L : Y →L[ℝ] ℝ) :
    cylindricalIntervalClosure Y :=
  ∑ j, L (stdOrthonormalBasis ℝ Y j) • F j

/-- The chosen row representatives assemble to a strongly measurable vector. -/
theorem IsCylindricalWiener.stronglyMeasurable_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    StronglyMeasurable (hW.cylindricalVectorIntegral F) := by
  unfold IsCylindricalWiener.cylindricalVectorIntegral
  convert Finset.stronglyMeasurable_sum Finset.univ
    (fun i _ => (Lp.stronglyMeasurable (hW.cylindricalIntegration (F i))).smul_const
      (stdOrthonormalBasis ℝ Y i)) using 1
  funext ω
  rw [Finset.sum_apply]

/-- The vector integral is square-integrable. -/
theorem IsCylindricalWiener.memLp_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    MemLp (hW.cylindricalVectorIntegral F) 2 P := by
  unfold IsCylindricalWiener.cylindricalVectorIntegral
  have hi (i : Fin (Module.finrank ℝ Y)) :
      MemLp (fun ω => hW.cylindricalIntegration (F i) ω • stdOrthonormalBasis ℝ Y i) 2 P := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ Y i)
    exact L.comp_memLp (hW.cylindricalIntegration (F i))
  convert memLp_finsetSum' Finset.univ (fun i _ => hi i) using 1
  funext ω
  rw [Finset.sum_apply]

/-- Each output coordinate is its defining scalar integral pointwise. -/
theorem IsCylindricalWiener.inner_basis_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (j : Fin (Module.finrank ℝ Y)) (ω : Ω) :
    inner ℝ (stdOrthonormalBasis ℝ Y j) (hW.cylindricalVectorIntegral F ω) =
      hW.cylindricalIntegration (F j) ω := by
  simp only [IsCylindricalWiener.cylindricalVectorIntegral, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ Y).orthonormal]
  simp

/-- A scalar test of the vector output commutes with integration after
forming the same linear combination of deterministic rows. -/
theorem IsCylindricalWiener.ae_apply_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (L : Y →L[ℝ] ℝ) :
    (fun ω => L (hW.cylindricalVectorIntegral F ω)) =ᵐ[P]
      (hW.cylindricalIntegration (cylindricalVectorTest F L) : Ω → ℝ) := by
  let a (j : Fin (Module.finrank ℝ Y)) := L (stdOrthonormalBasis ℝ Y j)
  let I := hW.cylindricalIntegration
  change _ =ᵐ[P] (I (∑ j, a j • F j) : Ω → ℝ)
  rw [map_sum]
  simp only [map_smul]
  have hs (j : Fin (Module.finrank ℝ Y)) := Lp.coeFn_smul (a j) (I (F j))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => a j • I (F j)), ae_all_iff.2 hs]
    with ω hsum hsmul
  rw [hsum]
  simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using (hsmul j).symm

/-- Every continuous scalar test is centered Gaussian, with variance the
squared time-space norm of its deterministic test. -/
theorem IsCylindricalWiener.hasLaw_apply_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (L : Y →L[ℝ] ℝ) :
    HasLaw (fun ω => L (hW.cylindricalVectorIntegral F ω))
      (gaussianReal 0 (Real.toNNReal (‖cylindricalVectorTest F L‖ ^ 2))) P :=
  (hW.hasLaw_cylindricalIntegration (cylindricalVectorTest F L)).congr
    (hW.ae_apply_cylindricalVectorIntegral F L)

/-- The assembled vector output has a Gaussian law. -/
theorem IsCylindricalWiener.hasGaussianLaw_cylindricalVectorIntegral
    [MeasurableSpace Y] [BorelSpace Y]
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    HasGaussianLaw (hW.cylindricalVectorIntegral F) P := by
  have hm := (hW.stronglyMeasurable_cylindricalVectorIntegral F).measurable
  refine ⟨hm.aemeasurable, isGaussian_of_map_eq_gaussianReal (fun L => ?_)⟩
  refine ⟨0, Real.toNNReal (‖cylindricalVectorTest F L‖ ^ 2), ?_⟩
  rw [Measure.map_map L.continuous.measurable hm]
  exact (hW.hasLaw_apply_cylindricalVectorIntegral F L).map_eq

/-- All scalar tests of the vector integral have mean zero. -/
theorem IsCylindricalWiener.integral_apply_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (L : Y →L[ℝ] ℝ) : (∫ ω, L (hW.cylindricalVectorIntegral F ω) ∂P) = 0 :=
  (hW.hasLaw_apply_cylindricalVectorIntegral F L).integral_eq.trans integral_id_gaussianReal

/-- The tested covariance is the inner product of the two deterministic
tests in time-space `L²`. Both real tests are centered. -/
theorem IsCylindricalWiener.integral_mul_apply_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (L M : Y →L[ℝ] ℝ) :
    (∫ ω, L (hW.cylindricalVectorIntegral F ω) * M (hW.cylindricalVectorIntegral G ω) ∂P) =
      ⟪cylindricalVectorTest F L, cylindricalVectorTest G M⟫_ℝ := by
  calc
    _ = ∫ ω, hW.cylindricalIntegration (cylindricalVectorTest F L) ω *
        hW.cylindricalIntegration (cylindricalVectorTest G M) ω ∂P :=
      integral_congr_ae
        ((hW.ae_apply_cylindricalVectorIntegral F L).mul
          (hW.ae_apply_cylindricalVectorIntegral G M))
    _ = _ := hW.integral_mul_cylindricalIntegration _ _

/-- The vector second moment is the sum of the squared time-space norms of
its deterministic rows. -/
theorem IsCylindricalWiener.integral_sq_norm_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    (∫ ω, ‖hW.cylindricalVectorIntegral F ω‖ ^ 2 ∂P) = ∑ j, ‖F j‖ ^ 2 := by
  let I := hW.cylindricalIntegration
  have hs (ω : Ω) : ‖hW.cylindricalVectorIntegral F ω‖ ^ 2 = ∑ j, (I (F j) ω) ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ Y).sum_sq_inner_right]
    simp only [hW.inner_basis_cylindricalVectorIntegral, I]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun j _ => (Lp.memLp (I (F j))).integrable_sq)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [pow_two, real_inner_self_eq_norm_sq] using
    hW.integral_mul_cylindricalIntegration (F j) (F j)

/-- The actual frozen matrix row represents the adjoint kernel applied
to the corresponding output basis element. -/
theorem cylindricalKernelRow_eq_adjoint
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (j : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2) :
    cylindricalKernelRow K j z = (K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j) := by
  let b := stdOrthonormalBasis ℝ Y
  calc
    _ = ∑ i, inner ℝ (b i) ((K z.1 z.2).adjoint (b j)) • b i := by
      unfold cylindricalKernelRow
      apply Finset.sum_congr rfl
      intro i _
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (K z.1 z.2 (b i)) (b j)]
    _ = _ := b.sum_repr' _

/-- Testing a vector kernel with a fixed output vector gives the adjoint
kernel applied to that vector, restricted to the common time slab. -/
theorem ae_cylindricalVectorTest_eq_adjoint
    (K : ℝ → Torus2 → Y →L[ℝ] Y) (r t : ℝ)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (v : Y)
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j r t) :
    (cylindricalVectorTest F (innerSL ℝ v) : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc r t).indicator (fun z => (K z.1 z.2).adjoint v) := by
  let b := stdOrthonormalBasis ℝ Y
  let c (i : Fin (Module.finrank ℝ Y)) := inner ℝ v (b i)
  let μ : Measure (ℝ × Torus2) := volume
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hsum : (cylindricalVectorTest F (innerSL ℝ v) : Lp Y 2 μ) =
      ∑ i, c i • (F i : Lp Y 2 μ) := by
    change (cylindricalIntervalClosure Y).subtype (∑ i, c i • F i) = _
    rw [map_sum]
    simp only [map_smul, Submodule.subtype_apply]
  rw [hsum]
  have hsmul (i : Fin (Module.finrank ℝ Y)) := Lp.coeFn_smul (c i) (F i : Lp Y 2 μ)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • (F i : Lp Y 2 μ)),
    ae_all_iff.2 hsmul, ae_all_iff.2 hF] with z hz hs hr
  rw [hz]
  by_cases hzD : z ∈ D
  · rw [indicator_of_mem hzD]
    calc
      _ = ∑ i, c i • (K z.1 z.2).adjoint (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hs i, Pi.smul_apply, hr i, cylindricalKernelRowOn, indicator_of_mem hzD,
          cylindricalKernelRow_eq_adjoint]
      _ = _ := by
        simp_rw [← map_smul]
        rw [← map_sum]
        apply congrArg (K z.1 z.2).adjoint
        simpa only [c, real_inner_comm v] using b.sum_repr' v
  · rw [indicator_of_notMem hzD]
    apply Finset.sum_eq_zero
    intro i _
    rw [hs i, Pi.smul_apply, hr i, cylindricalKernelRowOn, indicator_of_notMem hzD, smul_zero]

/-- The tested covariance of two kernels on the same slab is the integral
of their adjoint tests against actual time-space volume. -/
theorem IsCylindricalWiener.integral_mul_inner_kernelVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (K J : ℝ → Torus2 → Y →L[ℝ] Y) (r t : ℝ)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) (u v : Y)
    (hF : ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K i r t)
    (hG : ∀ i, (G i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J i r t) :
    (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
      inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc r t, inner ℝ ((K z.1 z.2).adjoint u) ((J z.1 z.2).adjoint v) := by
  let A := cylindricalVectorTest F (innerSL ℝ u)
  let B := cylindricalVectorTest G (innerSL ℝ v)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hc := hW.integral_mul_apply_cylindricalVectorIntegral F G (innerSL ℝ u) (innerSL ℝ v)
  change (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω) *
      inner ℝ v (hW.cylindricalVectorIntegral G ω) ∂P) = inner ℝ A B at hc
  rw [hc]
  change inner ℝ (A : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (B : Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [ae_cylindricalVectorTest_eq_adjoint K r t F u hF,
    ae_cylindricalVectorTest_eq_adjoint J r t G v hG] with z hz hw
  rw [hz, hw]
  by_cases hzD : z ∈ D
  · rw [indicator_of_mem hzD, indicator_of_mem hzD, indicator_of_mem hzD]
  · rw [indicator_of_notMem hzD, indicator_of_notMem hzD, indicator_of_notMem hzD, inner_zero_left]

/-- The expected squared norm is the time-space integral of the sum of
squared adjoint row norms on the slab. -/
theorem IsCylindricalWiener.integral_sq_norm_kernelVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) (K : ℝ → Torus2 → Y →L[ℝ] Y) (r t : ℝ)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K i r t) :
    (∫ ω, ‖hW.cylindricalVectorIntegral F ω‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc r t, ∑ j, ‖(K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ^ 2 := by
  let μ : Measure (ℝ × Torus2) := volume
  let G (i : Fin (Module.finrank ℝ Y)) : Lp Y 2 μ := F i
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc r t
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hnorm (i : Fin (Module.finrank ℝ Y)) : ‖F i‖ ^ 2 = ∫ z, ‖G i z‖ ^ 2 ∂μ := by
    change ‖G i‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hi (i : Fin (Module.finrank ℝ Y)) : Integrable (fun z => ‖G i z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (G i))).1 (Lp.memLp (G i))
  rw [hW.integral_sq_norm_cylindricalVectorIntegral]
  simp_rw [hnorm]
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_indicator hD]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hF] with z hz
  by_cases hzD : z ∈ D
  · rw [indicator_of_mem hzD]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(F i : Lp Y 2 μ) z‖ ^ 2 = _
    rw [hz i, cylindricalKernelRowOn, indicator_of_mem hzD, cylindricalKernelRow_eq_adjoint]
  · rw [indicator_of_notMem hzD]
    apply Finset.sum_eq_zero
    intro i _
    change ‖(F i : Lp Y 2 μ) z‖ ^ 2 = 0
    rw [hz i, cylindricalKernelRowOn, indicator_of_notMem hzD, norm_zero]
    norm_num

/-- On a smooth compact slab the full frozen path integral agrees almost
everywhere with the vector integral assembled from its actual kernel rows. -/
theorem IsCylindricalWiener.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y}
    {U : Set ℝ} {r t : ℝ≥0} (hU : IsOpen U) (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ∃ F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y,
      (∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j r t) ∧
      (fun ω => noisePathIntegral (W ω) K r t) =ᵐ[P] hW.cylindricalVectorIntegral F := by
  choose F hF hpath using
    (fun j => hW.exists_ae_inner_noisePathIntegral_eq_cylindricalIntegration K hU hrt hS hK j)
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_all_iff.2 hpath] with ω hω
  let b := stdOrthonormalBasis ℝ Y
  calc
    noisePathIntegral (W ω) K r t =
      ∑ j, inner ℝ (b j) (noisePathIntegral (W ω) K r t) • b j := (b.sum_repr' _).symm
    _ = hW.cylindricalVectorIntegral F ω := by
      unfold IsCylindricalWiener.cylindricalVectorIntegral
      exact Finset.sum_congr rfl fun j _ => congrArg (fun a : ℝ => a • b j) (hω j)

/-- The frozen path integral on a smooth compact slab has the exact
second moment of the deterministic kernel. -/
theorem IsCylindricalWiener.integral_sq_norm_noisePathIntegral
    (hW : IsCylindricalWiener 𝓕 P W) {K : ℝ → Torus2 → Y →L[ℝ] Y}
    {U : Set ℝ} {r t : ℝ≥0} (hU : IsOpen U) (hrt : r ≤ t) (hS : Icc (r : ℝ) (t : ℝ) ⊆ U)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    (∫ ω, ‖noisePathIntegral (W ω) K r t‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ),
        ∑ j, ‖(K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ^ 2 := by
  obtain ⟨F, hF, h⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral hU hrt hS hK
  exact (integral_congr_ae (h.fun_comp (fun y => ‖y‖ ^ 2))).trans
    (hW.integral_sq_norm_kernelVectorIntegral K r t F hF)

section SlabWindow

variable {K : ℝ → Torus2 → Y →L[ℝ] Y} {a : ℝ} {T : ℝ≥0}
  (hW : IsCylindricalWiener 𝓕 P W) (ha : 0 ≤ a) (haT : a < (T : ℝ))
  (hSmooth : KernelSmoothOnTailsFrom K a T)
  (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j a T) 2 volume)

/-- The vector integral of the square-integrable rows on `(a,T]`. -/
@[expose] noncomputable def IsCylindricalWiener.cylindricalKernelVectorIntegralFrom : Ω → Y :=
  hW.cylindricalVectorIntegral (fun j => cylindricalKernelInputFrom ha haT hSmooth (hF j))

/-- The vector integral on `(a,T]` has the time-space second moment on `(a,T]`. -/
theorem IsCylindricalWiener.integral_sq_norm_cylindricalKernelVectorIntegralFrom :
    (∫ ω, ‖hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ),
        ∑ j, ‖(K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ^ 2 :=
  hW.integral_sq_norm_kernelVectorIntegral K a T
    (fun j => cylindricalKernelInputFrom ha haT hSmooth (hF j))
    (fun j => (hF j).coeFn_toLp)

/-- Exact second moment of the linear readout `⟪v, ·⟫` of the vector
integral on `(a,T]`. -/
theorem IsCylindricalWiener.integral_sq_inner_cylindricalKernelVectorIntegralFrom (v : Y) :
    (∫ ω, inner ℝ v (hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω) ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ), ‖(K z.1 z.2).adjoint v‖ ^ 2 := by
  have h : (∫ ω, inner ℝ v (hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω) *
      inner ℝ v (hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω) ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ),
        inner ℝ ((K z.1 z.2).adjoint v) ((K z.1 z.2).adjoint v) :=
    hW.integral_mul_inner_kernelVectorIntegral K K a T
      (fun j => cylindricalKernelInputFrom ha haT hSmooth (hF j))
      (fun j => cylindricalKernelInputFrom ha haT hSmooth (hF j)) v v
      (fun j => (hF j).coeFn_toLp) (fun j => (hF j).coeFn_toLp)
  simpa only [pow_two, real_inner_self_eq_norm_sq] using h

/-- Internal conditional identification: an almost-sure full pathwise right
limit at `a` agrees with the vector integral on `(a,T]`. -/
theorem IsCylindricalWiener.ae_eq_vectorIntegralFrom_of_pathwise_tendsto {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T)
      (𝓝[>] a) (𝓝 (L ω))) :
    L =ᵐ[P] hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF := by
  let b := stdOrthonormalBasis ℝ Y
  have hcoord (j : Fin (Module.finrank ℝ Y)) :
      (fun ω => inner ℝ (b j) (L ω)) =ᵐ[P]
        (hW.cylindricalIntegration (cylindricalKernelInputFrom ha haT hSmooth (hF j)) :
          Ω → ℝ) := by
    apply hW.ae_eq_inputFrom_of_pathwise_tendsto ha haT hSmooth (hF j)
    filter_upwards [hL] with ω hω
    exact ((innerSL ℝ (b j)).continuous.tendsto (L ω)).comp hω
  filter_upwards [ae_all_iff.2 hcoord] with ω hω
  calc
    L ω = ∑ j, inner ℝ (b j) (L ω) • b j := (b.sum_repr' _).symm
    _ = hW.cylindricalKernelVectorIntegralFrom ha haT hSmooth hF ω := by
      unfold IsCylindricalWiener.cylindricalKernelVectorIntegralFrom
        IsCylindricalWiener.cylindricalVectorIntegral
      exact Finset.sum_congr rfl fun j _ => congrArg (fun c : ℝ => c • b j) (hω j)

include hW ha haT hSmooth hF in
/-- Internal conditional: if the pathwise right limit at `a` exists almost
surely, its linear readout has the exact second moment on `(a,T]`. -/
theorem IsCylindricalWiener.integral_sq_inner_of_pathwise_tendsto_from {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T)
      (𝓝[>] a) (𝓝 (L ω))) (v : Y) :
    (∫ ω, inner ℝ v (L ω) ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc a (T : ℝ), ‖(K z.1 z.2).adjoint v‖ ^ 2 := by
  rw [← hW.integral_sq_inner_cylindricalKernelVectorIntegralFrom ha haT hSmooth hF v]
  exact integral_congr_ae
    ((hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto ha haT hSmooth hF hL).fun_comp
      (fun y => inner ℝ v y ^ 2))

end SlabWindow

section InitialWindow

variable {K : ℝ → Torus2 → Y →L[ℝ] Y} {T : ℝ≥0}
  (hW : IsCylindricalWiener 𝓕 P W) (hT : 0 < T) (hSmooth : KernelSmoothOnPositiveTails K T)
  (hF : ∀ j : Fin (Module.finrank ℝ Y), MemLp (cylindricalKernelRowOn K j 0 T) 2 volume)

/-- The vector integral of the square-integrable initial-window rows. -/
@[expose] noncomputable def IsCylindricalWiener.cylindricalKernelInitialVectorIntegral : Ω → Y :=
  hW.cylindricalVectorIntegral (fun j => cylindricalKernelInitialInput hT hSmooth (hF j))

/-- The initial-window vector integral has the time-space second moment
on `(0,T]`. -/
theorem IsCylindricalWiener.integral_sq_norm_cylindricalKernelInitialVectorIntegral :
    (∫ ω, ‖hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF ω‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ),
        ∑ j, ‖(K z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ^ 2 :=
  hW.integral_sq_norm_kernelVectorIntegral K 0 T
    (fun j => cylindricalKernelInitialInput hT hSmooth (hF j))
    (fun j => (hF j).coeFn_toLp)

/-- If the full frozen pathwise right limit exists almost everywhere, it
agrees with the vector integral of the initial-window rows. -/
theorem IsCylindricalWiener.ae_eq_initialVector_of_pathwise_tendsto {L : Ω → Y}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) K r T)
      (𝓝[>] (0 : ℝ)) (𝓝 (L ω))) :
    L =ᵐ[P] hW.cylindricalKernelInitialVectorIntegral hT hSmooth hF :=
  hW.ae_eq_vectorIntegralFrom_of_pathwise_tendsto (a := 0) le_rfl
    (NNReal.coe_pos.mpr hT) hSmooth hF hL

end InitialWindow

end YangMillsGlobal
