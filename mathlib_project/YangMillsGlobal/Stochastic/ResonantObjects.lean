/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariance
public import YangMillsGlobal.Stochastic.CylindricalTimeLocalization

import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Quadratic covariance of cylindrical Wiener integrals

The scalar Gaussian fourth moment determines the mixed fourth moment
by polarization. Subtracting the product expectations leaves the two
cross-pairings.
-/

public section

open ENNReal MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

private def polarizationSign (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -1

private def polarizationCoefficients (u : Fin 2 × Fin 2 × Fin 2) : Fin 4 → ℝ :=
  ![1, polarizationSign u.1, polarizationSign u.2.1, polarizationSign u.2.2]

private noncomputable def polarizationSum {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (v : Fin 4 → E) (u : Fin 2 × Fin 2 × Fin 2) : E :=
  ∑ i, polarizationCoefficients u i • v i

private def polarizationWeight (u : Fin 2 × Fin 2 × Fin 2) : ℝ :=
  polarizationSign u.1 * polarizationSign u.2.1 * polarizationSign u.2.2

private theorem polarization_real_four (v : Fin 4 → ℝ) :
    (∑ u, polarizationWeight u * polarizationSum v u ^ 4) =
      192 * (v 0 * v 1 * (v 2 * v 3)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, polarizationSum,
    polarizationWeight, polarizationCoefficients, polarizationSign, smul_eq_mul]
  ring

private theorem polarization_norm_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 4 → E) :
    (∑ u, polarizationWeight u * ‖polarizationSum v u‖ ^ 4) =
      64 * (inner ℝ (v 0) (v 1) * inner ℝ (v 2) (v 3) +
        inner ℝ (v 0) (v 2) * inner ℝ (v 1) (v 3) +
        inner ℝ (v 0) (v 3) * inner ℝ (v 1) (v 2)) := by
  have hFour (x : E) : ‖x‖ ^ 4 = (inner ℝ x x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, polarizationSum,
    polarizationWeight, polarizationCoefficients, polarizationSign]
  simp only [hFour, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 0) (v 3),
    real_inner_comm (v 1) (v 2), real_inner_comm (v 1) (v 3), real_inner_comm (v 2) (v 3)]
  ring

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem memLp_four_cylindricalIntegration (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) :
    MemLp (hW.cylindricalIntegration f : Ω → ℝ) 4 P :=
  (hW.hasLaw_cylindricalIntegration f).memLp (memLp_id_gaussianReal 4)

private theorem holderTriple_four_four_two : HolderTriple (4 : ℝ≥0∞) 4 2 := by
  constructor
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4 : ℝ)),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

private theorem holderTriple_two_two_one : HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩

private theorem memLp_two_cylindricalPair (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    MemLp (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω) 2 P := by
  let := holderTriple_four_four_two
  exact (memLp_four_cylindricalIntegration hW f).fun_mul (memLp_four_cylindricalIntegration hW g)

private theorem integral_pow_four_cylindricalIntegration (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalClosure Y) :
    (∫ ω, (hW.cylindricalIntegration f ω) ^ 4 ∂P) = 3 * ‖f‖ ^ 4 := by
  have h := hW.integral_norm_even_pow_sub_cylindricalIntegration f 0 2
  rw [sub_zero] at h
  have hZero : (hW.cylindricalIntegration 0 : Ω → ℝ) =ᵐ[P] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 P
  have he : (fun ω => ‖hW.cylindricalIntegration f ω - hW.cylindricalIntegration 0 ω‖ ^ (2 * 2 : ℕ))
      =ᵐ[P] fun ω => (hW.cylindricalIntegration f ω) ^ 4 := by
    filter_upwards [hZero] with ω hω
    rw [hω, Pi.zero_apply, sub_zero, Real.norm_eq_abs, pow_mul, sq_abs]
    ring
  rw [integral_congr_ae he] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

private theorem ae_cylindricalIntegration_polarizationSum (hW : IsCylindricalWiener 𝓕 P W)
    (v : Fin 4 → cylindricalIntervalClosure Y) (u : Fin 2 × Fin 2 × Fin 2) :
    (hW.cylindricalIntegration (polarizationSum v u) : Ω → ℝ) =ᵐ[P]
      fun ω => polarizationSum (fun i => hW.cylindricalIntegration (v i) ω) u := by
  simp only [polarizationSum, map_sum, map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin 4 => polarizationCoefficients u i • hW.cylindricalIntegration (v i)),
    ae_all_iff.2 (fun i : Fin 4 =>
      Lp.coeFn_smul (polarizationCoefficients u i) (hW.cylindricalIntegration (v i)))]
    with ω hs hsmul
  rw [hs]
  exact Finset.sum_congr rfl fun i _ => hsmul i

private theorem integrable_cylindricalFour (hW : IsCylindricalWiener 𝓕 P W)
    (f g a b : cylindricalIntervalClosure Y) :
    Integrable (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω *
      (hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω)) P := by
  let := holderTriple_two_two_one
  exact (memLp_two_cylindricalPair hW f g).integrable_mul (memLp_two_cylindricalPair hW a b)

/-- The exact mixed fourth moment of four integrals against the same
Wiener process is the sum of the three covariance pairings. -/
theorem IsCylindricalWiener.integral_four_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f : Fin 4 → cylindricalIntervalClosure Y) :
    let X i (ω : Ω) := hW.cylindricalIntegration (f i) ω
    (∫ ω, X 0 ω * X 1 ω * (X 2 ω * X 3 ω) ∂P) =
      inner ℝ (f 0) (f 1) * inner ℝ (f 2) (f 3) +
      inner ℝ (f 0) (f 2) * inner ℝ (f 1) (f 3) +
      inner ℝ (f 0) (f 3) * inner ℝ (f 1) (f 2) := by
  intro X
  let U := Fin 2 × Fin 2 × Fin 2
  let Q (u : U) (ω : Ω) := polarizationWeight u * polarizationSum (fun i => X i ω) u ^ 4
  have hInt (u : U) : Integrable (Q u) P := by
    let g := polarizationSum f u
    have hg : Integrable (fun ω => (hW.cylindricalIntegration g ω) ^ 4) P := by
      apply (integrable_cylindricalFour hW g g g g).congr
      exact ae_of_all _ fun ω => by ring
    exact (hg.const_mul (polarizationWeight u)).congr
      ((ae_cylindricalIntegration_polarizationSum hW f u).mono fun _ h =>
        congrArg (fun x : ℝ => polarizationWeight u * x ^ 4) h)
  have hQ (u : U) : (∫ ω, Q u ω ∂P) =
      polarizationWeight u * (3 * ‖polarizationSum f u‖ ^ 4) := by
    calc
      _ = ∫ ω, polarizationWeight u * (hW.cylindricalIntegration (polarizationSum f u) ω) ^ 4 ∂P :=
        integral_congr_ae ((ae_cylindricalIntegration_polarizationSum hW f u).symm.mono fun _ h =>
          congrArg (fun x : ℝ => polarizationWeight u * x ^ 4) h)
      _ = _ := by rw [integral_const_mul, integral_pow_four_cylindricalIntegration]
  have h :
      192 * (∫ ω, X 0 ω * X 1 ω * (X 2 ω * X 3 ω) ∂P) =
        192 * (inner ℝ (f 0) (f 1) * inner ℝ (f 2) (f 3) +
          inner ℝ (f 0) (f 2) * inner ℝ (f 1) (f 3) +
          inner ℝ (f 0) (f 3) * inner ℝ (f 1) (f 2)) := by
    calc
      _ = ∫ ω, ∑ u : U, Q u ω ∂P := by
        rw [← integral_const_mul]
        exact integral_congr_ae
          (ae_of_all _ fun ω => (polarization_real_four (fun i => X i ω)).symm)
      _ = ∑ u : U, ∫ ω, Q u ω ∂P := integral_finsetSum _ (fun u _ => hInt u)
      _ = 3 * ∑ u : U, polarizationWeight u * ‖polarizationSum f u‖ ^ 4 := by
        simp only [hQ, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [polarization_norm_four]; ring
  linarith only [h]

/-- The covariance of two centered products consists of the two cross
pairings of their four deterministic time-space integrands. -/
theorem IsCylindricalWiener.integral_centeredPair_mul_centeredPair_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f : Fin 4 → cylindricalIntervalClosure Y) :
    let X i (ω : Ω) := hW.cylindricalIntegration (f i) ω
    let c i j := inner ℝ (f i) (f j)
    (∫ ω, (X 0 ω * X 1 ω - c 0 1) * (X 2 ω * X 3 ω - c 2 3) ∂P) =
      c 0 2 * c 1 3 + c 0 3 * c 1 2 := by
  intro X c
  let A (ω : Ω) := X 0 ω * X 1 ω
  let B (ω : Ω) := X 2 ω * X 3 ω
  let a := c 0 1
  let b := c 2 3
  have hA : Integrable A P := (memLp_two_cylindricalPair hW (f 0) (f 1)).integrable (by norm_num)
  have hB : Integrable B P := (memLp_two_cylindricalPair hW (f 2) (f 3)).integrable (by norm_num)
  have hAB : Integrable (fun ω => A ω * B ω) P := integrable_cylindricalFour hW _ _ _ _
  have h₁ : Integrable (fun ω => A ω * B ω - a * B ω) P := hAB.sub (hB.const_mul a)
  have he : (fun ω => (A ω - a) * (B ω - b)) =
      fun ω => A ω * B ω - a * B ω - b * A ω + a * b := by
    funext ω
    ring
  change (∫ ω, (A ω - a) * (B ω - b) ∂P) = _
  have hIntegral : (∫ ω, A ω * B ω - a * B ω - b * A ω + a * b ∂P) =
      (∫ ω, A ω * B ω ∂P) - (∫ ω, a * B ω ∂P) - (∫ ω, b * A ω ∂P) +
        ∫ _ : Ω, a * b ∂P := by
    calc
      _ = (∫ ω, A ω * B ω - a * B ω - b * A ω ∂P) + ∫ _ : Ω, a * b ∂P :=
        integral_add (h₁.sub (hA.const_mul b)) (integrable_const _)
      _ = ((∫ ω, A ω * B ω - a * B ω ∂P) - ∫ ω, b * A ω ∂P) + ∫ _ : Ω, a * b ∂P :=
        congrArg (fun z : ℝ => z + ∫ _ : Ω, a * b ∂P) (integral_sub h₁ (hA.const_mul b))
      _ = _ := congrArg (fun z : ℝ => z - (∫ ω, b * A ω ∂P) + ∫ _ : Ω, a * b ∂P)
        (integral_sub hAB (hB.const_mul a))
  have hMeanA : (∫ ω, A ω ∂P) = a := hW.integral_mul_cylindricalIntegration (f 0) (f 1)
  have hMeanB : (∫ ω, B ω ∂P) = b := hW.integral_mul_cylindricalIntegration (f 2) (f 3)
  have hMeanAB : (∫ ω, A ω * B ω ∂P) = a * b + c 0 2 * c 1 3 + c 0 3 * c 1 2 :=
    hW.integral_four_cylindricalIntegration f
  rw [he, hIntegral, integral_const_mul, integral_const_mul, hMeanA, hMeanB, hMeanAB,
    integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Cauchy--Schwarz bounds the quadratic covariance by twice the
product of the four deterministic time-space norms. -/
theorem IsCylindricalWiener.abs_integral_centeredPair_mul_centeredPair_le
    (hW : IsCylindricalWiener 𝓕 P W) (f : Fin 4 → cylindricalIntervalClosure Y) :
    let X i (ω : Ω) := hW.cylindricalIntegration (f i) ω
    let c i j := inner ℝ (f i) (f j)
    |∫ ω, (X 0 ω * X 1 ω - c 0 1) * (X 2 ω * X 3 ω - c 2 3) ∂P| ≤
      2 * (‖f 0‖ * ‖f 1‖ * (‖f 2‖ * ‖f 3‖)) := by
  intro X c
  rw [hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration f]
  have h (i j : Fin 4) : |c i j| ≤ ‖f i‖ * ‖f j‖ := abs_real_inner_le_norm _ _
  calc
    _ ≤ |c 0 2 * c 1 3| + |c 0 3 * c 1 2| := abs_add_le _ _
    _ ≤ (‖f 0‖ * ‖f 2‖) * (‖f 1‖ * ‖f 3‖) + (‖f 0‖ * ‖f 3‖) * (‖f 1‖ * ‖f 2‖) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (h 0 2) (h 1 3) (abs_nonneg _) (by positivity))
        (mul_le_mul (h 0 3) (h 1 2) (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- For four smooth kernel integrals on possibly different deterministic
slabs, the centered products have the two-cross-pairing covariance.
Each pairing integrates the actual adjoint-tested rows, with each
source-time indicator kept in the integrand. -/
theorem IsCylindricalWiener.integral_centeredPair_mul_centeredPair_noisePathIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (K : Fin 4 → ℝ → Torus2 → Y →L[ℝ] Y) (v : Fin 4 → Y)
    (r t : Fin 4 → ℝ≥0) (hrt : ∀ i, r i ≤ t i)
    (U : Fin 4 → Set ℝ) (hU : ∀ i, IsOpen (U i))
    (hS : ∀ i, Icc (r i : ℝ) (t i : ℝ) ⊆ U i)
    (hK : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => K i z.1 (torusProj z.2))
      (U i ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    let X (i : Fin 4) (ω : Ω) := inner ℝ (v i) (noisePathIntegral (W ω) (K i) (r i) (t i))
    let A (i : Fin 4) := (Prod.fst ⁻¹' Ioc (r i : ℝ) (t i : ℝ)).indicator
      (fun z : ℝ × Torus2 => (K i z.1 z.2).adjoint (v i))
    let C (i j : Fin 4) := ∫ z, inner ℝ (A i z) (A j z)
    (∀ i j, (∫ ω, X i ω * X j ω ∂P) = C i j) ∧
    (∫ ω, (X 0 ω * X 1 ω - C 0 1) * (X 2 ω * X 3 ω - C 2 3) ∂P) =
      C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  intro X A C
  choose F hF hPath using fun i =>
    hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral (hU i) (hrt i) (hS i) (hK i)
  let f (i : Fin 4) := cylindricalVectorTest (F i) (innerSL ℝ (v i))
  let Z (i : Fin 4) (ω : Ω) := hW.cylindricalIntegration (f i) ω
  have hTest (i : Fin 4) : X i =ᵐ[P] Z i := by
    have h : X i =ᵐ[P] fun ω => (innerSL ℝ (v i)) (hW.cylindricalVectorIntegral (F i) ω) :=
      (hPath i).mono (fun _ h => congrArg (innerSL ℝ (v i)) h)
    exact h.trans (hW.ae_apply_cylindricalVectorIntegral (F i) (innerSL ℝ (v i)))
  have hRow (i : Fin 4) :
      (f i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] A i :=
    ae_cylindricalVectorTest_eq_adjoint (K i) (r i) (t i) (F i) (v i) (hF i)
  have hC (i j : Fin 4) : inner ℝ (f i) (f j) = C i j := by
    change inner ℝ (f i : Lp Y 2 (volume : Measure (ℝ × Torus2)))
      (f j : Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRow i, hRow j] with z hi hj
    rw [hi, hj]
  refine ⟨fun i j => ?_, ?_⟩
  · exact (integral_congr_ae ((hTest i).mul (hTest j))).trans
      ((hW.integral_mul_cylindricalIntegration (f i) (f j)).trans (hC i j))
  · have hEq :
        (fun ω => (X 0 ω * X 1 ω - C 0 1) * (X 2 ω * X 3 ω - C 2 3)) =ᵐ[P]
          fun ω => (Z 0 ω * Z 1 ω - C 0 1) * (Z 2 ω * Z 3 ω - C 2 3) := by
      filter_upwards [ae_all_iff.2 hTest] with ω hω
      simp only [hω]
    rw [integral_congr_ae hEq, ← hC 0 1, ← hC 2 3, ← hC 0 2, ← hC 1 3, ← hC 0 3, ← hC 1 2]
    exact hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration f

/-- The tested quadratic covariance for actual regulated localized
fundamental solutions on four compact positive-lag windows. The same
statement applies to the scalar and curvature evolution operators. -/
theorem IsCylindricalWiener.integral_centeredPair_mul_centeredPair_lagLocalized
    (hW : IsCylindricalWiener 𝓕 P W)
    {D : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn D T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε : ℝ) (N τ : Fin 4 → ℝ) (x : Fin 4 → Torus2) (v : Fin 4 → Y)
    (r t : Fin 4 → ℝ≥0) (hr : ∀ i, 0 < r i) (hrt : ∀ i, r i ≤ t i)
    (ht : ∀ i, (t i : ℝ) < τ i) (hτ : ∀ i, τ i ≤ T) :
    let J (i : Fin 4) := lagLocalizedCovariantHeatKernel K ρ χ ε (N i) (τ i) (x i)
    let X (i : Fin 4) (ω : Ω) := inner ℝ (v i) (noisePathIntegral (W ω) (J i) (r i) (t i))
    let A (i : Fin 4) := (Prod.fst ⁻¹' Ioc (r i : ℝ) (t i : ℝ)).indicator
      (fun z : ℝ × Torus2 => (J i z.1 z.2).adjoint (v i))
    let C (i j : Fin 4) := ∫ z, inner ℝ (A i z) (A j z)
    (∀ i j, (∫ ω, X i ω * X j ω ∂P) = C i j) ∧
    (∫ ω, (X 0 ω * X 1 ω - C 0 1) * (X 2 ω * X 3 ω - C 2 3) ∂P) =
      C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  intro J X A C
  have hSmooth (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => J i p.1 (torusProj p.2))
      (Ioo 0 (τ i) ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    obtain ⟨ξ, hξ⟩ := torusProj_surjective (x i)
    let g (p : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (p.1, p.2, τ i, ξ)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hR : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
      hρ.1.comp (contDiff_const.mul contDiff_id)
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => τ i - p.1) :=
      contDiff_const.sub contDiff_fst
    have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
        rhoEps ρ ε (τ i - p.1) * χ (N i ^ 2 * (τ i - p.1))) :=
      (hR.comp hs).mul (hχ.comp (contDiff_const.mul hs))
    have hraw : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2) (τ i) (x i))
        (Ioo 0 (τ i) ×ˢ (univ : Set (Fin 2 → ℝ))) := by
      simpa only [g, hξ, Function.comp_def] using
        hK.1.comp (s := Ioo 0 (τ i) ×ˢ univ) hg.contDiffOn
          (fun _ hp => ⟨hp.1.1, hp.1.2, hτ i⟩)
    exact hcoeff.contDiffOn.smul hraw
  exact hW.integral_centeredPair_mul_centeredPair_noisePathIntegral J v r t hrt
    (fun i => Ioo 0 (τ i)) (fun _ => isOpen_Ioo)
    (fun i _ hs => ⟨(NNReal.coe_pos.2 (hr i)).trans_le hs.1, hs.2.trans_lt (ht i)⟩) hSmooth

end YangMillsGlobal
