/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalThirdChaosBounds
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm

import YangMillsGlobal.Stochastic.CutoffDerivativeWick
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Covariance of the integrated cubic Wick bands -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace NNReal TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section Product

variable {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {τ : Measure D} [SFinite τ]

private theorem memLp_left_cross {F : A × D → ℝ} (hF : MemLp F 2 (μ.prod τ)) :
    MemLp (fun p : (A × B) × D => F (p.1.1, p.2)) 2 ((μ.prod ν).prod τ) := by
  have h₁ := measurePreserving_prodAssoc μ ν τ
  have h₂ := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := τ))
  let e : (A × D) × B ≃ᵐ A × D × B := MeasurableEquiv.prodAssoc
  have h₃ := MeasurePreserving.symm e (measurePreserving_prodAssoc μ τ ν)
  exact (hF.comp_fst ν).comp_measurePreserving (h₃.comp (h₂.comp h₁))

private theorem memLp_right_cross {F : B × D → ℝ} (hF : MemLp F 2 (ν.prod τ)) :
    MemLp (fun p : (A × B) × D => F (p.1.2, p.2)) 2 ((μ.prod ν).prod τ) :=
  (hF.comp_snd μ).comp_measurePreserving (measurePreserving_prodAssoc μ ν τ)

/-- Internal. Fubini for the covariance of two parameter integrals of square-integrable
sections. The parameter measures may differ. -/
theorem cutoffWick_integral_mul_sections {F : A × D → ℝ} {G : B × D → ℝ}
    (hF : MemLp F 2 (μ.prod τ)) (hG : MemLp G 2 (ν.prod τ)) :
    (∫ z, (∫ a, F (a, z) ∂μ) * (∫ b, G (b, z) ∂ν) ∂τ) =
      ∫ p : A × B, ∫ z, F (p.1, z) * G (p.2, z) ∂τ ∂μ.prod ν := by
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hInt : Integrable (fun p : (A × B) × D => F (p.1.1, p.2) * G (p.1.2, p.2))
      ((μ.prod ν).prod τ) := (memLp_left_cross hF).integrable_mul (memLp_right_cross hG)
  calc
    _ = ∫ z, ∫ p : A × B, F (p.1, z) * G (p.2, z) ∂μ.prod ν ∂τ := by
      exact integral_congr_ae (ae_of_all _ fun z =>
        (integral_prod_mul (μ := μ) (ν := ν) (fun a => F (a, z)) (fun b => G (b, z))).symm)
    _ = _ := integral_integral_swap hInt.swap

/-- Internal. The inner product of two closed representatives of integrated sections is
the product-parameter integral of the section covariances. -/
theorem cutoffWick_inner_integral_sections {F : A × D → ℝ} {G : B × D → ℝ}
    (hF : MemLp F 2 (μ.prod τ)) (hG : MemLp G 2 (ν.prod τ)) {U V : Lp ℝ 2 τ}
    (hU : (fun z => ∫ a, F (a, z) ∂μ) =ᵐ[τ] U)
    (hV : (fun z => ∫ b, G (b, z) ∂ν) =ᵐ[τ] V) :
    inner ℝ U V = ∫ p : A × B, ∫ z, F (p.1, z) * G (p.2, z) ∂τ ∂μ.prod ν := by
  rw [← cutoffWick_integral_mul_sections hF hG, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU, hV] with z hz hw
  simp only [RCLike.inner_apply, conj_trivial, hz, hw, mul_comm]

end Product

section Permutations

variable {D : Type*} [MeasurableSpace D] {τ : Measure D} [SFinite τ]

private def swapFirst (v : D × D × D) : D × D × D := (v.2.1, v.1, v.2.2)

private def swapLast (v : D × D × D) : D × D × D := (v.1, v.2.2, v.2.1)

/-- Internal. The six permutations of the three ordered noise inputs. -/
@[expose] def cutoffWickNoisePerm (σ : Fin 6) : D × D × D → D × D × D :=
  ![id, fun v => (v.1, v.2.2, v.2.1), fun v => (v.2.1, v.1, v.2.2),
    fun v => (v.2.1, v.2.2, v.1), fun v => (v.2.2, v.1, v.2.1),
    fun v => (v.2.2, v.2.1, v.1)] σ

private theorem measurePreserving_swapFirst :
    MeasurePreserving (swapFirst : D × D × D → _) (τ.prod (τ.prod τ)) (τ.prod (τ.prod τ)) := by
  let e : (D × D) × D ≃ᵐ D × D × D := MeasurableEquiv.prodAssoc
  have hE := measurePreserving_prodAssoc τ τ τ
  have hF := (Measure.measurePreserving_swap (μ := τ) (ν := τ)).prod (MeasurePreserving.id τ)
  exact hE.comp (hF.comp (MeasurePreserving.symm e hE))

private theorem measurePreserving_swapLast :
    MeasurePreserving (swapLast : D × D × D → _) (τ.prod (τ.prod τ)) (τ.prod (τ.prod τ)) :=
  (MeasurePreserving.id τ).prod Measure.measurePreserving_swap

/-- Internal. Each Wick pairing permutes the three copies of the same noise measure. -/
theorem measurePreserving_cutoffWickNoisePerm (σ : Fin 6) :
    MeasurePreserving (cutoffWickNoisePerm σ : D × D × D → _)
      (τ.prod (τ.prod τ)) (τ.prod (τ.prod τ)) := by
  have h₁ := measurePreserving_swapFirst (τ := τ)
  have h₂ := measurePreserving_swapLast (τ := τ)
  fin_cases σ
  · exact MeasurePreserving.id _
  · exact h₂
  · exact h₁
  · exact h₂.comp h₁
  · exact h₁.comp h₂
  · exact h₁.comp (h₂.comp h₁)

end Permutations

section FiniteWick

variable {D : Type*} [MeasurableSpace D] {τ : Measure D} [SFinite τ]

local notation "D₃" => D × D × D
local notation "τ₃" => τ.prod (τ.prod τ)

/-- Internal. The ordered scalar product of three noise rows. -/
@[expose] def tripleRowProduct (f : Fin 3 → D → ℝ) (z : D₃) : ℝ :=
  f 0 z.1 * (f 1 z.2.1 * f 2 z.2.2)

private theorem integral_tripleRowProduct (f : Fin 3 → D → ℝ) :
    (∫ z, tripleRowProduct f z ∂τ₃) =
      (∫ z, f 0 z ∂τ) * ((∫ z, f 1 z ∂τ) * ∫ z, f 2 z ∂τ) := by
  unfold tripleRowProduct
  calc
    _ = (∫ z, f 0 z ∂τ) * ∫ z : D × D, f 1 z.1 * f 2 z.2 ∂τ.prod τ :=
      integral_prod_mul (f 0) (fun z : D × D => f 1 z.1 * f 2 z.2)
    _ = _ := congrArg (_ * ·) (integral_prod_mul (f 1) (f 2))

omit [SFinite τ] in
private theorem memLp_tripleRowProduct {f : Fin 3 → D → ℝ} (hf : ∀ i, MemLp (f i) 2 τ) :
    MemLp (tripleRowProduct f) 2 τ₃ := by
  have hm (i : Fin 3) : AEStronglyMeasurable (f i) τ := (hf i).aestronglyMeasurable
  have hA : AEStronglyMeasurable (tripleRowProduct f) τ₃ :=
    ((hm 0).comp_fst).mul (((hm 1).comp_fst).mul ((hm 2).comp_snd)).comp_snd
  apply (memLp_two_iff_integrable_sq hA).2
  simpa only [tripleRowProduct, mul_pow] using ((hf 0).integrable_sq.mul_prod
    ((hf 1).integrable_sq.mul_prod (hf 2).integrable_sq))

private theorem integral_tripleRowProduct_pairings (f g : Fin 3 → D → ℝ) :
    let J (i j : Fin 3) := ∫ z, f i z * g j z ∂τ
    (∑ σ : Fin 6, ∫ z, tripleRowProduct f z * tripleRowProduct g (cutoffWickNoisePerm σ z) ∂τ₃) =
      J 0 0 * J 1 1 * J 2 2 + J 0 0 * J 1 2 * J 2 1 +
      J 0 1 * J 1 0 * J 2 2 + J 0 1 * J 1 2 * J 2 0 +
      J 0 2 * J 1 0 * J 2 1 + J 0 2 * J 1 1 * J 2 0 := by
  intro J
  let r : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
    ![(0, 1, 2), (0, 2, 1), (1, 0, 2), (2, 0, 1), (1, 2, 0), (2, 1, 0)]
  have he (σ : Fin 6) :
      (∫ z, tripleRowProduct f z * tripleRowProduct g (cutoffWickNoisePerm σ z) ∂τ₃) =
        J 0 (r σ).1 * (J 1 (r σ).2.1 * J 2 (r σ).2.2) := by
    let p : Fin 3 → Fin 3 := ![(r σ).1, (r σ).2.1, (r σ).2.2]
    have h := integral_tripleRowProduct (τ := τ) (fun i z => f i z * g (p i) z)
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans h
    fin_cases σ <;> dsimp [tripleRowProduct, cutoffWickNoisePerm, r, p] <;> ring
  simp_rw [he, Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [r]
  ring

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem inner_wickCubicLp_eq_pairings
    (hW : IsCylindricalWiener 𝓕 P W) (f g h a b c : cylindricalIntervalClosure E) :
    inner ℝ (wickCubicLp hW f g h) (wickCubicLp hW a b c) =
      inner ℝ f a * inner ℝ g b * inner ℝ h c + inner ℝ f a * inner ℝ g c * inner ℝ h b +
      inner ℝ f b * inner ℝ g a * inner ℝ h c + inner ℝ f b * inner ℝ g c * inner ℝ h a +
      inner ℝ f c * inner ℝ g a * inner ℝ h b + inner ℝ f c * inner ℝ g b * inner ℝ h a := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, wickCubic (hW.cylindricalIntegration f ω) (hW.cylindricalIntegration g ω)
        (hW.cylindricalIntegration h ω) (inner ℝ f g) (inner ℝ f h) (inner ℝ g h) *
      wickCubic (hW.cylindricalIntegration a ω) (hW.cylindricalIntegration b ω)
        (hW.cylindricalIntegration c ω) (inner ℝ a b) (inner ℝ a c) (inner ℝ b c) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_wickCubicLp hW f g h, ae_wickCubicLp hW a b c] with ω hu hv
      rw [RCLike.inner_apply, conj_trivial, hu, hv, mul_comm]
    _ = _ := hW.integral_wickCubic_mul_wickCubic_cylindricalIntegration f g h a b c

/-- Internal. The covariance of finite linear combinations of cubic Wick products
is the sum of the six pairings of their ordered scalar kernels. -/
theorem cutoffWick_inner_sum_eq_integral_pairings (hW : IsCylindricalWiener 𝓕 P W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ)
    (f : ι → Fin 3 → cylindricalIntervalClosure E)
    (g : κ → Fin 3 → cylindricalIntervalClosure E)
    (F : ι → Fin 3 → D → ℝ) (G : κ → Fin 3 → D → ℝ)
    (hF : ∀ i r, MemLp (F i r) 2 τ) (hG : ∀ j r, MemLp (G j r) 2 τ)
    (he : ∀ i r j s, inner ℝ (f i r) (g j s) = ∫ z, F i r z * G j s z ∂τ) :
    let U := ∑ i, a i • wickCubicLp hW (f i 0) (f i 1) (f i 2)
    let V := ∑ j, b j • wickCubicLp hW (g j 0) (g j 1) (g j 2)
    let K (z : D₃) := ∑ i, a i * tripleRowProduct (F i) z
    let L (z : D₃) := ∑ j, b j * tripleRowProduct (G j) z
    inner ℝ U V = ∑ σ : Fin 6, ∫ z, K z * L (cutoffWickNoisePerm σ z) ∂τ₃ := by
  intro U V K L
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  let k (i : ι) := tripleRowProduct (F i)
  let l (j : κ) := tripleRowProduct (G j)
  have hI (i : ι) (j : κ) (σ : Fin 6) :
      Integrable (fun z => k i z * l j (cutoffWickNoisePerm σ z)) τ₃ :=
    (memLp_tripleRowProduct (hF i)).integrable_mul ((memLp_tripleRowProduct
      (hG j)).comp_measurePreserving (measurePreserving_cutoffWickNoisePerm (τ := τ) σ))
  have hp (σ : Fin 6) :
      (∫ z, K z * L (cutoffWickNoisePerm σ z) ∂τ₃) =
        ∑ i, ∑ j, a i * b j * ∫ z, k i z * l j (cutoffWickNoisePerm σ z) ∂τ₃ := by
    have hE : (fun z => K z * L (cutoffWickNoisePerm σ z)) =
        fun z => ∑ i, ∑ j, (a i * b j) * (k i z * l j (cutoffWickNoisePerm σ z)) := by
      funext z
      change (∑ i, a i * k i z) * (∑ j, b j * l j (cutoffWickNoisePerm σ z)) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hE, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => (hI i j σ).const_mul _)]
    simp_rw [integral_finsetSum _ (fun j _ => (hI _ j σ).const_mul _), integral_const_mul]
  simp only [U, V, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp_rw [inner_wickCubicLp_eq_pairings, he, ← integral_tripleRowProduct_pairings, hp,
    Finset.mul_sum, mul_assoc]
  let u (i : ι) (j : κ) (σ : Fin 6) := a i *
    (b j * ∫ z, k i z * l j (cutoffWickNoisePerm σ z) ∂τ₃)
  calc
    _ = ∑ j, ∑ i, ∑ σ, u i j σ := by
      simp only [u, k, l, mul_left_comm (b _) (a _)]
    _ = ∑ j, ∑ σ, ∑ i, u i j σ := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ σ, ∑ j, ∑ i, u i j σ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun σ _ => Finset.sum_comm

end FiniteWick

section IntegratedKernel

variable {A B D Ω : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace D] [MeasurableSpace Ω]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {τ : Measure D} [SFinite τ] {P : Measure Ω} [SFinite P]

local notation "D₃" => D × D × D
local notation "τ₃" => τ.prod (τ.prod τ)

/-- Internal. A sectionwise kernel covariance identity passes through both source
integrals and retains all six permutations of the integrated kernels. -/
theorem cutoffWick_integral_kernel_covariance
    {X : A × Ω → ℝ} {Y : B × Ω → ℝ}
    (hX : MemLp X 2 (μ.prod P)) (hY : MemLp Y 2 (ν.prod P))
    {F : A × D₃ → ℝ} {G : B × D₃ → ℝ}
    (hF : MemLp F 2 (μ.prod τ₃)) (hG : MemLp G 2 (ν.prod τ₃))
    {U V : Lp ℝ 2 P}
    (hU : (fun ω => ∫ a, X (a, ω) ∂μ) =ᵐ[P] U)
    (hV : (fun ω => ∫ b, Y (b, ω) ∂ν) =ᵐ[P] V)
    (hPair : ∀ᵐ ab ∂μ.prod ν, (∫ ω, X (ab.1, ω) * Y (ab.2, ω) ∂P) =
      ∑ σ : Fin 6, ∫ z, F (ab.1, z) * G (ab.2, cutoffWickNoisePerm σ z) ∂τ₃) :
    inner ℝ U V = ∑ σ : Fin 6, ∫ z, (∫ a, F (a, z) ∂μ) *
      (∫ b, G (b, cutoffWickNoisePerm σ z) ∂ν) ∂τ₃ := by
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  let J (σ : Fin 6) (p : B × D₃) := G (p.1, cutoffWickNoisePerm σ p.2)
  have hJ (σ : Fin 6) : MemLp (J σ) 2 (ν.prod τ₃) :=
    hG.comp_measurePreserving ((MeasurePreserving.id ν).prod
      (measurePreserving_cutoffWickNoisePerm (τ := τ) σ))
  have hi (σ : Fin 6) : Integrable
      (fun ab : A × B => ∫ z, F (ab.1, z) * J σ (ab.2, z) ∂τ₃) (μ.prod ν) :=
    ((memLp_left_cross hF).integrable_mul (memLp_right_cross (hJ σ))).integral_prod_left
  rw [cutoffWick_inner_integral_sections hX hY hU hV, integral_congr_ae hPair]
  change (∫ ab : A × B, ∑ σ : Fin 6, ∫ z, F (ab.1, z) * J σ (ab.2, z) ∂τ₃ ∂μ.prod ν) = _
  rw [integral_finsetSum _ (fun σ _ => hi σ)]
  exact Finset.sum_congr rfl fun σ _ => (cutoffWick_integral_mul_sections hF (hJ σ)).symm

end IntegratedKernel

section KernelNorm

variable {D H : Type*} [MeasurableSpace D] {τ : Measure D} [SFinite τ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "D₃" => D × D × D
local notation "τ₃" => τ.prod (τ.prod τ)

/-- Internal. Each permuted diagonal covariance is bounded by the square norm of
the ordered kernel. -/
theorem cutoffWick_norm_le_of_kernel_covariance {U : H} {K : D₃ → ℝ}
    (hK : MemLp K 2 τ₃)
    (hCov : inner ℝ U U =
      ∑ σ : Fin 6, ∫ v, K v * K (cutoffWickNoisePerm σ v) ∂τ₃) :
    ‖U‖ ≤ Real.sqrt 6 * (eLpNorm K 2 τ₃).toReal := by
  let A := hK.toLp K
  have hI (σ : Fin 6) :
      (∫ v, K v * K (cutoffWickNoisePerm σ v) ∂τ₃) ≤ (eLpNorm K 2 τ₃).toReal ^ 2 := by
    let σ' := cutoffWickNoisePerm (D := D) σ
    have hσ := measurePreserving_cutoffWickNoisePerm (τ := τ) σ
    have hK' := hK.comp_measurePreserving hσ
    let B := hK'.toLp (K ∘ σ')
    have hb : ‖B‖ = (eLpNorm K 2 τ₃).toReal := by
      rw [Lp.norm_toLp, eLpNorm_comp_measurePreserving hK.aestronglyMeasurable hσ]
    have he : (∫ v, K v * K (σ' v) ∂τ₃) = inner ℝ A B := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hK.coeFn_toLp, hK'.coeFn_toLp] with v hv hw
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show A v = K v from hv, show B v = K (σ' v) from hw, mul_comm]
    calc
      _ = inner ℝ A B := he
      _ ≤ ‖A‖ * ‖B‖ := real_inner_le_norm _ _
      _ = _ := by rw [show ‖A‖ = _ from Lp.norm_toLp K hK, hb, pow_two]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), ← real_inner_self_eq_norm_sq, hCov]
  calc
    _ ≤ ∑ _ : Fin 6, (eLpNorm K 2 τ₃).toReal ^ 2 := Finset.sum_le_sum fun σ _ => hI σ
    _ = _ := by simp

/-- Internal. The kernel covariance representation controls distances between
two tested Wick products in the ordered-kernel (L^2) space. -/
theorem cutoffWick_dist_le_of_kernel_covariance {U V : H} {K L : D₃ → ℝ}
    (hK : MemLp K 2 τ₃) (hL : MemLp L 2 τ₃)
    (hUU : inner ℝ U U =
      ∑ σ : Fin 6, ∫ v, K v * K (cutoffWickNoisePerm σ v) ∂τ₃)
    (hUV : inner ℝ U V =
      ∑ σ : Fin 6, ∫ v, K v * L (cutoffWickNoisePerm σ v) ∂τ₃)
    (hVU : inner ℝ V U =
      ∑ σ : Fin 6, ∫ v, L v * K (cutoffWickNoisePerm σ v) ∂τ₃)
    (hVV : inner ℝ V V =
      ∑ σ : Fin 6, ∫ v, L v * L (cutoffWickNoisePerm σ v) ∂τ₃) :
    dist U V ≤ Real.sqrt 6 * dist (hK.toLp K) (hL.toLp L) := by
  let : HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩
  have hh : inner ℝ (U - V) (U - V) =
      ∑ σ : Fin 6, ∫ v, (K - L) v * (K - L) (cutoffWickNoisePerm σ v) ∂τ₃ := by
    simp only [inner_sub_left, inner_sub_right, hUU, hUV, hVU, hVV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hσ := measurePreserving_cutoffWickNoisePerm (τ := τ) σ
    have hK' := hK.comp_measurePreserving hσ
    have hL' := hL.comp_measurePreserving hσ
    have hi₁ : Integrable (fun v => K v * K (cutoffWickNoisePerm σ v)) τ₃ :=
      hK.integrable_mul hK'
    have hi₂ : Integrable (fun v => K v * L (cutoffWickNoisePerm σ v)) τ₃ :=
      hK.integrable_mul hL'
    have hi₃ : Integrable (fun v => L v * K (cutoffWickNoisePerm σ v)) τ₃ :=
      hL.integrable_mul hK'
    have hi₄ : Integrable (fun v => L v * L (cutoffWickNoisePerm σ v)) τ₃ :=
      hL.integrable_mul hL'
    have h₁ : Integrable (fun v => K v * K (cutoffWickNoisePerm σ v) -
        L v * K (cutoffWickNoisePerm σ v)) τ₃ := hi₁.sub hi₃
    have h₂ : Integrable (fun v => K v * L (cutoffWickNoisePerm σ v) -
        L v * L (cutoffWickNoisePerm σ v)) τ₃ := hi₂.sub hi₄
    rw [← integral_sub hi₁ hi₃, ← integral_sub hi₂ hi₄, ← integral_sub h₁ h₂]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [Pi.sub_apply]; ring)
  rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub hK hL, Lp.norm_toLp]
  exact cutoffWick_norm_le_of_kernel_covariance (hK.sub hL) hh

end KernelNorm

section NoiseCoordinates

variable {Z E ι : Type*} [MeasurableSpace Z] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Z} [SFinite μ]

/-- Internal. An orthonormal basis identifies the (L^2) row pairing with the
integral over physical noise points and the finite counting measure of noise coordinates. -/
theorem cutoffWick_inner_eq_count_coordinate_integral (e : OrthonormalBasis ι ℝ E)
    {F G : Z → E} {f g : Lp E 2 μ} (hf : (f : Z → E) =ᵐ[μ] F)
    (hg : (g : Z → E) =ᵐ[μ] G) {s : Set Z} (hs : MeasurableSet s)
    (hz : ∀ z ∉ s, F z = 0)
    (hI : Integrable (fun v : ι × Z => inner ℝ (F v.2) (e v.1) * inner ℝ (G v.2) (e v.1))
      (Measure.count.prod (μ.restrict s))) :
    inner ℝ f g = ∫ v : ι × Z, inner ℝ (F v.2) (e v.1) * inner ℝ (G v.2) (e v.1)
      ∂Measure.count.prod (μ.restrict s) := by
  rw [L2.inner_def, integral_prod_symm _ hI]
  simp_rw [integral_count]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hf, hg] with v hfv hgv
  rw [hfv, hgv]
  by_cases hv : v ∈ s
  · rw [indicator_of_mem hv, ← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (e a) (G v)]
  · rw [indicator_of_notMem hv, hz v hv, inner_zero_left]

end NoiseCoordinates

section ProductMeasure

private theorem measurePreserving_pairProd_transpose {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (τ : Measure C) (η : Measure D)
    [SFinite μ] [SFinite ν] [SFinite τ] [SFinite η] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (τ.prod η)) ((μ.prod τ).prod (ν.prod η)) := by
  let eBC : (B × C) × D ≃ᵐ B × C × D := MeasurableEquiv.prodAssoc
  let eAC : (A × C) × (B × D) ≃ᵐ A × C × B × D := MeasurableEquiv.prodAssoc
  have hb := MeasurePreserving.symm eBC (measurePreserving_prodAssoc ν τ η)
  have hc := (Measure.measurePreserving_swap (μ := ν) (ν := τ)).prod (MeasurePreserving.id η)
  have hbc := (measurePreserving_prodAssoc τ ν η).comp (hc.comp hb)
  have ha := (MeasurePreserving.id μ).prod hbc
  have he := MeasurePreserving.symm eAC (measurePreserving_prodAssoc μ τ (ν.prod η))
  exact he.comp (ha.comp (measurePreserving_prodAssoc μ ν (τ.prod η)))

/-- Internal. Regroup the three coordinate labels and the three physical noise points
without changing their product measure. -/
theorem measurePreserving_cutoffWickTripleProd_transpose {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun v : (A × B) × (A × B) × (A × B) =>
      ((v.1.1, v.2.1.1, v.2.2.1), (v.1.2, v.2.1.2, v.2.2.2)))
      ((μ.prod ν).prod ((μ.prod ν).prod (μ.prod ν)))
      ((μ.prod (μ.prod μ)).prod (ν.prod (ν.prod ν))) :=
  (measurePreserving_pairProd_transpose μ ν (μ.prod μ) (ν.prod ν)).comp
    ((MeasurePreserving.id (μ.prod ν)).prod (measurePreserving_pairProd_transpose μ ν μ ν))

/-- Internal. Uniform (L^2) section bounds control the joint (L^2) norm
with the square root of the parameter mass. -/
theorem cutoffWick_eLpNorm_two_prod_le {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    {μ : Measure A} {τ : Measure D} [SFinite μ] [SFinite τ] {F : A × D → ℝ}
    (hF : Measurable F) {C : ℝ≥0∞} (hC : ∀ a, eLpNorm (fun v => F (a, v)) 2 τ ≤ C) :
    eLpNorm F 2 (μ.prod τ) ≤ μ univ ^ (1 / 2 : ℝ) * C := by
  have he (a : A) : (∫⁻ v, ‖F (a, v)‖ₑ ^ (2 : ℝ) ∂τ) =
      (eLpNorm (fun v => F (a, v)) 2 τ) ^ (2 : ℕ) := by
    have ha : AEStronglyMeasurable (fun v => F (a, v)) τ :=
      (hF.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) ha,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
    norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    ENNReal.toReal_ofNat, lintegral_prod _ ((hF.enorm).pow_const (2 : ℝ)).aemeasurable]
  have hBound : (∫⁻ a, ∫⁻ v, ‖F (a, v)‖ₑ ^ (2 : ℝ) ∂τ ∂μ) ≤ μ univ * C ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ _ : A, C ^ (2 : ℕ) ∂μ := lintegral_mono fun a =>
        (he a).trans_le (pow_le_pow_left' (hC a) 2)
      _ = _ := by rw [lintegral_const, mul_comm]
  refine (ENNReal.rpow_le_rpow hBound (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast_mul]
  norm_num

end ProductMeasure

section MixedNorm

variable {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure A} {ν : Measure D} [SFinite μ] [IsFiniteMeasure ν]

/-- Internal. A spatially uniform moment bound controls the mixed norm when the
probability exponent dominates the spatial exponent. -/
theorem cutoffWick_mixed_eLpNorm_le {F : A × D → E} (hF : Measurable F)
    {s p : ℝ} (hs : 0 < s) (hsp : s ≤ p) {C : ℝ≥0∞}
    (hC : ∀ x, eLpNorm (fun a => F (a, x)) (ofReal p) μ ≤ C) :
    eLpNorm (fun a => eLpNorm (fun x => F (a, x)) (ofReal s) ν) (ofReal p) μ ≤
      ν univ ^ s⁻¹ * C := by
  have hp := hs.trans_le hsp
  have h₁ (a : A) : AEStronglyMeasurable (fun x => F (a, x)) ν :=
    (hF.comp (measurable_prodMk_left (x := a))).aestronglyMeasurable
  have h₂ (x : D) : AEStronglyMeasurable (fun a => F (a, x)) μ :=
    (hF.comp (measurable_prodMk_right (y := x))).aestronglyMeasurable
  let g (a : A) := eLpNorm (fun x => F (a, x)) (ofReal p) ν
  have hN (r : ℝ) (hr : 0 < r) (a : A) : eLpNorm (fun x => F (a, x)) (ofReal r) ν =
      (∫⁻ x, ‖F (a, x)‖ₑ ^ r ∂ν) ^ r⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hr).ne' ofReal_ne_top
      (h₁ a), toReal_ofReal hr.le, one_div]
  have hFm := hF.enorm.pow_const p
  have hNm (r : ℝ) (hr : 0 < r) : Measurable fun a =>
      eLpNorm (fun x => F (a, x)) (ofReal r) ν := by
    simp_rw [hN r hr]
    exact (hF.enorm.pow_const r).lintegral_prod_right'.pow_const _
  have hgm : Measurable g := hNm p hp
  have hPow (x : D) : (∫⁻ a, ‖F (a, x)‖ₑ ^ p ∂μ) ≤ C ^ p := by
    have he := ENNReal.rpow_le_rpow (hC x) hp.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne' ofReal_ne_top
      (h₂ x), toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one] at he
    exact he
  have hG : eLpNorm g (ofReal p) μ ≤ ν univ ^ p⁻¹ * C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_pos.mpr hp).ne' ofReal_ne_top
      hgm.aestronglyMeasurable, toReal_ofReal hp.le, one_div]
    simp_rw [g, hN p hp, enorm_eq_self, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
    rw [lintegral_lintegral_swap hFm.aemeasurable]
    calc
      _ ≤ (∫⁻ _ : D, C ^ p ∂ν) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow (lintegral_mono hPow) (inv_nonneg.mpr hp.le)
      _ = _ := by
        rw [lintegral_const, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  have hsp' : 0 ≤ s⁻¹ - p⁻¹ := sub_nonneg.mpr (inv_anti₀ hs hsp)
  calc
    _ ≤ eLpNorm (fun a => ν univ ^ (s⁻¹ - p⁻¹) * g a) (ofReal p) μ := by
      refine eLpNorm_mono_enorm_ae (hNm s hs).aestronglyMeasurable (ae_of_all _ fun a => ?_)
      simpa only [enorm_eq_self, g, toReal_ofReal hs.le, toReal_ofReal hp.le, one_div, mul_comm]
        using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ofReal_le_ofReal hsp) (h₁ a)
    _ = ν univ ^ (s⁻¹ - p⁻¹) * eLpNorm g (ofReal p) μ :=
      eLpNorm_const_mul_ennreal hgm.aestronglyMeasurable
    _ ≤ ν univ ^ s⁻¹ * C := by
      refine (mul_le_mul_right hG _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hsp' (inv_nonneg.mpr hp.le)]
      ring_nf

end MixedNorm

/-- Internal. Finite sums of bands with joint representatives have measurable
negative temporal norms. -/
theorem cutoffWick_timeRegLrENorm_measurable_finset {Ω A E : Type*}
    [MeasurableSpace Ω] [Countable A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {T a : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : -1 < a) (ha₀ : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ∞) (s : Finset A)
    {b : A → Ω → ℝ → Torus2 → E}
    (hJ : ∀ i, ∃ G : (ℝ × Torus2) × Ω → E, StronglyMeasurable G ∧
      (∀ᵐ ω ∂P, ∀ z : ℝ × Torus2, z.1 ∈ Ioc 0 T → G (z, ω) = b i ω z.1 z.2) ∧
      ∀ x : Torus2, ∀ᵐ ω ∂P, IntervalIntegrable (fun t => G ((t, x), ω)) volume 0 T) :
    AEMeasurable (fun ω => timeRegLrENorm T a r (∑ i ∈ s, b i ω)) P := by
  choose G hG hGe hGI using hJ
  have hgm := s.stronglyMeasurable_fun_sum (fun i _ => hG i)
  have hInt (x : Torus2) : ∀ᵐ ω ∂P,
      IntervalIntegrable (fun t => ∑ i ∈ s, G i ((t, x), ω)) volume 0 T := by
    filter_upwards [ae_all_iff.2 fun i => hGI i x] with ω hω
    rw [show (fun t => ∑ i ∈ s, G i ((t, x), ω)) = ∑ i ∈ s, fun t => G i ((t, x), ω) by
      funext t; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum s (fun i _ => hω i)
  refine (aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁ ha ha₀
    hr hrt hgm.measurable hInt).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 hGe] with ω hω
  apply timeRegLrENorm_congr_of_neg _ ha₀
  intro t ht
  funext x
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hω i (t, x) ht)

/-- Internal. The resonance bound in terms of the largest of four dyadic indices. -/
theorem cutoffWick_bandScale {θ κ : ℝ} (hθ : 0 ≤ θ) (hα : θ - κ ≤ 1 / 2)
    (i j p q : ℕ) (hres : ((2 : ℝ) ^ j) ^ (1 - θ) ≤ (2 : ℝ) ^ i) :
    let L := (2 : ℝ) ^ j
    let M := max ((2 : ℝ) ^ i) (max ((2 : ℝ) ^ p) ((2 : ℝ) ^ q))
    let d := max i (max j (max p q))
    ofReal ((L / M) * (32 * (L ^ 2)⁻¹) ^ (θ - κ)) ≤
      ofReal (32 ^ (θ - κ)) * ((ofReal ((2 : ℝ) ^ ((-θ + 2 * κ) / 4))) ^ (4 : ℕ)) ^ d := by
  intro L M d
  have hL : 0 < L := by positivity
  have hM : 1 ≤ M := (one_le_pow₀ (by norm_num)).trans (le_max_left _ _)
  have hL₁ : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hMi : (2 : ℝ) ^ i ≤ M := le_max_left _ _
  have hdec := cutoffWick_resonance_decay (κ := κ) hM hL₁ hθ (by linarith) (hres.trans hMi)
  have hpow : (L / M) * (32 * (L ^ 2)⁻¹) ^ (θ - κ) =
      32 ^ (θ - κ) * (M⁻¹ * L ^ (1 - 2 * (θ - κ))) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul hL.le]
    rw [show (1 - 2 * (θ - κ)) = 1 + (2 : ℕ) * (-(θ - κ)) by push_cast; ring,
      Real.rpow_add hL, Real.rpow_one]
    simp only [div_eq_mul_inv]
    ac_rfl
  have he : max M L = (2 : ℝ) ^ d := by
    have hf : Monotone (fun n : ℕ => (2 : ℝ) ^ n) := pow_right_mono₀ (by norm_num)
    simp only [M, L, d, hf.map_max, max_left_comm, max_comm]
  have hgeom : ofReal ((max M L) ^ (-θ + 2 * κ)) =
      (ofReal ((2 : ℝ) ^ ((-θ + 2 * κ) / 4)) ^ (4 : ℕ)) ^ d := by
    rw [he, ← ofReal_pow (by positivity), ← ofReal_pow (by positivity),
      ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
      show (-θ + 2 * κ) / 4 * (4 : ℕ) = -θ + 2 * κ by push_cast; ring,
      ← Real.rpow_mul_natCast (by norm_num), mul_comm]
  rw [hpow, ← hgeom, ← ofReal_mul (by positivity)]
  exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdec (by positivity))

/-- Internal. The four heat-kernel losses fit in the degree-three time scale. -/
theorem cutoffWick_time_loss_le {ϰ T : ℝ} (hϰ : 0 ≤ ϰ) (hϰ' : ϰ ≤ 1 / 2)
    (hT : 0 < T) (hT' : T ≤ 1) :
    (T ^ (-(ϰ ^ (256 : ℕ)))) ^ (4 : ℕ) ≤ T ^ (-(3 * ϰ ^ (2 : ℕ) / 2)) := by
  have h : ϰ ^ (256 : ℕ) ≤ ϰ ^ (4 : ℕ) :=
    pow_le_pow_of_le_one hϰ (hϰ'.trans (by norm_num)) (by decide)
  have h₂ : ϰ ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hϰ hϰ' 2).trans_eq (by norm_num)
  have he := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ϰ)
  rw [← Real.rpow_mul_natCast hT.le]
  exact Real.rpow_le_rpow_of_exponent_ge hT hT' (by push_cast; nlinarith)

/-- Internal. Finite orthonormal coordinates transfer scalar interval moments
and pathwise interval integrability to a vector-valued process. -/
theorem cutoffWick_interval_moment_of_coordinates {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure A} [SFinite P] {a b : ℝ} (hab : a ≤ b) {F : ℝ × A → E}
    (hF : StronglyMeasurable F) {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (hCoord : ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => ℓ (F (t, ω))) volume a b) ∧
      eLpNorm (fun ω => ∫ t in a..b, ℓ (F (t, ω))) (ofReal p) P ≤ K) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t => F (t, ω)) volume a b) ∧
      eLpNorm (fun ω => ∫ t in a..b, F (t, ω)) (ofReal p) P ≤
        (Module.finrank ℝ E : ℝ≥0∞) * K := by
  let e := stdOrthonormalBasis ℝ E
  let ℓ (i : Fin (Module.finrank ℝ E)) := innerSL ℝ (e i)
  have hℓ (i) : ‖ℓ i‖ ≤ 1 := by
    change ‖innerSL ℝ (e i)‖ ≤ 1
    rw [innerSL_apply_norm, e.norm_eq_one i]
  have he (v : E) : (∑ i, ℓ i v • e i) = v := e.sum_repr' v
  have hInt : ∀ᵐ ω ∂P, IntervalIntegrable (fun t => F (t, ω)) volume a b := by
    filter_upwards [ae_all_iff.2 fun i => (hCoord (ℓ i) (hℓ i)).1] with ω hw
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    have H := integrable_finsetSum Finset.univ fun i _ =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hw i)).smul_const (e i)
    simpa only [IntegrableOn, he] using H
  refine ⟨hInt, ?_⟩
  let v (ω : A) := ∫ t in a..b, F (t, ω)
  let u (i : Fin (Module.finrank ℝ E)) (ω : A) := ∫ t in a..b, ℓ i (F (t, ω))
  have hv : AEStronglyMeasurable v P := by
    rw [show v = fun ω => ∫ t in Ioc a b, F (t, ω) by
      funext ω; exact intervalIntegral.integral_of_le hab]
    exact (hF.integral_prod_left' (μ := volume.restrict (Ioc a b))).aestronglyMeasurable
  have hd : ∀ᵐ ω ∂P, ‖v ω‖ₑ ≤ ‖(∑ i, fun ω => ‖u i ω‖ₑ) ω‖ₑ := by
    filter_upwards [hInt] with ω hw
    simp only [Finset.sum_apply, enorm_eq_self]
    have hU (i) : u i ω = ℓ i (v ω) := (ℓ i).intervalIntegral_comp_comm hw
    rw [← he (v ω)]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [hU, ← ofReal_norm, norm_smul, e.norm_eq_one i, mul_one]
    exact le_rfl
  calc
    _ ≤ eLpNorm (∑ i, fun ω => ‖u i ω‖ₑ) (ofReal p) P := eLpNorm_mono_enorm_ae hv hd
    _ ≤ ∑ i, eLpNorm (fun ω => ‖u i ω‖ₑ) (ofReal p) P :=
      eLpNorm_sum_le (ofReal_one ▸ ofReal_le_ofReal hp)
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), K := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hu : AEStronglyMeasurable (u i) P := by
        rw [show u i = fun ω => ∫ t in Ioc a b, ℓ i (F (t, ω)) by
          funext ω; exact intervalIntegral.integral_of_le hab]
        exact (((ℓ i).continuous.comp_stronglyMeasurable hF).integral_prod_left'
          (μ := volume.restrict (Ioc a b))).aestronglyMeasurable
      rw [eLpNorm_enorm _ hu]
      exact (hCoord (ℓ i) (hℓ i)).2
    _ = _ := by simp [nsmul_eq_mul]

section MeasurableSections

variable {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
  {τ : Measure D} [SFinite τ]

/-- Internal. A jointly measurable square-integrable kernel defines a strongly
measurable family of (L^2) classes whenever the kernel (L^2) space is separable. -/
theorem cutoffWick_stronglyMeasurable_Lp_two_of_joint
    [SecondCountableTopology (Lp ℝ 2 τ)] {F : A × D → ℝ}
    (hF : Measurable F) (hLp : ∀ a, MemLp (fun z => F (a, z)) 2 τ) :
    StronglyMeasurable (fun a => (hLp a).toLp (fun z => F (a, z))) := by
  let L := Lp ℝ 2 τ
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let f (a : A) : L := (hLp a).toLp (fun z => F (a, z))
  have hd (b : L) : Measurable (fun a => dist (f a) b) := by
    let G (v : A × D) := F v - b v.2
    have hm : Measurable G := hF.sub ((Lp.stronglyMeasurable b).measurable.comp measurable_snd)
    have he (a : A) : dist (f a) b =
        ((∫⁻ z, ‖G (a, z)‖ₑ ^ (2 : ℝ) ∂τ) ^ (1 / 2 : ℝ)).toReal := by
      let hg := (hLp a).sub (Lp.memLp b)
      have h := MemLp.toLp_sub (hLp a) (Lp.memLp b)
      rw [Lp.toLp_coeFn] at h
      rw [dist_eq_norm]
      change ‖f a - b‖ = _
      rw [← h, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
        hg.aestronglyMeasurable, ENNReal.toReal_ofNat]
      rfl
    simp_rw [he]
    exact ((hm.enorm.pow_const (2 : ℝ)).lintegral_prod_right'.pow_const _).ennreal_toReal
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  let U := {v : Set L | ∃ a r, v = Metric.ball a r ∧ v ⊆ s}
  have hu : ⋃₀ U = s := by
    apply le_antisymm
    · exact sUnion_subset fun _ ⟨_, _, _, h⟩ => h
    · intro v hv
      obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hs v hv
      exact mem_sUnion.2 ⟨_, ⟨v, r, rfl, h⟩, Metric.mem_ball_self hr⟩
  obtain ⟨V, hV, hVU, hv⟩ := TopologicalSpace.isOpen_sUnion_countable U
    (fun _ ⟨_, _, h, _⟩ => h.symm ▸ Metric.isOpen_ball)
  rw [← hu, ← hv, preimage_sUnion]
  apply MeasurableSet.biUnion hV
  intro v hv
  obtain ⟨a, r, rfl, _⟩ := hVU hv
  exact measurableSet_lt (hd a) measurable_const

/-- Internal. A family that depends Lipschitz continuously on a strongly
measurable family with second-countable range is strongly measurable. -/
theorem cutoffWick_stronglyMeasurable_of_dist_le {E H : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MetricSpace H]
    {F : A → E} {U : A → H} (hF : StronglyMeasurable F) (C : ℝ≥0)
    (h : ∀ s t, dist (U s) (U t) ≤ C * dist (F s) (F t)) : StronglyMeasurable U := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  choose a ha using fun v : range F => v.2
  let L (v : range F) := U (a v)
  have hL : LipschitzWith C L := LipschitzWith.of_dist_le_mul fun v w => by
    change dist (U (a v)) (U (a w)) ≤ C * dist (v : E) (w : E)
    simpa only [ha v, ha w] using h (a v) (a w)
  have hG : StronglyMeasurable (rangeFactorization F) := hF.measurable.subtype_mk.stronglyMeasurable
  have he : L ∘ rangeFactorization F = U := by
    funext s
    apply dist_eq_zero.1
    have he := h (a (rangeFactorization F s)) s
    rw [ha, show (rangeFactorization F s : E) = F s from rfl, dist_self, mul_zero] at he
    exact le_antisymm he dist_nonneg
  rw [← he]
  exact hL.continuous.comp_stronglyMeasurable hG

end MeasurableSections

end YangMillsGlobal.Proofs.CutoffEnhancement
