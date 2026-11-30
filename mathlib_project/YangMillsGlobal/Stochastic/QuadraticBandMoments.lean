/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.ResonantObjects
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Quadratic band moments

Centered products of the same cylindrical noise form a continuous
bilinear map into `L²(P)`. The Wick covariance and the narrower of two
lag supports give the time-integration gain.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Products

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem memLp_centeredCylindricalProduct (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    MemLp (fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω -
      inner ℝ f g) 2 P := by
  let : HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (4 : ℝ)),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have h (u : cylindricalIntervalClosure Y) :
      MemLp (hW.cylindricalIntegration u : Ω → ℝ) 4 P :=
    (hW.hasLaw_cylindricalIntegration u).memLp (memLp_id_gaussianReal 4)
  exact ((h f).fun_mul (h g)).sub (memLp_const _)

private noncomputable def centeredProductLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) : Lp ℝ 2 P :=
  (memLp_centeredCylindricalProduct hW f g).toLp _

private theorem ae_centeredProductLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    (centeredProductLp hW f g : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g :=
  (memLp_centeredCylindricalProduct hW f g).coeFn_toLp

private theorem inner_centeredProductLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u v : cylindricalIntervalClosure Y) :
    inner ℝ (centeredProductLp hW f g) (centeredProductLp hW u v) =
      inner ℝ f u * inner ℝ g v + inner ℝ f v * inner ℝ g u := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, (hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g) *
        (hW.cylindricalIntegration u ω * hW.cylindricalIntegration v ω - inner ℝ u v) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_centeredProductLp hW f g, ae_centeredProductLp hW u v] with ω hf hu
      rw [hf, hu, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![f, g, u, v]

private theorem norm_centeredProductLp_le (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    ‖centeredProductLp hW f g‖ ≤ Real.sqrt 2 * ‖f‖ * ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [← real_inner_self_eq_norm_sq, inner_centeredProductLp,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm f g,
    ← sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h := (sq_le_sq₀ (abs_nonneg (inner ℝ f g)) (by positivity :
    0 ≤ ‖f‖ * ‖g‖)).2 (abs_real_inner_le_norm f g)
  rw [sq_abs, mul_pow] at h
  linarith only [h]

private theorem centeredProductLp_add_left (hW : IsCylindricalWiener 𝓕 P W)
    (f g u : cylindricalIntervalClosure Y) :
    centeredProductLp hW (f + g) u = centeredProductLp hW f u + centeredProductLp hW g u := by
  apply Lp.ext
  have hI : (hW.cylindricalIntegration (f + g) : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω + hW.cylindricalIntegration g ω := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [ae_centeredProductLp hW (f + g) u, ae_centeredProductLp hW f u,
    ae_centeredProductLp hW g u, Lp.coeFn_add (centeredProductLp hW f u) (centeredProductLp hW g u),
    hI] with ω hf hg hu hsum hω
  rw [hf, hsum, Pi.add_apply, hg, hu, hω, inner_add_left]
  ring

private theorem centeredProductLp_smul_left (hW : IsCylindricalWiener 𝓕 P W)
    (c : ℝ) (f g : cylindricalIntervalClosure Y) :
    centeredProductLp hW (c • f) g = c • centeredProductLp hW f g := by
  apply Lp.ext
  have hI : (hW.cylindricalIntegration (c • f) : Ω → ℝ) =ᵐ[P]
      fun ω => c • hW.cylindricalIntegration f ω := by
    rw [map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [ae_centeredProductLp hW (c • f) g, ae_centeredProductLp hW f g,
    Lp.coeFn_smul c (centeredProductLp hW f g), hI] with ω hf hg hc hω
  rw [hf, hc, Pi.smul_apply, hg, hω, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  ring

private theorem centeredProductLp_comm (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    centeredProductLp hW f g = centeredProductLp hW g f := by
  apply Lp.ext
  filter_upwards [ae_centeredProductLp hW f g, ae_centeredProductLp hW g f] with ω hf hg
  rw [hf, hg, real_inner_comm f g, mul_comm]

/-- The centered product of two real cylindrical tests, as a continuous
bilinear map into `L²(P)`. -/
private noncomputable def IsCylindricalWiener.centeredCylindricalProduct
    (hW : IsCylindricalWiener 𝓕 P W) :
    cylindricalIntervalClosure Y →L[ℝ] cylindricalIntervalClosure Y →L[ℝ] Lp ℝ 2 P :=
  (LinearMap.mk₂ ℝ (centeredProductLp hW)
    (centeredProductLp_add_left hW) (centeredProductLp_smul_left hW)
    (fun f g u => by
      rw [centeredProductLp_comm hW f (g + u), centeredProductLp_add_left,
        centeredProductLp_comm hW g f, centeredProductLp_comm hW u f])
    (fun c f g => by
      rw [centeredProductLp_comm hW f (c • g), centeredProductLp_smul_left,
        centeredProductLp_comm hW g f])).mkContinuous₂ _ (norm_centeredProductLp_le hW)

/-- The `L²(P)` class represents the actual same-Wiener centered product. -/
private theorem IsCylindricalWiener.ae_centeredCylindricalProduct (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    (hW.centeredCylindricalProduct f g : Ω → ℝ) =ᵐ[P]
      fun ω => hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g :=
  ae_centeredProductLp hW f g

/-- The two Wick pairings give the inner product of centered products. -/
private theorem IsCylindricalWiener.inner_centeredCylindricalProduct
    (hW : IsCylindricalWiener 𝓕 P W) (f g u v : cylindricalIntervalClosure Y) :
    inner ℝ (hW.centeredCylindricalProduct f g) (hW.centeredCylindricalProduct u v) =
      inner ℝ f u * inner ℝ g v + inner ℝ f v * inner ℝ g u :=
  inner_centeredProductLp hW f g u v

end Products

section Rows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private theorem norm_sq_testedKernelRow_le
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {v : Y} {t Q : ℝ}
    (hQ : 0 ≤ Q) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun z : ℝ × Torus2 => (K z.1 z.2).adjoint v))
    (hVar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤ ENNReal.ofReal Q) :
    ‖F‖ ^ 2 ≤ ‖v‖ ^ 2 * Q := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := F
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) t
  let R := D.indicator (fun z : ℝ × Torus2 => (K z.1 z.2).adjoint v)
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hNorm : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hm : μ = (volume : Measure ℝ).prod (volume : Measure Torus2) :=
    Measure.volume_eq_prod _ _
  have hProd : AEMeasurable (fun z => ‖R z‖ₑ ^ (2 : ℕ))
      ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← hm]
    exact (hR.enorm : AEMeasurable (fun z => ‖R z‖ₑ) μ).pow_const _
  let c := ‖v‖ₑ ^ (2 : ℕ)
  have hc : c ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hPt (s : ℝ) :
      (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Ioc (0 : ℝ) t).indicator (fun s => c * ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs, ← lintegral_const_mul' _ _ hc]
      apply lintegral_mono
      intro y
      change ‖R (s, y)‖ₑ ^ 2 ≤ c * ‖K s y‖ₑ ^ 2
      rw [show R (s, y) = (K s y).adjoint v from indicator_of_mem (show (s, y) ∈ D from hs) _]
      have h : ‖(K s y).adjoint v‖ ≤ ‖v‖ * ‖K s y‖ := by
        simpa only [ContinuousLinearMap.adjoint.norm_map, mul_comm] using
          (K s y).adjoint.le_opNorm v
      have he : ‖(K s y).adjoint v‖ₑ ≤ ‖v‖ₑ * ‖K s y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal h
      rw [← mul_pow]
      exact pow_le_pow_left' he 2
    · rw [indicator_of_notMem hs]
      have h (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ D from hs) _
      simp only [h, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
  have hBound : ‖f‖ₑ ^ (2 : ℕ) ≤ c * ENNReal.ofReal Q := by
    rw [hNorm, hm, lintegral_prod _ hProd]
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ hc]
    exact mul_le_mul' le_rfl hVar
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hQ)).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hBound

private theorem inner_eq_zero_of_later_lagLocalized_test
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (L : ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {s t : ℝ} (x : Torus2) (u v : Y)
    {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) s).indicator (fun z : ℝ × Torus2 => (L z.1 z.2).adjoint u))
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        (lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2).adjoint v))
    (hGap : 16 * (N ^ 2)⁻¹ < t - s) : inner ℝ F G = 0 := by
  change inner ℝ (F : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) = _
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hf hg
  rw [hf, hg]
  by_cases hs : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) s
  · by_cases ht : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t
    · have hLag : 16 * (N ^ 2)⁻¹ < t - z.1 :=
        hGap.trans_le (sub_le_sub_left (show z.1 ≤ s from hs.2) t)
      have hb : 16 < N ^ 2 * (t - z.1) := by
        rw [← div_eq_mul_inv] at hLag
        simpa only [mul_comm] using (div_lt_iff₀ (pow_pos hN 2)).1 hLag
      rw [indicator_of_mem ht,
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x z.1 z.2
          (fun hl => (not_le_of_gt hb) hl.2)]
      simp
    · rw [indicator_of_notMem ht, inner_zero_right]
  · rw [indicator_of_notMem hs, inner_zero_left]

end Rows

section TimeMoments

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

omit [IsProbabilityMeasure P] in
private theorem integral_sq_of_ae_eq_Lp {X : Ω → ℝ} {F : Lp ℝ 2 P}
    (hX : X =ᵐ[P] F) : (∫ ω, X ω ^ 2 ∂P) = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX] with ω h
  change X ω ^ 2 = inner ℝ (F ω) (F ω)
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem exists_joint_centeredProduct_of_rows
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℝ} (hT : 0 ≤ T)
    (f : Fin 2 → ℝ → cylindricalIntervalClosure Y) (Z : Fin 2 → ℝ × Ω → ℝ)
    (hfCont : ∀ i, ContinuousOn (f i) (Icc (0 : ℝ) T))
    (hMeasZ : ∀ i, Measurable (Z i))
    (hTest : ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => Z i (t, ω)) =ᵐ[P] hW.cylindricalIntegration (f i t)) :
    ∃ Q : ℝ × Ω → ℝ, Measurable Q ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ ω, Q (t, ω) =
        Z 0 (t, ω) * Z 1 (t, ω) - ∫ ξ, Z 0 (t, ξ) * Z 1 (t, ξ) ∂P) ∧
      ∀ t ∈ Icc (0 : ℝ) T, (fun ω => Q (t, ω)) =ᵐ[P]
        hW.centeredCylindricalProduct (f 0 t) (f 1 t) := by
  let D := Icc (0 : ℝ) T
  let c := projIcc (0 : ℝ) T hT
  let g (t : ℝ) := inner ℝ (f 0 (c t)) (f 1 (c t))
  have hg : Continuous g := by
    have h0 : Continuous (fun t : D => f 0 t) :=
      continuousOn_iff_continuous_domRestrict.1 (hfCont 0)
    have h1 : Continuous (fun t : D => f 1 t) :=
      continuousOn_iff_continuous_domRestrict.1 (hfCont 1)
    exact (h0.inner h1).comp continuous_projIcc
  have hProj (t : ℝ) (ht : t ∈ D) : g t = inner ℝ (f 0 t) (f 1 t) := by
    have ht' : (c t : ℝ) = t := by
      change (projIcc (0 : ℝ) T hT t : ℝ) = t
      rw [coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
    simp only [g, ht']
  let Q (u : ℝ × Ω) := Z 0 u * Z 1 u - g u.1
  let V (t : ℝ) := hW.centeredCylindricalProduct (f 0 t) (f 1 t)
  have hMean (t : ℝ) (ht : t ∈ D) : (∫ ω, Z 0 (t, ω) * Z 1 (t, ω) ∂P) = g t := by
    rw [hProj t ht]
    exact (integral_congr_ae ((hTest 0 t ht).mul (hTest 1 t ht))).trans
      (hW.integral_mul_cylindricalIntegration (f 0 t) (f 1 t))
  have hMeasQ : Measurable Q := ((hMeasZ 0).mul (hMeasZ 1)).sub (hg.measurable.comp measurable_fst)
  have hAe (t : ℝ) (ht : t ∈ D) : (fun ω => Q (t, ω)) =ᵐ[P] V t := by
    filter_upwards [hTest 0 t ht, hTest 1 t ht, hW.ae_centeredCylindricalProduct (f 0 t) (f 1 t)]
      with ω h0 h1 hω
    change Z 0 (t, ω) * Z 1 (t, ω) - g t = V t ω
    rw [h0, h1, hProj t ht, hω]
  refine ⟨Q, hMeasQ, fun t ht ω => ?_, hAe⟩
  change Z 0 (t, ω) * Z 1 (t, ω) - g t = _
  rw [← hMean t ht]

private theorem quadraticProductMoments_of_joint
    {T R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {V : ℝ → Lp ℝ 2 P} (hVCont : ContinuousOn V (Icc (0 : ℝ) T))
    {Q : ℝ × Ω → ℝ} (hMeasQ : Measurable Q)
    (hAe : ∀ t ∈ Icc (0 : ℝ) T, (fun ω => Q (t, ω)) =ᵐ[P] V t)
    (hV : ∀ t ∈ Icc (0 : ℝ) T, ‖V t‖ ^ 2 ≤ M)
    (hZero : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
      inner ℝ (V s) (V t) = 0) :
    (∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun ω => Q (t, ω)) 2 P ∧ (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
      (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
    ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
      MemLp (fun ω => ∫ t in a..b, Q (t, ω)) 2 P ∧
      (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M := by
  let D := Icc (0 : ℝ) T
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨MemLp.ae_eq (hAe t ht).symm (Lp.memLp (V t)),
      (integral_sq_of_ae_eq_Lp (hAe t ht)).trans_le (hV t ht)⟩
  · intro s hs t ht hGap
    have hEq : (fun ω => Q (s, ω) * Q (t, ω)) =ᵐ[P] fun ω => V s ω * V t ω :=
      (hAe s hs).mul (hAe t ht)
    exact (integral_congr_ae hEq).trans
      (by simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using
        hZero s hs t ht hGap)
  · intro a b ha hab hb
    let η : Measure ℝ := volume.restrict (Ioc a b)
    have hSub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ D := ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hInt : Integrable V η :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        ((hVCont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    have hAeη : ∀ᵐ t ∂η, (fun ω => Q (t, ω)) =ᵐ[P] V t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      exact hAe t (hSub t ht)
    obtain ⟨hProd, hEq⟩ := integrable_and_ae_integral_eq_integral_Lp_two_of_joint hInt hMeasQ hAeη
    have hTimeEq : (fun ω => ∫ t in a..b, Q (t, ω)) =ᵐ[P]
        ((∫ t in Ioc a b, V t : Lp ℝ 2 P) : Ω → ℝ) := by
      simpa only [intervalIntegral.integral_of_le hab] using hEq
    have hBound : ‖∫ t in Ioc a b, V t‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * M := by
      refine norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hM hInt
        (fun t ht => hV t (hSub t ht)) (fun s hs t ht => hZero s (hSub s hs) t (hSub t ht))
    exact ⟨hProd.prod_left_ae.mono fun _ h =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h,
      MemLp.ae_eq hTimeEq.symm (Lp.memLp _), (integral_sq_of_ae_eq_Lp hTimeEq).trans_le hBound⟩

end TimeMoments

private theorem continuousOn_clm₂_comp
    {A H L : Type*} [TopologicalSpace A] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (B : H →L[ℝ] H →L[ℝ] L) (f g : A → H) {s : Set A}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => B (f x) (g x)) s :=
  (B.continuous.comp_continuousOn hf).clm_apply hg

section Curvature

variable {n : ℕ} {𝔤 E Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Order-zero second moments for centered products of two actual
curvature bands. The time integral gains the narrower lag bandwidth.
All samplewise equalities and limits are on the original Wiener space. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvature_quadraticBand_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ) (N : Fin 2 → ℝ), (∀ i, 0 < N i) →
      ∀ (x : Fin 2 → Torus2) (v : Fin 2 → OneFormVal 𝔤),
      let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
      let M := 2 * (‖v 0‖ ^ 2 * (C * G ^ 2)) * (‖v 1‖ ^ 2 * (C * G ^ 2))
      ∃ (X : Fin 2 → ℝ × Ω → OneFormVal 𝔤) (Q : ℝ × Ω → ℝ),
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (w ω)
            (lagLocalizedCovariantHeatKernel q ρ χ ε (N i) t (x i)) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (t, ω)))) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ ω, Q (t, ω) =
            inner ℝ (v 0) (X 0 (t, ω)) * inner ℝ (v 1) (X 1 (t, ω)) -
            ∫ ξ, inner ℝ (v 0) (X 0 (t, ξ)) * inner ℝ (v 1) (X 1 (t, ξ)) ∂P) ∧
          MemLp (fun ω => Q (t, ω)) 2 P ∧ (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
          (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
          MemLp (fun ω => ∫ t in a..b, Q (t, ω)) 2 P ∧
          (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M := by
  intro G
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedCurvature_le hκ hT hq
  obtain ⟨_, _, hContinuity⟩ :=
    hI.exists_continuous_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  obtain ⟨_, _, hVersion⟩ :=
    hI.exists_measurable_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN x v R M
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  let D := Icc (0 : ℝ) T
  let J (i : Fin 2) (t : ℝ) := lagLocalizedCovariantHeatKernel q ρ χ ε (N i) t (x i)
  choose F X hX hRows hFixed hRaw _hTime using
    fun i : Fin 2 => hVersion hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  choose F' hCont hRows' _hTime' using
    fun i : Fin 2 => hContinuity hρ hχsmooth hχ hSupp ε (N i) (hN i) (x i)
  have hF (i : Fin 2) (t : ℝ) (ht : t ∈ D) : F i t = F' i t :=
    funext fun j => Subtype.ext (Lp.ext ((hRows i t ht j).trans (hRows' i t ht j).symm))
  let f (i : Fin 2) (t : ℝ) := cylindricalVectorTest (F i t) (innerSL ℝ (v i))
  have hfCont (i : Fin 2) : ContinuousOn (f i) D := by
    change ContinuousOn (fun t => ∑ j : I, (innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j) •
      F i t j) D
    refine continuousOn_finsetSum _ fun j _ => ?_
    have h : ContinuousOn (fun t => F i t j) D :=
      (hCont i j).congr (fun t ht => congrFun (hF i t ht) j)
    exact h.const_smul ((innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j))
  have hf (i : Fin 2) (t : ℝ) (ht : t ∈ D) :
      (f i t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        (J i t z.1 z.2).adjoint (v i)) :=
    ae_cylindricalVectorTest_eq_adjoint (J i t) 0 t (F i t) (v i) (hRows i t ht)
  have hfSq (i : Fin 2) (t : ℝ) (ht : t ∈ D) : ‖f i t‖ ^ 2 ≤ ‖v i‖ ^ 2 * (C * G ^ 2) :=
    norm_sq_testedKernelRow_le (mul_nonneg hC.le (sq_nonneg _)) (hf i t ht)
      (hVar hρ hχ hSupp ε (N i) (hN i) t ht (x i))
  let Z (i : Fin 2) (u : ℝ × Ω) := (innerSL ℝ (v i)) (X i u)
  let V (t : ℝ) := hW.centeredCylindricalProduct (f 0 t) (f 1 t)
  have hTest (i : Fin 2) (t : ℝ) (ht : t ∈ D) :
      (fun ω => Z i (t, ω)) =ᵐ[P] hW.cylindricalIntegration (f i t) := by
    have h : (fun ω => Z i (t, ω)) =ᵐ[P]
        fun ω => (innerSL ℝ (v i)) (hW.cylindricalVectorIntegral (F i t) ω) :=
      (hFixed i t ht).mono (fun _ h => congrArg (innerSL ℝ (v i)) h)
    exact h.trans (hW.ae_apply_cylindricalVectorIntegral (F i t) (innerSL ℝ (v i)))
  have hV (t : ℝ) (ht : t ∈ D) : ‖V t‖ ^ 2 ≤ M := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
      (norm_centeredProductLp_le hW (f 0 t) (f 1 t))
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hfSq 0 t ht) (by norm_num))
      (hfSq 1 t ht) (sq_nonneg _) (by dsimp only [G]; positivity))
  have hLater (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D) (i j : Fin 2)
      (hGap : 16 * (N j ^ 2)⁻¹ < t - s) : inner ℝ (f i s) (f j t) = 0 :=
    inner_eq_zero_of_later_lagLocalized_test q (J i s) ρ hSupp ε (hN j) (x j) (v i) (v j)
      (hf i s hs) (hf j t ht) hGap
  have hOrdered (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < t - s) : inner ℝ (V s) (V t) = 0 := by
    rcases le_total ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹) with hl | hl
    · have h : 16 * (N 0 ^ 2)⁻¹ < t - s := by
        simpa only [R, min_eq_left hl] using hGap
      change inner ℝ (hW.centeredCylindricalProduct (f 0 s) (f 1 s))
        (hW.centeredCylindricalProduct (f 0 t) (f 1 t)) = _
      rw [hW.inner_centeredCylindricalProduct, hLater s hs t ht 0 0 h, hLater s hs t ht 1 0 h,
        zero_mul, mul_zero, add_zero]
    · have h : 16 * (N 1 ^ 2)⁻¹ < t - s := by
        simpa only [R, min_eq_right hl] using hGap
      change inner ℝ (hW.centeredCylindricalProduct (f 0 s) (f 1 s))
        (hW.centeredCylindricalProduct (f 0 t) (f 1 t)) = _
      rw [hW.inner_centeredCylindricalProduct, hLater s hs t ht 0 1 h, hLater s hs t ht 1 1 h,
        zero_mul, mul_zero, add_zero]
  have hZero (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < |t - s|) : inner ℝ (V s) (V t) = 0 := by
    rcases le_total s t with h | h
    · exact hOrdered s hs t ht (by simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hGap)
    · rw [real_inner_comm (V t) (V s)]
      exact hOrdered t ht s hs (by simpa only [abs_of_nonpos (sub_nonpos.2 h), neg_sub] using hGap)
  have hMeasZ (i : Fin 2) : Measurable (Z i) :=
    (innerSL ℝ (v i)).continuous.measurable.comp (hX i)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨Q, hMeasQ, hValue, hAe⟩ :=
    exists_joint_centeredProduct_of_rows hW hI.1.1.le f Z hfCont hMeasZ hTest
  have hVCont : ContinuousOn V D :=
    continuousOn_clm₂_comp hW.centeredCylindricalProduct (f 0) (f 1) (s := D) (hfCont 0) (hfCont 1)
  obtain ⟨hPoint, hCov, hInt⟩ :=
    quadraticProductMoments_of_joint hR hM hVCont hMeasQ hAe hV hZero
  exact ⟨X, Q, hX, hMeasQ, hRaw, fun t ht => ⟨hValue t ht, hPoint t ht⟩, hCov, hInt⟩

end Curvature

end YangMillsGlobal
