/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.SecondChaosMoments
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

import Mathlib.Data.Fin.VecNotation

/-!
# Assembly of quadratic cylindrical band moments

This internal estimate combines continuous realized rows, exact lag
support, and the squared kernel bound. The Wick covariance determines
the second moment of the time integral, and the second-chaos estimate
preserves that time gain at every finite moment order.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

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

section Moments

variable {Y Ω : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual Y}

private theorem inner_centeredPairLp (hW : IsCylindricalWiener 𝓕 P W)
    (f g u v : cylindricalIntervalClosure Y) :
    inner ℝ (hW.centeredPairLp f g) (hW.centeredPairLp u v) =
      inner ℝ f u * inner ℝ g v + inner ℝ f v * inner ℝ g u := by
  rw [L2.inner_def]
  calc
    _ = ∫ ω, (hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω - inner ℝ f g) *
        (hW.cylindricalIntegration u ω * hW.cylindricalIntegration v ω - inner ℝ u v) ∂P := by
      apply integral_congr_ae
      filter_upwards [hW.ae_centeredPairLp f g, hW.ae_centeredPairLp u v] with ω hf hu
      rw [hf, hu, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = _ := hW.integral_centeredPair_mul_centeredPair_cylindricalIntegration ![f, g, u, v]

private theorem continuous_centeredPairLp (hW : IsCylindricalWiener 𝓕 P W) :
    Continuous (fun u : cylindricalIntervalClosure Y × cylindricalIntervalClosure Y =>
      hW.centeredPairLp u.1 u.2) := by
  let U := cylindricalIntervalClosure Y × cylindricalIntervalClosure Y
  let Z (u : U) := hW.centeredPairLp u.1 u.2
  let K (u v : U) := inner ℝ u.1 v.1 * inner ℝ u.2 v.2 + inner ℝ u.1 v.2 * inner ℝ u.2 v.1
  have hInner (u v : U) : inner ℝ (Z u) (Z v) = K u v :=
    inner_centeredPairLp hW u.1 u.2 v.1 v.2
  have hK {f g : U → U} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun u => K (f u) (g u)) :=
    ((hf.fst.inner hg.fst).mul (hf.snd.inner hg.snd)).add
      ((hf.fst.inner hg.snd).mul (hf.snd.inner hg.fst))
  apply continuous_iff_continuousAt.2
  intro v
  have heq (u : U) : ‖Z u - Z v‖ ^ 2 = K u u - K u v - K v u + K v v := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [hInner]
    ring
  have hc : Continuous (fun u => K u u - K u v - K v u + K v v) :=
    (((hK continuous_id continuous_id).sub (hK continuous_id continuous_const)).sub
      (hK continuous_const continuous_id)).add continuous_const
  have hd : Continuous (fun u => dist (Z u) (Z v)) := by
    apply (Real.continuous_sqrt.comp hc).congr
    intro u
    change Real.sqrt (K u u - K u v - K v u + K v v) = _
    rw [← heq, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto Z (𝓝 v) (𝓝 (Z v))
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_self] using hd.tendsto v)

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
        hW.centeredPairLp (f 0 t) (f 1 t) := by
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
  let V (t : ℝ) := hW.centeredPairLp (f 0 t) (f 1 t)
  have hMean (t : ℝ) (ht : t ∈ D) : (∫ ω, Z 0 (t, ω) * Z 1 (t, ω) ∂P) = g t := by
    rw [hProj t ht]
    exact (integral_congr_ae ((hTest 0 t ht).mul (hTest 1 t ht))).trans
      (hW.integral_mul_cylindricalIntegration (f 0 t) (f 1 t))
  have hMeasQ : Measurable Q := ((hMeasZ 0).mul (hMeasZ 1)).sub (hg.measurable.comp measurable_fst)
  have hAe (t : ℝ) (ht : t ∈ D) : (fun ω => Q (t, ω)) =ᵐ[P] V t := by
    filter_upwards [hTest 0 t ht, hTest 1 t ht, hW.ae_centeredPairLp (f 0 t) (f 1 t)]
      with ω h0 h1 hω
    change Z 0 (t, ω) * Z 1 (t, ω) - g t = V t ω
    rw [h0, h1, hProj t ht, hω]
  refine ⟨Q, hMeasQ, fun t ht ω => ?_, hAe⟩
  change Z 0 (t, ω) * Z 1 (t, ω) - g t = _
  rw [← hMean t ht]

private theorem norm_sq_centeredPairLp_le (hW : IsCylindricalWiener 𝓕 P W)
    (f g : cylindricalIntervalClosure Y) :
    ‖hW.centeredPairLp f g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg (inner ℝ f g)) (by positivity :
    0 ≤ ‖f‖ * ‖g‖)).2 (abs_real_inner_le_norm f g)
  rw [sq_abs, mul_pow] at h
  rw [← real_inner_self_eq_norm_sq, inner_centeredPairLp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm f g, ← sq]
  linarith only [h]

private theorem moment_of_ae_eq_secondChaos
    (hW : IsCylindricalWiener 𝓕 P W) {X : Ω → ℝ} {Z : Lp ℝ 2 P}
    (hX : X =ᵐ[P] Z) (hZ : Z ∈ hW.secondChaos) {M : ℝ} (hM : ‖Z‖ ^ 2 ≤ M)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * Real.sqrt M) := by
  have hnorm : ‖Z‖ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hM
  have hmoment : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (24 * p * Real.sqrt M) := by
    rw [eLpNorm_congr_ae hX]
    exact (hW.eLpNorm_le_of_mem_secondChaos hZ hp).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  exact ⟨memLp_iff.2 (hmoment.trans_lt ENNReal.ofReal_lt_top), hmoment⟩

/-- An internal assembly lemma for quadratic bands of a realized deterministic
kernel on one Wiener space. Its interval estimate uses the narrower lag band. -/
theorem IsCylindricalWiener.exists_measurable_lagLocalized_quadraticBandMoments
    [MeasurableSpace Y] [BorelSpace Y] (hW : IsCylindricalWiener 𝓕 P W)
    {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε : ℝ)
    {N : Fin 2 → ℝ} (hN : ∀ i, 0 < N i) (x : Fin 2 → Torus2) (v : Fin 2 → Y)
    (F : Fin 2 → ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (X : Fin 2 → ℝ × Ω → Y) (hX : ∀ i, Measurable (X i))
    (hCont : ∀ i j, ContinuousOn (fun t => F i t j) (Icc (0 : ℝ) T))
    (hRows : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      (F i t j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε (N i) t (x i)) j 0 t)
    (hFixed : ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => X i (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral (F i t))
    (hVar : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε (N i) t (x i) s y‖ₑ ^ 2) ≤ ENNReal.ofReal U) :
    let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
    let M := 2 * (‖v 0‖ ^ 2 * U) * (‖v 1‖ ^ 2 * U)
    ∃ Q : ℝ × Ω → ℝ, Measurable Q ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (∀ ω, Q (t, ω) =
          inner ℝ (v 0) (X 0 (t, ω)) * inner ℝ (v 1) (X 1 (t, ω)) -
          ∫ ξ, inner ℝ (v 0) (X 0 (t, ξ)) * inner ℝ (v 1) (X 1 (t, ξ)) ∂P) ∧
        (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M ∧
        ∀ p : ℝ, 1 ≤ p →
          MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
          eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (24 * p * Real.sqrt M)) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
        (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
        (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M ∧
        ∀ p : ℝ, 1 ≤ p →
          MemLp (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ∧
          eLpNorm (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (24 * p * Real.sqrt ((b - a) * min (b - a) (2 * R) * M)) := by
  intro R M
  let I := Fin (Module.finrank ℝ Y)
  let D := Icc (0 : ℝ) T
  let J (i : Fin 2) (t : ℝ) := lagLocalizedCovariantHeatKernel K ρ χ ε (N i) t (x i)
  let f (i : Fin 2) (t : ℝ) := cylindricalVectorTest (F i t) (innerSL ℝ (v i))
  have hfCont (i : Fin 2) : ContinuousOn (f i) D := by
    change ContinuousOn (fun t => ∑ j : I, (innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j) •
      F i t j) D
    exact continuousOn_finsetSum _ fun j _ =>
      (hCont i j).const_smul ((innerSL ℝ (v i)) (stdOrthonormalBasis ℝ Y j))
  have hf (i : Fin 2) (t : ℝ) (ht : t ∈ D) :
      (f i t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z : ℝ × Torus2 =>
        (J i t z.1 z.2).adjoint (v i)) :=
    ae_cylindricalVectorTest_eq_adjoint (J i t) 0 t (F i t) (v i) (hRows i t ht)
  let Z (i : Fin 2) (u : ℝ × Ω) := (innerSL ℝ (v i)) (X i u)
  let V (t : ℝ) := hW.centeredPairLp (f 0 t) (f 1 t)
  have hMeasZ (i : Fin 2) : Measurable (Z i) :=
    (innerSL ℝ (v i)).continuous.measurable.comp (hX i)
  have hTest (i : Fin 2) (t : ℝ) (ht : t ∈ D) :
      (fun ω => Z i (t, ω)) =ᵐ[P] hW.cylindricalIntegration (f i t) := by
    have h : (fun ω => Z i (t, ω)) =ᵐ[P]
        fun ω => (innerSL ℝ (v i)) (hW.cylindricalVectorIntegral (F i t) ω) :=
      (hFixed i t ht).mono (fun _ h => congrArg (innerSL ℝ (v i)) h)
    exact h.trans (hW.ae_apply_cylindricalVectorIntegral (F i t) (innerSL ℝ (v i)))
  obtain ⟨Q, hMeasQ, hValue, hAe⟩ :=
    exists_joint_centeredProduct_of_rows hW hT f Z hfCont hMeasZ hTest
  have hVCont : ContinuousOn V D :=
    (continuous_centeredPairLp hW).comp_continuousOn ((hfCont 0).prodMk (hfCont 1))
  have hChaos (t : ℝ) : V t ∈ hW.secondChaos :=
    hW.centeredPairLp_mem_secondChaos (f 0 t) (f 1 t)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hV (t : ℝ) (ht : t ∈ D) : ‖V t‖ ^ 2 ≤ M := by
    have hfSq (i : Fin 2) : ‖f i t‖ ^ 2 ≤ ‖v i‖ ^ 2 * U :=
      norm_sq_testedKernelRow_le hU (hf i t ht) (hVar i t ht)
    exact (norm_sq_centeredPairLp_le hW (f 0 t) (f 1 t)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hfSq 0) (by norm_num))
        (hfSq 1) (sq_nonneg _) (by positivity))
  have hLater (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D) (i j : Fin 2)
      (hGap : 16 * (N j ^ 2)⁻¹ < t - s) : inner ℝ (f i s) (f j t) = 0 :=
    inner_eq_zero_of_later_lagLocalized_test K (J i s) ρ hSupp ε (hN j) (x j) (v i) (v j)
      (hf i s hs) (hf j t ht) hGap
  have hOrdered (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < t - s) : inner ℝ (V s) (V t) = 0 := by
    change inner ℝ (hW.centeredPairLp (f 0 s) (f 1 s))
      (hW.centeredPairLp (f 0 t) (f 1 t)) = _
    rw [inner_centeredPairLp]
    rcases le_total ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹) with hl | hl
    · have h : 16 * (N 0 ^ 2)⁻¹ < t - s := by
        simpa only [R, min_eq_left hl] using hGap
      rw [hLater s hs t ht 0 0 h, hLater s hs t ht 1 0 h, zero_mul, mul_zero, add_zero]
    · have h : 16 * (N 1 ^ 2)⁻¹ < t - s := by
        simpa only [R, min_eq_right hl] using hGap
      rw [hLater s hs t ht 0 1 h, hLater s hs t ht 1 1 h, zero_mul, mul_zero, add_zero]
  have hZero (s : ℝ) (hs : s ∈ D) (t : ℝ) (ht : t ∈ D)
      (hGap : R < |t - s|) : inner ℝ (V s) (V t) = 0 := by
    rcases le_total s t with h | h
    · exact hOrdered s hs t ht (by simpa only [abs_of_nonneg (sub_nonneg.2 h)] using hGap)
    · rw [real_inner_comm (V t) (V s)]
      exact hOrdered t ht s hs (by simpa only [abs_of_nonpos (sub_nonpos.2 h), neg_sub] using hGap)
  refine ⟨Q, hMeasQ, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hValue t ht, (integral_sq_of_ae_eq_Lp (hAe t ht)).trans_le (hV t ht),
      fun p hp => moment_of_ae_eq_secondChaos hW (hAe t ht) (hChaos t) (hV t ht) hp⟩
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
    have hChaosInt : (∫ t, V t ∂η) ∈ hW.secondChaos :=
      hW.integral_mem_secondChaos hInt (ae_of_all _ hChaos)
    exact ⟨hProd.prod_left_ae.mono fun _ h =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h,
      (integral_sq_of_ae_eq_Lp hTimeEq).trans_le hBound,
      fun p hp => moment_of_ae_eq_secondChaos hW hTimeEq hChaosInt hBound hp⟩

end Moments

end YangMillsGlobal
