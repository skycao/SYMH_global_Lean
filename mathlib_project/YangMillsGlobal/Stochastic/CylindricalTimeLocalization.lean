/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
public import YangMillsGlobal.Stochastic.CylindricalKernelInitialRegulator
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.YMFlow.Bracket

/-!
# Lag localization and terminal-time integration

For a fixed noise tuple, its narrowest lag window bounds the size of the
terminal-time support. Cauchy–Schwarz on that support and Tonelli give
the deterministic gain in the variance of an integrated kernel.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem sq_lintegral_le_mul_lintegral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (g := fun _ => 1) aemeasurable_const
  have h₂ : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => by
    exact_mod_cast ENNReal.rpow_natCast x 2
  simp only [Pi.mul_apply, mul_one, h₂, one_pow, lintegral_const, one_mul] at h
  calc
    _ ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ univ) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
        mul_comm]

/-- Cauchy–Schwarz in terminal time uses only the intersection of the
integration interval with the lag band for the fixed noise tuple. -/
theorem sq_setLIntegral_Ioc_le_of_timeBand
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a b s R : ℝ}
    (hzero : ∀ t ∈ Ioc a b, R < |t - s| → f t = 0) :
    (∫⁻ t in Ioc a b, f t) ^ 2 ≤
      ENNReal.ofReal (min (b - a) (2 * R)) * ∫⁻ t in Ioc a b, f t ^ 2 := by
  let U := Ioc a b
  let V := U ∩ Icc (s - R) (s + R)
  have hU : MeasurableSet U := measurableSet_Ioc
  have hV : MeasurableSet V := hU.inter measurableSet_Icc
  have hEq : (∫⁻ t in U, f t) = ∫⁻ t in V, f t := by
    rw [← lintegral_indicator hU, ← lintegral_indicator hV]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ U
    · by_cases hband : t ∈ Icc (s - R) (s + R)
      · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ V from ⟨ht, hband⟩)]
      · rw [indicator_of_mem ht, indicator_of_notMem (show t ∉ V from fun h => hband h.2)]
        refine hzero t ht (lt_of_not_ge fun h => hband ?_)
        obtain ⟨h₁, h₂⟩ := abs_le.1 h
        exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ V from fun h => ht h.1)]
  have hlen₁ : volume V ≤ ENNReal.ofReal (b - a) := by
    rw [← Real.volume_Ioc]
    exact measure_mono inter_subset_left
  have hlen₂ : volume V ≤ ENNReal.ofReal (2 * R) := by
    rw [show 2 * R = (s + R) - (s - R) by ring, ← Real.volume_Icc]
    exact measure_mono inter_subset_right
  have hlen : volume V ≤ ENNReal.ofReal (min (b - a) (2 * R)) := by
    rcases le_total (b - a) (2 * R) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  change (∫⁻ t in U, f t) ^ 2 ≤ _
  rw [hEq]
  refine (sq_lintegral_le_mul_lintegral_sq (μ := volume.restrict V) hf.aemeasurable).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' hlen (lintegral_mono_set inter_subset_left)

/-- The deterministic gain for a single time band, on any noise measure.
Both interval lengths are measured in the actual terminal-time volume. -/
theorem lintegral_sq_setLIntegral_Ioc_le_of_timeBand
    {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {k : Z × ℝ → ℝ≥0∞} (hk : Measurable k) {a b R : ℝ} (s : Z → ℝ)
    (hzero : ∀ z t, t ∈ Ioc a b → R < |t - s z| → k (z, t) = 0)
    (U : ℝ≥0∞) (hU : ∀ t ∈ Ioc a b, (∫⁻ z, k (z, t) ^ 2 ∂ν) ≤ U) :
    (∫⁻ z, (∫⁻ t in Ioc a b, k (z, t)) ^ 2 ∂ν) ≤
      ENNReal.ofReal (b - a) * ENNReal.ofReal (min (b - a) (2 * R)) * U := by
  let M := ENNReal.ofReal (min (b - a) (2 * R))
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hm : Measurable (fun p : Z × ℝ => k p ^ (2 : ℕ)) := hk.pow_const _
  have ht : Measurable (fun z => ∫⁻ t, k (z, t) ^ (2 : ℕ) ∂μ) :=
    hm.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ z, M * (∫⁻ t, k (z, t) ^ 2 ∂μ) ∂ν := by
      refine lintegral_mono fun z => ?_
      exact sq_setLIntegral_Ioc_le_of_timeBand (hk.comp measurable_prodMk_left) (hzero z)
    _ = M * (∫⁻ t, ∫⁻ z, k (z, t) ^ 2 ∂ν ∂μ) := by
      rw [lintegral_const_mul M ht]
      congr 1
      exact lintegral_lintegral_swap hm.aemeasurable
    _ ≤ M * (∫⁻ _ : ℝ, U ∂μ) := by
      refine mul_le_mul' (le_refl M) (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with t ht
      exact hU t ht
    _ = _ := by
      rw [lintegral_const, show μ univ = ENNReal.ofReal (b - a) by
        change (volume.restrict (Ioc a b)) univ = _
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]]
      dsimp only [M]
      ac_rfl

/-- The shortest of a nonempty finite family of lag windows gives the
gain of the largest scale. Only the upper edge of each support band is
needed for this estimate. -/
theorem lintegral_sq_setLIntegral_Ioc_le_of_timeLocalization
    {ι Z : Type*} [Finite ι] [Nonempty ι] [MeasurableSpace Z]
    {ν : Measure Z} [SFinite ν] {k : Z × ℝ → ℝ≥0∞} (hk : Measurable k)
    {a b C₀ : ℝ} (hab : a ≤ b) (hC₀ : 1 ≤ C₀)
    (N : ι → ℝ) (hN : ∀ j, 0 < N j) (s : Z → ι → ℝ)
    (hzero : ∀ z t, t ∈ Ioc a b → ∀ j, C₀ * ((N j) ^ 2)⁻¹ < |t - s z j| →
      k (z, t) = 0)
    (U : ℝ≥0∞) (hU : ∀ t ∈ Ioc a b, (∫⁻ z, k (z, t) ^ 2 ∂ν) ≤ U) :
    ∃ j : ι, 0 < N j ∧ (∀ i, N i ≤ N j) ∧
      (∫⁻ z, (∫⁻ t in Ioc a b, k (z, t)) ^ 2 ∂ν) ≤
        ENNReal.ofReal (2 * C₀) * ENNReal.ofReal (b - a) *
          ENNReal.ofReal (min (b - a) ((N j) ^ 2)⁻¹) * U := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image N Finset.univ_nonempty
  refine ⟨j, hN j, fun i => hj i (Finset.mem_univ _), ?_⟩
  let δ := ((N j) ^ 2)⁻¹
  have hconst : 0 ≤ 2 * C₀ := by linarith
  have hmin : min (b - a) (2 * (C₀ * δ)) ≤ (2 * C₀) * min (b - a) δ := by
    rw [mul_min_of_nonneg _ _ hconst]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (le_mul_of_one_le_left (sub_nonneg.2 hab) (by linarith))
    · simpa only [mul_assoc] using (min_le_right (b - a) (2 * (C₀ * δ)))
  calc
    _ ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal (min (b - a) (2 * (C₀ * δ))) * U :=
      lintegral_sq_setLIntegral_Ioc_le_of_timeBand hk (R := C₀ * δ) (fun z => s z j)
        (fun z t ht => hzero z t ht j) U hU
    _ ≤ ENNReal.ofReal (b - a) *
        (ENNReal.ofReal (2 * C₀) * ENNReal.ofReal (min (b - a) δ)) * U := by
      have h := ENNReal.ofReal_le_ofReal hmin
      rw [ENNReal.ofReal_mul hconst] at h
      exact mul_le_mul' (mul_le_mul' le_rfl h) (le_refl U)
    _ = _ := by
      dsimp only [δ]
      ac_rfl

/-- A real Hilbert-valued time integral gains the same restricted
bandwidth when values with separated times are orthogonal. -/
theorem norm_setIntegral_Ioc_sq_le_of_inner_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b R M : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hf : IntegrableOn f (Ioc a b) volume)
    (hbound : ∀ t ∈ Ioc a b, ‖f t‖ ^ 2 ≤ M)
    (hzero : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc a b, R < |t - s| → inner ℝ (f s) (f t) = 0) :
    ‖∫ t in Ioc a b, f t‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * M := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let δ := min (b - a) (2 * R)
  have hδ : 0 ≤ δ := le_min (sub_nonneg.2 hab) (by positivity)
  let V : E := ∫ t, f t ∂μ
  have hμ : μ univ = ENNReal.ofReal (b - a) := by
    change (volume.restrict (Ioc a b)) univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  let _ : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable f μ := hf
  have hRow (s : ℝ) (hs : s ∈ Ioc a b) :
      (∫ t, inner ℝ (f s) (f t) ∂μ) ≤ δ * M := by
    let U := Ioc a b ∩ Icc (s - R) (s + R)
    have hU : MeasurableSet U := measurableSet_Ioc.inter measurableSet_Icc
    have hlen₁ : volume U ≤ ENNReal.ofReal (b - a) := by
      rw [← Real.volume_Ioc]
      exact measure_mono inter_subset_left
    have hlen₂ : volume U ≤ ENNReal.ofReal (2 * R) := by
      rw [show 2 * R = (s + R) - (s - R) by ring, ← Real.volume_Icc]
      exact measure_mono inter_subset_right
    have hlen : volume U ≤ ENNReal.ofReal δ := by
      dsimp only [δ]
      rcases le_total (b - a) (2 * R) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    have hVol : μ.real U ≤ δ := by
      change ((volume.restrict (Ioc a b)) U).toReal ≤ δ
      rw [Measure.restrict_apply hU, inter_eq_left.2 inter_subset_left]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen).trans_eq
        (ENNReal.toReal_ofReal hδ)
    calc
      _ ≤ ∫ t, U.indicator (fun _ => M) t ∂μ := by
        apply integral_mono_ae (hInt.const_inner (f s)) ((integrable_const _).indicator hU)
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
          with t ht
        by_cases h : t ∈ U
        · rw [indicator_of_mem h]
          refine (real_inner_le_norm _ _).trans ?_
          nlinarith only [hbound s hs, hbound t ht, sq_nonneg (‖f s‖ - ‖f t‖)]
        · rw [indicator_of_notMem h, hzero s hs t ht]
          refine lt_of_not_ge fun hts => h ⟨ht, ?_⟩
          obtain ⟨h₁, h₂⟩ := abs_le.1 hts
          exact ⟨by linarith, by linarith⟩
      _ ≤ _ := by
        rw [integral_indicator_const M hU, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hVol hM
  change ‖V‖ ^ 2 ≤ (b - a) * δ * M
  rw [← real_inner_self_eq_norm_sq V, ← integral_inner hInt V]
  calc
    _ ≤ ∫ _t : ℝ, δ * M ∂μ := by
      apply integral_mono_ae (hInt.const_inner V) (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
        with s hs
      rw [real_inner_comm, ← integral_inner hInt (f s)]
      exact hRow s hs
    _ = _ := by
      rw [integral_const, measureReal_def, hμ, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
        smul_eq_mul, mul_assoc]

section HeatKernels

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem norm_sq_closedKernelRow_le [FiniteDimensional ℝ Y]
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t U : ℝ}
    (hU : 0 ≤ U) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hvar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤
      ENNReal.ofReal U) :
    ‖F‖ ^ 2 ≤ U := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := F
  let R := cylindricalKernelRowOn K j 0 t
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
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
  have hpt (s : ℝ) :
      (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Ioc (0 : ℝ) t).indicator (fun s => ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs]
      apply lintegral_mono
      intro y
      change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (cylindricalKernelRow K j) (s, y)‖ₑ ^ 2 ≤ _
      rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs)]
      have hn : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
        rw [cylindricalKernelRow_eq_adjoint]
        calc
          _ ≤ ‖(K s y).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
            (K s y).adjoint.le_opNorm _
          _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map,
            (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
      exact pow_le_pow_left' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hn) 2
    · rw [indicator_of_notMem hs]
      have hzero (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
  have hbound : ‖f‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal U := by
    rw [hF₂, hm, lintegral_prod _ hProd]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator measurableSet_Ioc]
    exact hvar
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hbound

/-- The lag-localized regularized linear kernel of Section 7, before
integration in the noise variable. -/
@[expose] noncomputable def lagLocalizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (ρ χ : ℝ → ℝ) (ε N t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2) : Y →L[ℝ] Y :=
  (rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) • K s y t x

/-- The cutoff of the `m = 0` linear kernel vanishes outside its exact
dyadic lag band. The statement also covers nonpositive lags. -/
theorem lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {χ : ℝ → ℝ} (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε N t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2)
    (hs : N ^ 2 * (t - s) ∉ Icc (1 / 16 : ℝ) 16) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y = 0 := by
  have hz : χ (N ^ 2 * (t - s)) = 0 := by
    by_contra h
    exact hs (hχ h)
  simp only [lagLocalizedCovariantHeatKernel, hz, mul_zero, zero_smul]

/-- A smooth profile supported in the lag window has zero derivative outside it. -/
private theorem deriv_cutoff_eq_zero_of_not_mem_Icc
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {x : ℝ} (hx : x ∉ Icc (1 / 16 : ℝ) 16) : deriv χ x = 0 := by
  have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    by_contra h
    exact hy (hSupp (show y ∈ Function.support χ from h))
  rw [hev.deriv_eq]
  exact deriv_const _ _

/-- On the lag band, the derivative of `rhoEps` is bounded by `32 * 1000! * N ^ 2`.
The constant does not depend on `ε`: the derivative is supported where `ε² ≤ u ≤ 2ε²`,
and the band gives `u ≥ (N ^ 2)⁻¹ / 16`. -/
theorem abs_deriv_rhoEps_le_of_scaled_mem_Icc
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε N u : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hu : N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16) :
    |deriv (rhoEps ρ ε) u| ≤ 32 * (Nat.factorial 1000 : ℝ) * N ^ 2 := by
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hε2 : 0 < ε ^ 2 := pow_pos hε _
  have hK0 : (0 : ℝ) ≤ (Nat.factorial 1000 : ℝ) := Nat.cast_nonneg _
  have hu0 : 0 < u := by
    by_contra h
    have h₁ : N ^ 2 * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h)
    exact not_le_of_gt (lt_of_le_of_lt h₁ (by norm_num : (0 : ℝ) < 1 / 16)) hu.1
  by_cases hz : deriv (rhoEps ρ ε) u = 0
  · rw [hz, abs_zero]
    positivity
  · have h₁ : ε ^ 2 < u := by
      by_contra h
      exact hz (deriv_rhoEps_eq_zero_of_mem_Icc hρ hε ⟨hu0.le, not_lt.1 h⟩)
    have h₂ : u < 2 * ε ^ 2 := by
      by_contra h
      exact hz (deriv_rhoEps_eq_zero_of_two_sq_le hρ hε (not_lt.1 h))
    have hder : |deriv ρ ((ε ^ 2)⁻¹ * u)| ≤ (Nat.factorial 1000 : ℝ) := by
      simpa only [iteratedDeriv_one] using
        hρ.2.2.2.2.2 1 (by norm_num) ((ε ^ 2)⁻¹ * u)
          (show (ε ^ 2)⁻¹ * u ∈ Ici (0 : ℝ) from
            mul_nonneg (inv_nonneg.2 hε2.le) hu0.le)
    have h₃ : N ^ 2 * u < N ^ 2 * (2 * ε ^ 2) := mul_lt_mul_of_pos_left h₂ hn
    have hinv : (ε ^ 2)⁻¹ ≤ 32 * N ^ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hε2).2 (by linarith [hu.1])
    rw [deriv_rhoEps_eq_sq_inv_mul_deriv hρ, abs_mul, abs_of_pos (inv_pos.2 hε2)]
    calc
      (ε ^ 2)⁻¹ * |deriv ρ ((ε ^ 2)⁻¹ * u)| ≤ (ε ^ 2)⁻¹ * (Nat.factorial 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hder (inv_pos.2 hε2).le
      _ ≤ (32 * N ^ 2) * (Nat.factorial 1000 : ℝ) := mul_le_mul_of_nonneg_right hinv hK0
      _ = _ := by ring

/-- Product rule for the scalar cutoff `u ↦ rhoEps ρ ε u * χ (N² u)`. -/
theorem hasDerivAt_rhoEps_mul_cutoff
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ε N u : ℝ) :
    HasDerivAt (fun v => rhoEps ρ ε v * χ (N ^ 2 * v))
      (deriv (rhoEps ρ ε) u * χ (N ^ 2 * u) +
        rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)) u := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) := hρ.1.comp (contDiff_const.mul contDiff_id)
  have h₁ : HasDerivAt (rhoEps ρ ε) (deriv (rhoEps ρ ε) u) u :=
    (hr.differentiable (by simp) u).hasDerivAt
  have hin : HasDerivAt (fun v : ℝ => N ^ 2 * v) (N ^ 2) u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (N ^ 2)
  have h₂ : HasDerivAt χ (deriv χ (N ^ 2 * u)) (N ^ 2 * u) :=
    (hχ.differentiable (by simp) (N ^ 2 * u)).hasDerivAt
  exact h₁.mul (h₂.comp u hin)

/-- The scalar derivative of the cutoff product is `O(N²)` with a constant independent of
`ε`, `N` and `u`, and vanishes off the closed lag band `N² u ∈ [1/16, 16]`. -/
theorem exists_abs_deriv_rhoEps_mul_cutoff_le
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ01 : ∀ v ≥ 0, χ v ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε N u : ℝ, 0 < ε → 0 < N →
      |deriv (fun v => rhoEps ρ ε v * χ (N ^ 2 * v)) u| ≤ C * N ^ 2 ∧
      (N ^ 2 * u ∉ Icc (1 / 16 : ℝ) 16 →
        deriv (fun v => rhoEps ρ ε v * χ (N ^ 2 * v)) u = 0) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv χ) (s := Icc (1 / 16 : ℝ) 16)
    (contDiff_infty_iff_deriv.1 hχ).2.continuous.continuousOn
  refine ⟨32 * (Nat.factorial 1000 : ℝ) + |B₀|, by positivity, ?_⟩
  intro ε N u hε hN
  have hn : 0 < N ^ 2 := pow_pos hN _
  rw [(hasDerivAt_rhoEps_mul_cutoff hρ hχ ε N u).deriv]
  by_cases hband : N ^ 2 * u ∈ Icc (1 / 16 : ℝ) 16
  · refine ⟨?_, fun h => absurd hband h⟩
    have hu0 : 0 < u := by
      by_contra h
      have h₁ : N ^ 2 * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h)
      exact not_le_of_gt (lt_of_le_of_lt h₁ (by norm_num : (0 : ℝ) < 1 / 16)) hband.1
    have hχ' : |χ (N ^ 2 * u)| ≤ 1 := by
      have h := hχ01 (N ^ 2 * u) (mul_pos hn hu0).le
      rw [abs_of_nonneg h.1]
      exact h.2
    have hr : rhoEps ρ ε u ∈ Icc (0 : ℝ) 1 :=
      hρ.2.1 _ (by
        rw [zpow_neg, zpow_ofNat]
        exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) hu0.le)
    have hr' : |rhoEps ρ ε u| ≤ 1 := by
      rw [abs_of_nonneg hr.1]
      exact hr.2
    have hd : |deriv χ (N ^ 2 * u)| ≤ |B₀| := by
      have h := hB₀ (N ^ 2 * u) hband
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_abs_self B₀)
    have hρ' := abs_deriv_rhoEps_le_of_scaled_mem_Icc hρ hε hN hband
    have t₁ : |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u)| ≤
        32 * (Nat.factorial 1000 : ℝ) * N ^ 2 := by
      rw [abs_mul]
      calc
        _ ≤ 32 * (Nat.factorial 1000 : ℝ) * N ^ 2 * 1 :=
          mul_le_mul hρ' hχ' (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have t₂ : |rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| ≤ |B₀| * N ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hn]
      calc
        _ ≤ 1 * (|B₀| * N ^ 2) :=
          mul_le_mul hr' (mul_le_mul_of_nonneg_right hd hn.le) (by positivity) zero_le_one
        _ = _ := one_mul _
    calc
      _ ≤ |deriv (rhoEps ρ ε) u * χ (N ^ 2 * u)| +
          |rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2)| := abs_add_le _ _
      _ ≤ 32 * (Nat.factorial 1000 : ℝ) * N ^ 2 + |B₀| * N ^ 2 := add_le_add t₁ t₂
      _ = _ := by ring
  · have hz₁ : χ (N ^ 2 * u) = 0 := by
      by_contra h
      exact hband (hSupp (show N ^ 2 * u ∈ Function.support χ from h))
    have hz₂ := deriv_cutoff_eq_zero_of_not_mem_Icc hSupp hband
    have hzero : deriv (rhoEps ρ ε) u * χ (N ^ 2 * u) +
        rhoEps ρ ε u * (deriv χ (N ^ 2 * u) * N ^ 2) = 0 := by
      rw [hz₁, hz₂]
      simp
    refine ⟨?_, fun _ => hzero⟩
    rw [hzero, abs_zero]
    positivity

/-- Product rule in terminal time for the actual lag-localized kernel at `u = t - s`,
given a terminal-time derivative of the underlying kernel. -/
theorem hasDerivAt_terminal_lagLocalizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε N : ℝ) {s t : ℝ} (x y : Torus2) {D : Y →L[ℝ] Y}
    (hK : HasDerivAt (fun r => K s y r x) D t) :
    HasDerivAt (fun r => lagLocalizedCovariantHeatKernel K ρ χ ε N r x s y)
      ((rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) • D +
        (deriv (rhoEps ρ ε) (t - s) * χ (N ^ 2 * (t - s)) +
          rhoEps ρ ε (t - s) * (deriv χ (N ^ 2 * (t - s)) * N ^ 2)) • K s y t x) t := by
  have hc := HasDerivAt.comp_sub_const t s (hasDerivAt_rhoEps_mul_cutoff hρ hχ ε N (t - s))
  exact hc.smul hK

/-- The vector action of the terminal-time product rule. -/
theorem hasDerivAt_terminal_lagLocalizedCovariantHeatKernel_apply
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε N : ℝ) {s t : ℝ} (x y : Torus2) {D : Y →L[ℝ] Y}
    (hK : HasDerivAt (fun r => K s y r x) D t) (v : Y) :
    HasDerivAt (fun r => lagLocalizedCovariantHeatKernel K ρ χ ε N r x s y v)
      ((rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) • D v +
        (deriv (rhoEps ρ ε) (t - s) * χ (N ^ 2 * (t - s)) +
          rhoEps ρ ε (t - s) * (deriv χ (N ^ 2 * (t - s)) * N ^ 2)) • K s y t x v) t := by
  have h := hasDerivAt_terminal_lagLocalizedCovariantHeatKernel K hρ hχ ε N x y hK
  have h' := (ContinuousLinearMap.apply ℝ Y v).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using h'

/-- `deriv` form of the terminal-time product rule. -/
theorem deriv_terminal_lagLocalizedCovariantHeatKernel
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε N : ℝ) {s t : ℝ} (x y : Torus2)
    (hK : DifferentiableAt ℝ (fun r => K s y r x) t) :
    deriv (fun r => lagLocalizedCovariantHeatKernel K ρ χ ε N r x s y) t =
      (rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) • deriv (fun r => K s y r x) t +
        (deriv (rhoEps ρ ε) (t - s) * χ (N ^ 2 * (t - s)) +
          rhoEps ρ ε (t - s) * (deriv χ (N ^ 2 * (t - s)) * N ^ 2)) • K s y t x :=
  (hasDerivAt_terminal_lagLocalizedCovariantHeatKernel K hρ hχ ε N x y hK.hasDerivAt).deriv

/-- Two localized closed rows are orthogonal whenever their terminal
times differ by more than the maximal width of the source-time support. -/
theorem inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows [FiniteDimensional ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε : ℝ) {N : ℝ} (hN : 0 < N) {t u : ℝ} (x : Torus2)
    {j k : Fin (Module.finrank ℝ Y)} {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t)
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N u x) k 0 u)
    (hgap : 16 * (N ^ 2)⁻¹ < |u - t|) :
    inner ℝ F G = 0 := by
  let tend (v : ℝ) (i : Fin (Module.finrank ℝ Y)) :=
    cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N v x) i 0 v
  have hzero (v : ℝ) (i : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2)
      (hz : N ^ 2 * (v - z.1) ∉ Icc (1 / 16 : ℝ) 16) : tend v i z = 0 := by
    let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) v
    change A.indicator
      (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N v x) i) z = 0
    by_cases h : z ∈ A
    · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint,
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N v x z.1 z.2 hz]
      simp
    · exact indicator_of_notMem h _
  have hr (v : ℝ) (z : ℝ × Torus2) (hz : N ^ 2 * (v - z.1) ∈ Icc (1 / 16 : ℝ) 16) :
      0 ≤ v - z.1 ∧ v - z.1 ≤ 16 * (N ^ 2)⁻¹ := by
    have hN₂ : 0 < N ^ 2 := pow_pos hN _
    have hn₀ : 0 ≤ N ^ 2 * (v - z.1) := (by norm_num : 0 ≤ (1 / 16 : ℝ)).trans hz.1
    refine ⟨nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hn₀) hN₂, ?_⟩
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hz.2)
  change inner ℝ (F : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hzF hzG
  change (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = tend t j z at hzF
  change (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) z = tend u k z at hzG
  rw [hzF, hzG]
  by_cases hz₁ : N ^ 2 * (t - z.1) ∈ Icc (1 / 16 : ℝ) 16
  · have hz₂ : N ^ 2 * (u - z.1) ∉ Icc (1 / 16 : ℝ) 16 := by
      intro hz
      obtain ⟨h₁, h₂⟩ := hr t z hz₁
      obtain ⟨h₃, h₄⟩ := hr u z hz
      exact (not_le_of_gt hgap) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hzero u k z hz₂, inner_zero_right]
  · rw [hzero t j z hz₁, inner_zero_left]

private theorem norm_lagLocalizedCovariantHeatKernel_le
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  have hmul : rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) ≤ 1 := calc
    _ ≤ 1 * χ (N ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hr.2 hc.1
    _ ≤ 1 := by simpa only [one_mul] using hc.2
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

variable [FiniteDimensional ℝ Y]

variable {𝔨 : Type*} [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨] in
/-- The scalar covariant heat band is bounded on the positive source slab
at each fixed cutoff scale. -/
theorem exists_norm_lagLocalizedCovariantHeatKernel_le
    (act : 𝔨 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} (hT : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsCovHeatKernel act T B K)
    (hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC, hSup⟩ := exists_norm_torusHeatKernel_le_small
  refine ⟨⟨C * (16 * N ^ 2), by positivity⟩, fun t ht s hs x y => ?_⟩
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hlag : 0 < t - s := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h))
    have hlag₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : (t - s)⁻¹ ≤ 16 * N ^ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hlag).2 (by nlinarith [hband.1])
    calc
      _ ≤ ‖K s y t x‖ := norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y
      _ ≤ torusHeatKernel (t - s) (x - y) :=
        Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew
          hK hs.1 (sub_pos.1 hlag) ht.2
          (fun r hr => hB r ⟨hs.1.trans hr.1, hr.2.le.trans ht.2⟩) y x
      _ ≤ C * (16 * N ^ 2) :=
        (le_abs_self _).trans ((hSup _ hlag hlag₁ _).trans
          (mul_le_mul_of_nonneg_left hInv hC))
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband,
      norm_zero]
    exact NNReal.coe_nonneg _

omit [FiniteDimensional ℝ Y] in
/-- A smooth kernel on the positive-time triangle has smooth localized source tails.
The lag support makes the localized kernel zero near and beyond the diagonal. -/
theorem kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel_of_contDiffOn
    [FiniteDimensional ℝ Y]
    {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K q.1 (torusProj q.2.1) q.2.2.1 (torusProj q.2.2.2))
      {q | 0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.2.1 ≤ T})
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let δ := (N ^ 2)⁻¹ / 32
  let A : Set (ℝ × X) := Ioo 0 (t : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((t : ℝ) - δ) ×ˢ univ
  let J (z : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t
    (torusProj ξ) z.1 (torusProj z.2)
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  have hS : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (t : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩
  have htρ : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => (t : ℝ) - z.1) :=
    contDiff_const.sub contDiff_fst
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      rhoEps ρ ε ((t : ℝ) - z.1) * χ (N ^ 2 * ((t : ℝ) - z.1))) :=
    (htρ.comp hlag).mul (hχ.comp (contDiff_const.mul hlag))
  let g (z : ℝ × X) : ℝ × X × ℝ × X := (z.1, z.2, t, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hraw := hK.comp (s := A) hg.contDiffOn
    (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := hcoeff.contDiffOn.smul hraw
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × X => (0 : Y →L[ℝ] Y)) B :=
      contDiffOn_const
    refine hc.congr ?_
    intro z hz
    have hδ' : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : (t : ℝ) - z.1 < δ := by
      have hl : (t : ℝ) - δ < z.1 := hz.1
      linarith
    have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 := by
      calc
        _ < N ^ 2 * δ := mul_lt_mul_of_pos_left hs hn
        _ < _ := by rw [hδ']; norm_num
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t (torusProj ξ)
      z.1 (torusProj z.2) fun h => (not_le_of_gt hsmall) h.1
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hS⟩

/-- At fixed source position, the lag support allows the windowed adjoint row
to extend continuously in terminal time up to the diagonal. -/
theorem continuous_terminal_lagLocalizedKernelRow_of_contDiffOn
    {T : ℝ} {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      K w.1 (torusProj w.2.1) w.2.2.1 (torusProj w.2.2.2))
      {w | 0 < w.1 ∧ w.1 < w.2.2.1 ∧ w.2.2.1 ≤ T})
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) (j : Fin (Module.finrank ℝ Y))
    (z : ℝ × Torus2) :
    Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn
      (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z) := by
  let X := Icc (0 : ℝ) T
  let f (t : X) :=
    cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z
  by_cases hz : 0 < z.1
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    obtain ⟨η, hη⟩ := torusProj_surjective z.2
    let δ := (N ^ 2)⁻¹ / 32
    have hn : 0 < N ^ 2 := pow_pos hN _
    have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
    let A : Set X := Subtype.val ⁻¹' Ioi z.1
    let B : Set X := Subtype.val ⁻¹' Iio (z.1 + δ)
    have hA : IsOpen A := isOpen_Ioi.preimage continuous_subtype_val
    have hB : IsOpen B := isOpen_Iio.preimage continuous_subtype_val
    have hU : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro t
      by_cases h : z.1 < (t : ℝ)
      · exact Or.inl h
      · exact Or.inr ((le_of_not_gt h).trans_lt (lt_add_of_pos_right _ hδ))
    let g (t : X) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1, η, t, ξ)
    have hg : Continuous g := continuous_const.prodMk
      (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
    have hBase : ContinuousOn (fun t : X => K z.1 z.2 t x) A := by
      rw [← hξ, ← hη]
      exact hK.continuousOn.comp hg.continuousOn fun t ht => ⟨hz, ht, t.2.2⟩
    have hLag : Continuous (fun t : X => (t : ℝ) - z.1) :=
      continuous_subtype_val.sub continuous_const
    have hRho : Continuous (rhoEps ρ ε) :=
      hρ.1.continuous.comp (continuous_const.mul continuous_id)
    have hCoeff : Continuous (fun t : X => rhoEps ρ ε ((t : ℝ) - z.1) *
        χ (N ^ 2 * ((t : ℝ) - z.1))) :=
      (hRho.comp hLag).mul (hχ.continuous.comp (continuous_const.mul hLag))
    have hOp : ContinuousOn
        (fun t : X => lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2) A :=
      hCoeff.continuousOn.smul hBase
    have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous
      |>.comp_continuousOn hOp
    have h₁ : ContinuousOn f A := by
      refine (hAdj.clm_apply (continuousOn_const (c := stdOrthonormalBasis ℝ Y j))).congr ?_
      intro t ht
      have hm : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) := ⟨hz, ht.le⟩
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = _
      rw [indicator_of_mem hm, cylindricalKernelRow_eq_adjoint]
      rfl
    have h₂ : ContinuousOn f B := by
      refine (continuousOn_const (c := (0 : Y))).congr ?_
      intro t ht
      have hd : N ^ 2 * δ = 1 / 32 := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
      have hs : (t : ℝ) - z.1 < δ := by have hh : (t : ℝ) < z.1 + δ := ht; linarith
      have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 :=
        (mul_lt_mul_of_pos_left hs hn).trans (by rw [hd]; norm_num)
      have hzero := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x
        z.1 z.2 (fun h => (not_le_of_gt hsmall) h.1)
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = 0
      by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
      · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint, hzero]
        simp
      · exact indicator_of_notMem h _
    exact continuousOn_univ.mp (hU ▸ h₁.union_of_isOpen h₂ hA hB)
  · have h : f = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
        fun h => hz h.1) _
    change Continuous f
    rw [h]
    exact continuous_const

/-- Pointwise terminal continuity of uniformly bounded windowed rows yields
continuity of their closed cylindrical inputs in L². -/
theorem continuous_closedRows_of_dominated_lagLocalized
    {T : ℝ} {K : Icc (0 : ℝ) T → ℝ → Torus2 → Y →L[ℝ] Y}
    {j : Fin (Module.finrank ℝ Y)}
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K t) j 0 t)
    (C : ℝ≥0)
    (hC : ∀ (t : Icc (0 : ℝ) T) s, s ∈ Ioc (0 : ℝ) (t : ℝ) →
      ∀ y, ‖K t s y‖ ≤ (C : ℝ))
    (hCont : ∀ z : ℝ × Torus2,
      Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn (K t) j 0 t z)) :
    Continuous F := by
  let μ : Measure (ℝ × Torus2) := volume
  let f (t : Icc (0 : ℝ) T) : Lp Y 2 μ := F t
  let R (t : Icc (0 : ℝ) T) := cylindricalKernelRowOn (K t) j 0 t
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) T
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  let D := A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2))
  have hz (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) (hn : z ∉ A) : R t z = 0 := by
    have hn' : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) :=
      fun hm => hn ⟨hm.1, hm.2.trans t.2.2⟩
    exact indicator_of_notMem hn' _
  have hM (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) : ‖R t z‖ ≤ (C : ℝ) := by
    change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
      (cylindricalKernelRow (K t) j) z‖ ≤ _
    by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
    · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint]
      calc
        _ ≤ ‖(K t z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
          (K t z.1 z.2).adjoint.le_opNorm _
        _ = ‖K t z.1 z.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map,
          (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
        _ ≤ _ := hC t z.1 h z.2
    · rw [indicator_of_notMem h, norm_zero]
      exact C.coe_nonneg
  have hFin : (∫⁻ z, D z ∂μ) ≠ ∞ := by
    have hμ : μ A ≠ ∞ := by
      have he : A = Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
        ext z
        simp [A]
      change (volume : Measure (ℝ × Torus2)) A ≠ ∞
      rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    change (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z ∂μ) ≠ ∞
    rw [lintegral_indicator_const hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto f (𝓝 t) (𝓝 (f t))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)]
  have hMeas (u : Icc (0 : ℝ) T) : AEStronglyMeasurable (R u - R t) μ :=
    ((Lp.aestronglyMeasurable (f u)).congr (hF u)).sub
      ((Lp.aestronglyMeasurable (f t)).congr (hF t))
  let g (u : Icc (0 : ℝ) T) (z : ℝ × Torus2) := ‖R u z - R t z‖ₑ ^ (2 : ℕ)
  have hlim : Tendsto (fun u => ∫⁻ z, g u z ∂μ) (𝓝 t) (𝓝 0) := by
    rw [← lintegral_zero (α := ℝ × Torus2) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' D ?_ ?_ hFin ?_
    · exact Eventually.of_forall fun u =>
        (show AEMeasurable (fun z => ‖(R u - R t) z‖ₑ) μ from (hMeas u).enorm).pow_const _
    · refine Eventually.of_forall fun u => ae_of_all _ fun z => ?_
      by_cases h : z ∈ A
      · change ‖R u z - R t z‖ₑ ^ (2 : ℕ) ≤ A.indicator
          (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z
        rw [indicator_of_mem h, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * (C : ℝ))) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hM u z, hM t z])
      · simp only [g, hz u z h, hz t z h, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast s 2
      have hc : Continuous (fun u : Icc (0 : ℝ) T => ‖R u z - R t z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R t z))).enorm
      simpa only [g, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto t
  have hnorm (u : Icc (0 : ℝ) T) :
      eLpNorm (⇑(f u) - ⇑(f t)) 2 μ = (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF u).sub (hF t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas u),
      ENNReal.toReal_ofNat]
    simp only [g, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R u z - R t z‖ₑ 2
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

variable {n : ℕ} {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual curvature band is bounded on the full positive source slab
at each fixed cutoff scale. -/
theorem exists_norm_lagLocalizedCurvature_le
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
  obtain ⟨C', hC', hSup⟩ := exists_norm_torusHeatKernel_le_small
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  have hG₀ : 0 ≤ G := Real.exp_nonneg _
  let M : ℝ≥0 := ⟨G * C' * (16 * N ^ 2), by positivity⟩
  refine ⟨M, fun t ht s hs x y => ?_⟩
  let J := lagLocalizedCovariantHeatKernel q ρ χ ε N t x
  change ‖J s y‖ ≤ (M : ℝ)
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hlag : 0 < t - s := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h))
    have hst : s < t := sub_pos.1 hlag
    have hlag₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : (t - s)⁻¹ ≤ 16 * N ^ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hlag).2 (by nlinarith [hband.1])
    have hGrowth :
        Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in s..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) ≤ G :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval hs.1.le hst.le ht.2
          (ae_of_all _ fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _)) hInt)
        (by positivity))
    have hf := hSup (t - s) hlag hlag₁ (x - y)
    rw [Real.norm_of_nonneg (torusHeatKernel_pos hlag _).le] at hf
    have hFlat := hf.trans (mul_le_mul_of_nonneg_left hInv hC')
    calc
      _ ≤ ‖q s y t x‖ := norm_lagLocalizedCovariantHeatKernel_le q hρ hχ ε N t s hs.2 x y
      _ ≤ _ := Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
        hI.1.2.1 hq hs.1 hst ht.2 y x
      _ ≤ G * (C' * (16 * N ^ 2)) :=
        mul_le_mul hGrowth hFlat (torusHeatKernel_pos hlag _).le hG₀
      _ = (G * C') * (16 * N ^ 2) := (mul_assoc _ _ _).symm
  · rw [show J s y = 0 from
      lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N t x s y hband, norm_zero]
    exact M.coe_nonneg

/-- The actual curvature kernel is differentiable in terminal time on `0 < s < t < T`,
as an operator-valued map. -/
theorem differentiableAt_terminal_isCovHeatKernelCurv
    {S : YMHSetting n 𝔤 E} {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t < T) (x y : Torus2) :
    DifferentiableAt ℝ (fun r => q s y r x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let g (r : ℝ) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (s, η, r, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have h := hq.1.comp (s := Ioo s T) hg.contDiffOn (fun r hr => ⟨hs, hr.1, hr.2.le⟩)
  exact (h.differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds hst ht)

/-- The terminal-time derivative of the actual curvature kernel, applied to a vector,
is the curvature operator `Δ^F_B` applied to that column of the kernel. -/
theorem deriv_apply_terminal_isCovHeatKernelCurv_eq_covLapCurv
    {S : YMHSetting n 𝔤 E} {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t < T) (x y : Torus2) (v : OneFormVal 𝔤) :
    deriv (fun r => q s y r x) t v =
      covLapCurv S S.bracket (B t) (fun z => q s y t z v) x := by
  let a := (s + t) / 2
  let b := (t + T) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hbT : b ≤ T := by dsimp only [b]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu := Proofs.isClassicalSolOn_isCovHeatKernelCurv_column S S.bracket
    S.inner_bracket_left hs hsa (hat.trans htb) hbT hBa hq y v
  have h₁ := hu.2 t (by rw [interior_Icc]; exact ⟨hat, htb⟩) x
  have h₂ := (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v).hasFDerivAt.comp_hasDerivAt t
    (differentiableAt_terminal_isCovHeatKernelCurv hq hs hst ht x y).hasDerivAt
  exact h₂.unique h₁

/-- The terminal-time derivative of the lag-localized curvature kernel on
`0 < s < t < T` follows by the cutoff product rule with lag `u = t - s`. -/
theorem hasDerivAt_terminal_lagLocalizedCurvature
    {S : YMHSetting n 𝔤 E} {T : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε N : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) (x y : Torus2) :
    HasDerivAt (fun r => lagLocalizedCovariantHeatKernel q ρ χ ε N r x s y)
      ((rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) • deriv (fun r => q s y r x) t +
        (deriv (rhoEps ρ ε) (t - s) * χ (N ^ 2 * (t - s)) +
          rhoEps ρ ε (t - s) * (deriv χ (N ^ 2 * (t - s)) * N ^ 2)) • q s y t x) t :=
  hasDerivAt_terminal_lagLocalizedCovariantHeatKernel q hρ hχ ε N x y
    (differentiableAt_terminal_isCovHeatKernelCurv hq hs hst ht x y).hasDerivAt

/-- The vector action of the actual terminal derivative, with the kernel derivative
discharged as `Δ^F_B` of the kernel column. -/
theorem hasDerivAt_terminal_lagLocalizedCurvature_apply
    {S : YMHSetting n 𝔤 E} {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (ε N : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) (x y : Torus2)
    (v : OneFormVal 𝔤) :
    HasDerivAt (fun r => lagLocalizedCovariantHeatKernel q ρ χ ε N r x s y v)
      ((rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))) •
          covLapCurv S S.bracket (B t) (fun z => q s y t z v) x +
        (deriv (rhoEps ρ ε) (t - s) * χ (N ^ 2 * (t - s)) +
          rhoEps ρ ε (t - s) * (deriv χ (N ^ 2 * (t - s)) * N ^ 2)) • q s y t x v) t := by
  have h := hasDerivAt_terminal_lagLocalizedCovariantHeatKernel_apply q hρ hχ ε N x y
    (differentiableAt_terminal_isCovHeatKernelCurv hq hs hst ht x y).hasDerivAt v
  rw [deriv_apply_terminal_isCovHeatKernelCurv_eq_covLapCurv hB hq hs hst ht x y v] at h
  exact h

/-- The actual localized curvature rows admit a continuous closed
(L^2) family across the entire terminal interval, including zero. -/
theorem IsInitialClassFlow.exists_continuous_lagLocalizedCurvature_inputs
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) :
    ∃ F : Icc (0 : ℝ) T → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ j, Continuous (fun t => F t j)) ∧
      ∀ t j, (F t j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) j 0 t := by
  let Y := OneFormVal 𝔤
  let J (t : Icc (0 : ℝ) T) := lagLocalizedCovariantHeatKernel q ρ χ ε N t x
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedCurvature_le hI hκ hT hq hρ hχ hSupp ε N
  have hRows (t : Icc (0 : ℝ) T) (j : Fin (Module.finrank ℝ Y)) :
      ∃ F : cylindricalIntervalClosure Y,
        (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J t) j 0 t := by
    by_cases ht : 0 < (t : ℝ)
    · let u : ℝ≥0 := ⟨t, t.2.1⟩
      have hu : 0 < u := NNReal.coe_pos.1 ht
      have hSmooth : KernelSmoothOnPositiveTails (J t) u :=
        kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel_of_contDiffOn
          (show IsFundamentalSolOn _ _ q from hq).1 hρ hχsmooth
          hSupp ε hN (t := u) t.2.2 x
      have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (u : ℝ)) (y : Torus2) :
          ‖J t s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t t.2 s hs x y
      have hLp := memLp_cylindricalKernelInitialRow_of_power hu hSmooth j
        (γ := 0) le_rfl (by norm_num) M hEnv
      exact ⟨cylindricalKernelInitialInput hu hSmooth hLp, hLp.coeFn_toLp⟩
    · have ht' : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
      refine ⟨0, ?_⟩
      rw [show cylindricalKernelRowOn (J t) j 0 t = 0 by
        simp only [ht', cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty,
          Pi.zero_def]]
      exact Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))
  choose F hF using hRows
  refine ⟨F, fun j => ?_, hF⟩
  exact continuous_closedRows_of_dominated_lagLocalized (K := J) (fun t => F t j) (fun t => hF t j)
    M (fun t s hs y => hM t t.2 s hs x y)
    (continuous_terminal_lagLocalizedKernelRow_of_contDiffOn
      (show IsFundamentalSolOn _ _ q from hq).1 hρ hχsmooth hSupp ε hN x j)

/-- For the actual curvature kernel the `m = 0` localized deterministic
variance bound is uniform in the dyadic scale and the regulator. The
growth factor uses the full integrable curvature of the initial-class
flow on the same time interval. -/
theorem IsInitialClassFlow.exists_lintegral_sq_lagLocalizedCurvature_le
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε N : ℝ), 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))) ^ 2) := by
  obtain ⟨C, hC, hFlat⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  refine ⟨256 * C, by positivity, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hN t ht x
  let F (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let D := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let G := Real.exp (D * (∫ r in 0..T, F r))
  let J := lagLocalizedCovariantHeatKernel q ρ χ ε N t x
  let V := Icc (t - 16 * (N ^ 2)⁻¹) t
  let M := ENNReal.ofReal (16 * N ^ 2 * (C * G ^ 2))
  have hN₂ : 0 < N ^ 2 := pow_pos hN _
  have hV : MeasurableSet V := measurableSet_Icc
  have hG (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      Real.exp (D * (∫ r in s..t, F r)) ≤ G :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval hs hst ht.2
        (ae_of_all _ fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _)) hInt)
      (by dsimp only [D]; positivity))
  have hInner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ V.indicator (fun _ => M) s := by
    by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · have hlag : 0 < t - s := by
        by_contra! h
        exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
          (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos hN₂.le h))
      have hst : s < t := sub_pos.1 hlag
      have hlag₁ : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
      have hlagU : t - s ≤ 16 * (N ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hband.2)
      have hsV : s ∈ V := ⟨by linarith, hs.2⟩
      rw [indicator_of_mem hsV]
      have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
        (div_le_iff₀ hlag).2 (by nlinarith [hband.1])
      have hqLp := Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ _ q from hq)
        hs.1 hst ht.2 x
      have hqInt := (memLp_two_iff_integrable_sq_norm hqLp.aestronglyMeasurable).1 hqLp
      calc
        _ ≤ ∫⁻ y : Torus2, ‖q s y t x‖ₑ ^ 2 := by
          apply lintegral_mono
          intro y
          exact pow_le_pow_left' (by
            simpa only [← ofReal_norm, J] using ENNReal.ofReal_le_ofReal
              (norm_lagLocalizedCovariantHeatKernel_le q hρ hχ ε N t s hs.2 x y)) 2
        _ = ENNReal.ofReal (∫ y : Torus2, ‖q s y t x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hqInt (ae_of_all _ fun _ => sq_nonneg _)]
          exact lintegral_congr fun y => by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ ≤ ENNReal.ofReal ((Real.exp (D * (∫ r in s..t, F r))) ^ 2 *
            torusHeatKernel (2 * (t - s)) 0) :=
          ENNReal.ofReal_le_ofReal
            (Proofs.integral_norm_sq_isCovHeatKernelCurv_bracket_le S hI.1.2.1 hq hs.1 hst ht.2 x)
        _ ≤ M := by
          apply ENNReal.ofReal_le_ofReal
          have hHeat : torusHeatKernel (2 * (t - s)) 0 ≤ C * (16 * N ^ 2) := by
            refine (hFlat _ hlag hlag₁).trans ?_
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hInv hC.le
          have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) (hG s hs.1.le hs.2) 2
          have h := mul_le_mul hsq hHeat (torusHeatKernel_pos (mul_pos (by norm_num) hlag) _).le
            (sq_nonneg G)
          convert h using 1
          ring
    · have hz : ∀ y, J s y = 0 := fun y =>
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N t x s y hband
      simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  change (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, V.indicator (fun _ => M) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact hInner s hs
    _ ≤ ∫⁻ s, V.indicator (fun _ => M) s :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (256 * C * G ^ 2) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * (N ^ 2)⁻¹) := by
        change volume (Icc (t - 16 * (N ^ 2)⁻¹) t) = _
        rw [Real.volume_Icc, sub_sub_cancel]
      rw [hv]
      dsimp only [M]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hN.ne']
      ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The localized undifferentiated connection object is the initial
cylindrical integral of the actual dyadic rows. Its moments have square-root
growth with no loss of scale in the deterministic variance. -/
theorem IsInitialClassFlow.exists_eLpNorm_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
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
      ∀ (ε N : ℝ), 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      let J := lagLocalizedCovariantHeatKernel q ρ χ ε N t x
      ∃ F : Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ j, (F j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn J j 0 t) ∧
        (0 < t → ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω) J r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))) ∧
        ∀ p : ℝ, 2 ≤ p →
          eLpNorm (hW.cylindricalVectorIntegral F) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt ((p + 2) *
              (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * C) * G) := by
  intro G
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedCurvature_le hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN t ht x J
  let Y := OneFormVal 𝔤
  have hZero : hW.cylindricalVectorIntegral (fun _ => 0) =ᵐ[P] 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero]
  by_cases ht₀ : 0 < t
  · let T' : ℝ≥0 := ⟨t, ht.1⟩
    have ht' : 0 < T' := NNReal.coe_pos.1 ht₀
    have hSmooth : KernelSmoothOnPositiveTails J T' :=
      kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel_of_contDiffOn
        (show IsFundamentalSolOn _ _ q from hq).1 hρ hχsmooth hSupp ε hN
        (t := T') ht.2 x
    obtain ⟨M, hM⟩ := exists_norm_lagLocalizedCurvature_le hI hκ hT hq hρ hχ hSupp ε N
    have hG₀ : 0 ≤ G := Real.exp_nonneg _
    have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (T' : ℝ)) (y : Torus2) :
        ‖J s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
      simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t ht s hs x y
    let hF (j : Fin (Module.finrank ℝ Y)) :=
      memLp_cylindricalKernelInitialRow_of_power ht' hSmooth j
        (γ := 0) le_rfl (by norm_num) M hEnv
    let F (j : Fin (Module.finrank ℝ Y)) := cylindricalKernelInitialInput ht' hSmooth (hF j)
    have hrow (j : Fin (Module.finrank ℝ Y)) :
        (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn J j 0 t := (hF j).coeFn_toLp
    refine ⟨F, hrow, fun _ => ?_, fun p hp => ?_⟩
    · obtain ⟨_, _, _, _, _, hlim⟩ :=
        hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power ht' hSmooth
          (γ := 0) le_rfl (by norm_num) M hEnv
      filter_upwards [hlim] with ω hω
      exact hω.2
    · have hGauss := hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F (fun _ => 0) hp
      have hEq : (fun ω => hW.cylindricalVectorIntegral F ω -
          hW.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P] hW.cylindricalVectorIntegral F := by
        filter_upwards [hZero] with ω hω
        simp only [hω, Pi.zero_apply, sub_zero]
      rw [eLpNorm_congr_ae hEq] at hGauss
      apply hGauss.trans
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.sqrt_sq hG₀, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      simp only [sub_zero]
      have hSum : (∑ j, ‖F j‖ ^ 2) ≤ (Module.finrank ℝ Y : ℝ) * (C * G ^ 2) := by
        calc
          _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), C * G ^ 2 :=
            Finset.sum_le_sum (fun j _ => norm_sq_closedKernelRow_le (by positivity) (hrow j)
              (hVar hρ hχ hSupp ε N hN t ht x))
          _ = _ := by simp
      nlinarith only [mul_le_mul_of_nonneg_left hSum (by linarith : 0 ≤ p + 2)]
  · have he : t = 0 := le_antisymm (le_of_not_gt ht₀) ht.1
    subst t
    refine ⟨fun _ => 0, fun j => ?_, fun h => (lt_irrefl _ h).elim, fun p hp => ?_⟩
    · simpa only [Submodule.coe_zero, cylindricalKernelRowOn, Ioc_self, preimage_empty,
        indicator_empty, Pi.zero_def] using
        (Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2))))
    · rw [eLpNorm_congr_ae hZero, eLpNorm_zero]
      exact zero_le

/-- Integrating a measurable closed row family in terminal time commutes
with the cylindrical isometry. For the actual localized curvature rows
its variance acquires the terminal interval and lag bandwidth factors. -/
theorem IsInitialClassFlow.exists_eLpNorm_timeIntegral_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε N : ℝ), 0 < N → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → ∀ x,
      ∀ (F : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤)),
      (∀ t ∈ Ioc a b, ∀ j,
        (F t j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) j 0 t) →
      (∀ j, IntegrableOn (fun t => F t j) (Ioc a b) volume) →
      let I j := ∫ t in Ioc a b, F t j
      (∀ j, hW.cylindricalIntegration (I j) =
        ∫ t in Ioc a b, hW.cylindricalIntegration (F t j)) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (hW.cylindricalVectorIntegral I) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * C *
            (b - a) * min (b - a) ((N ^ 2)⁻¹)) * G) := by
  intro G
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedCurvature_le hκ hT hq
  refine ⟨32 * C, by positivity, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hN a b ha hab hb x F hF hInt I
  let Y := OneFormVal 𝔤
  let _ : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let _ : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  let R := 16 * (N ^ 2)⁻¹
  let δ := min (b - a) ((N ^ 2)⁻¹)
  have hG₀ : 0 ≤ G := Real.exp_nonneg _
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hL : 0 ≤ b - a := sub_nonneg.2 hab
  have hδ : 0 ≤ δ := le_min hL (by positivity)
  have hBand : min (b - a) (2 * R) ≤ 32 * δ := by
    dsimp only [R, δ]
    rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (32 : ℝ))]
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (le_mul_of_one_le_left hL (by norm_num))
    · have h := min_le_right (b - a) (2 * (16 * (N ^ 2)⁻¹))
      linarith only [h]
  have hSq (j : Fin (Module.finrank ℝ Y)) :
      ‖I j‖ ^ 2 ≤ (b - a) * (32 * δ) * (C * G ^ 2) := by
    have hbound (t : ℝ) (ht : t ∈ Ioc a b) : ‖F t j‖ ^ 2 ≤ C * G ^ 2 :=
      norm_sq_closedKernelRow_le (by positivity) (hF t ht j)
        (hVar hρ hχ hSupp ε N hN t ⟨ha.trans ht.1.le, ht.2.trans hb⟩ x)
    have hsupp (s : ℝ) (hs : s ∈ Ioc a b) (t : ℝ) (ht : t ∈ Ioc a b)
        (hgap : R < |t - s|) : inner ℝ (F s j) (F t j) = 0 :=
      inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows q hSupp ρ ε hN x
        (hF s hs j) (hF t ht j) hgap
    exact (norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR (by positivity)
      (hInt j) hbound hsupp).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBand hL) (by positivity))
  refine ⟨fun j => ?_, fun p hp => ?_⟩
  · exact (hW.cylindricalIntegration.toContinuousLinearMap.integral_comp_comm (hInt j)).symm
  · have hGauss := hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two I (fun _ => 0) hp
    have hEq : (fun ω => hW.cylindricalVectorIntegral I ω -
        hW.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P] hW.cylindricalVectorIntegral I := by
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
      have hz : hW.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
        simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
          zero_smul, Finset.sum_const_zero]
      rw [hz, sub_zero]
    rw [eLpNorm_congr_ae hEq] at hGauss
    apply hGauss.trans
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_sq hG₀, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    simp only [sub_zero]
    have hSum : (∑ j, ‖I j‖ ^ 2) ≤
        (Module.finrank ℝ Y : ℝ) * ((b - a) * (32 * δ) * (C * G ^ 2)) := by
      calc
        _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), (b - a) * (32 * δ) * (C * G ^ 2) :=
          Finset.sum_le_sum fun j _ => hSq j
        _ = _ := by simp
    nlinarith only [mul_le_mul_of_nonneg_left hSum (by linarith : 0 ≤ p + 2)]

/-- The actual continuous row family is Bochner integrable on every
terminal interval. The corresponding `L²` stochastic time integral
has the localized scale gain. -/
theorem IsInitialClassFlow.exists_continuous_timeIntegral_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W)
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
      ∀ (ε N : ℝ), 0 < N → ∀ x,
      ∃ F : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ j, ContinuousOn (fun t => F t j) (Icc (0 : ℝ) T)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ j,
          (F t j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) j 0 t) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          let I j := ∫ t in Ioc a b, F t j
          (∀ j, hW.cylindricalIntegration (I j) =
            ∫ t in Ioc a b, hW.cylindricalIntegration (F t j)) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (hW.cylindricalVectorIntegral I) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                C * (b - a) * min (b - a) ((N ^ 2)⁻¹)) * G) := by
  intro G
  obtain ⟨C, hC, hGain⟩ := hI.exists_eLpNorm_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN x
  obtain ⟨F, hf, hRows⟩ :=
    hI.exists_continuous_lagLocalizedCurvature_inputs hκ hT hq hρ hχsmooth hχ hSupp ε hN x
  let Y := OneFormVal 𝔤
  let D := Icc (0 : ℝ) T
  let F' (t : ℝ) (j : Fin (Module.finrank ℝ Y)) : cylindricalIntervalClosure Y :=
    if ht : t ∈ D then F ⟨t, ht⟩ j else 0
  have h' (j : Fin (Module.finrank ℝ Y)) : ContinuousOn (fun t => F' t j) D := by
    apply continuousOn_iff_continuous_domRestrict.2
    convert hf j using 1
    funext t
    simp only [F', Set.domRestrict_apply, dite_eq_left t.2]
    rfl
  have hF' (t : ℝ) (ht : t ∈ D) (j : Fin (Module.finrank ℝ Y)) :
      (F' t j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q ρ χ ε N t x) j 0 t := by
    simpa only [F', dite_eq_left ht] using hRows ⟨t, ht⟩ j
  refine ⟨F', h', hF', ?_⟩
  intro a b ha hab hb
  have hIoc (j : Fin (Module.finrank ℝ Y)) :
      IntegrableOn (fun t => F' t j) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (((h' j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
  exact hGain hρ hχ hSupp ε N hN ha hab hb x F'
    (fun t ht => hF' t ⟨ha.trans ht.1.le, ht.2.trans hb⟩) hIoc

end HeatKernels

end YangMillsGlobal
