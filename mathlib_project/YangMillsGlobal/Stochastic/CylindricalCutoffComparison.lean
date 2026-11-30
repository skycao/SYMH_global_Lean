/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.OpenQuotient
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.CylindricalKernelLowerCutoffVersion
import YangMillsGlobal.Stochastic.CylindricalSlabClosure
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Same-noise comparison of localized temporal cutoffs

The difference of two cutoffs is supported where their common zero and
one regions leave a band of positive lags. On that band the ordinary
cylindrical isometry controls the difference using the same noise path.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem rhoEps_eq_div_lag (ρ : ℝ → ℝ) (ε τ : ℝ) :
    rhoEps ρ ε τ = ρ (τ / ε ^ 2) := by
  unfold rhoEps
  rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm]

/-- The rescaled cutoff takes values in `[0, 1]` at nonnegative lags. -/
theorem rhoEps_mem_Icc_of_nonneg_lag {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hτ : 0 ≤ τ) :
    rhoEps ρ ε τ ∈ Icc (0 : ℝ) 1 := by
  rw [rhoEps_eq_div_lag]
  exact hρ.2.1 _ (div_nonneg hτ (sq_nonneg ε))

/-- The temporal cutoff itself is zero on its initial constant region. -/
theorem rhoEps_eq_zero_of_mem_Icc_lag {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ Icc (0 : ℝ) (ε ^ 2)) :
    rhoEps ρ ε τ = 0 := by
  rw [rhoEps_eq_div_lag]
  exact hρ.2.2.1 _ ⟨div_nonneg hτ.1 (sq_nonneg ε), (div_le_one₀ (pow_pos hε _)).2 hτ.2⟩

/-- The temporal cutoff itself is one on its upper constant region. -/
theorem rhoEps_eq_one_of_two_sq_le_lag {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    {ε τ : ℝ} (hε : 0 < ε) (hτ : 2 * ε ^ 2 ≤ τ) :
    rhoEps ρ ε τ = 1 := by
  rw [rhoEps_eq_div_lag]
  exact hρ.2.2.2.2.1 _ ((le_div_iff₀ (pow_pos hε _)).2 hτ)

/-- For one profile the difference of two rescalings is bounded by its
checked first derivative and by the universal cutoff range. -/
theorem abs_rhoEps_sub_same_profile_le
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) {ε δ τ : ℝ} (hτ : 0 ≤ τ) :
    |rhoEps ρ ε τ - rhoEps ρ δ τ| ≤
      min 1 ((Nat.factorial 1000 : ℝ) * τ * |(ε ^ 2)⁻¹ - (δ ^ 2)⁻¹|) := by
  have hε := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hτ
  have hδ := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := δ) hτ
  refine le_min (abs_le.2 ⟨by linarith only [hε.1, hδ.2],
    by linarith only [hε.2, hδ.1]⟩) ?_
  have hder (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : ‖deriv ρ x‖ ≤ (Nat.factorial 1000 : ℝ) := by
    simpa only [Real.norm_eq_abs, iteratedDeriv_one] using
      hρ.2.2.2.2.2 1 (by norm_num) x hx
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hρ.1.differentiable (by simp)) x) hder (convex_Ici (0 : ℝ))
    (show τ / δ ^ 2 ∈ Ici (0 : ℝ) from div_nonneg hτ (sq_nonneg δ))
    (show τ / ε ^ 2 ∈ Ici (0 : ℝ) from div_nonneg hτ (sq_nonneg ε))
  simpa only [rhoEps_eq_div_lag, Real.norm_eq_abs, div_eq_mul_inv, ← mul_sub, abs_mul,
    abs_of_nonneg hτ, mul_assoc] using h

private theorem lag_mem_Icc_of_scaled_mem {N τ : ℝ} (hN : 0 < N)
    (hτ : N ^ 2 * τ ∈ Icc (1 / 16 : ℝ) 16) :
    τ ∈ Icc ((N ^ 2)⁻¹ / 16) (16 * (N ^ 2)⁻¹) := by
  have hn : 0 < N ^ 2 := pow_pos hN _
  constructor
  · rw [show (N ^ 2)⁻¹ / 16 = (1 / 16 : ℝ) / N ^ 2 by field_simp [hN.ne']]
    exact (div_le_iff₀ hn).2 (by simpa only [mul_comm] using hτ.1)
  · rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hn).2 (by simpa only [mul_comm] using hτ.2)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The two cutoff parameters give identical kernels when both plateaus
cover the localized lag band. -/
theorem lagLocalizedCovariantHeatKernel_eq_of_plateau
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ σ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε δ N : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hN : 0 < N)
    (hplateau : 2 * max (ε ^ 2) (δ ^ 2) ≤ (N ^ 2)⁻¹ / 16) (t : ℝ) (x : Torus2) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x =
      lagLocalizedCovariantHeatKernel K σ χ δ N t x := by
  funext s y
  by_cases h : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hLag := hplateau.trans (lag_mem_Icc_of_scaled_mem hN h).1
    have hε' := (mul_le_mul_of_nonneg_left (le_max_left (ε ^ 2) (δ ^ 2))
      (by norm_num : (0 : ℝ) ≤ 2)).trans hLag
    have hδ' := (mul_le_mul_of_nonneg_left (le_max_right (ε ^ 2) (δ ^ 2))
      (by norm_num : (0 : ℝ) ≤ 2)).trans hLag
    simp only [lagLocalizedCovariantHeatKernel, rhoEps_eq_one_of_two_sq_le_lag hρ hε hε',
      rhoEps_eq_one_of_two_sq_le_lag hσ hδ hδ']
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ ρ ε N t x s y h,
      lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ σ δ N t x s y h]

/-- A plateau threshold at the maximum scale suffices for simultaneous
deterministic stabilization on the entire finite set of scales. -/
theorem lagLocalizedCovariantHeatKernel_eq_on_finset_of_plateau
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ σ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (scales : Finset ℝ) (hs : scales.Nonempty) (hpos : ∀ N ∈ scales, 0 < N)
    (hplateau : 2 * max (ε ^ 2) (δ ^ 2) ≤ ((scales.max' hs) ^ 2)⁻¹ / 16) :
    ∀ N ∈ scales, ∀ t x,
      lagLocalizedCovariantHeatKernel K ρ χ ε N t x =
        lagLocalizedCovariantHeatKernel K σ χ δ N t x := by
  intro N hN t x
  have hsq : N ^ 2 ≤ (scales.max' hs) ^ 2 :=
    pow_le_pow_left₀ (hpos N hN).le (Finset.le_max' scales N hN) 2
  have hi : ((scales.max' hs) ^ 2)⁻¹ ≤ (N ^ 2)⁻¹ := by
    simpa only [one_div] using div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1 : ℝ))
      (pow_pos (hpos N hN) 2) hsq
  exact lagLocalizedCovariantHeatKernel_eq_of_plateau K hρ hσ hχ hε hδ (hpos N hN)
    (hplateau.trans (div_le_div_of_nonneg_right hi (by norm_num))) t x

/-- A scale whose entire lag band lies below the cutoff threshold
contributes the zero kernel. -/
theorem lagLocalizedCovariantHeatKernel_eq_zero_of_high_scale
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hzero : 16 * (N ^ 2)⁻¹ ≤ ε ^ 2) (t : ℝ) (x : Torus2) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x = 0 := by
  funext s y
  by_cases h : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hLag := lag_mem_Icc_of_scaled_mem hN h
    simp only [lagLocalizedCovariantHeatKernel, Pi.zero_apply,
      rhoEps_eq_zero_of_mem_Icc_lag hρ hε
        ⟨(by positivity : 0 ≤ (N ^ 2)⁻¹ / 16).trans hLag.1, hLag.2.trans hzero⟩,
      zero_mul, zero_smul]
  · exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ ρ ε N t x s y h

/-- Outside the overlap of the dyadic lag band with the transition
region of the two parameters, the operator difference vanishes. -/
theorem lagLocalizedCovariantHeatKernel_sub_eq_zero_of_not_mem_lag
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ σ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hχ : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε δ N : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hN : 0 < N)
    (t : ℝ) (x : Torus2) (s : ℝ) (y : Torus2)
    (h : t - s ∉ Icc (max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2)))
      (min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2)))) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
      lagLocalizedCovariantHeatKernel K σ χ δ N t x s y = 0 := by
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hLag := lag_mem_Icc_of_scaled_mem hN hband
    have hτ := (by positivity : 0 ≤ (N ^ 2)⁻¹ / 16).trans hLag.1
    by_cases hlo : t - s ≤ min (ε ^ 2) (δ ^ 2)
    · simp only [lagLocalizedCovariantHeatKernel, rhoEps_eq_zero_of_mem_Icc_lag hρ hε
        ⟨hτ, hlo.trans (min_le_left _ _)⟩, rhoEps_eq_zero_of_mem_Icc_lag hσ hδ
        ⟨hτ, hlo.trans (min_le_right _ _)⟩, zero_mul, zero_smul, sub_zero]
    · have hhi : 2 * max (ε ^ 2) (δ ^ 2) ≤ t - s := by
        by_contra! hm
        exact h ⟨max_le hLag.1 (le_of_not_ge hlo), le_min hLag.2 hm.le⟩
      have hε' := (mul_le_mul_of_nonneg_left (le_max_left (ε ^ 2) (δ ^ 2))
        (by norm_num : (0 : ℝ) ≤ 2)).trans hhi
      have hδ' := (mul_le_mul_of_nonneg_left (le_max_right (ε ^ 2) (δ ^ 2))
        (by norm_num : (0 : ℝ) ≤ 2)).trans hhi
      simp only [lagLocalizedCovariantHeatKernel, rhoEps_eq_one_of_two_sq_le_lag hρ hε hε',
        rhoEps_eq_one_of_two_sq_le_lag hσ hδ hδ', sub_self]
  · rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ ρ ε N t x s y hband,
      lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ σ δ N t x s y hband, sub_zero]

private theorem norm_sub_lagLocalizedCovariantHeatKernel_le
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ σ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hχ : ∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1)
    (ε δ N t : ℝ) (x : Torus2) {s : ℝ} (hst : s ≤ t) (y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
      lagLocalizedCovariantHeatKernel K σ χ δ N t x s y‖ ≤ ‖K s y t x‖ := by
  have hτ : 0 ≤ t - s := sub_nonneg.2 hst
  have hp := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) hτ
  have hq := rhoEps_mem_Icc_of_nonneg_lag hσ (ε := δ) hτ
  have hc := hχ _ (mul_nonneg (sq_nonneg N) hτ)
  have hcap : |rhoEps ρ ε (t - s) - rhoEps σ δ (t - s)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hp.1, hq.2], by linarith only [hp.2, hq.1]⟩
  rw [lagLocalizedCovariantHeatKernel, lagLocalizedCovariantHeatKernel, ← sub_smul,
    ← sub_mul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hcap hc.1).trans (by simpa only [one_mul] using hc.2)

private theorem lintegral_sq_spatial_row_eq {K : Torus2 → Y →L[ℝ] Y}
    (hK : MemLp K 2 (volume : Measure Torus2)) :
    (∫⁻ y : Torus2, ‖K y‖ₑ ^ 2) = ENNReal.ofReal (∫ y : Torus2, ‖K y‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lintegral_sq_sub_lagLocalizedCovariantHeatKernel_le
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ σ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hσ : σ ∈ mollifierClass)
    (hχ : ∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε δ N : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hN : 0 < N)
    (t : ℝ) (x : Torus2) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ r ∈ Ioo (0 : ℝ) t,
      (∫⁻ y : Torus2, ‖K r y t x‖ₑ ^ 2) ≤ ENNReal.ofReal (C / (t - r))) :
    let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2))
    let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2))
    (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
        lagLocalizedCovariantHeatKernel K σ χ δ N t x s y‖ₑ ^ 2) ≤
      ENNReal.ofReal (C * (max 0 (u - l) / l)) := by
  intro l u
  let J (s : ℝ) (y : Torus2) :=
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
      lagLocalizedCovariantHeatKernel K σ χ δ N t x s y
  let V := Icc (t - u) (t - l)
  have hl : 0 < l := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le (le_max_left _ _)
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤
        V.indicator (fun _ => ENNReal.ofReal (C / l)) s := by
    by_cases h : t - s ∈ Icc l u
    · have hl' := h.1
      have hu' := h.2
      have hsV : s ∈ V := ⟨by linarith, by linarith⟩
      have hlag := hl.trans_le hl'
      rw [indicator_of_mem hsV]
      calc
        _ ≤ ∫⁻ y : Torus2, ‖K s y t x‖ₑ ^ 2 := by
          apply lintegral_mono
          intro y
          exact pow_le_pow_left' (by
            simpa only [← ofReal_norm, J] using ENNReal.ofReal_le_ofReal
              (norm_sub_lagLocalizedCovariantHeatKernel_le K hρ hσ hχ ε δ N t x hs.2 y)) 2
        _ ≤ ENNReal.ofReal (C / (t - s)) := hK s ⟨hs.1, sub_pos.1 hlag⟩
        _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC hl hl')
    · have hz (y : Torus2) : J s y = 0 :=
        lagLocalizedCovariantHeatKernel_sub_eq_zero_of_not_mem_lag
          K hρ hσ hSupp hε hδ hN t x s y h
      simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  change (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal (C / l)) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact hInner s hs
    _ ≤ ∫⁻ s, V.indicator (fun _ => ENNReal.ofReal (C / l)) s :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator_const hV, show (volume : Measure ℝ) V =
          ENNReal.ofReal (u - l) by
        change volume (Icc (t - u) (t - l)) = _
        rw [Real.volume_Icc]
        congr 1
        ring]
      have h := ENNReal.ofReal_of_nonpos (le_refl (0 : ℝ))
      have hm : ENNReal.ofReal (max 0 (u - l)) = ENNReal.ofReal (u - l) := by
        rcases le_total 0 (u - l) with h' | h'
        · rw [max_eq_right h']
        · rw [max_eq_left h', ENNReal.ofReal_of_nonpos h', h]
      rw [← hm, ← ENNReal.ofReal_mul (div_nonneg hC hl.le)]
      congr 1
      ring

private theorem lintegral_sq_lagLocalizedCovariantHeatKernel_le_uniform
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (t : ℝ) (x : Torus2) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ r ∈ Ioo (0 : ℝ) t,
      (∫⁻ y : Torus2, ‖K r y t x‖ₑ ^ 2) ≤ ENNReal.ofReal (C / (t - r))) :
    (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ₑ ^ 2) ≤
      ENNReal.ofReal (C * 256) := by
  let δ := Real.sqrt (max 1 t)
  have hδ : 0 < δ := Real.sqrt_pos.2 (zero_lt_one.trans_le (le_max_left _ _))
  have hδsq : δ ^ 2 = max 1 t := Real.sq_sqrt (zero_le_one.trans (le_max_left _ _))
  let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2))
  let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2))
  have hl : 0 < l := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le (le_max_left _ _)
  have hratio : max 0 (u - l) / l ≤ 256 := by
    apply (div_le_iff₀ hl).2
    calc
      _ ≤ 16 * (N ^ 2)⁻¹ := max_le (by positivity)
        ((sub_le_self u hl.le).trans (min_le_left _ _))
      _ = 256 * ((N ^ 2)⁻¹ / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hzero (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (y : Torus2) :
      lagLocalizedCovariantHeatKernel K ρ χ δ N t x s y = 0 := by
    have hz : rhoEps ρ δ (t - s) = 0 :=
      rhoEps_eq_zero_of_mem_Icc_lag hρ hδ
        ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans (by rw [hδsq]; exact le_max_right 1 t)⟩
    simp only [lagLocalizedCovariantHeatKernel, hz, zero_mul, zero_smul]
  calc
    _ = ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y -
          lagLocalizedCovariantHeatKernel K ρ χ δ N t x s y‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact lintegral_congr fun y => by rw [hzero s hs y, sub_zero]
    _ ≤ ENNReal.ofReal (C * (max 0 (u - l) / l)) :=
      lintegral_sq_sub_lagLocalizedCovariantHeatKernel_le K hρ hρ hχ hSupp hε hδ hN t x hC hK
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hratio hC)

section Curvature

variable {n : ℕ} {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem lintegral_sq_curvatureKernel_le_div_lag
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {C : ℝ} (hFlat : ∀ r : ℝ, 0 < r → r ≤ 1 → torusHeatKernel (2 * r) 0 ≤ C / r) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ x,
      (∫⁻ y : Torus2, ‖q s y t x‖ₑ ^ 2) ≤ ENNReal.ofReal (C * G ^ 2 / (t - s)) := by
  intro G
  obtain ⟨_, hInt, _⟩ := hI.exists_integral_curvatureSup_le hκ
  intro s t hs hst ht x
  have hlag := sub_pos.2 hst
  have hlag₁ : t - s ≤ 1 := (sub_le_self _ hs.le).trans (ht.trans hT)
  let F (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let D := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hg : Real.exp (D * (∫ r in s..t, F r)) ≤ G :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval hs.le hst.le ht
        (ae_of_all _ fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _)) hInt)
      (by dsimp only [D]; positivity))
  rw [lintegral_sq_spatial_row_eq
    (Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ _ q from hq) hs hst ht x)]
  apply ENNReal.ofReal_le_ofReal
  refine (Proofs.integral_norm_sq_isCovHeatKernelCurv_bracket_le S
    hI.1.2.1 hq hs hst ht x).trans ?_
  calc
    _ ≤ G ^ 2 * (C / (t - s)) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hg 2) (hFlat _ hlag hlag₁)
        (torusHeatKernel_pos (mul_pos (by norm_num) hlag) _).le (sq_nonneg G)
    _ = _ := by rw [← mul_div_assoc, mul_comm (G ^ 2)]

private theorem IsInitialClassFlow.exists_lintegral_sq_curvatureKernel_le_div_lag
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ x,
      (∫⁻ y : Torus2, ‖q s y t x‖ₑ ^ 2) ≤ ENNReal.ofReal (C * G ^ 2 / (t - s)) := by
  obtain ⟨C, hC, hFlat⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  exact ⟨C, hC, lintegral_sq_curvatureKernel_le_div_lag hI hκ hT hq hFlat⟩

end Curvature

variable [FiniteDimensional ℝ Y]

private theorem ae_sub_closedRows
    {K J : ℝ → Torus2 → Y →L[ℝ] Y} {t : ℝ}
    {j : Fin (Module.finrank ℝ Y)} {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j 0 t) :
    ((F - G : cylindricalIntervalClosure Y) :
      Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (fun s y => K s y - J s y) j 0 t := by
  let V : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) t
  let f : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F
  let g : Lp Y 2 (volume : Measure (ℝ × Torus2)) := G
  change ⇑(f - g) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub f g, hF, hG] with z hz hzf hzg
  rw [hz, Pi.sub_apply, hzf, hzg]
  change V.indicator (cylindricalKernelRow K j) z -
    V.indicator (cylindricalKernelRow J j) z =
    V.indicator (cylindricalKernelRow (fun s y => K s y - J s y) j) z
  by_cases hzV : z ∈ V
  · rw [indicator_of_mem hzV, indicator_of_mem hzV, indicator_of_mem hzV]
    simp only [cylindricalKernelRow_eq_adjoint, map_sub, sub_apply]
  · rw [indicator_of_notMem hzV, indicator_of_notMem hzV, indicator_of_notMem hzV, sub_zero]

private theorem closedRow_eq_of_kernel_eq
    {K J : ℝ → Torus2 → Y →L[ℝ] Y} {t : ℝ} (h : K = J)
    {j : Fin (Module.finrank ℝ Y)} {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j 0 t) : F = G := by
  subst J
  exact Subtype.ext (Lp.ext (hF.trans hG.symm))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual Y}

private theorem ae_sub_cylindricalVectorIntegral_rows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y) :
    (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω) =ᵐ[P]
      hW.cylindricalVectorIntegral (fun j => F j - G j) := by
  have hRows (j : Fin (Module.finrank ℝ Y)) :
      (fun ω => hW.cylindricalIntegration (F j) ω - hW.cylindricalIntegration (G j) ω) =ᵐ[P]
        hW.cylindricalIntegration (F j - G j) := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).symm
  filter_upwards [ae_all_iff.2 hRows] with ω hω
  simp only [IsCylindricalWiener.cylindricalVectorIntegral, ← Finset.sum_sub_distrib,
    ← sub_smul, hω]

/-- The tested covariance of a same-noise difference uses the adjoint
of the operator difference on the physical time-space slab. -/
theorem IsCylindricalWiener.integral_mul_inner_sub_kernelVectorIntegral
    (hW : IsCylindricalWiener 𝓕 P W)
    (K J : ℝ → Torus2 → Y →L[ℝ] Y) (t : ℝ)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    (hF : ∀ j, (F j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hG : ∀ j, (G j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn J j 0 t) (u v : Y) :
    (∫ ω, inner ℝ u (hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω) *
      inner ℝ v (hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω) ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
        inner ℝ ((K z.1 z.2 - J z.1 z.2).adjoint u) ((K z.1 z.2 - J z.1 z.2).adjoint v) := by
  let D (s : ℝ) (y : Torus2) := K s y - J s y
  have hD (j : Fin (Module.finrank ℝ Y)) :
      ((F j - G j : cylindricalIntervalClosure Y) :
        Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] cylindricalKernelRowOn D j 0 t :=
    ae_sub_closedRows (hF j) (hG j)
  calc
    _ = ∫ ω, inner ℝ u (hW.cylindricalVectorIntegral (fun j => F j - G j) ω) *
        inner ℝ v (hW.cylindricalVectorIntegral (fun j => F j - G j) ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_sub_cylindricalVectorIntegral_rows hW F G] with ω hω
      rw [hω]
    _ = _ := hW.integral_mul_inner_kernelVectorIntegral D D 0 t
      (fun j => F j - G j) (fun j => F j - G j) u v hD hD

private theorem lintegral_enorm_sq_cylindricalKernelRowOn_le
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t : ℝ}
    (hR : AEStronglyMeasurable (cylindricalKernelRowOn K j 0 t)
      (volume : Measure (ℝ × Torus2))) :
    (∫⁻ z : ℝ × Torus2, ‖cylindricalKernelRowOn K j 0 t z‖ₑ ^ 2) ≤
      ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2 := by
  let μ : Measure (ℝ × Torus2) := volume
  let R := cylindricalKernelRowOn K j 0 t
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
  change (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ) ≤ _
  rw [hm, lintegral_prod _ hProd, ← lintegral_indicator measurableSet_Ioc]
  exact lintegral_mono hpt

private theorem norm_sq_closedCutoffRow_le
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t U : ℝ}
    (hU : 0 ≤ U) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hvar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤
      ENNReal.ofReal U) :
    ‖F‖ ^ 2 ≤ U := by
  let f : Lp Y 2 (volume : Measure (ℝ × Torus2)) := F
  let R := cylindricalKernelRowOn K j 0 t
  have hR : AEStronglyMeasurable R volume := (Lp.aestronglyMeasurable f).congr hF
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  change ‖f‖ₑ ^ (2 : ℕ) ≤ _
  rw [hF₂]
  exact (lintegral_enorm_sq_cylindricalKernelRowOn_le hR).trans hvar

private theorem exists_closedRow_of_lintegral_sq
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t : ℝ}
    (hR : AEStronglyMeasurable (cylindricalKernelRowOn K j 0 t)
      (volume : Measure (ℝ × Torus2)))
    (hV : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) < ∞) :
    ∃ F : cylindricalIntervalClosure Y,
      (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn K j 0 t := by
  let R := cylindricalKernelRowOn K j 0 t
  have hInt := (lintegral_enorm_sq_cylindricalKernelRowOn_le hR).trans_lt hV
  have hLp : MemLp R 2 (volume : Measure (ℝ × Torus2)) := by
    change eLpNorm R 2 (volume : Measure (ℝ × Torus2)) < ∞
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR, ENNReal.toReal_ofNat]
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    have he : (∫⁻ z, ‖R z‖ₑ ^ (2 : ℝ)) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) :=
      lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
    rw [he]
    exact hInt.ne
  have hsupp (z : ℝ × Torus2) (hz : z.1 ∉ Ioc (0 : ℝ) t) : R z = 0 :=
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hz) _
  exact ⟨⟨hLp.toLp R, mem_cylindricalIntervalClosure_of_memLp_slab t hLp hsupp⟩, hLp.coeFn_toLp⟩

private theorem aestronglyMeasurable_cylindricalKernelRowOn_lagLocalized
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {t : ℝ} {ξ : Fin 2 → ℝ}
    (hLift : ContinuousOn (fun w : ℝ × (Fin 2 → ℝ) =>
      K w.1 (torusProj w.2) t (torusProj ξ)) (Ioo (0 : ℝ) t ×ˢ univ))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχm : Measurable χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) (j : Fin (Module.finrank ℝ Y)) :
    AEStronglyMeasurable
      (cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N t (torusProj ξ)) j 0 t)
      (volume : Measure (ℝ × Torus2)) := by
  let J := lagLocalizedCovariantHeatKernel K ρ χ ε N t (torusProj ξ)
  let V : Set (ℝ × Torus2) := Ioo (0 : ℝ) t ×ˢ univ
  have hV : MeasurableSet V := measurableSet_Ioo.prod MeasurableSet.univ
  have hBase : ContinuousOn (fun z : ℝ × Torus2 => K z.1 z.2 t (torusProj ξ)) V := by
    let π : (ℝ × (Fin 2 → ℝ)) → ℝ × Torus2 := Prod.map id torusProj
    have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
    apply continuousOn_iff_continuous_domRestrict.2
    apply (hπ.restrictPreimage V).continuous_comp_iff.1
    exact continuousOn_iff_continuous_domRestrict.1 hLift
  have hρc : Continuous (rhoEps ρ ε) :=
    hρ.1.continuous.comp (continuous_const.mul continuous_id)
  have hc : Measurable fun s : ℝ => rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) :=
    (hρc.measurable.comp (measurable_const.sub measurable_id)).mul
      (hχm.comp (measurable_const.mul (measurable_const.sub measurable_id)))
  let b := stdOrthonormalBasis ℝ Y j
  let g : ℝ × Torus2 → Y := fun z => (J z.1 z.2).adjoint b
  have hg : AEStronglyMeasurable g (volume.restrict V) := by
    have hJ : AEStronglyMeasurable (fun z : ℝ × Torus2 => J z.1 z.2) (volume.restrict V) :=
      (hc.comp measurable_fst).aestronglyMeasurable.smul (hBase.aestronglyMeasurable hV)
    have hadj : Continuous fun A : Y →L[ℝ] Y => A.adjoint b :=
      (ContinuousLinearMap.apply ℝ Y b).continuous.comp ContinuousLinearMap.adjoint.continuous
    exact hadj.comp_aestronglyMeasurable hJ
  have hR : cylindricalKernelRowOn J j 0 t = V.indicator g := by
    funext z
    change (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (cylindricalKernelRow J j) z = V.indicator g z
    by_cases hz : z.1 ∈ Ioo (0 : ℝ) t
    · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from ⟨hz.1, hz.2.le⟩),
        indicator_of_mem (show z ∈ V from ⟨hz, mem_univ _⟩)]
      exact cylindricalKernelRow_eq_adjoint J j z
    · rw [indicator_of_notMem (show z ∉ V from fun h => hz h.1)]
      by_cases hA : z.1 ∈ Ioc (0 : ℝ) t
      · have hzt : z.1 = t := le_antisymm hA.2 (not_lt.1 fun h => hz ⟨hA.1, h⟩)
        have hJ₀ : J z.1 z.2 = 0 :=
          lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t (torusProj ξ)
            z.1 z.2 (by rw [hzt, sub_self, mul_zero]; norm_num [mem_Icc])
        rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hA),
          cylindricalKernelRow_eq_adjoint, hJ₀]
        simp
      · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hA) _
  rw [hR]
  exact (aestronglyMeasurable_indicator_iff hV).2 hg

section Covariant

variable {𝔨 : Type*} [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨]
  [FiniteDimensional ℝ 𝔨]

private theorem lintegral_sq_scalarKernel_le_div_lag
    (act : 𝔨 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} (hT : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj))
    {C : ℝ} (hFlat : ∀ r : ℝ, 0 < r → r ≤ 1 → torusHeatKernel (2 * r) 0 ≤ C / r) :
    ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T → ∀ x,
      (∫⁻ y : Torus2, ‖p s y t x‖ₑ ^ 2) ≤ ENNReal.ofReal (C / (t - s)) := by
  intro s t hs hst ht x
  rw [lintegral_sq_spatial_row_eq
    (Proofs.memLp_fundamentalSol_row (show IsFundamentalSolOn _ _ p from hp) hs hst ht x)]
  apply ENNReal.ofReal_le_ofReal
  refine (Proofs.integral_norm_sq_isCovHeatKernel_le act hskew hp hs hst ht
    (fun r hr => hB r ⟨hs.trans hr.1, hr.2.le.trans ht⟩) x).trans ?_
  exact hFlat _ (sub_pos.2 hst) ((sub_le_self _ hs.le).trans (ht.trans hT))

/-- The undifferentiated covariant kernel difference is controlled by
the length of the active lag band divided by its strictly positive lower edge. -/
theorem IsCovHeatKernel.exists_lintegral_sq_sub_lagLocalized_le
    (act : 𝔨 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} (hT : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ σ χ : ℝ → ℝ},
      ρ ∈ mollifierClass → σ ∈ mollifierClass →
      (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε δ N : ℝ}, 0 < ε → 0 < δ → 0 < N → ∀ t ≤ T, ∀ x,
      let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2))
      let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2))
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel p ρ χ ε N t x s y -
          lagLocalizedCovariantHeatKernel p σ χ δ N t x s y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (max 0 (u - l) / l)) := by
  obtain ⟨C, hC, hFlat⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C, hC, ?_⟩
  intro ρ σ χ hρ hσ hχ hSupp ε δ N hε hδ hN t ht x
  exact lintegral_sq_sub_lagLocalizedCovariantHeatKernel_le
    p hρ hσ hχ hSupp hε hδ hN t x hC.le fun _ hs =>
      lintegral_sq_scalarKernel_le_div_lag act hskew hT hp hB hFlat hs.1 hs.2 ht x

/-- An actual scalar covariant heat band has a uniform squared operator row bound
over space and time. The temporal cutoff and the dyadic scale can vary independently. -/
theorem IsCovHeatKernel.exists_lintegral_sq_lagLocalized_le_uniform
    (act : 𝔨 →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} (hT : T ≤ 1) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {p : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hp : IsCovHeatKernel act T B p)
    (hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ},
      ρ ∈ mollifierClass → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ≤ T, ∀ x,
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel p ρ χ ε N t x s y‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hFlat⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C * 256, by positivity, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hε hN t ht x
  exact lintegral_sq_lagLocalizedCovariantHeatKernel_le_uniform
    p hρ hχ hSupp hε hN t x hC.le fun _ hs =>
      lintegral_sq_scalarKernel_le_div_lag act hskew hT hp hB hFlat hs.1 hs.2 ht x

end Covariant

section NoiseSpaceBand

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem norm_yEndSum_sq_le
    (a : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (b : V →L[ℝ] V) :
    ‖yEndSum a b‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  let M := max ‖a‖ ‖b‖
  have hM : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have hOp : ‖yEndSum a b‖ ≤ M := ContinuousLinearMap.opNorm_le_bound _ hM fun z => by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg z))
      (by norm_num : (2 : ℕ) ≠ 0)).mp
    have hValue : ‖yEndSum a b z‖ ^ 2 = ‖a z.fst‖ ^ 2 + ‖b z.snd‖ ^ 2 := by
      change ‖WithLp.toLp 2 (a z.fst, b z.snd)‖ ^ 2 = _
      exact WithLp.prod_norm_sq_eq_of_L2 _
    rw [hValue, mul_pow, WithLp.prod_norm_sq_eq_of_L2 z, mul_add, ← mul_pow, ← mul_pow]
    refine add_le_add ?_ ?_ <;> apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    · exact (a.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (b.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hOp 2).trans ?_
  by_cases hab : ‖a‖ ≤ ‖b‖
  · rw [show M = ‖b‖ from max_eq_right hab]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [show M = ‖a‖ from max_eq_left (le_of_not_ge hab)]
    exact le_add_of_nonneg_right (sq_nonneg _)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem lintegral_sq_yKernel_row_le
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {s t : ℝ} {x : Torus2}
    (hq : MemLp (fun y => q s y t x) 2 (volume : Measure Torus2)) :
    (∫⁻ y, ‖yKernel q p s y t x‖ₑ ^ 2) ≤
      (∫⁻ y, ‖q s y t x‖ₑ ^ 2) + ∫⁻ y, ‖p s y t x‖ₑ ^ 2 := by
  calc
    _ ≤ ∫⁻ y, (‖q s y t x‖ₑ ^ 2 + ‖p s y t x‖ₑ ^ 2) := by
      apply lintegral_mono
      intro y
      simpa only [yKernel, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using
        ENNReal.ofReal_le_ofReal (norm_yEndSum_sq_le (q s y t x) (p s y t x))
    _ = _ := lintegral_add_left' (hq.aestronglyMeasurable.enorm.pow_const 2) _

/-- Uniform squared row bound for the full noise-space covariant band.
The two genuine heat kernels use the same background and cutoff.
The constant is independent of the flow, with curvature dependence in the stated factor. -/
theorem exists_lintegral_sq_lagLocalizedYKernel_le_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤}, IsInitialClassFlow S κ T A₀ B →
        κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
        ∀ {ρ χ : ℝ → ℝ},
          ρ ∈ mollifierClass → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
          Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ≤ T, ∀ x,
          (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
            ‖lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x s y‖ₑ ^ 2) ≤
            ENNReal.ofReal (C * G ^ 2) := by
  obtain ⟨C, hC, hFlat⟩ := Proofs.exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨C * 512, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT q hq p hp G ρ χ hρ hχ hSupp ε N hε hN t ht x
  have hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj) := fun s hs =>
    contDiff_torusLift_slice (hI.1.2.1.1.of_le (by simp)) hs
  have hG : 1 ≤ G := by
    dsimp only [G]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (intervalIntegral.integral_nonneg hI.1.1.le fun _ _ =>
        Real.iSup_nonneg (fun _ => norm_nonneg _)))
  have hG₂ : 1 ≤ G ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hG 2
  have hRows (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) :
      (∫⁻ y, ‖yKernel q p s y t x‖ₑ ^ 2) ≤
        ENNReal.ofReal ((C * G ^ 2 + C) / (t - s)) := by
    have hRow := Proofs.memLp_fundamentalSol_row
      (show IsFundamentalSolOn _ _ q from hq) hs.1 hs.2 ht x
    refine (lintegral_sq_yKernel_row_le (p := p) hRow).trans ?_
    have hSq := lintegral_sq_curvatureKernel_le_div_lag hI hκ hT hq hFlat hs.1 hs.2 ht x
    have hSp := lintegral_sq_scalarKernel_le_div_lag ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      S.inner_rhoStar_left hT hp hB hFlat hs.1 hs.2 ht x
    refine (add_le_add hSq hSp).trans_eq ?_
    have hlag : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hC.le (sq_nonneg G)) hlag)
      (div_nonneg hC.le hlag), ← add_div]
  refine (lintegral_sq_lagLocalizedCovariantHeatKernel_le_uniform
    (yKernel q p) hρ hχ hSupp hε hN t x (by positivity) hRows).trans ?_
  exact ENNReal.ofReal_le_ofReal
    (by nlinarith [mul_le_mul_of_nonneg_left hG₂ hC.le])

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem contDiff_yEndSum :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun ab : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) × (V →L[ℝ] V) =>
      yEndSum ab.1 ab.2) := by
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let D := ContinuousLinearMap.prodMapL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) V V
  change ContDiff ℝ (⊤ : ℕ∞) (fun ab => P.symm.toContinuousLinearMap.comp
    ((D ab).comp P.toContinuousLinearMap))
  exact contDiff_const.clm_comp (D.contDiff.clm_comp contDiff_const)

/-- The direct sum of the actual heat kernels is smooth on the source-target triangle. -/
theorem contDiffOn_lift_yKernel {S : YMHSetting n 𝔤 V} {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
      yKernel q p w.1 (torusProj w.2.1) w.2.2.1 (torusProj w.2.2.2))
      {w | 0 < w.1 ∧ w.1 < w.2.2.1 ∧ w.2.2.1 ≤ T} := by
  have hPair := (show IsFundamentalSolOn _ _ q from hq).1.prodMk
    (show IsFundamentalSolOn _ _ p from hp).1
  simpa only [Function.comp_def, yKernel, Prod.fst, Prod.snd] using
    (contDiff_yEndSum (𝔤 := 𝔤) (V := V)).comp_contDiffOn hPair

private theorem continuousOn_lift_yKernel_source {S : YMHSetting n 𝔤 V} {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {t : ℝ} (ht : t ≤ T) (ξ : Fin 2 → ℝ) :
    ContinuousOn (fun w : ℝ × (Fin 2 → ℝ) => yKernel q p w.1 (torusProj w.2) t (torusProj ξ))
      (Ioo (0 : ℝ) t ×ˢ univ) := by
  let A := Ioo (0 : ℝ) t ×ˢ (univ : Set (Fin 2 → ℝ))
  let g (z : ℝ × (Fin 2 → ℝ)) := (z.1, z.2, t, ξ)
  have hg : Continuous g :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hDom : MapsTo g A {w | 0 < w.1 ∧ w.1 < w.2.2.1 ∧ w.2.2.1 ≤ T} :=
    fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩
  simpa only [Function.comp_def, g, Prod.fst, Prod.snd] using
    (contDiffOn_lift_yKernel hq hp).continuousOn.comp hg.continuousOn hDom

/-- For each scale, the actual localized noise-space kernel is bounded on
the full positive source slab, uniformly in both spatial variables. -/
theorem exists_norm_lagLocalizedYKernel_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  obtain ⟨M₁, h₁⟩ := exists_norm_lagLocalizedCurvature_le hI hκ hT hq hρ hχ hSupp ε N
  have hB : ∀ s ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (B s ∘ torusProj) := fun s hs =>
    contDiff_torusLift_slice (hI.1.2.1.1.of_le (by simp)) hs
  obtain ⟨M₂, h₂⟩ := exists_norm_lagLocalizedCovariantHeatKernel_le _ S.inner_rhoStar_left
    hT hp hB hρ hχ hSupp ε N
  refine ⟨M₁ + M₂, fun t ht s hs x y => ?_⟩
  let c := rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s))
  have hSum : ‖yEndSum (q s y t x) (p s y t x)‖ ≤ ‖q s y t x‖ + ‖p s y t x‖ := by
    have hNonneg : 0 ≤ ‖q s y t x‖ + ‖p s y t x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hProd : 0 ≤ ‖q s y t x‖ * ‖p s y t x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hNonneg (by norm_num : (2 : ℕ) ≠ 0)).mp
    exact (norm_yEndSum_sq_le _ _).trans (by nlinarith only [hProd])
  calc
    _ = ‖c‖ * ‖yEndSum (q s y t x) (p s y t x)‖ := norm_smul _ _
    _ ≤ ‖c‖ * (‖q s y t x‖ + ‖p s y t x‖) := mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ = ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ +
        ‖lagLocalizedCovariantHeatKernel p ρ χ ε N t x s y‖ := by
      simp only [lagLocalizedCovariantHeatKernel, norm_smul, ← mul_add, c]
    _ ≤ _ := add_le_add (h₁ t ht s hs x y) (h₂ t ht s hs x y)

/-- The genuine noise-space heat band defines closed cylindrical adjoint rows.
Their squared norms inherit the uniform curvature-weighted estimate. -/
theorem exists_closedRows_lagLocalizedYKernel :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤}, IsInitialClassFlow S κ T A₀ B →
        κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
        ∀ {ρ χ : ℝ → ℝ},
          ρ ∈ mollifierClass → Measurable χ → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
          Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ≤ T, ∀ x,
          ∃ F : Fin (Module.finrank ℝ (NoiseSpace 𝔤 V)) →
              cylindricalIntervalClosure (NoiseSpace 𝔤 V),
            (∀ j, (F j : Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalKernelRowOn
                (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) j 0 t) ∧
            ∀ j, ‖F j‖ ^ 2 ≤ C * G ^ 2 := by
  obtain ⟨C, hC, hVar⟩ :=
    exists_lintegral_sq_lagLocalizedYKernel_le_uniform (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT q hq p hp G ρ χ hρ hχm hχ hSupp ε N hε hN t ht x
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hv := hVar hI hκ hT hq hp hρ hχ hSupp hε hN t ht (torusProj ξ)
  have hU : 0 ≤ C * G ^ 2 := mul_nonneg hC.le (sq_nonneg G)
  let Y := NoiseSpace 𝔤 V
  let J := lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t (torusProj ξ)
  let μ : Measure (ℝ × Torus2) := volume
  have hRows (j : Fin (Module.finrank ℝ Y)) :
      ∃ F : cylindricalIntervalClosure Y, (F : Lp Y 2 μ) =ᵐ[μ] cylindricalKernelRowOn J j 0 t := by
    have hMeas := aestronglyMeasurable_cylindricalKernelRowOn_lagLocalized
      (continuousOn_lift_yKernel_source hq hp ht ξ) hρ hχm hSupp ε N j
    exact exists_closedRow_of_lintegral_sq (K := J) hMeas (hv.trans_lt ENNReal.ofReal_lt_top)
  choose F hF using hRows
  exact ⟨F, hF, fun j => norm_sq_closedCutoffRow_le hU (hF j) hv⟩

end NoiseSpaceBand

private theorem inner_eq_zero_of_lag_supported_rows
    {D : ℝ → ℝ → Torus2 → Y →L[ℝ] Y} {l u a b : ℝ}
    (hD : ∀ t s y, t - s ∉ Icc l u → D t s y = 0)
    {j k : Fin (Module.finrank ℝ Y)} {F G : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (D a) j 0 a)
    (hG : (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (D b) k 0 b)
    (hab : max 0 (u - l) < |b - a|) :
    inner ℝ F G = 0 := by
  have hz (t : ℝ) (i : Fin (Module.finrank ℝ Y)) (z : ℝ × Torus2)
      (h : t - z.1 ∉ Icc l u) : cylindricalKernelRowOn (D t) i 0 t z = 0 := by
    let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) t
    change A.indicator (cylindricalKernelRow (D t) i) z = 0
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, cylindricalKernelRow_eq_adjoint, hD t z.1 z.2 h]
      simp
    · exact indicator_of_notMem hzA _
  change inner ℝ (F : Lp Y 2 (volume : Measure (ℝ × Torus2)))
    (G : Lp Y 2 (volume : Measure (ℝ × Torus2))) = 0
  rw [L2.inner_def, ← integral_zero (α := ℝ × Torus2) (G := ℝ) (μ := volume)]
  apply integral_congr_ae
  filter_upwards [hF, hG] with z hzF hzG
  rw [hzF, hzG]
  by_cases ha : a - z.1 ∈ Icc l u
  · have hb : b - z.1 ∉ Icc l u := by
      intro h
      exact (not_le_of_gt hab) ((abs_le.2
        ⟨by linarith only [ha.2, h.1], by linarith only [ha.1, h.2]⟩).trans
          (le_max_right _ _))
    rw [hz b k z hb, inner_zero_right]
  · rw [hz a j z ha, inner_zero_left]

private theorem IsCylindricalWiener.eLpNorm_sub_cylindricalVectorIntegral_le_of_cutoffRows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F G : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {Q p : ℝ} (hp : 2 ≤ p) (hQ : ∀ j, ‖F j - G j‖ ^ 2 ≤ Q) :
    eLpNorm (fun ω => hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω)
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ Y : ℝ) * Q)) := by
  refine (hW.eLpNorm_sub_cylindricalVectorIntegral_le_trace_add_two F G hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have ht : (∑ j, ‖F j - G j‖ ^ 2) ≤ (Module.finrank ℝ Y : ℝ) * Q := by
    calc
      _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), Q := Finset.sum_le_sum (fun j _ => hQ j)
      _ = _ := by simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by linarith)

/-- A uniform squared norm bound on the rows bounds the Gaussian vector
moment by the square root of that bound times the dimension and moment factor. -/
theorem IsCylindricalWiener.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y)
    {Q r : ℝ} (hr : 2 ≤ r) (hQ : ∀ j, ‖F j‖ ^ 2 ≤ Q) :
    eLpNorm (hW.cylindricalVectorIntegral F) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal (Real.sqrt ((r + 2) * (Module.finrank ℝ Y : ℝ) * Q)) := by
  have h := hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_cutoffRows F (fun _ => 0) hr
    (Q := Q) (fun j => by simpa only [sub_zero] using hQ j)
  have hEq : (fun ω => hW.cylindricalVectorIntegral F ω -
      hW.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P] hW.cylindricalVectorIntegral F := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    have hz : hW.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
    rw [hz, sub_zero]
  rwa [eLpNorm_congr_ae hEq] at h

section NoiseSpaceMoments

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise finite probability moments for the actual covariant noise-space
heat band, on a single cylindrical Wiener path. -/
theorem IsCylindricalWiener.exists_eLpNorm_lagLocalizedYKernel_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
        {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
        (hW : IsCylindricalWiener 𝓕 P W),
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤}, IsInitialClassFlow S κ T A₀ B →
        κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
        let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
        ∀ {ρ χ : ℝ → ℝ},
          ρ ∈ mollifierClass → Measurable χ → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
          Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ≤ T, ∀ x,
          ∃ F : Fin (Module.finrank ℝ (NoiseSpace 𝔤 V)) →
              cylindricalIntervalClosure (NoiseSpace 𝔤 V),
            (∀ j, (F j : Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              cylindricalKernelRowOn
                (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) j 0 t) ∧
            ∀ r : ℝ, 2 ≤ r →
              eLpNorm (hW.cylindricalVectorIntegral F) (ENNReal.ofReal r) P ≤
                ENNReal.ofReal (Real.sqrt ((r + 2) *
                  (Module.finrank ℝ (NoiseSpace 𝔤 V) : ℝ) * C) * G) := by
  obtain ⟨C, hC, hRows⟩ := exists_closedRows_lagLocalizedYKernel (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ 𝓕 P hP W hW S κ T A₀ B hI hκ hT q hq p hp G ρ χ hρ hχm hχ hSupp ε N hε hN t ht x
  obtain ⟨F, hF, hnorm⟩ := hRows hI hκ hT hq hp hρ hχm hχ hSupp hε hN t ht x
  refine ⟨F, hF, fun r hr => ?_⟩
  have hG₀ : 0 ≤ G := Real.exp_nonneg _
  refine (hW.eLpNorm_cylindricalVectorIntegral_le_of_cutoffRows F hr hnorm).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [show (r + 2) * (Module.finrank ℝ (NoiseSpace 𝔤 V) : ℝ) * (C * G ^ 2) =
      ((r + 2) * (Module.finrank ℝ (NoiseSpace 𝔤 V) : ℝ) * C) * G ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hG₀]

/-- At a fixed positive terminal point, the pathwise lower-cutoff integrals
converge almost surely to the cylindrical integral of the actual noise band. -/
theorem IsCylindricalWiener.ae_tendsto_noisePathIntegral_lagLocalizedYKernel
    [MeasurableSpace (NoiseSpace 𝔤 V)] [BorelSpace (NoiseSpace 𝔤 V)]
    {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)} (hW : IsCylindricalWiener 𝓕 P W)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N t : ℝ} (hN : 0 < N) (ht₀ : 0 < t) (ht : t ≤ T) (x : Torus2)
    (F : Fin (Module.finrank ℝ (NoiseSpace 𝔤 V)) → cylindricalIntervalClosure (NoiseSpace 𝔤 V))
    (hF : ∀ j, (F j : Lp (NoiseSpace 𝔤 V) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) j 0 t) :
    ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (W ω)
      (lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x) r t)
      (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω)) := by
  let Y := NoiseSpace 𝔤 V
  let J := lagLocalizedCovariantHeatKernel (yKernel q p) ρ χ ε N t x
  let t' : ℝ≥0 := ⟨t, ht₀.le⟩
  have ht' : 0 < t' := NNReal.coe_pos.1 ht₀
  have hSmooth : KernelSmoothOnPositiveTails J t' :=
    kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel_of_contDiffOn
      (contDiffOn_lift_yKernel hq hp) hρ hχsmooth hSupp ε hN (t := t') ht x
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedYKernel_le hI hκ hT hq hp hρ hχ hSupp ε N
  have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (t' : ℝ)) (y : Torus2) :
      ‖J s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t ⟨ht₀.le, ht⟩ s hs x y
  let hMem (j : Fin (Module.finrank ℝ Y)) :=
    memLp_cylindricalKernelInitialRow_of_power ht' hSmooth j
      (γ := 0) le_rfl (by norm_num) M hEnv
  have hEq (j : Fin (Module.finrank ℝ Y)) :
      F j = cylindricalKernelInitialInput ht' hSmooth (hMem j) :=
    closedRow_eq_of_kernel_eq rfl (hF j) (hMem j).coeFn_toLp
  obtain ⟨_, _, _, _, _, hlim⟩ := hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power
    ht' hSmooth (γ := 0) le_rfl (by norm_num) M hEnv
  filter_upwards [hlim] with ω hω
  rw [funext hEq]
  exact hω.2

end NoiseSpaceMoments

private theorem norm_sq_integral_sub_cutoffRows_le
    {F G : ℝ → Fin (Module.finrank ℝ Y) → cylindricalIntervalClosure Y}
    {D : ℝ → ℝ → Torus2 → Y →L[ℝ] Y} {l u a b Q : ℝ}
    (hab : a ≤ b) (hQ : 0 ≤ Q)
    (hD : ∀ t s y, t - s ∉ Icc l u → D t s y = 0)
    (hF : ∀ t ∈ Ioc a b, ∀ j, ((F t j - G t j : cylindricalIntervalClosure Y) :
      Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume] cylindricalKernelRowOn (D t) j 0 t)
    (hRow : ∀ t ∈ Ioc a b, ∀ j, ‖F t j - G t j‖ ^ 2 ≤ Q)
    (hIntF : ∀ j, IntegrableOn (fun t => F t j) (Ioc a b) volume)
    (hIntG : ∀ j, IntegrableOn (fun t => G t j) (Ioc a b) volume)
    (j : Fin (Module.finrank ℝ Y)) :
    ‖(∫ t in Ioc a b, F t j) - ∫ t in Ioc a b, G t j‖ ^ 2 ≤
      (b - a) * min (b - a) (2 * max 0 (u - l)) * Q := by
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  rw [← integral_sub (hIntF j) (hIntG j)]
  exact norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab (le_max_left _ _) hQ
    ((hIntF j).sub (hIntG j)) (fun t ht => hRow t ht j)
    (fun s hs t ht h => inner_eq_zero_of_lag_supported_rows hD (hF s hs j) (hF t ht j) h)

section InitialCurvature

variable {n : ℕ} {𝔤 E Ξ : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [mΞ : MeasurableSpace Ξ]
  {𝓕' : Filtration ℝ≥0 mΞ} {μ : Measure Ξ} [IsProbabilityMeasure μ]

/-- The squared operator difference of the actual curvature kernel is
bounded by the active lag width over its lower edge, with the curvature growth. -/
theorem IsInitialClassFlow.exists_lintegral_sq_sub_lagLocalizedCurvature_le
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ σ χ : ℝ → ℝ},
      ρ ∈ mollifierClass → σ ∈ mollifierClass →
      (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε δ N : ℝ}, 0 < ε → 0 < δ → 0 < N → ∀ t ≤ T, ∀ x,
      let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2))
      let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2))
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y -
          lagLocalizedCovariantHeatKernel q σ χ δ N t x s y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * G ^ 2 * (max 0 (u - l) / l)) := by
  intro G
  obtain ⟨C, hC, hSpatial⟩ := hI.exists_lintegral_sq_curvatureKernel_le_div_lag hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ σ χ hρ hσ hχ hSupp ε δ N hε hδ hN t ht x
  exact lintegral_sq_sub_lagLocalizedCovariantHeatKernel_le q hρ hσ hχ hSupp hε hδ hN t x
    (mul_nonneg hC.le (sq_nonneg G)) (fun s hs => hSpatial hs.1 hs.2 ht x)

/-- The actual curvature heat band has a uniform squared operator row bound
with the curvature growth factor. -/
theorem IsInitialClassFlow.exists_lintegral_sq_lagLocalizedCurvature_le_uniform
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ},
      ρ ∈ mollifierClass → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε N : ℝ}, 0 < ε → 0 < N → ∀ t ≤ T, ∀ x,
      (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
        ‖lagLocalizedCovariantHeatKernel q ρ χ ε N t x s y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * G ^ 2) := by
  intro G
  obtain ⟨C, hC, hSpatial⟩ := hI.exists_lintegral_sq_curvatureKernel_le_div_lag hκ hT hq
  refine ⟨C * 256, by positivity, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hε hN t ht x
  rw [show C * 256 * G ^ 2 = C * G ^ 2 * 256 by ring]
  exact lintegral_sq_lagLocalizedCovariantHeatKernel_le_uniform q hρ hχ hSupp hε hN t x
    (mul_nonneg hC.le (sq_nonneg G)) (fun s hs => hSpatial hs.1 hs.2 ht x)

/-- The actual curvature kernel difference has a quantitative
same-noise comparison on the intersection of the dyadic and cutoff
lag bands. The two regularization parameters act on one Wiener process. -/
theorem IsInitialClassFlow.exists_sameNoise_lagLocalizedCurvature_comparison
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {w : Ξ → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕' μ w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ σ χ : ℝ → ℝ},
      ρ ∈ mollifierClass → σ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ τ ≥ 0, χ τ ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {ε δ N : ℝ}, 0 < ε → 0 < δ → 0 < N → ∀ x,
      let l := max ((N ^ 2)⁻¹ / 16) (min (ε ^ 2) (δ ^ 2))
      let u := min (16 * (N ^ 2)⁻¹) (2 * max (ε ^ 2) (δ ^ 2))
      let width := max 0 (u - l)
      let Q := C * G ^ 2 * (width / l)
      let J t := lagLocalizedCovariantHeatKernel q ρ χ ε N t x
      let K t := lagLocalizedCovariantHeatKernel q σ χ δ N t x
      let D t s y := J t s y - K t s y
      ∃ X Z : ℝ × Ξ → OneFormVal 𝔤, Measurable X ∧ Measurable Z ∧
        (∀ t ∈ Ioc (0 : ℝ) T,
          (∀ᵐ ω ∂μ, Tendsto (fun r => noisePathIntegral (w ω) (J t) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω)))) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun r => noisePathIntegral (w ω) (K t) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (Z (t, ω))))) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ v v' : OneFormVal 𝔤,
            (∫ ω, inner ℝ v (X (t, ω) - Z (t, ω)) *
                inner ℝ v' (X (t, ω) - Z (t, ω)) ∂μ) =
              ∫ z in Prod.fst ⁻¹' Ioc (0 : ℝ) t,
                inner ℝ ((D t z.1 z.2).adjoint v) ((D t z.1 z.2).adjoint v')) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => X (t, ω) - Z (t, ω)) (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (Real.sqrt
                ((p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * Q))) ∧
        (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          (∀ᵐ ω ∂μ, IntervalIntegrable (fun t => X (t, ω) - Z (t, ω)) volume a b) ∧
          ∀ p : ℝ, 2 ≤ p →
            eLpNorm (fun ω => ∫ t in a..b, X (t, ω) - Z (t, ω)) (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (Real.sqrt ((p + 2) * (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                ((b - a) * min (b - a) (2 * width) * Q)))) ∧
        (2 * max (ε ^ 2) (δ ^ 2) ≤ (N ^ 2)⁻¹ / 16 →
          (∀ t ∈ Icc (0 : ℝ) T, (fun ω => X (t, ω)) =ᵐ[μ] fun ω => Z (t, ω)) ∧
          ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
            (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[μ] fun ω => ∫ t in a..b, Z (t, ω)) := by
  intro G
  obtain ⟨C, hC, hSpatial⟩ := hI.exists_lintegral_sq_curvatureKernel_le_div_lag hκ hT hq
  obtain ⟨_, _, hRows⟩ :=
    hI.exists_continuous_timeIntegral_lagLocalizedCurvature_le hW hκ hT hq
  obtain ⟨_, _, hPoint⟩ := hI.exists_eLpNorm_lagLocalizedCurvature_le hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ σ χ hρ hσ hχsmooth hχ hSupp ε δ N hε hδ hN x l u width Q J K D
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  have hT₀ : 0 ≤ T := hI.1.1.le
  obtain ⟨F, hF, hRowsF, _⟩ := hRows hρ hχsmooth hχ hSupp ε N hN x
  obtain ⟨H, hH, hRowsH, _⟩ := hRows hσ hχsmooth hχ hSupp δ N hN x
  obtain ⟨X, hX, hFixedX, hIntX⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hT₀ F hF
  obtain ⟨Z, hZ, hFixedZ, hIntZ⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hT₀ H hH
  have hl : 0 < l := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le (le_max_left _ _)
  have hQ : 0 ≤ Q :=
    mul_nonneg (mul_nonneg hC.le (sq_nonneg G)) (div_nonneg (le_max_left _ _) hl.le)
  have hD (t s : ℝ) (y : Torus2) (h : t - s ∉ Icc l u) : D t s y = 0 :=
    lagLocalizedCovariantHeatKernel_sub_eq_zero_of_not_mem_lag q
      hρ hσ hSupp hε hδ hN t x s y h
  have hRowsD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : I) :
      ((F t j - H t j : cylindricalIntervalClosure Y) :
        Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (D t) j 0 t :=
    ae_sub_closedRows (hRowsF t ht j) (hRowsH t ht j)
  have hRow (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : I) : ‖F t j - H t j‖ ^ 2 ≤ Q :=
    norm_sq_closedCutoffRow_le hQ (hRowsD t ht j)
      (lintegral_sq_sub_lagLocalizedCovariantHeatKernel_le q hρ hσ hχ hSupp hε hδ hN t x
        (mul_nonneg hC.le (sq_nonneg G)) (fun s hs => hSpatial hs.1 hs.2 ht.2 x))
  have hPath (φ : ℝ → ℝ) (hφ : φ ∈ mollifierClass) (e : ℝ)
      (F₀ : ℝ → I → cylindricalIntervalClosure Y) (X₀ : ℝ × Ξ → Y)
      (hr : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
        (F₀ t j : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel q φ χ e N t x) j 0 t)
      (hf : ∀ t ∈ Icc (0 : ℝ) T,
        (fun ω => X₀ (t, ω)) =ᵐ[μ] hW.cylindricalVectorIntegral (F₀ t))
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      ∀ᵐ ω ∂μ, Tendsto
        (fun r => noisePathIntegral (w ω) (lagLocalizedCovariantHeatKernel q φ χ e N t x) r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (X₀ (t, ω))) := by
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    obtain ⟨A, hA, hLim, _⟩ := hPoint hφ hχsmooth hχ hSupp e N hN t ht' x
    have hA' : A = F₀ t := funext fun j => closedRow_eq_of_kernel_eq rfl (hA j) (hr t ht' j)
    filter_upwards [hLim ht.1, hf t ht'] with ω hω hv
    rw [hv, ← hA']
    exact hω
  refine ⟨X, Z, hX, hZ, fun t ht => ⟨hPath ρ hρ ε F X hRowsF hFixedX t ht,
    hPath σ hσ δ H Z hRowsH hFixedZ t ht⟩, ?_, ?_, ?_⟩
  · intro t ht
    have he :
        (fun ω => X (t, ω) - Z (t, ω)) =ᵐ[μ]
          fun ω => hW.cylindricalVectorIntegral (F t) ω - hW.cylindricalVectorIntegral (H t) ω :=
      (hFixedX t ht).sub (hFixedZ t ht)
    refine ⟨fun v v' => ?_, fun p hp => ?_⟩
    · calc
        _ = ∫ ω, inner ℝ v (hW.cylindricalVectorIntegral (F t) ω -
                hW.cylindricalVectorIntegral (H t) ω) *
            inner ℝ v' (hW.cylindricalVectorIntegral (F t) ω -
                hW.cylindricalVectorIntegral (H t) ω) ∂μ := by
          apply integral_congr_ae
          filter_upwards [he] with ω hω
          rw [hω]
        _ = _ := hW.integral_mul_inner_sub_kernelVectorIntegral (J t) (K t) t
          (F t) (H t) (hRowsF t ht) (hRowsH t ht) v v'
    · rw [eLpNorm_congr_ae he]
      exact hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_cutoffRows (F t) (H t) hp (hRow t ht)
  · intro a b ha hab hb
    have ht (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Icc (0 : ℝ) T :=
      ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hIntF (j : I) : IntegrableOn (fun t => F t j) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        (((hF j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    have hIntH (j : I) : IntegrableOn (fun t => H t j) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        (((hH j).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
    let F₁ (j : I) := ∫ t in Ioc a b, F t j
    let H₁ (j : I) := ∫ t in Ioc a b, H t j
    have hBound (j : I) :
        ‖F₁ j - H₁ j‖ ^ 2 ≤ (b - a) * min (b - a) (2 * width) * Q :=
      norm_sq_integral_sub_cutoffRows_le hab hQ hD
        (fun t hs => hRowsD t (ht t hs)) (fun t hs => hRow t (ht t hs)) hIntF hIntH j
    have hi :
        ∀ᵐ ω ∂μ, IntervalIntegrable (fun t => X (t, ω) - Z (t, ω)) volume a b ∧
          (∫ t in a..b, X (t, ω) - Z (t, ω)) =
            hW.cylindricalVectorIntegral F₁ ω - hW.cylindricalVectorIntegral H₁ ω := by
      filter_upwards [hIntX ha hab hb, hIntZ ha hab hb] with ω hx hz
      refine ⟨hx.1.sub hz.1, ?_⟩
      rw [intervalIntegral.integral_sub hx.1 hz.1, hx.2, hz.2]
    refine ⟨hi.mono (fun _ h => h.1), fun p hp => ?_⟩
    rw [eLpNorm_congr_ae (hi.mono fun _ h => h.2)]
    exact hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_cutoffRows F₁ H₁ hp hBound
  · intro hp
    have hStable (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : F t = H t := by
      have hk : J t = K t :=
        lagLocalizedCovariantHeatKernel_eq_of_plateau q hρ hσ hSupp hε hδ hN hp t x
      exact funext fun j => closedRow_eq_of_kernel_eq hk (hRowsF t ht j) (hRowsH t ht j)
    refine ⟨fun t ht => ?_, ?_⟩
    · have hx := hFixedX t ht
      rw [hStable t ht] at hx
      exact hx.trans (hFixedZ t ht).symm
    · intro a b ha hab hb
      have he (j : I) : (∫ t in Ioc a b, F t j) = ∫ t in Ioc a b, H t j := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))]
          with t ht
        rw [hStable t ⟨ha.trans ht.1.le, ht.2.trans hb⟩]
      filter_upwards [hIntX ha hab hb, hIntZ ha hab hb] with ω hx hz
      rw [hx.2, hz.2, funext he]

end InitialCurvature

end YangMillsGlobal
