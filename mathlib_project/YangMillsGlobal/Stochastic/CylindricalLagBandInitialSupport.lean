/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandClosedSlab

import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-! # Initial support of the actual linear lag bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Before the first admissible lag, the kernel is identically zero for
all nonnegative source times. The bound is uniform in the cutoff. -/
theorem lagLocalizedCovariantHeatKernel_eq_zero_of_terminal_lt
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε : ℝ) {N : ℝ} (hN : 0 < N) {t s : ℝ}
    (ht : t < (N ^ 2)⁻¹ / 16) (hs : 0 ≤ s) (x y : Torus2) :
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y = 0 := by
  have hN₂ : 0 < N ^ 2 := sq_pos_of_pos hN
  have hLag : N ^ 2 * (t - s) < 1 / 16 := calc
    _ ≤ N ^ 2 * t := mul_le_mul_of_nonneg_left (sub_le_self _ hs) hN₂.le
    _ < N ^ 2 * ((N ^ 2)⁻¹ / 16) := mul_lt_mul_of_pos_left ht hN₂
    _ = _ := by rw [← mul_div_assoc, mul_inv_cancel₀ hN₂.ne']
  exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y
    (fun h => (not_le_of_gt hLag) h.1)

/-- The zero kernel before the first lag gives a single event of vanishing
for the actual sample-continuous version, at all times and spatial points
in the initial strip. Both the Higgs and curvature carriers use this proof. -/
theorem ae_lagLocalizedVersion_eq_zero_of_terminal_lt
    [FiniteDimensional ℝ E] [MeasurableSpace E] {W : Ω → ℝ → TestDual E} {b : ℝ}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ρ : ℝ → ℝ) (ε : ℝ) {N : ℝ} (hN : 0 < N)
    {U : (Icc (0 : ℝ) b × Torus2) × Ω → E}
    (hCont : ∀ ω, Continuous fun p => U (p, ω))
    (hZero : ∀ p : Icc (0 : ℝ) b × Torus2, (p.1 : ℝ) = 0 → ∀ᵐ ω ∂P, U (p, ω) = 0)
    (hLim : ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) :
    ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2,
      (p.1 : ℝ) < (N ^ 2)⁻¹ / 16 → U (p, ω) = 0 := by
  let Q := Icc (0 : ℝ) b × Torus2
  let A := {p : Q // (p.1 : ℝ) < (N ^ 2)⁻¹ / 16}
  have hPoint (p : A) : ∀ᵐ ω ∂P, U (p.1, ω) = 0 := by
    rcases p.1.1.2.1.eq_or_lt with ht | ht
    · exact hZero p.1 ht.symm
    · filter_upwards [hLim p.1 ht] with ω hU
      apply tendsto_nhds_unique hU
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with r hr
      let J := lagLocalizedCovariantHeatKernel K ρ χ ε N p.1.1 p.1.2
      have hK (s : ℝ) (hs : s ∈ Icc r (p.1.1 : ℝ)) (y : Torus2) :
          J s y = 0 :=
        lagLocalizedCovariantHeatKernel_eq_zero_of_terminal_lt K hSupp ρ ε hN p.2
          (hr.1.le.trans hs.1) p.1.2 y
      change 0 = noisePathIntegral (W ω) J r p.1.1
      rw [noisePathIntegral_eq_of_zero_upper_strip (W ω) J le_rfl hr.2.le hK]
      simp only [noisePathIntegral, sub_self, intervalIntegral.integral_same]
  have hAll := ae_forall_eq_of_continuous_of_forall_ae_eq (B := A) (ι := Unit) (P := P)
    (fun _ p ω => U (p.1, ω)) (fun _ _ _ => 0)
    (fun _ ω => (hCont ω).comp continuous_subtype_val) (fun _ _ => continuous_const)
    (fun _ p => hPoint p)
  exact hAll.mono fun ω hω p hp => hω () ⟨p, hp⟩

/-- The actual dyadic bands at every dyadic physical cutoff have the
A-024 support constant `1/16` on one event. In particular, the stabilized
choice of cutoff for each band has the same initial support. -/
theorem ae_dyadic_lagLocalizedVersions_eq_zero_of_terminal_lt
    [FiniteDimensional ℝ E] [MeasurableSpace E] {W : Ω → ℝ → TestDual E} {b : ℝ}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {χ : ℝ → ℝ} (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ρ : ℝ → ℝ)
    {U : ℕ → ℕ → (Icc (0 : ℝ) b × Torus2) × Ω → E}
    (hCont : ∀ k j ω, Continuous fun p => U k j (p, ω))
    (hZero : ∀ k j (p : Icc (0 : ℝ) b × Torus2), (p.1 : ℝ) = 0 →
      ∀ᵐ ω ∂P, U k j (p, ω) = 0)
    (hLim : ∀ k j (p : Icc (0 : ℝ) b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k j (p, ω)))) :
    ∀ᵐ ω ∂P, ∀ k j (p : Icc (0 : ℝ) b × Torus2),
      (p.1 : ℝ) < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 → U k j (p, ω) = 0 := by
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
  exact ae_lagLocalizedVersion_eq_zero_of_terminal_lt K hSupp ρ _ (by positivity)
    (hCont k j) (hZero k j) (hLim k j)

/-- Selecting the first stabilized cutoff yields the actual unregulated
linear band with the same initial support, simultaneously for all bands. -/
theorem ae_support_and_tendsto_unregulated_of_dyadicVersions
    [FiniteDimensional ℝ E] [MeasurableSpace E] {W : Ω → ℝ → TestDual E} {b : ℝ}
    (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {U : ℕ → ℕ → (Icc (0 : ℝ) b × Torus2) × Ω → E}
    (hCont : ∀ k j ω, Continuous fun p => U k j (p, ω))
    (hZero : ∀ k j (p : Icc (0 : ℝ) b × Torus2), (p.1 : ℝ) = 0 →
      ∀ᵐ ω ∂P, U k j (p, ω) = 0)
    (hLim : ∀ k j (p : Icc (0 : ℝ) b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k j (p, ω)))) :
    (∀ᵐ ω ∂P, ∀ j (p : Icc (0 : ℝ) b × Torus2),
      (p.1 : ℝ) < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 → U (j + 3) j (p, ω) = 0) ∧
    ∀ j (p : Icc (0 : ℝ) b × Torus2), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (W ω)
        (fun s y => χ (((2 : ℝ) ^ j) ^ 2 * ((p.1 : ℝ) - s)) • K s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (j + 3) j (p, ω))) := by
  refine ⟨(ae_dyadic_lagLocalizedVersions_eq_zero_of_terminal_lt
    K hSupp ρ hCont hZero hLim).mono (fun ω hω j p hp => hω (j + 3) j p hp), ?_⟩
  intro j p hp
  simpa only [lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated K hρ hSupp
    (le_rfl : j + 3 ≤ j + 3) p.1 p.2] using hLim (j + 3) j p hp

end YangMillsGlobal

end
