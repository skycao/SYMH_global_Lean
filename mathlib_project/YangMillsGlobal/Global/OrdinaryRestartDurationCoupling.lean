/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRestartActualStep

import YangMillsGlobal.Global.MeasurableRestartState

/-! # Coupling through the strictly causal restart duration -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Before the observation time, equal clipped histories with common restart
data determine the same strictly causal duration and the same regularized
noise on that entire step. TeX L13644–13662. -/
theorem ae_eq_duration_and_regularizedNoise_of_clippedOrdinaryRestartPath_eq
    {H : Type*} {D : H × TestedWienerPath Y → ℝ≥0} (θ : Ω → H)
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} {ε : ℝ}
    {W W' : Ω → ℝ → TestDual Y} {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) {U₁ U₂ : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y}
    (hU₁ : ∀ ω, Continuous fun p => U₁ (p, ω)) (hU₂ : ∀ ω, Continuous fun p => U₂ (p, ω))
    (hz₁ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
      (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U₁ (p, ω) = 0)
    (hz₂ : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) t₁ × Torus2,
      (p.1 : ℝ) ≤ min t₁ (ε ^ 2) → U₂ (p, ω) = 0)
    (hl₁ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (shiftNoise W σ ω)
        (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 (U₁ (p, ω))))
    (hl₂ : ∀ p : Icc (0 : ℝ) t₁ × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (shiftNoise W' σ ω)
        (regularizedCovariantHeatKernel K ρ ε p.1 p.2) r p.1)
      (𝓝[>] (0 : ℝ)) (𝓝 (U₂ (p, ω)))) :
    ∀ᵐ ω ∂P,
      let d := D (θ ω, testedWienerPath (shiftNoise W σ) ω)
      let d' := D (θ ω, testedWienerPath (shiftNoise W' σ) ω)
      σ ω + (d : WithTop ℝ≥0) < (t : WithTop ℝ≥0) →
      clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω →
      d' = d ∧ ∀ p : Icc (0 : ℝ) t₁ × Torus2,
        (p.1 : ℝ) ≤ (d : ℝ) → U₁ (p, ω) = U₂ (p, ω) := by
  have hStep :=
    ae_forall_eq_closedSlab_regularizedNoise_of_clippedOrdinaryRestartPath_eq_random_step
      (t := t) ht₁ hU₁ hU₂ hz₁ hz₂ hl₁ hl₂
  filter_upwards [hStep] with ω hVersions
  intro d d' hd hcl
  have hClip := (shiftNoise_add_lt_iff_clipped (W := W) (D := D) (b := θ ω) hD).1 hd
  have hd' : σ ω + (d' : WithTop ℝ≥0) < (t : WithTop ℝ≥0) :=
    (shiftNoise_add_lt_iff_clipped (W := W') (D := D) (b := θ ω) hD).2 (hcl ▸ hClip)
  have hSame (b : H) (x x' : TestedWienerPath Y) (r : ℝ≥0)
      (he : ∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) (hr : D (b, x) < r) :
      D (b, x') = D (b, x) := eq_of_lt_of_strictCausal hD he hr
  have hLeft := clipped_eq_of_shiftNoise_add_lt (W := W) (K := D) hSame hd
  have hRight := clipped_eq_of_shiftNoise_add_lt (W := W') (K := D) hSame hd'
  exact ⟨hRight.symm.trans (hcl ▸ hLeft), hVersions d ⟨hd.le, hcl⟩⟩

end YangMillsGlobal

end
