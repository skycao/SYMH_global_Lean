module

public import YangMillsGlobal.Global.OrdinaryRestartPrefix

/-! # Actual-step coupling of regularized restart versions

Two sample-continuous regularized closed-slab versions (slab horizon `t₁`), built from the
restarted noises `shiftNoise W σ` and `shiftNoise W' σ`, agree on `[0, u] × 𝕋²` at every `ω`
whose clipped restart histories at observation time `t` agree and for which `σ ω + u ≤ t`,
simultaneously, outside one null set. The time `u` is the actual restart step. -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Prefix dependence on the actual step, on one event, from equal clipped restart paths. -/
theorem ae_forall_eq_closedSlab_regularizedNoise_of_clippedOrdinaryRestartPath_eq
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} {ε : ℝ}
    {W W' : Ω → ℝ → TestDual Y} {σ : Ω → WithTop ℝ≥0} {t u : ℝ≥0} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁)
    {U₁ U₂ : (Icc (0 : ℝ) t₁ × Torus2) × Ω → Y}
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
      (σ ω + (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω) →
      ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ (u : ℝ) → U₁ (p, ω) = U₂ (p, ω) :=
  ae_forall_eq_closedSlab_regularizedNoise_of_testedWienerPath_eqOn
    (W₁ := shiftNoise W σ) (W₂ := shiftNoise W' σ) ht₁ u.2 hU₁ hU₂ hz₁ hz₂ hl₁ hl₂
    (A := {ω | σ ω + (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
      clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω})
    (fun _ hω => testedWienerPath_shiftNoise_eq_of_clippedOrdinaryRestartPath_eq hω.1 hω.2)

end YangMillsGlobal

end
