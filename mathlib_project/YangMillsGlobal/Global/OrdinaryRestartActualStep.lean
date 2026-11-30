/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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

/-- Clip the terminal time of the closed slab at `max s 0`. -/
private noncomputable def slabClipAt {t₁ : ℝ} (p : Icc (0 : ℝ) t₁ × Torus2) (s : ℝ) :
    Icc (0 : ℝ) t₁ × Torus2 :=
  (⟨min (p.1 : ℝ) (max s 0), le_min p.1.2.1 (le_max_right _ _),
    (min_le_left _ _).trans p.1.2.2⟩, p.2)

private theorem continuous_slabClipAt {t₁ : ℝ} (p : Icc (0 : ℝ) t₁ × Torus2) :
    Continuous (slabClipAt p) := by
  unfold slabClipAt
  exact (Continuous.subtype_mk
    (continuous_const.min (continuous_id.max continuous_const)) _).prodMk continuous_const

private theorem slabClipAt_of_le {t₁ s : ℝ} {p : Icc (0 : ℝ) t₁ × Torus2}
    (hp : (p.1 : ℝ) ≤ s) : slabClipAt p s = p :=
  Prod.ext (Subtype.ext (min_eq_left (hp.trans (le_max_left _ _)))) rfl

/-- A nonnegative time is the limit of dyadic times from below. -/
private theorem exists_dyadic_seq (x : ℝ≥0) :
    ∃ i : ℕ → ℕ × ℕ, (∀ n, ((i n).2 : ℝ) / 2 ^ (i n).1 ≤ (x : ℝ)) ∧
      Tendsto (fun n => ((i n).2 : ℝ) / 2 ^ (i n).1) atTop (𝓝 (x : ℝ)) := by
  have e : ∀ n : ℕ, ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := fun n => by
    rw [← mul_pow]; norm_num
  have hlow : ∀ n : ℕ, (x : ℝ) - (1 / 2) ^ n ≤ (⌊(x : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n := fun n => by
    rw [le_div_iff₀ (by positivity), sub_mul, e n]
    linarith [Nat.lt_floor_add_one ((x : ℝ) * 2 ^ n)]
  have hup : ∀ n : ℕ, (⌊(x : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ (x : ℝ) := fun n => by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlowT : Tendsto (fun n : ℕ => (x : ℝ) - (1 / 2) ^ n) atTop (𝓝 (x : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (x : ℝ))).sub h0
  exact ⟨fun n => (n, ⌊(x : ℝ) * 2 ^ n⌋₊), hup,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlowT tendsto_const_nhds hlow hup⟩

/-- On one event of full measure, agreement of the clipped histories gives agreement
of the continuous versions throughout every admissible step. TeX L13644–13662
reads a restarted noise segment through the end of the actual step. -/
theorem ae_forall_eq_closedSlab_regularizedNoise_of_clippedOrdinaryRestartPath_eq_random_step
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} {ρ : ℝ → ℝ} {ε : ℝ}
    {W W' : Ω → ℝ → TestDual Y} {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {t₁ : ℝ}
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
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      (σ ω + (u : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω) →
      ∀ p : Icc (0 : ℝ) t₁ × Torus2, (p.1 : ℝ) ≤ (u : ℝ) → U₁ (p, ω) = U₂ (p, ω) := by
  classical
  have hcoe : ∀ i : ℕ × ℕ, ((((i.2 : ℝ≥0) / 2 ^ i.1 : ℝ≥0)) : ℝ) = (i.2 : ℝ) / 2 ^ i.1 :=
    fun i => by simp
  have hall : ∀ᵐ ω ∂P, ∀ i : ℕ × ℕ,
      (σ ω + (((i.2 : ℝ≥0) / 2 ^ i.1 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        clippedOrdinaryRestartPath W σ t ω = clippedOrdinaryRestartPath W' σ t ω) →
      ∀ p : Icc (0 : ℝ) t₁ × Torus2,
        (p.1 : ℝ) ≤ ((((i.2 : ℝ≥0) / 2 ^ i.1 : ℝ≥0)) : ℝ) → U₁ (p, ω) = U₂ (p, ω) :=
    ae_all_iff.2 fun i =>
      ae_forall_eq_closedSlab_regularizedNoise_of_clippedOrdinaryRestartPath_eq
        (u := (i.2 : ℝ≥0) / 2 ^ i.1) ht₁ hU₁ hU₂ hz₁ hz₂ hl₁ hl₂
  filter_upwards [hall] with ω hω u hA p hp
  obtain ⟨i, hi_le, hi_tend⟩ := exists_dyadic_seq u
  have hS : IsClosed {q : Icc (0 : ℝ) t₁ × Torus2 | U₁ (q, ω) = U₂ (q, ω)} :=
    isClosed_eq (hU₁ ω) (hU₂ ω)
  have hlim : Tendsto (fun n => slabClipAt p (((i n).2 : ℝ) / 2 ^ (i n).1)) atTop
      (𝓝 (slabClipAt p (u : ℝ))) :=
    ((continuous_slabClipAt p).tendsto _).comp hi_tend
  rw [slabClipAt_of_le hp] at hlim
  refine hS.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hθ : (((i n).2 : ℝ≥0) / 2 ^ (i n).1 : ℝ≥0) ≤ u := by
    rw [← NNReal.coe_le_coe, hcoe]; exact hi_le n
  refine hω (i n) ⟨(add_le_add le_rfl (WithTop.coe_le_coe.2 hθ)).trans hA.1, hA.2⟩ _ ?_
  rw [hcoe (i n)]
  exact (min_le_right _ _).trans (max_le le_rfl (by positivity))

end YangMillsGlobal

end
