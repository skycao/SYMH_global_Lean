/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PhasedMehler
public import YangMillsGlobal.Heat.StationaryMehlerInitialTrace

import Mathlib.MeasureTheory.Group.Integral

/-! # Weak initial trace of the phased Mehler kernel -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

/-- (L5367–5374 with the trace of L5363–5365) `𝔪_λ^θ(s, y; t, ·) → δ_y` as `t ↓ s`,
every real `λ`, against bounded continuous `ℂ`-vector-valued tests. -/
theorem tendsto_integral_mehlerPhase_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (lam s : ℝ) (y : Fin 2 → ℝ)
    {g : (Fin 2 → ℝ) → F} (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun t => ∫ x, mehlerPhase lam s y t x • g x) (𝓝[>] s) (𝓝 (g y)) := by
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let phase (z : Fin 2 → ℝ) : ℂ :=
    Complex.exp (Complex.I * ((lam / 2 * (z 0 * y 1 - z 1 * y 0) : ℝ) : ℂ))
  let g' (z : Fin 2 → ℝ) : F := phase z • g (z + y)
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hg' : Continuous g' := hphase.smul (hg.comp (continuous_id.add continuous_const))
  have hg'M (z : Fin 2 → ℝ) : ‖g' z‖ ≤ M := by
    simpa only [g', phase, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul] using hM (z + y)
  have hg'0 : g' 0 = g y := by simp [g', phase]
  have hshift : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => t - s) := continuous_id.sub continuous_const
      simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show s < t from ht)
  have h := (tendsto_integral_mehlerKernel_smul lam hg' hg'M).comp hshift
  rw [hg'0] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change (∫ z, mehlerKernel lam (t - s) z • g' z) =
    ∫ x, mehlerPhase lam s y t x • g x
  rw [← integral_add_right_eq_self (fun x => mehlerPhase lam s y t x • g x) y]
  apply integral_congr_ae
  filter_upwards with z
  have hphaseArg :
      (z + y) 0 * y 1 - (z + y) 1 * y 0 = z 0 * y 1 - z 1 * y 0 := by
    simp only [Pi.add_apply]
    ring
  rw [mehlerPhase, add_sub_cancel_right, hphaseArg, mul_smul]
  rfl

end YangMillsGlobal

end
