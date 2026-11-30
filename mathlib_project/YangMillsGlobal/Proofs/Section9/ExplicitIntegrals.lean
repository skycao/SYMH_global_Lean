/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Frozen.Setting.TorusPartial

import YangMillsGlobal.Stochastic.FlatExplicitCovariance

/-! # Proof of the Section 9 explicit-integrals estimate -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs.Section9

theorem explicit_integrals :
  ∀ {χ : ℝ → ℝ}, χ ∈ dyadicCutoffClass →
    ∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ {T : ℝ}, 0 < T → T ≤ 1 / 128 →
    ∃ C₀ : ℝ → ℝ, MemLp C₀ ⊤ (volume.restrict (Ici 0)) ∧
      ∀ {q ν : ℝ}, 1 < q → 0 < ν → ν < min (1 / q) θ →
        ∃ C : ℝ, 0 < C ∧ ∀ ρ ∈ mollifierClass, ∀ ε : ℝ, (∃ m : ℕ, ε = ((2 : ℝ) ^ m)⁻¹) →
          ∀ k l : Fin 2,
            eLpNorm (fun t => eLpNorm (fun x =>
                (∑' p : ℕ × ℕ, {p : ℕ × ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ p.1 ∧
                    lowDyadicScale T ≤ (2 : ℝ) ^ p.2 ∧
                    ¬ (2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∧
                    ¬ (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ)}.indicator
                  (fun p => ∫ s in (0 : ℝ)..t, ∫ y : Torus2, ∫ r in s..t, ∫ z : Torus2,
                    dyadicCutoffN χ ((2 : ℝ) ^ p.1) (t - r) * rhoEps ρ ε (r - s) *
                      (rhoEps ρ ε (t - s) * dyadicCutoffN χ ((2 : ℝ) ^ p.2) (t - s)) *
                      (torusPartial k (torusHeatKernel (t - r)) (x - z) *
                        torusHeatKernel (r - s) (z - y) *
                        torusPartial l (torusHeatKernel (t - s)) (x - y))) p) -
                (if k = l then (4 : ℝ)⁻¹ else 0) *
                  (sigmaSq ρ ε + cRho ρ ε + C₀ t + (8 * Real.pi)⁻¹ * Real.log t)) ⊤ volume)
              (ENNReal.ofReal q) (volume.restrict (Icc 0 T)) ≤ ENNReal.ofReal (C * ε ^ (2 * ν)) :=
                by
  intro χ hχ θ hθ hθ₁ T hT hT'
  obtain ⟨n₀, hn₀, C₀, hC₀, h⟩ := exists_flatExplicitResonantCovariance_sub_le hχ hT hT' hθ hθ₁
  refine ⟨C₀, hC₀, ?_⟩
  intro q ν hq hν hν'
  obtain ⟨C, hC, hBound⟩ := h hq hν (lt_min_iff.mp hν').1 (lt_min_iff.mp hν').2
  refine ⟨C, hC, fun ρ hρ ε hε k l => ?_⟩
  obtain ⟨m, rfl⟩ := hε
  have hPos : 0 < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr (by positivity)
  have hLe : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hIndex : resonantBandIndex θ n₀ = {p : ℕ × ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ p.1 ∧
      lowDyadicScale T ≤ (2 : ℝ) ^ p.2 ∧ ¬ (2 : ℝ) ^ p.1 ≤ ((2 : ℝ) ^ p.2) ^ (1 - θ) ∧
      ¬ (2 : ℝ) ^ p.2 ≤ ((2 : ℝ) ^ p.1) ^ (1 - θ)} := by
    ext p
    rw [mem_resonantBandIndex_iff, Set.mem_ofPred_eq, hn₀]
    simp only [pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
  simpa only [flatExplicitResonantCovariance, flatExplicitBandCovariance,
    hIndex] using hBound hρ hPos hLe k l

end YangMillsGlobal.Proofs.Section9

end
