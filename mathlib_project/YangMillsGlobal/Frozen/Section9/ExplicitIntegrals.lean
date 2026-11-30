/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `explicit_integrals_v1` (see frozen-anchors.json). Do not edit.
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

import YangMillsGlobal.Proofs.Section9.ExplicitIntegrals

/-! # Explicit flat covariance integrals (frozen)

Source: `Yang-Mills_Global.tex` L11808–11818. Approval: `formalization/RULINGS.md#A-022`.
 -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section9.explicit_integrals
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
