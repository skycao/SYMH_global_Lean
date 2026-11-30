/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `supermartingale_Z_bound_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import YangMillsGlobal.Proofs.Prelim.SupermartingaleZ

/-! # Supermartingale bound for the process Z -/

public section

namespace YangMillsGlobal

open MeasureTheory
open scoped ENNReal

universe u

/-- Source: `Yang-Mills_Global.tex`, Lemma `prelim:lem-Z-supermartingale-bound`
(lines 3668–3678). Conditional expectations of nonnegative quantities are the
generalized (`ℝ≥0∞`-valued) conditional expectations `condLExp`. -/
theorem supermartingale_Z_bound (c K p : ℝ) (hc : 0 < c) (hK : 1 ≤ K) (hp : 3 / 2 < p)
    (r α : ℝ) (hr₀ : 0 < r) (hr : r < p - 1 / 2) (hα₀ : 1 / 2 < α) (hα : α < min (p - r) 1) :
    ∃ C : ℝ, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒢 : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ),
      (∀ m, Measurable[𝒢 m] (Z m)) →
      (∀ᵐ ω ∂P, ∀ m, 10 ≤ Z m ω) →
      (∀ m, ∀ᵐ ω ∂P,
        condLExp (𝒢 m) P (fun ω' => ENNReal.ofReal (Z (m + 1) ω' ^ p)) ω ^ (1 / p) ≤
          ENNReal.ofReal (Z m ω - c * Real.sqrt (Z m ω) / Real.log (Z m ω) + K)) →
      ∀ m : ℕ, ∀ᵐ ω ∂P,
        condLExp (𝒢 0) P (fun ω' => ENNReal.ofReal (Z m ω' ^ r)) ω ≤
          ENNReal.ofReal
            (min (Z 0 ω ^ r) (C * Z 0 ω ^ p / ((m : ℝ) + 1) ^ ((p - r) / α)) + C) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.supermartingale_Z_bound c K p hc hK hp r α hr₀ hr hα₀ hα
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
