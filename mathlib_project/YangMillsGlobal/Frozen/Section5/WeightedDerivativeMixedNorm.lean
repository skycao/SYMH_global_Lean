/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `weightedDerivativeMixedNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.Section5.WeightedWordMixedNorm

/-! # Weighted mixed norms at fixed spatial derivative order -/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sum over the ordered derivative words of degree j (L2540–2545). -/
noncomputable def weightedDerivativeMixedNorm (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (p q : ℝ≥0∞)
    (weight : ℝ → ℝ) (u : ℝ → Torus2 → E) (j : ℕ) : ℝ≥0∞ :=
  ((covariantDerivativeWords j).map (weightedWordMixedNorm act B T p q weight u)).sum

end YangMillsGlobal

end
