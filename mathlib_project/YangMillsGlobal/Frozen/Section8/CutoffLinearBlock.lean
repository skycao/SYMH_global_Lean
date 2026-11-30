/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cutoffLinearBlock_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Local.DyadicKernel
public import YangMillsGlobal.Frozen.Renorm.RhoEps
public import YangMillsGlobal.Frozen.Section8.PathwiseResponse
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # Pathwise cutoff linear block -/

public section

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The pathwise response of a dyadic heat kernel at `ε = 2⁻ᵐ` and `N = 2ʲ`
(`local:eq-qB-eps-N` and `local:eq-philinear-N`, L7848–7873). -/
@[expose] noncomputable def cutoffLinearBlock (K : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)
    (χ ρ : ℝ → ℝ)
    (w : ℝ → TestDual E) (m j : ℕ) (t : ℝ) (x : Torus2) : E :=
  pathwiseResponse w
    (fun s y => rhoEps ρ ((2 : ℝ) ^ m)⁻¹ (t - s) • dyadicKernel K χ ((2 : ℝ) ^ j) t x s y) t

end YangMillsGlobal

end
