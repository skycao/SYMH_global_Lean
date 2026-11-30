/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `noisePathIntegral_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.SYMHEps.PairKernel

/-!
# The pathwise noise integral over [r, t] (frozen)

Source: `Yang-Mills_Global.tex` L1696–1697; R-015, R-028 (2).
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

/-- The pathwise integral ∫_r^t ∫_{𝕋²} K(s, y) ξ(s, y) dy ds against ξ = ∂_t w, defined by
integration by parts in time (R-015, R-028 (2)):
⟪w(t), K(t)⟫ − ⟪w(r), K(r)⟫ − ∫_r^t ⟪w(s), ∂_s K(s)⟫ ds, with ⟪·,·⟫ = `pairKernel`. -/
noncomputable def noisePathIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (w : ℝ → TestDual E) (K : ℝ → Torus2 → E →L[ℝ] E) (r t : ℝ) : E :=
  pairKernel (w t) (K t) - pairKernel (w r) (K r) -
    ∫ s in r..t, pairKernel (w s) (fun y => deriv (fun s' => K s' y) s)

end YangMillsGlobal

end
