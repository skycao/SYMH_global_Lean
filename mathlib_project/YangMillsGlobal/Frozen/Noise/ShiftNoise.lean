/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `shiftNoise_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.TestDual

/-!
# The noise restarted at a random time (frozen)

Source: `Yang-Mills_Global.tex` L13657–13662 (the shift 𝒯_{t_m} at the stopping times t_m),
L2048 (strong Markov property, used later as a theorem); R-008, R-018 D6.
Approval: `formalization/RULINGS.md#A-005`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal

namespace YangMillsGlobal

/-- The noise restarted at a random time τ (R-008, R-018 D6): W(τ + t) − W(τ), i.e. the
shifted noise 𝒯_τ ξ of L13660 integrated in time; it is 0 where τ = ∞. Only t ≥ 0 is meaningful
(for t < 0 it reads W at times before τ, possibly negative ones, where W is unconstrained). -/
noncomputable def shiftNoise {Ω Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : Ω → ℝ → TestDual Y) (τ : Ω → WithTop ℝ≥0) : Ω → ℝ → TestDual Y :=
  fun ω t => match τ ω with
    | ⊤ => 0
    | (r : ℝ≥0) => W ω ((r : ℝ) + t) - W ω r

end YangMillsGlobal

end
