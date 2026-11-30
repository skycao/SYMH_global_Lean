/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `timeScale2_eq_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.SmoothData.TimeScale2
import YangMillsGlobal.Proofs.SmoothData.TimeScale2Eq

/-!
# Witness independence of T^{(2)} (frozen statement)

Source: `Yang-Mills_Global.tex` L1994–1996 (`main:eq-time-step-2`); R-030 (7). The proof follows
from the uniqueness half of `existsUnique_isSmoothYMFlowFrom` (A-010) and waits until that anchor
is PROVED (HARD RULE 4). Approval: `formalization/RULINGS.md#A-015`.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- T^{(2)}(A) is the L1995 formula at every smooth Yang–Mills flow B from A (R-030 Q7): the
witness in `timeScale2` does not matter. Follows from the uniqueness half of
`existsUnique_isSmoothYMFlowFrom` (A-010); proof deferred with it. -/
theorem timeScale2_eq (S : YMHSetting n 𝔤 V) (ε₀ : ℝ) {A : Torus2 → OneFormVal 𝔤}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsSmoothYMFlowFrom S A B) :
    timeScale2 S ε₀ A =
      ⨅ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤
          2 * ∫⁻ s in Set.Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2),
        ENNReal.ofReal t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.timeScale2_eq S ε₀ hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
