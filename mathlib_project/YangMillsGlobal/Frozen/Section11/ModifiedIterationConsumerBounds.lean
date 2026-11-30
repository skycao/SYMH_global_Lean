/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `ModifiedIterationConsumerBounds_v1`.
-- See frozen-anchors.json. Do not edit.

public import Mathlib.Basic.Real.Basic

/-! # ModifiedIterationConsumerBounds -/

public section

namespace YangMillsGlobal

@[expose] section

/-- Coefficients for the §11.3 bounds used in §11.4 (L14299–14310, L14335–14370,
L14449–14474, L14713–14719 and L14990–14994) and the positive-slice remainder
bound (L9228–9232, used at L15451–15454 and L15513–15516). -/
structure ModifiedIterationConsumerBounds where
  ordinaryStep : ℝ
  tail : ℝ
  basic : ℝ
  linear : ℝ → ℝ
  level : ℝ → ℝ
  uniform : ℝ → ℝ
  remainder : ℝ

end

end YangMillsGlobal

end
