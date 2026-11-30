/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cappedScales_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Local.LowDyadicScale

/-! # cappedScales -/

public section

namespace YangMillsGlobal

/-- The admissible scales `N_lo ≤ 2^k` with `k ≤ J`, where `J = m + 1` for cutoff `2⁻ᵐ`. -/
@[expose] noncomputable def cappedScales (T : ℝ) (J : ℕ) : Finset ℕ :=
  (Finset.range (J + 1)).filter fun k => lowDyadicScale T ≤ (2 : ℝ) ^ k

end YangMillsGlobal

end
