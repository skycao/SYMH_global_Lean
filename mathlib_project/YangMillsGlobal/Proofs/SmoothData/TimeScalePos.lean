/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates

/-!
# Provider for the frozen anchor `timeScale_pos_v1`

Proves `YangMillsGlobal.Proofs.timeScale_pos`, the exact statement of the frozen anchor
`YangMillsGlobal.timeScale_pos` (`YangMillsGlobal/Frozen/SmoothData/TimeScalePos.lean`,
source L1986–1998; R-030 (8)). T^{(1)}(A, 0) > 0 because ‖F_A‖_{L²} < ∞ for smooth A;
T^{(2)}(A) > 0 by the uniform energy-identity bound 2∫_0^t‖∇^*F_B‖² ≤ ‖F_A‖² over all flows B
from A (pre-approval audit F3, F4). No existence or uniqueness of the flow is used.

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem timeScale_pos (S : YMHSetting n 𝔤 V) {ε₀ δ : ℝ} (r γ₀ : ℝ) (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    0 < min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A) := by
  have hA1 : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by simp)
  have hfin := eLpNorm_twoFormNorm_curvature_lt_top S hA1
  refine lt_min (timeScale1_zero_pos S r γ₀ hε₀ hδ hfin.ne) ?_
  have hC : 0 ≤ (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2).toReal :=
    ENNReal.toReal_nonneg
  refine lt_of_lt_of_le ?_ (le_timeScale2_of_energy_le S hε₀ hC
    (ENNReal.ofReal_toReal (ENNReal.pow_ne_top hfin.ne)).ge)
  apply ENNReal.ofReal_pos.mpr
  refine lt_min (by norm_num) (div_pos hε₀ ?_)
  linarith

end YangMillsGlobal.Proofs

end
