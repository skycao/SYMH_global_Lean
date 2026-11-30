/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `timeScale_pos_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2
import YangMillsGlobal.Proofs.SmoothData.TimeScalePos

/-!
# Positivity of the horizon (T^{(1)} ∧ T^{(2)})(A, 0) (frozen statement)

Source: `Yang-Mills_Global.tex` L1986–1998 (`main:def-time-scales`), L13366–13372; R-030 (8). The
proof needs the flow uniqueness, or existence with the uniform energy-identity bound (pre-approval
audit F3, F4). Approval: `formalization/RULINGS.md#A-015`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For smooth A and ε₀, δ_step > 0 the time horizon
(T^{(1)} ∧ T^{(2)})(A) = (T^{(1)} ∧ T^{(2)})(A, 0) of the global covariant Hölder norms is positive
(R-030 Q8), so these norms never degenerate to a supremum over an empty set of times. -/
theorem timeScale_pos (S : YMHSetting n 𝔤 V) {ε₀ δ : ℝ} (r γ₀ : ℝ) (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    0 < min (timeScale1 S ε₀ δ r γ₀ A 0) (timeScale2 S ε₀ A) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.timeScale_pos S r γ₀ hε₀ hδ hA
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
