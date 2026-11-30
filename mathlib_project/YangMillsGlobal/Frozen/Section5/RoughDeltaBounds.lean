/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RoughDeltaBounds_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # RoughDeltaBounds -/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {𝔤 : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

/-- Both estimates for a curvature-free representation, L6351–6355. -/
@[expose] def RoughDeltaBounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (t₀ α : ℝ) (p : ℝ≥0∞) (C Q z : ℝ≥0∞) (pull w v : ℝ → Torus2 → E) : Prop :=
  let N := fun (u : ℝ → Torus2 → E) (j : ℕ) => weightedDerivativeMixedNorm act B t₀ ⊤ p
    (fun s => s ^ (((j : ℝ) + α) / 2)) u j
  N (pull - v) 0 ≤ C * Q * z * N v 0 ∧
  N w 0 + N w 1 ≤ C * Q ^ 2 * (1 + z) * N v 0

end YangMillsGlobal

end
