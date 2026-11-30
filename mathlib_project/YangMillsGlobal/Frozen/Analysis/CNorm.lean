/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `cNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The C^k norm on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; finite-order distributions).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The C^k norm of a function on 𝕋²: Σ_{j ≤ k} sup_x |D^j φ(x)|, computed on the lift to ℝ². -/
noncomputable def cNorm (k : ℕ) (φ : Torus2 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ⨆ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ j (φ ∘ torusProj) y‖

end YangMillsGlobal

end
