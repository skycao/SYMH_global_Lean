/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `testFunctions_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Basic
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# Smooth test functions on 𝕋² (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`, C^∞_x), R-013.
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- Smooth real test functions on 𝕋²: φ is C^∞ through the covering map (R-013). -/
def testFunctions : Submodule ℝ (Torus2 → ℝ) where
  carrier := {φ | ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)}
  zero_mem' := by exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : Fin 2 → ℝ => (0 : ℝ))
  add_mem' := fun {φ ψ} hφ hψ => by
    exact (ContDiff.add hφ hψ : ContDiff ℝ (⊤ : ℕ∞) fun y => (φ ∘ torusProj) y + (ψ ∘ torusProj) y)
  smul_mem' := fun c φ hφ => by
    exact (hφ.const_smul c : ContDiff ℝ (⊤ : ℕ∞) fun y => c • (φ ∘ torusProj) y)

end YangMillsGlobal

end
