/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `trigCos_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import YangMillsGlobal.Frozen.Analysis.FreqAngle
public import YangMillsGlobal.Frozen.Analysis.TestFunctions
public import YangMillsGlobal.Frozen.Setting.TorusProj

/-!
# The test function cos(k·x) (frozen)

Source: `Yang-Mills_Global.tex` L3413–3415 (`def:Holder-space`; Fourier modes for the norm).
Approval: `formalization/RULINGS.md#A-004`.
-/

@[expose] public section

open scoped Topology ENNReal

namespace YangMillsGlobal

/-- The test function x ↦ cos(k·x). -/
noncomputable def trigCos (k : Fin 2 → ℤ) : testFunctions :=
  ⟨fun x => Real.Angle.cos (freqAngle k x), by
    have h : (fun x => Real.Angle.cos (freqAngle k x)) ∘ torusProj =
        fun y => Real.cos ((k 0 : ℝ) * y 0 + (k 1 : ℝ) * y 1) := by
      funext y
      simp only [Function.comp, freqAngle, torusProj]
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_add]
      change Real.Angle.cos ((k 0 • y 0 + k 1 • y 1 : ℝ) : Real.Angle) = _
      rw [Real.Angle.cos_coe]
      simp [zsmul_eq_mul]
    change ContDiff ℝ (⊤ : ℕ∞) ((fun x => Real.Angle.cos (freqAngle k x)) ∘ torusProj)
    rw [h]
    fun_prop⟩

end YangMillsGlobal

end
