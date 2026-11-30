/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsHiggsDataSplit_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Analysis.IsDistribution
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy

/-! # Splitting the Higgs datum into regular and rough parts -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YangMillsGlobal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A split of the total Higgs initial datum H₀ = h₀⁺ + h₀⁻ into a regular Lʳ function h₀⁺,
embedded by integration, and a rough distribution h₀⁻ (L6711, L6729, L6742). -/
def IsHiggsDataSplit (r : ℝ) (H₀ : TestDual V) (h₀ : Torus2 → V) (Hrough₀ : TestDual V) :
    Prop :=
  MemLp h₀ (ENNReal.ofReal r) volume ∧ IsRepresentedBy (H₀ - Hrough₀) h₀ ∧
    IsDistribution Hrough₀

end YangMillsGlobal

end
