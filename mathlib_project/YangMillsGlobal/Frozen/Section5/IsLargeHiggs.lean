/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsLargeHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HasLpInitialTrace
public import YangMillsGlobal.Frozen.Section5.HiggsCube

/-! # The nonlinear evolution of the large Higgs component -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The large component h⁺: the nonlinear solution driven by the already constructed C
(L6745–6749), with the regular datum as its Lʳ initial trace. -/
def IsLargeHiggs (S : YMHSetting n 𝔤 V) (r T : ℝ)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (h : ℝ → Torus2 → V) : Prop :=
  IsClassicalSolOn (fun t φ x => deterministicHiggsOperator S (B t) (C t) φ x - higgsCube (φ x))
      (Ioc 0 T) h ∧
    HasLpInitialTrace r T h h₀

end YangMillsGlobal

end
