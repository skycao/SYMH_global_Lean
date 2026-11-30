/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsRegularLinearHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Section5.HasLpInitialTrace
public import YangMillsGlobal.Frozen.Section5.HiggsAct

/-! # The linear Higgs evolution with regular initial data -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The regular linear evolution with Lʳ initial trace (L6814–6817, L6894–6900). -/
def IsRegularLinearHiggs (S : YMHSetting n 𝔤 V) (r T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (L : ℝ → Torus2 → V) : Prop :=
  IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) L ∧ HasLpInitialTrace r T L h₀

end YangMillsGlobal

end
