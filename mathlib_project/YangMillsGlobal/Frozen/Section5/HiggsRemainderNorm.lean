/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `higgsRemainderNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # Weighted supremum norm of the Higgs remainder -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The unweighted sup of the remainder plus the t^(1/2)-weighted sup of its gradient
(L6786–6788, L7060–7062). -/
noncomputable def higgsRemainderNorm (S : YMHSetting n 𝔤 V) (T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : ℝ → Torus2 → V) : ℝ≥0∞ :=
  weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun _ => 1) w 0 +
    weightedDerivativeMixedNorm (higgsAct S) B T ⊤ ⊤ (fun t => t ^ (1 / 2 : ℝ)) w 1

end YangMillsGlobal

end
