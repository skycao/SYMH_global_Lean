/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `linearConnTest_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Params.KappaOf

/-! # linearConnTest -/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The running curvature test with fixed reference cap. -/
@[expose] noncomputable def linearConnTest (S : YMHSetting n 𝔤 V) (ϰ cap T : ℝ)
    (B : ℝ → Torus2 → Conn) (U : ℝ → TestDual Conn) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
    cap (fun s => B (t + s)) (U t)

end YangMillsGlobal

end
