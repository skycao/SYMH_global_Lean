/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `linearHiggsTest_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.HiggsAct

/-! # linearHiggsTest -/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The running Higgs propagation test with fixed reference cap. -/
@[expose] noncomputable def linearHiggsTest (S : YMHSetting n 𝔤 V) (ϰ cap T : ℝ)
    (B : ℝ → Torus2 → Conn) (Z : ℝ → TestDual V) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
    cap (fun s => B (t + s)) (Z t)

end YangMillsGlobal

end
