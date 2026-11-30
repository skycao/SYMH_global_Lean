/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `higgsFourDissipation_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Setting.CovD

/-! # Higgs dissipation from the field and its covariant gradient -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The squared L² space-time norm of |h| |∇_{B+C}h| at L6773 and L7271. -/
noncomputable def higgsFourDissipation (S : YMHSetting n 𝔤 V) (t : ℝ)
    (A : ℝ → Torus2 → OneFormVal 𝔤) (h : ℝ → Torus2 → V) : ℝ :=
  ∫ s in Ioc 0 t, ∫ x : Torus2, ‖h s x‖ ^ 2 *
    (∑ j : Fin 2, ‖covD (higgsAct S) (A s) j (h s) x‖ ^ 2)

end YangMillsGlobal

end
