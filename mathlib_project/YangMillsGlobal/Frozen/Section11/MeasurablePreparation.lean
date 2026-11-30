/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `MeasurablePreparation_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrix
public import YangMillsGlobal.Frozen.Section11.Prepared

/-! # MeasurablePreparation -/

public section

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Evaluation measurability for a family of preparation data.
-/
@[expose] def MeasurablePreparation {X : Type*} [MeasurableSpace X]
    (S : YMHSetting n 𝔤 V) (d : X → Prepared S) (Bext : X → ℝ → Torus2 → Conn) : Prop :=
  (∀ φ, Measurable[_, borel Conn] (fun x => (d x).A₀ φ) ∧
    Measurable[_, borel V] (fun x => (d x).H₀ φ)) ∧
  (∀ D : Prepared S → ℝ → Torus2 → Conn,
    D = Prepared.Bplus ∨ D = Prepared.B ∨ D = Prepared.C →
    Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => D (d y.1) y.2.1 y.2.2)) ∧
  Measurable[_, borel V] (fun y : X × ℝ × Torus2 => (d y.1).H y.2.1 y.2.2) ∧
  Measurable[_, borel Conn] (fun y : X × ℝ × Torus2 => Bext y.1 y.2.1 y.2.2) ∧
  Measurable[_, borel _] (fun y : X × ℝ × Torus2 =>
    gaugeMatrix S ((d y.1).g y.2.1) y.2.2) ∧
  (∀ D : Prepared S → Kernel Conn, D = Prepared.q ∨ D = Prepared.p' →
    Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
      D (d y.1) y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) ∧
  Measurable[_, borel _] (fun y : X × ℝ × Torus2 × ℝ × Torus2 =>
    (d y.1).p y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)

end YangMillsGlobal

end
