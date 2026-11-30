/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `isSmoothGaugeActionConn_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.TorusPartial

/-!
# The action of smooth gauge maps on smooth connection one-forms (frozen)

Source: `Yang-Mills_Global.tex` L1068–1072 (`intro:eq-gauge-transform`), in the matrix
picture of R-012.
Approval: `formalization/RULINGS.md#A-007`.
-/

@[expose] public section

open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gauge action B = g • A = Ad_g A − dg g⁻¹ of a smooth gauge map on connection one-forms
(L1069–1072), in the matrix picture: g is smooth and
ι(B_j(x)) = g(x) ι(A_j(x)) g(x)⁻¹ − (∂_j g)(x) g(x)⁻¹ for all x and j. -/
def IsSmoothGaugeActionConn (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G)
    (A B : Torus2 → OneFormVal 𝔤) : Prop :=
  IsSmoothGauge S g ∧ ∀ (x : Torus2) (j : Fin 2),
    S.ι (B x j) = gaugeMatrix S g x * S.ι (A x j) * gaugeMatrix S g⁻¹ x -
      torusPartial j (gaugeMatrix S g) x * gaugeMatrix S g⁻¹ x

end YangMillsGlobal

end
