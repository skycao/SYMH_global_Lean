/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsRoughAdjointOneFormAction_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.Frozen.Gauge.MatrixAdjointOperator
public import YangMillsGlobal.Frozen.Setting.OneFormVal

/-! # IsRoughAdjointOneFormAction -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The homogeneous rough adjoint action on one-form data. -/
@[expose] def IsRoughAdjointOneFormAction (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (k : Torus2 → S.G) (U W : TestDual (OneFormVal 𝔤)) : Prop :=
  IsHolderGauge S (1 - κ) k ∧ U ∈ negHolderSpace (-κ) ∧
    ∀ (ks : ℕ → Torus2 → S.G) (us : ℕ → Torus2 → OneFormVal 𝔤)
      (u w : ℕ → TestDual (OneFormVal 𝔤)),
      (∀ j, IsSmoothGauge S (ks j) ∧ ContDiff ℝ ∞ (us j ∘ torusProj) ∧
        IsRepresentedBy (u j) (us j) ∧
        IsRepresentedBy (w j) (fun x => WithLp.toLp 2
          (fun i => S.matrixAdjointOperator (ks j x) (us j x i)))) →
      Tendsto (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S k - gaugeMatrix S (ks j)))
        atTop (𝓝 0) →
      Tendsto (fun j => negHolderNorm (-κ) (U - u j)) atTop (𝓝 0) →
      Tendsto (fun j => negHolderNorm (-κ) (W - w j)) atTop (𝓝 0)

end YangMillsGlobal

end
