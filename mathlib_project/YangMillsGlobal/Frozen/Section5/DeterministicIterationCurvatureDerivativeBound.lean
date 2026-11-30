/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicIterationCurvatureDerivativeBound_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicDecrease
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.IsLargeHiggs
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

/-! # Terminal bound for the covariant derivative of curvature -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terminal curvature derivative bound of L7613–7618. In two dimensions, the spatial
norm of the covariant curvature derivative equals the norm of the covariant codifferential. -/
@[expose] noncomputable def deterministicIterationCurvatureDerivativeBound
    (S : YMHSetting n 𝔤 V) (r γ₀ γ₁ a K T t : ℝ)
    (Bs A : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (h : ℝ → Torus2 → V) : Prop :=
  let F := fun s x => twoFormNorm (curvature S (Bs s) x)
  let timeCurv := (eLpNorm (fun s => s ^ (1 / 2 : ℝ) * (eLpNorm (F s) ⊤ volume).toReal)
    2 (volume.restrict (Ioc 0 T))).toReal
  let DF := fun s => covDivCurvature S (Bs s)
  let diss := Real.sqrt (∫ s in Ioc 0 T, ∫ x : Torus2, ‖DF s x‖ ^ 2)
  let drop := ((eLpNorm h₀ 4 volume).toReal) ^ γ₁ - ((eLpNorm (h t) 4 volume).toReal) ^ γ₁
  let d := (γ₀ - 2) / 50 - 2 * a - 2 / r
  eLpNorm (covDivCurvature S (A t)) 2 volume < ⊤ ∧
  (eLpNorm (covDivCurvature S (A t)) 2 volume).toReal ≤
    K * t ^ (-(1 / 2 : ℝ)) * (1 + timeCurv) * diss + K * t ^ (-(3 / 2 : ℝ) + d) +
    K * t ^ (-(1 / 2 : ℝ) + d) * ((eLpNorm (F t) 2 volume).toReal + K * Real.sqrt drop)

end YangMillsGlobal

end
