/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `PreparedSlabBounds_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Section11.Prepared
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # PreparedSlabBounds -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The shifted cap hypotheses at the beginning of a deterministic slab. The last bound carries
the factor `√(2π) = vol(𝕋²) ^ (1 / 4)` of the unnormalized spatial measure (finding
F-§11-slab-constant; author decision R-055, option A). -/
@[expose] def PreparedSlabBounds (S : YMHSetting n 𝔤 V) (C₀ ϰ a γ₀ T : ℝ)
    (z : Split 𝔤 V) (d : Prepared S) : Prop :=
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let h₀ := fun x => S.ρ (d.g 0 x) (z.Hplus x)
  InitialClass S κ T d.A₀ d.H₀ ∧
  lossFactor S C₀ ϰ T d.B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ∧
  IsHiggsDataSplit r d.H₀ h₀ d.Hrough ∧
  max (eLpNorm h₀ (ENNReal.ofReal r) volume)
      (covHolderNorm (higgsAct S) κ (-κ) T d.B d.Hrough) ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
  gronwallPertLoss S C₀ T d.Bplus 100 ≤ ENNReal.ofReal (T ^ (-a)) ∧
  covariantHeatJetOrderTwoNormCurv S κ (-κ) T d.Bplus z.Aminus ≤
    ENNReal.ofReal (T ^ (-2 * a)) ∧
  ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * eLpNorm h₀ (ENNReal.ofReal r) volume ≤
    ENNReal.ofReal (T ^ ((γ₀ - 2) / 100)) ∧
  covHolderNorm (higgsAct S) κ (-κ) T d.B d.Hrough ≤ ENNReal.ofReal (T ^ (-2 * a)) ∧
  ∃ p, IsCovHeatPropagation (higgsAct S) κ T d.Bplus z.Hminus p ∧
    weightedDerivativeMixedNorm (higgsAct S) d.Bplus T ⊤ 4 (fun s => s ^ (κ / 2)) p 0 ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * T ^ (-a))

end YangMillsGlobal

end
