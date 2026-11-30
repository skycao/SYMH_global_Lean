/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicIterationEnergyBounds_v1`.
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

/-! # Terminal energy bounds and comparison with the reference energy drop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The terminal energy conclusions of L7251–7278 and the decrease comparison of L7280–7287.
`L` propagates the rough connection datum along `Bs`. `P` and `Q` propagate the two pulled-back
Higgs data along `Bs`. The crude bound retaining half the decrease is an excess clause used by
#98 at L14514–14516 to obtain the bound retaining a quarter of the decrease when `m = 0`. -/
@[expose] noncomputable def deterministicIterationEnergyBounds (S : YMHSetting n 𝔤 V)
    (κ r γ₁ c₄ cᵣ K t : ℝ) (Bs A L : ℝ → Torus2 → OneFormVal 𝔤)
    (h₀ : Torus2 → V) (H h P Q : ℝ → Torus2 → V) : Prop :=
  let E₀ := (covEnergy S r γ₁ 3 (Bs 0) h₀).toReal
  let E := (covEnergy S r γ₁ 3 (A t) (H t)).toReal
  let D := deterministicDecrease S r γ₁ c₄ cᵣ t Bs A h₀ h
  let F := fun x => curvature S (Bs t) x 0 1
  let J := covariantCurl S (Bs t) (L t)
  let R := fun x => S.bracket (L t x 0) (L t x 1)
  let X := (eLpNorm h₀ 4 volume).toReal
  covEnergy S r γ₁ 3 (Bs 0) h₀ < ⊤ ∧ covEnergy S r γ₁ 3 (A t) (H t) < ⊤ ∧
  E ≤ E₀ - (1 / 2 : ℝ) * D + K * t ^ (-1 + κ) +
    (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, inner ℝ (F x) (J x)) +
    2 * (∫ x, inner ℝ (F x) (R x)) +
    K * X ^ (γ₁ - 4) * |∫ x, ‖P t x‖ ^ 2 * inner ℝ (P t x) (Q t x)| ∧
  E ≤ E₀ + K * t ^ (-(7 / 4 : ℝ)) ∧
  E ≤ E₀ - (1 / 2 : ℝ) * D + K * t ^ (-(7 / 4 : ℝ)) ∧
  0 ≤ D ∧ D ≤ E₀ - (covEnergy S r γ₁ 3 (Bs t) (h t)).toReal

end YangMillsGlobal

end
