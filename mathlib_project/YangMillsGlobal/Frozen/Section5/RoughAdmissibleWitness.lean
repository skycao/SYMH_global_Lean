/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RoughAdmissibleWitness_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Gauge.GaugeMatrixSpace
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.MatrixOf
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormOf
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Section5.BackgroundCovDivergence
public import YangMillsGlobal.Frozen.Section5.CovariantCurl
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

/-! # RoughAdmissibleWitness -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

/-- The common flow, gauge, and estimates of L6294–6310. -/
@[expose] def RoughAdmissibleWitness (S : YMHSetting n 𝔤 V) (κ C₀ T K C : ℝ)
    (Bs : ℝ → Torus2 → OneFormVal 𝔤) (u₀ : TestDual (OneFormVal 𝔤))
    (B U L : ℝ → Torus2 → OneFormVal 𝔤)
    (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G) : Prop :=
  g 0 = g₀ ∧
  (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
  (∀ t ∈ Icc 0 T, Tendsto
    (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
    (𝓝[Icc 0 T] t) (𝓝 0)) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
    (Ioc 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
    (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (Bs t) (U t) x)) (Ioc 0 T) t) ∧
  (∃ (A₀s A₀ : TestDual (OneFormVal 𝔤)),
    IsRepresentedBy A₀s (Bs 0) ∧ IsGaugeActionConn S κ g₀ (A₀s + u₀) A₀ ∧
    IsYMFlowFrom S κ T A₀ B) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => U z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioc 0 T, IsSmoothGaugeActionConn S (g t)⁻¹ (B t) (Bs t + U t)) ∧
  IsCovHeatPropagationCurv S S.bracket κ T Bs u₀ L ∧
  (∀ t₀ ∈ Ioc 0 T, covariantHeatJetOrderTwoNormOf S (-κ) t₀ Bs (U - L) ≤
    ENNReal.ofReal (C * K ^ 2 * t₀ ^ ((1 - κ) / 2)) * gronwallPertLoss S C₀ T Bs 2) ∧
  (∀ t ∈ Ioc 0 T, ∀ p : ℝ≥0∞, p = 2 ∨ p = ⊤ →
    let F := fun x => curvature S (Bs t) x 0 1
    let G := fun x => curvature S (B t) x 0 1
    eLpNorm G p volume ≤ eLpNorm F p volume +
      ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) ∧
    (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i G) p volume) ≤
      (∑ i : Fin 2, eLpNorm (covD S.bracket (Bs t) i F) p volume) +
      ENNReal.ofReal (C * K * t ^ (-(κ / 2))) *
        (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm F p volume)) ∧
  ∀ t ∈ Ioc 0 T,
    let F := fun s x => curvature S (Bs s) x 0 1
    let J := covariantCurl S (Bs t) (L t)
    let Q := fun x => S.bracket (L t x 0) (L t x 1)
    ENNReal.ofReal |(∫ x, ‖curvature S (B t) x 0 1‖ ^ 2) - (∫ x, ‖F t x‖ ^ 2) -
      (∫ x, ‖J x‖ ^ 2) - 2 * (∫ x, inner ℝ (F t x) (J x + Q x))| ≤
      ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 3 *
        (ENNReal.ofReal (K ^ 2 * t ^ (-κ)) *
          weightedDerivativeMixedNorm S.bracket Bs t 2 2 (fun _ => 1) F 1 +
        ENNReal.ofReal (K ^ 3 * t ^ (-(1 + 3 * κ) / 2)) +
        ENNReal.ofReal (K ^ 3 * t ^ ((1 - 3 * κ) / 2)) * eLpNorm (F t) 2 volume)

end YangMillsGlobal

end
