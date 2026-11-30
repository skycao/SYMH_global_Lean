/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `admissible_timescale_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGaugeActionConn
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

import YangMillsGlobal.Proofs.Section11.AdmissibleTimescale

/-! # Admissible gauge-aligned local background (frozen)

Source: `Yang-Mills_Global.tex` L13392–13396. Approval: `formalization/RULINGS.md#A-023`.
 -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem admissible_timescale (S : YMHSetting n 𝔤 V) :
  ∀ C₀ : ℝ, 0 ≤ C₀ →
  ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
  ∀ (T₀ c₁ : ℝ), 0 < T₀ → 0 < c₁ →
    ∃ ε₀ : ℝ, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧
    ∀ δ ∈ Ioc (0 : ℝ) T₀,
    ∀ (L : ℝ) (Asmooth Arough : TestDual (OneFormVal 𝔤)) (Φsmooth Φrough : TestDual V)
      (fA : Torus2 → OneFormVal 𝔤) (fΦ : Torus2 → V),
      1 ≤ L →
      ContDiff ℝ (⊤ : ℕ∞) (fA ∘ torusProj) → ContDiff ℝ (⊤ : ℕ∞) (fΦ ∘ torusProj) →
      IsRepresentedBy Asmooth fA → IsRepresentedBy Φsmooth fΦ →
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      globalCovHolderNormCurv S S.bracket κ (-κ) ε₀ δ r γ₀ fA Arough ≤ ENNReal.ofReal (L ^ a) →
      globalCovHolderNorm S act κ (-κ) ε₀ δ r γ₀ fA Φrough ≤ ENNReal.ofReal (L ^ a) →
      let T := (min (min (timeScale1 S ε₀ δ r γ₀ fA fΦ) (timeScale2 S ε₀ fA))
        (ENNReal.ofReal L⁻¹)).toReal
      0 < T ∧ T ≤ T₀ ∧
      ∃ (B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
        (A' : TestDual (OneFormVal 𝔤)) (H Ψ : TestDual V),
        IsGaugeActionConn S κ (g 0) (Asmooth + Arough) A' ∧ IsYMFlowFrom S κ T A' B ∧
        (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
        (∀ t ∈ Icc 0 T, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T] t) (𝓝 0)) ∧
        (∀ t ∈ Ioc 0 T, IsSmoothGauge S (g t)) ∧
        (∃ Y : ℝ → TestDual (OneFormVal 𝔤),
          (∀ t ∈ Ioc 0 T, ∃ b, IsSmoothGaugeActionConn S (g t)⁻¹ (B t) b ∧
            IsRepresentedBy (Y t) b) ∧
          Tendsto (fun t => negHolderNorm (-κ) (Y t - (Asmooth + Arough)))
            (𝓝[Ioc 0 T] 0) (𝓝 0)) ∧
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) ∧
        IsGaugeActionHiggs S κ (g 0) Φrough H ∧
        let P := eLpNorm (fun x => S.ρ (g 0 x) (fΦ x)) (ENNReal.ofReal r) volume
        let Q := covHolderNorm act κ (-κ) T B H
        P ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧ Q ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
        gronwallPertLoss S C₀ T B 10 *
            (ENNReal.ofReal (T ^ (1 / 2 - r⁻¹)) * P +
              ENNReal.ofReal (T ^ ((1 - κ) / 2)) * Q) ≤ ENNReal.ofReal c₁ ∧
        IsGaugeActionHiggs S κ (g 0) (Φsmooth + Φrough) Ψ ∧ InitialClass S κ T A' Ψ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section11.admissible_timescale S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
