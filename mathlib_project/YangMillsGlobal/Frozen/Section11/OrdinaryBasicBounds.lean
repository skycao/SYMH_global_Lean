/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `OrdinaryBasicBounds_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.CurvatureL2
public import YangMillsGlobal.Frozen.Section11.EndpointIndices
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation

/-! # OrdinaryBasicBounds -/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The basic curvature, lifetime, and remainder bounds for
adjacent slabs. -/
@[expose] def OrdinaryBasicBounds (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ C : ℝ)
    (T τ : ℝ≥0) (L : ℕ) (d : Prepared S) (z : Split 𝔤 V)
    (U : TestDual Conn) (Z : TestDual V) : Prop :=
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let H := min (timeScale1 S ε δ r γ₀ z.Aplus z.Hplus) (timeScale2 S ε z.Aplus)
  (∀ s ∈ Ioc (0 : ℝ) (T : ℝ),
      s ^ (1 + a) * ((⨆ x, twoFormNorm (curvature S (d.Bplus s) x)) +
        (⨆ x, twoFormNorm (curvature S (d.B s) x))) ≤ C) ∧
  (∀ s ∈ Icc (0 : ℝ) (T : ℝ), curvatureL2 S (d.Bplus s) ≤ C * H.toReal ^ (-1 - a)) ∧
  Real.sqrt (∫ s in (0 : ℝ)..(T : ℝ), ∫ x, ‖covDivCurvature S (d.Bplus s) x‖ ^ 2) ≤
    C * min (H.toReal ^ (-1 / 2 - deltaLossOf ϰ)) (curvatureL2 S z.Aplus) ∧
  ENNReal.ofReal (τ : ℝ) ≤ ENNReal.ofReal C *
    min (ENNReal.ofReal (min δ ε))
      (min ((ENNReal.ofReal (curvatureL2 S z.Aplus)) ^ (-1 / 2 : ℝ))
        ((⨆ x, ‖z.Hplus x‖ₑ) ^ (-(γ₀⁻¹ + r⁻¹ + deltaLossOf ϰ)⁻¹))) ∧
  (τ : ℝ) ≤ C * H.toReal ^ (1 / 10 : ℝ) ∧
  globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus U +
      globalCovHolderNormCurv S S.bracket κ (-κ) ε δ r γ₀ z.Aplus z.Aminus ≤
    ENNReal.ofReal (C * (L : ℝ) ^ a) ∧
  globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus Z +
      globalCovHolderNorm S (higgsAct S) κ (-κ) ε δ r γ₀ z.Aplus z.Hminus ≤
    ENNReal.ofReal (C * (L : ℝ) ^ a) ∧
  globalCovHolderNormCurv S S.bracket κ 0 ε δ r γ₀ z.Aplus (z.Aminus - U) ≤
    ENNReal.ofReal (C * (τ : ℝ) ^ (100 * a)) ∧
  globalCovHolderNorm S (higgsAct S) κ 0 ε δ r γ₀ z.Aplus (z.Hminus - Z) ≤
    ENNReal.ofReal (C * (τ : ℝ) ^ (100 * a))

end YangMillsGlobal

end
