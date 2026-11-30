/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `IsLAdmissible_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section11.Split
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-! # IsLAdmissible -/

public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth and rough split at admissibility level `L`. -/
@[expose] def IsLAdmissible (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ : ℝ)
    (L : ℕ) (z : Split 𝔤 V) : Prop :=
  1 ≤ L ∧ ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj) ∧
  ContDiff ℝ (⊤ : ℕ∞) (z.Hplus ∘ torusProj) ∧
  globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε δ
      (rOf ϰ) γ₀ z.Aplus z.Aminus ≤ (L : ℝ≥0∞) ^ a ∧
  globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ
      (rOf ϰ) γ₀ z.Aplus z.Hminus ≤ (L : ℝ≥0∞) ^ a

end YangMillsGlobal

end
