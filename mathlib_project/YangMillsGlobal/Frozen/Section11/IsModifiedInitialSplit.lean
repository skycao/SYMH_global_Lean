/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

-- Frozen definition anchor `IsModifiedInitialSplit_v1`.
-- See frozen-anchors.json. Do not edit.

public import YangMillsGlobal.Frozen.Section11.IsLAdmissible
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-! # IsModifiedInitialSplit -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real initial admissibility (`defn:L_admissible`, L13376–13383, and
`defn:time_steps_mod`, L14169–14174). R-058 rounds the state used for the first cap. -/
@[expose] def IsModifiedInitialSplit (S : YMHSetting n 𝔤 V) (ϰ a ε δ γ₀ L₀ : ℝ)
    (z : Split 𝔤 V) : Prop :=
  1 ≤ L₀ ∧ ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj) ∧
    ContDiff ℝ (⊤ : ℕ∞) (z.Hplus ∘ torusProj) ∧
    globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) ε δ
        (rOf ϰ) γ₀ z.Aplus z.Aminus ≤ ENNReal.ofReal L₀ ^ a ∧
    globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ) ε δ
        (rOf ϰ) γ₀ z.Aplus z.Hminus ≤ ENNReal.ofReal L₀ ^ a

end YangMillsGlobal

end
