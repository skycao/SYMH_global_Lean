/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `RemainderBounds_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Section11.StepPath
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-! # RemainderBounds -/

public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Positive-time covariant bounds after subtracting the linear part. -/
@[expose] def RemainderBounds (S : YMHSetting n 𝔤 V) (ϰ ε δ γ₀ K T β : ℝ)
    (u : StepPath S) : Prop :=
  ∀ t ∈ Ioc 0 T,
    let z := u.state t
    let α := β - 2 * deltaLossOf ϰ
    let κ := kappaOf ϰ
    let r := rOf ϰ
    let Tplus := (min (timeScale1 S ε δ r γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
    globalCovHolderNormCurv S S.bracket κ α ε δ r γ₀ z.Aplus (z.Aminus - u.U t) ≤
      ENNReal.ofReal (K * T ^ ((1 - lambdaOf ϰ) / 2 - γ₀⁻¹ - lambda2Of ϰ) *
        (T ^ (-β / 2) + Tplus ^ (-β / 2))) ∧
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ z.Aplus (z.Hminus - u.Z t) ≤
      ENNReal.ofReal (K * T ^ ((1 - lambdaOf ϰ - β) / 2 - γ₀⁻¹ - lambda2Of ϰ))

end YangMillsGlobal

end
