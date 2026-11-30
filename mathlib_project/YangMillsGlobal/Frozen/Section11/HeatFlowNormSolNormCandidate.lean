/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `heat_flow_norm_sol_norm_candidate_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Section11.DyadicJetBound
public import YangMillsGlobal.Frozen.Section11.IsDyadicSum
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNorm
public import YangMillsGlobal.Frozen.SmoothData.GlobalCovHolderNormCurv

/-! # heat_flow_norm_sol_norm_candidate -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- C2 (`le:heat_flow_norm_sol_norm`, L13557–13569). The two projection estimates on the
zero-Higgs admissible horizon. -/
@[expose] def heat_flow_norm_sol_norm_candidate (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₁ > (0 : ℝ), ∀ β ν : ℝ, 2 * deltaLossOf ϰ ≤ β → β < ν → ν ≤ 1 →
      ∃ C > (0 : ℝ),
      ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn},
        0 < ε → ε ≤ ε₁ → 0 < δ → ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
        let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
        (∀ (J : ℕ) (f : ℕ → Torus2 → Conn) (u : TestDual Conn), IsDyadicSum J f u →
          let M := (2 : ℝ) ^ J
          globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (β - 2 * deltaLossOf ϰ) ε δ r γ₀ A u ≤
            ENNReal.ofReal (C * M ^ (-ν) * (M ^ β + T ^ (-β / 2))) *
              dyadicJetBound (covDOneForm S.bracket A) J ν f) ∧
        (∀ (J : ℕ) (h : ℕ → Torus2 → V) (v : TestDual V), IsDyadicSum J h v →
          let M := (2 : ℝ) ^ J
          globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (β - 2 * deltaLossOf ϰ) ε δ r γ₀ A v ≤
            ENNReal.ofReal (C * M ^ (β - ν)) * dyadicJetBound (covD (higgsAct S) A) J ν h)

end YangMillsGlobal

end
