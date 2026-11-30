/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `gaugeInvNorm_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNormOf
public import YangMillsGlobal.Frozen.InvNorm.IsGaugeInvNormWitness

/-!
# The gauge-invariant Hölder norm ‖·‖_{cov,−κ} (frozen)

Source: `Yang-Mills_Global.tex` L1928–1933 (`main:def-invnorm`); R-024 (2). That a witness exists
and that all witnesses give the same value is the separate anchor `gaugeInvNorm_wellDefined_v1`
(R-024 (3)). Approval: `formalization/RULINGS.md#A-011`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The gauge-invariant Hölder norm ‖(A₀, Φ₀)‖_{cov,−κ} (`main:def-invnorm`, L1928–1933;
R-024 (2)): the infimum of `gaugeInvNormOf` over all witnesses (`IsGaugeInvNormWitness`); it is
⊤ when no witness exists. -/
noncomputable def gaugeInvNorm (S : YMHSetting n 𝔤 V) (κ : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (Φ₀ : TestDual V) : ℝ≥0∞ :=
  ⨅ (g : Torus2 → S.G) (A : TestDual (OneFormVal 𝔤)) (Φ : TestDual V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (Ψ : ℝ → Torus2 → V)
    (_ : IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ), gaugeInvNormOf S κ B Ψ

end YangMillsGlobal

end
