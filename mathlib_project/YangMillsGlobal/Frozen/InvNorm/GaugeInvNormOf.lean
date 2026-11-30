/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `gaugeInvNormOf_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm

/-!
# The quantity of the gauge-invariant norm (frozen)

Source: `Yang-Mills_Global.tex` L1931 (`main:eq-invnorm`), L2540–2545, L2606; R-024 (1).
Approval: `formalization/RULINGS.md#A-011`.
-/

@[expose] public section

open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quantity of `main:eq-invnorm` (L1931) for a flow `B` and a Higgs field `Ψ`:
sup_{s ∈ (0,1]} s^{κ/2} (s^{1/2} ‖F_B(s)‖_{L^∞} + s ‖∇_B F_B(s)‖_{L^∞} + ‖Ψ(s)‖_{L^∞}), with
‖F_B‖ the two-form norm (L2606), ‖∇_B F_B‖_{L^∞} = Σ_i ‖∇_{B,i} F_B‖_{L^∞} (R-024 (1)), L^∞ as a
supremum over 𝕋², with values in [0, ∞]. -/
noncomputable def gaugeInvNormOf (S : YMHSetting n 𝔤 V) (κ : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (Ψ : ℝ → Torus2 → V) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (κ / 2)) *
    (ENNReal.ofReal (s ^ ((1 : ℝ) / 2)) *
        (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B s) x))) +
      ENNReal.ofReal s * ∑ i : Fin 2, (⨆ x : Torus2,
        ENNReal.ofReal (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x))) +
      ⨆ x : Torus2, ‖Ψ s x‖ₑ)

end YangMillsGlobal

end
