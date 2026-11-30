/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicSmallness_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct

/-! # Smallness of the regular and rough Higgs data -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smallness expression c(T) = M_T(B, 10) (T^(1/2−1/r) ‖h₀⁺‖_{Lʳ} +
T^((1−κ)/2) ‖h₀⁻‖_{C^{−κ}_{B(0),T}}) of L6728–6729 and L6782–6788, with the frozen
background-relative Hölder norm and M_T. -/
noncomputable def deterministicSmallness (S : YMHSetting n 𝔤 V) (C₀ κ r T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (Hrough₀ : TestDual V) : ℝ≥0∞ :=
  gronwallPertLoss S C₀ T B 10 *
    (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
      ENNReal.ofReal (T ^ ((1 - κ) / 2)) * covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀)

end YangMillsGlobal

end
