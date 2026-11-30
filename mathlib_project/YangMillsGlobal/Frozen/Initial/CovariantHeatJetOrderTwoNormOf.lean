/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `covariantHeatJetOrderTwoNormOf_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import YangMillsGlobal.Frozen.Initial.CovDOneForm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormOf
public import YangMillsGlobal.Frozen.Setting.YMHSetting

/-! # covariantHeatJetOrderTwoNormOf -/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The order-two weighted quantity of the selected linear evolution. The
second-order term sums the spatial suprema over both derivative directions. -/
@[expose] noncomputable def covariantHeatJetOrderTwoNormOf (S : YMHSetting n 𝔤 V)
    (α T : ℝ) (B v : ℝ → Torus2 → OneFormVal 𝔤) : ℝ≥0∞ :=
  max (covHolderNormOf (fun s i => covDOneForm S.bracket (B s) i) α T v)
    (⨆ s ∈ Ioc 0 T, ENNReal.ofReal (min (s ^ ((-α + 2) / 2)) 1) *
      ∑ i : Fin 2, ∑ j : Fin 2,
        ⨆ x : Torus2, ‖covDOneForm S.bracket (B s) i
          (covDOneForm S.bracket (B s) j (v s)) x‖ₑ)

end YangMillsGlobal

end
