/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `iterationTerms_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Section11.IsCapPreparation
public import YangMillsGlobal.Frozen.Section11.TransferRows
public import YangMillsGlobal.Frozen.Section5.CovariantCurl

/-! # iterationTerms -/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- The four transfer terms in the ordinary energy expansion. -/
@[expose] noncomputable def iterationTerms (S : YMHSetting n 𝔤 V) (γ₁ K T : ℝ)
    (Bplus : ℝ → Torus2 → Conn) (Hplus : Torus2 → V) (v : TransferRows 𝔤 V) : ℝ :=
  let J := covariantCurl S (Bplus T) (v.a T)
  let F := fun x => curvature S (Bplus T) x 0 1
  (∫ x, ‖J x‖ ^ 2) + 2 * (∫ x, @inner ℝ 𝔤 _ (F x) (J x)) +
    2 * (∫ x, @inner ℝ 𝔤 _ (F x) (S.bracket (v.a T x 0) (v.a T x 1))) +
    K * (eLpNorm Hplus 4 volume).toReal ^ (γ₁ - 4) *
      |∫ x, ‖v.hplus T x‖ ^ 2 * @inner ℝ V _ (v.hplus T x) (v.hminus T x)|

end YangMillsGlobal

end
