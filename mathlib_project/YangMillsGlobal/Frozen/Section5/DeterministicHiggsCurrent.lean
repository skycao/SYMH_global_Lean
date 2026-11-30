/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `deterministicHiggsCurrent_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.Setting.CovD

/-! # The covariant Higgs current in the connection equation -/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The one-form Higgs current 𝐁(H ⊗ ∇_A H), componentwise (L6708, L1108–1110). -/
@[expose] noncomputable def deterministicHiggsCurrent (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (H : Torus2 → V) (x : Torus2) : OneFormVal 𝔤 :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    bil S (H x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A i H x))

end YangMillsGlobal

end
