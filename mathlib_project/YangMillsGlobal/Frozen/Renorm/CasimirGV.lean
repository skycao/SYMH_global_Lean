/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `casimirGV_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Frozen.Renorm.Bil

/-!
# The Casimir map Cov^𝔤_V (frozen)

Source: `Yang-Mills_Global.tex` L3303–3312, L3320 (`prelim:def-Casimir-induced`); R-027 Q4.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Casimir map Cov^𝔤_V (`prelim:eq-Casimir-induced-1`, L3312; R-027 Q4), for an
orthonormal basis (v_m) of V: A ↦ Σ_m 𝐁(v_m ⊗ ρ_*(A) v_m). -/
noncomputable def casimirGV (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ V) : 𝔤 →ₗ[ℝ] 𝔤 :=
  ∑ m, ((bil S).comp (TensorProduct.mk ℝ V V (v m))).comp
    ((ContinuousLinearMap.apply ℝ V (v m) : (V →L[ℝ] V) →L[ℝ] V).toLinearMap.comp S.ρStar)

end YangMillsGlobal

end
