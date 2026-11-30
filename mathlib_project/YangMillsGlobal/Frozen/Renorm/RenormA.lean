/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `renormA_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.CasimirGG
public import YangMillsGlobal.Frozen.Renorm.CasimirGV

/-!
# The renormalisation operator C^A_ρ (frozen)

Source: `Yang-Mills_Global.tex` L1764–1769 (`main:eq-renormalization-operators`); R-027 Q4, Q5.
Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- C^A_ρ := C_ρ (Cov^𝔤_𝔤 + Cov^𝔤_V) − (1/8π) Cov^𝔤_V ∈ End(𝔤)
(`main:eq-renormalization-operators`, L1766), with the Casimir maps taken in the standard
orthonormal bases (R-027 Q4); the ε enters only through C_ρ (R-027 Q5). -/
noncomputable def renormA (S : YMHSetting n 𝔤 V) (ρ : ℝ → ℝ) (ε : ℝ) : 𝔤 →ₗ[ℝ] 𝔤 :=
  cRho ρ ε • (casimirGG S (stdOrthonormalBasis ℝ 𝔤) + casimirGV S (stdOrthonormalBasis ℝ V)) -
    (1 / (8 * Real.pi)) • casimirGV S (stdOrthonormalBasis ℝ V)

end YangMillsGlobal

end
