/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `renormPhi_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Renorm.SigmaSq
public import YangMillsGlobal.Frozen.Renorm.CRho
public import YangMillsGlobal.Frozen.Renorm.CasimirVG

/-!
# The renormalisation operator C^Φ_{ρ,ε} (frozen)

Source: `Yang-Mills_Global.tex` L1764–1769 (`main:eq-renormalization-operators`), L1715;
R-027 Q4. Approval: `formalization/RULINGS.md#A-012`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- C^Φ_{ρ,ε} := (−σ²_{ρ,ε} + C_ρ) Cov^V_𝔤 + (dim V + 2) σ²_{ρ,ε} Id_V − 𝖬 ∈ End(V)
(`main:eq-renormalization-operators`, L1767; the mass is absorbed, L1715), with Cov^V_𝔤 taken
in the standard orthonormal basis of 𝔤 (R-027 Q4). -/
noncomputable def renormPhi (S : YMHSetting n 𝔤 V) (ρ : ℝ → ℝ) (ε : ℝ) : V →ₗ[ℝ] V :=
  (-sigmaSq ρ ε + cRho ρ ε) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) +
    (((Module.finrank ℝ V : ℝ) + 2) * sigmaSq ρ ε) • LinearMap.id - S.mass.toLinearMap

end YangMillsGlobal

end
