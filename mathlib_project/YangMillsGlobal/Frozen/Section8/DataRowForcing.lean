/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `dataRowForcing_v1` (see frozen-anchors.json). Do not edit.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Local.YInl
public import YangMillsGlobal.Frozen.Local.YInr
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Section8.EnhancedData
public import YangMillsGlobal.Frozen.Setting.Torus2

/-! # dataRowForcing -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- The enhanced-data forcing (L8132–8137 and L8167–8169) uses the renormalized derivative
entries of `makeEnhancedData` (L9284–9302). On `𝔤²` it is
`𝐋_b(quad, ∇Ψ) + (σ²+C_ρ) Cov^𝔤_𝔤(Ψ) + 𝐋_b(phiquad, ∇Ψ) +
2𝐁(mixedquad ⊜ ∇φ_lin) + (σ²+C_ρ) Cov^𝔤_V(Ψ)`. On `V` it is
`2(quad + phiquad)^j ⊜ ∇_jφ_lin + (σ²+C_ρ) Cov^V_𝔤(φ_lin) − 2(∇_jΨ^j) ⊜ mixedquad`. -/
@[expose] noncomputable def dataRowForcing (D : EnhancedData 𝔤 V) : ℝ → Torus2 → Y := fun t x =>
  yInl (D.derivative.connBracket t x + D.derivative.higgsCurrentBracket t x +
      (2 : ℝ) • D.derivative.mixedCurrent t x) +
    yInr ((2 : ℝ) • D.derivative.connHiggs t x + (2 : ℝ) • D.derivative.higgsCurrentHiggs t x -
      (2 : ℝ) • D.derivative.divConnMixed t x)

end YangMillsGlobal

end
