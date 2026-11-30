/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- Frozen definition anchor `symhEpsRhsHiggs_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff

/-!
# The right-hand side of the Φ-equation of SYMH-ε (frozen)

Source: `Yang-Mills_Global.tex` L1710–1711, L1715 (`main:eq-SYMH-eps`); R-028.
Approval: `formalization/RULINGS.md#A-013`.
-/

@[expose] public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The right-hand side of the Φ-equation of SYMH-ε at one time (`main:eq-SYMH-eps`, L1710–1711;
the mass is part of C^Φ, L1715): Δ_A Φ + ρ_*(∇_A^*(A − B)) Φ − |Φ|² Φ + C^Φ(Φ) + ζε. -/
noncomputable def symhEpsRhsHiggs (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    (A B : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) (ζε : Torus2 → V) (x : Torus2) : V :=
  covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A Φ x
    + S.ρStar (covCodiff S.bracket A (fun y => A y - B y) x) (Φ x)
    - ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x) + ζε x

end YangMillsGlobal

end
