/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `isSYMHEpsSol_unique_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Renorm.Bil
public import YangMillsGlobal.Frozen.SYMHEps.IsSYMHEpsSol
import YangMillsGlobal.Proofs.SYMHEps.IsSYMHEpsSolUnique

/-!
# Uniqueness of SYMH-ε solutions (frozen statement)

Source: `Yang-Mills_Global.tex` L1716 ("the unique solution … provided that it exists");
R-014, R-028 (7), (9), (10). The source gives no proof (pre-approval audit F3).
Approval: `formalization/RULINGS.md#A-013`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniqueness of SYMH-ε solutions ("the unique solution … provided that it exists", L1716;
R-014, R-028 (7), (9), (10)): for 0 < κ < 1/2 and a background B that is a Yang–Mills flow from
A₀ as in ℐ_T (`IsInitialClassFlow`), two solutions in the class of `IsSYMHEpsSol` with the same
data, background, renormalisation constants and forcings agree on (0, T]. -/
theorem isSYMHEpsSol_unique (S : YMHSetting n 𝔤 V) {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {Φ₀ : TestDual V} {B : ℝ → Torus2 → OneFormVal 𝔤} {CA : 𝔤 →ₗ[ℝ] 𝔤} {CΦ : V →ₗ[ℝ] V}
    {ξε : ℝ → Torus2 → OneFormVal 𝔤} {ζε : ℝ → Torus2 → V}
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hB : IsInitialClassFlow S κ T A₀ B)
    (h : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ)
    (h' : IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A' Φ') :
    ∀ t ∈ Set.Ioc 0 T, A t = A' t ∧ Φ t = Φ' t :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.isSYMHEpsSol_unique S hκ hκ' hB h h'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
