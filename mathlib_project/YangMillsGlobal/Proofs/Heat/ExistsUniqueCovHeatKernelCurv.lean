/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.CovariantKernelExistence

/-!
# Provider for the frozen anchor `existsUnique_isCovHeatKernelCurv_v1`

This module proves `YangMillsGlobal.Proofs.existsUnique_isCovHeatKernelCurv`, the exact
statement of the frozen anchor `YangMillsGlobal.existsUnique_isCovHeatKernelCurv`
(`YangMillsGlobal/Frozen/Heat/ExistsUniqueCovHeatKernelCurv.lean`, source L1440, L1453–1465).

The frozen anchor exports the theorem through the project root.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Exact provider for the approved positive-gap heat kernel theorem. -/
theorem existsUnique_isCovHeatKernelCurv (S : YMHSetting n 𝔤 V) {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B) :
    (∃ q, IsCovHeatKernelCurv S S.bracket T B q) ∧
      ∀ q q', IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernelCurv S S.bracket T B q' →
        ∀ (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2), 0 < s → s < t → t ≤ T →
          q s y t x = q' s y t x :=
  existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hT hB

end YangMillsGlobal.Proofs

end
