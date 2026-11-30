/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.YMFlow.GlobalSmooth

/-!
# Provider for the frozen anchor `existsUnique_isSmoothYMFlowFrom_v1`

This module proves `YangMillsGlobal.Proofs.existsUnique_isSmoothYMFlowFrom`, the exact
statement of the frozen anchor `YangMillsGlobal.existsUnique_isSmoothYMFlowFrom`
(`YangMillsGlobal/Frozen/Initial/ExistsUniqueSmoothYMFlowFrom.lean`, source L1095–1099, L1976,
L1997).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The smooth two-dimensional Yang–Mills flow exists globally and is unique
on the nonnegative half-line. -/
theorem existsUnique_isSmoothYMFlowFrom (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    (∃ B, IsSmoothYMFlowFrom S A B) ∧
      ∀ B B', IsSmoothYMFlowFrom S A B → IsSmoothYMFlowFrom S A B' →
        ∀ t ∈ Set.Ici (0 : ℝ), B t = B' t :=
  ⟨yangMillsGlobalSmooth S A hA, isSmoothYMFlowFrom_unique_on_Ici S⟩

end YangMillsGlobal.Proofs

end
