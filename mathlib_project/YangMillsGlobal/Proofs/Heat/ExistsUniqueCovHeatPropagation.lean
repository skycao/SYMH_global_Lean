/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
import YangMillsGlobal.Heat.CovariantRoughPropagation

/-!
# Provider for the frozen anchor `existsUnique_isCovHeatPropagation_v1`

This module proves `YangMillsGlobal.Proofs.existsUnique_isCovHeatPropagation`, the exact
statement of the frozen anchor `YangMillsGlobal.existsUnique_isCovHeatPropagation`
(`YangMillsGlobal/Frozen/Heat/ExistsUniqueCovHeatPropagation.lean`, source L6229–6243,
L1650–1658).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem existsUnique_isCovHeatPropagation (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hB : IsYMFlowOn S (Set.Ioc 0 T) B)
    (hBcont : ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) A ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t))
    (hF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C)
    (hDF : ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C)
    (hv₀ : v₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v) ∧
      ∀ v v', IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v' →
        ∀ t ∈ Set.Ioc 0 T, v t = v' t :=
  YangMillsGlobal.existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' hT
    hB hBcont hF hDF hv₀

end YangMillsGlobal.Proofs

end
