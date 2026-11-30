/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `existsUnique_isCovHeatPropagation_v1` (see frozen-anchors.json). Do not edit.
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
import YangMillsGlobal.Proofs.Heat.ExistsUniqueCovHeatPropagation

/-!
# The covariant heat propagator e^{sΔ_A} is well defined (frozen statement)

Source: `Yang-Mills_Global.tex` L6229–6243, L1650–1658; R-014, R-021.
Approval: `formalization/RULINGS.md#A-008`.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- e^{sΔ_A} v₀ on V-valued distributions v₀ ∈ 𝒞^{−κ}_x is well defined for s ∈ (0, T]
(remark after `notation:linear-propagation`, L6243; R-021 (1)–(4)), for a Yang–Mills flow B as
in the initial class ℐ_T (L1650–1658): smooth on (0, T], in C⁰_t 𝒞^{−κ}_x on [0, T], with
‖t^{(1+κ)/2} F_B‖_{L^∞} < ∞ and ‖t^{(2+κ)/2} ∇_B^* F_B‖_{L^∞} < ∞. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.existsUnique_isCovHeatPropagation S hκ hκ' hT hB hBcont hF hDF hv₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
