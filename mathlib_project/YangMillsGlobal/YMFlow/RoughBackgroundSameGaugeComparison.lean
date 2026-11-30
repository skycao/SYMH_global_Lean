/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance
public import YangMillsGlobal.Frozen.Section5.WeightedDerivativeMixedNorm

import YangMillsGlobal.YMFlow.RoughBackgroundAdjointRepresentation

/-!
# Heat comparison in the gauge of the rough background construction

The difference of two heat propagations with matching initial data in the
witness gauge is controlled on each positive prefix (TeX L6343–6365,
with the Duhamel argument at L6642–6711).
-/

public section

open Filter Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. On each admissible prefix the curved heat difference in the
construction gauge has the order-one Gronwall loss (TeX L6357–6365). -/
theorem eventually_exists_roughCurvedSameGaugeComparison (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ : ℝ}, 0 < κ → κ < 1 / 2 → ∀ {C : ℝ}, 0 ≤ C →
    ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C' : ℝ, 0 < C' ∧
      ∀ {T : ℝ}, T ∈ Ioc (0 : ℝ) 1 →
      ∀ {Bs : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) Bs →
      ∀ {K : ℝ}, 1 ≤ K →
      gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤
        ENNReal.ofReal c₀ →
      ∀ {u₀ : TestDual (OneFormVal 𝔤)},
      covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
      ∀ {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G},
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ →
      ∀ t₀ ∈ Ioc (0 : ℝ) T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
      ∀ {v₀ w₀ : TestDual (OneFormVal 𝔤)} {v w : ℝ → Torus2 → OneFormVal 𝔤},
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct S.bracket) B t₀ ⊤ p
        (fun s => s ^ (α / 2)) f 0
      let pull := fun s x => adjointOneFormOperator S (g s x)⁻¹ (w s x)
      N (pull - v) ≤ ENNReal.ofReal C' * gronwallPertLoss S C₀ T Bs 1 *
        ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K) * N v :=
  eventually_exists_roughCurvedSameGaugeComparison_of_adjointRepresentation S

end YangMillsGlobal.Proofs

end
