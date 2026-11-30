/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `deterministic_components_solution_norms_v1`.
-- See frozen-anchors.json. Do not edit.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicConnectionForce
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicHiggsOperator
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCube
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
import YangMillsGlobal.Proofs.Section8.DeterministicComponents

/-!
# DeterministicComponents

Statement of `local:prop-higgsdet-sdet` (with `local:eq-higgsdet-sol` and
`local:eq-sdet-sol`) in `Yang-Mills_Global.tex` L9360–9371, under Assumption B as printed
(L9184–9190) and Assumption higgs-initial (L9194–9200). The deterministic pair solves
L6706–6711 with finite §5 continuity norms. The blocks are those of L7904–7914; the
source-time-zero linear block is χ_N(t) v(t,x) for every class-2κ covariant heat propagation
v of the Higgs datum, and such a v exists. Approval in `formalization/RULINGS.md#A-030`;
interpretation `#R-044`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

namespace Section78Draft

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem deterministic_components_solution_norms (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ α η : ℝ, α ∈ Icc (0 : ℝ) 2 → η ≤ 0 → ∃ K : ℝ, 0 < K ∧
          ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
            {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
            {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
            {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
            0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
            lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
            IsCovHeatKernelCurv S S.bracket T B q →
            IsCovHeatKernel (higgsAct S) T B p →
            IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
            let κ := kappaOf ϰ
            let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
            let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
            max A R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
            ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
              IsDeterministicSystemSol S T B C H H₀ ∧
              deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
              deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
              (α + η ≤ 1 - 2 * κ →
                solNorm (oneFormAct S.bracket) B T α η
                    (fun j : ℕ => dyadicDuhamel q χ ((2 : ℝ) ^ j)
                      (fun t => deterministicConnectionForce S (B t) (C t) (H t))) ≤
                  ENNReal.ofReal K * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) *
                    ENNReal.ofReal (T ^ ((1 - α - η - 2 * κ) / 2)) * (A + R) ^ 2) ∧
              (∃ v : ℝ → Torus2 → V,
                IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
              ∀ v : ℝ → Torus2 → V,
                IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
                α + η ≤ -κ →
                solNorm (higgsAct S) B T α η
                    (fun (j : ℕ) (t : ℝ) (x : Torus2) =>
                      dyadicCutoffN χ ((2 : ℝ) ^ j) t • v t x +
                        dyadicDuhamel p χ ((2 : ℝ) ^ j) (fun s y =>
                          deterministicHiggsOperator S (B s) (C s) (H s) y -
                            covLap (higgsAct S) (B s) (H s) y - higgsCube (H s y)) t x) ≤
                  ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
                    ENNReal.ofReal (T ^ (-(α + η + κ) / 2)) * (A + R) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section8.deterministic_components_solution_norms S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section78Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
