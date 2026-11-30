/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalMainGuards

import YangMillsGlobal.LocalTheory.LocalMainAllPairs
import YangMillsGlobal.LocalTheory.LocalMainGuardsTwo
import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Guarded blockwise local fixed points and limit remainders for every deterministic pair

For every finite-norm deterministic solution pair and every class-`2κ` propagation, the
blockwise cutoff fixed points satisfy the map guards, and both remainder bounds pass to the
limit with the cutoff constant. This internal result for `Yang-Mills_Global.tex`, L9218–9235,
prepares the combination of author options AQ2 (b), AQ4 (b), and AQ6 for the blockwise map.
It is never reported as the source result.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (T7, AQ2 (b), AQ4 (b), AQ6). For every finite-norm deterministic pair and
class-`2κ` propagation, the blockwise fixed points satisfy the guards and converge, with
both remainder estimates for the cutoffs and the limit using the same constant. -/
theorem localMap_fixedPoints_tendsto_combined_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          (input : ℕ → EnhancedAnsatz 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).linearHiggs) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticConn) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticHiggsCurrent) →
          (∀ m, VanishesEarly T (1 / 16) (input m).quadraticMixed) →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let D := fun m : ℕ => makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m (input m)
          max A Rr ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          (⨆ m, enhancedDataSize S B ϰ T (D m)) ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          Tendsto (fun mm : ℕ × ℕ => enhancedDataDistance S B ϰ T (D mm.1) (D mm.2))
            atTop (𝓝 0) →
          (∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤) ∧
          (∃ v : ℝ → Torus2 → V,
            IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
          ∀ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ →
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ →
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ →
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              let Sd := deterministicConnBlocks S B q χ C H
              let hd := deterministicHiggsBlocks S B p χ C H v
              let Rad := ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
              ∃ (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V),
                (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16) ∧
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m ∧
                  localMapGuards S B T ϰ χ q p ρ m (D m) Sd hd (u m)) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                  ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                  ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                  (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                  ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) ∧
                (∀ m,
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticConn j t x +
                          (D m).ansatz.quadraticHiggsCurrent j t x + (u m).xWhite j t x +
                          (u m).xBlack j t x + (u m).yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        ((D m).ansatz.quadraticMixed j t x + (u m).xHiggs j t x +
                          (u m).yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
                        (u m).xWhite + (u m).xBlack + (u m).yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      ((D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))) ∧
                ∃ (qConnLim qHiggsCurrentLim : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
                  (qMixedLim : ℕ → ℝ → Torus2 → V),
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticConn - qConnLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticHiggsCurrent - qHiggsCurrentLim)) atTop (𝓝 0) ∧
                  Tendsto (fun m => solNorm (higgsAct S) B T (1 - 2 * kappaOf ϰ) 0
                    ((D m).ansatz.quadraticMixed - qMixedLim)) atTop (𝓝 0) ∧
                  (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qConnLim j t x + qHiggsCurrentLim j t x + uLim.xWhite j t x +
                          uLim.xBlack j t x + uLim.yConn j t x)‖ₑ) +
                    (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
                      ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j},
                        (qMixedLim j t x + uLim.xHiggs j t x + uLim.yHiggs j t x)‖ₑ) ≤
                    ENNReal.ofReal K *
                      ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) ∧
                  solNorm (oneFormAct S.bracket) B T (1 - lambdaOf ϰ) 0
                      (qConnLim + qHiggsCurrentLim + uLim.xWhite + uLim.xBlack + uLim.yConn) +
                    solNorm (higgsAct S) B T (1 - lambdaOf ϰ) 0
                      (qMixedLim + uLim.xHiggs + uLim.yHiggs) ≤
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localMap_fixedPoints_tendsto_forAllPairs_blockwise S,
    localMap_guards_on_ball_blockwise S] with C₀ hT7 hGuard
  filter_upwards [hT7] with γ₀ hT7
  filter_upwards [hT7, hGuard, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 64)]
    with ϰ hT7 hGuard hϰ
  intro χ hχ
  obtain ⟨T₁, hT₁, K, hK, hT7⟩ := hT7 χ hχ
  obtain ⟨T₂, hT₂, hGuard⟩ := hGuard χ hχ
  refine ⟨min T₁ T₂, ⟨lt_min hT₁.1 hT₂.1, (min_le_left _ _).trans hT₁.2⟩, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT hFlow hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  have hTT₁ := hTT.trans (min_le_left _ _)
  have hTT₂ := hTT.trans (min_le_right _ _)
  have hTmax := hTT₁.trans hT₁.2
  obtain ⟨hPair, hProp, hAll⟩ :=
    hT7 input hρ hT hTT₁ hFlow hLoss hq hp' hp hSplit hLc hLh hQc hQh hQm hData hSize hCauchy
  obtain ⟨qcLim, qhLim, qmLim, hqcLim, hqhLim, hqmLim⟩ :=
    enhancedData_quadraticLimits S D hFlow.2.1.exists_bound hSize hCauchy
  refine ⟨hPair, hProp, ?_⟩
  intro C H hSol hNS hNh v hv Sd hd Rad
  obtain ⟨u, uLim, hFixed, hx, hh, hy, hz, hBounds⟩ := hAll C H hSol hNS hNh v hv
  have hRr := ((le_max_right A Rr).trans hData).trans_lt ENNReal.ofReal_lt_top
  have hGuards (m : ℕ) : localMapGuards S B T ϰ χ q p ρ m (D m) Sd hd (u m) := by
    have hSize' := ((le_iSup (fun m => enhancedDataSize S B ϰ T (D m)) m).trans hSize).trans_lt
      ENNReal.ofReal_lt_top
    exact hGuard m (input m) hρ hT hTT₂ hFlow hLoss hq hp' hp hSplit
      (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hRr hSol hNS hNh hv hSize'.ne
      ENNReal.ofReal_ne_top (u m) (hFixed m).1
  refine ⟨u, uLim, fun m => ⟨(hFixed m).1, (hFixed m).2, hGuards m⟩,
    hx, hh, hy, hz, hBounds, qcLim, qhLim, qmLim, hqcLim, hqhLim, hqmLim, ?_⟩
  exact local_remainder_limit_bounds S (γ₀ := γ₀) (K := K) hT hTmax hϰ
    D u uLim qcLim qhLim qmLim hqcLim hqhLim hqmLim hx hh hy hz
    (fun m => (hFixed m).1.2.2.2.2.1) (fun m => (hFixed m).1.2.2.2.2.2) hBounds

end YangMillsGlobal.Proofs
