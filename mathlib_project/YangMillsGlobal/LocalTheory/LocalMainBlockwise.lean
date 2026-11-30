/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import YangMillsGlobal.LocalTheory.LocalContraction
import YangMillsGlobal.LocalTheory.LocalDataDifference
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.LocalMainProposition
import YangMillsGlobal.LocalTheory.LocalRemainderRows
import YangMillsGlobal.LocalTheory.LocalSelfMap

/-!
# Internal estimates and fixed points for the blockwise local map

For the landed blockwise map, the remainder row estimates give the self-map, contraction,
and enhanced-data difference bounds, existence and uniqueness on the supported ball, and
convergence of the cutoff fixed points with uniform remainder bounds.

See `Yang-Mills_Global.tex` L9218–9235 (`local:prop-main`), L10611–10625 (self-map),
and L10610 (contraction and Lipschitz dependence on the enhanced data).
The map's remainder form awaits resolution of author question AQ1. These internal results
are never reported as the source result.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (T2). The six-term self-map estimate for the blockwise local map.
Internal result for the blockwise map (author question AQ1); never reported as the source result. -/
theorem localMap_selfMap_le_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          IsLocalBlockSupported T (1 / 16) u.xWhite →
          IsLocalBlockSupported T (1 / 16) u.xBlack →
          IsLocalBlockSupported T (1 / 16) u.xHiggs →
          IsLocalBlockSupported T (1 / 16) u.yConn →
          IsLocalBlockSupported T (1 / 16) u.yHiggs →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          localUnknownsDist S B T ϰ (localMap S B T ϰ χ q p ρ m D Sd hd u)
              LocalUnknowns.zero ≤
            ENNReal.ofReal C *
              mainSelfMapBound T ϰ (enhancedDataSize S B ϰ T D) (detBlockSize S B T ϰ Sd hd)
                (remainderNorm S B T ϰ D u) (smoothNorm S B T ϰ u) :=
  localMap_selfMap_le_of_remainderRow S (localMapRemainderRowBound_holds S)

/-- Internal (T4). The contraction estimate for the blockwise local map.
Internal result for the blockwise map (author question AQ1); never reported as the source result. -/
theorem localMap_contraction_le_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u u' : LocalUnknowns 𝔤 V) (R : ℝ≥0∞),
          R ≠ ⊤ →
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          u ∈ localBall S B T ϰ R (1 / 16) → u' ∈ localBall S B T ϰ R (1 / 16) →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          localUnknownsDist S B T ϰ (localMap S B T ϰ χ q p ρ m D Sd hd u)
              (localMap S B T ϰ χ q p ρ m D Sd hd u') ≤
            ENNReal.ofReal C *
              contractionFactor T ϰ (enhancedDataSize S B ϰ T D) (detBlockSize S B T ϰ Sd hd)
                (remainderNorm S B T ϰ D u) (remainderNorm S B T ϰ D u') *
              localUnknownsDist S B T ϰ u u' :=
  localMap_contraction_le_of_remainderRow S (localMapRemainderRowContraction_holds S)

/-- Internal (T5). The enhanced-data difference estimate for the blockwise local map.
Internal result for the blockwise map (author question AQ1); never reported as the source result. -/
theorem localMap_dataDifference_le_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m m' : ℕ)
          (input input' : EnhancedAnsatz 𝔤 V)
          (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
          (u : LocalUnknowns 𝔤 V) (R : ℝ≥0∞),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          VanishesEarly T (1 / 16) input'.linearConn →
          VanishesEarly T (1 / 16) input'.linearHiggs →
          VanishesEarly T (1 / 16) input'.quadraticConn →
          VanishesEarly T (1 / 16) input'.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input'.quadraticMixed →
          VanishesEarly T (1 / 16) Sd → VanishesEarly T (1 / 16) hd →
          u ∈ localBall S B T ϰ R (1 / 16) →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let D' := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m' input'
          enhancedDataSize S B ϰ T D ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          enhancedDataSize S B ϰ T D' ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          localUnknownsDist S B T ϰ (localMap S B T ϰ χ q p ρ m D Sd hd u)
              (localMap S B T ϰ χ q p ρ m' D' Sd hd u) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + enhancedDataSize S B ϰ T D + enhancedDataSize S B ϰ T D' +
                detBlockSize S B T ϰ Sd hd + R) ^ 3 *
              enhancedDataDistance S B ϰ T D D' :=
  localMap_dataDifference_le_of_remainderRow S (localMapRemainderRowDataDifference_holds S)

/-- Internal (T6). Existence and uniqueness of the blockwise fixed point on the supported ball.
Internal result for the blockwise map (author question AQ1); never reported as the source result. -/
theorem localMap_existsUnique_fixedPoint_blockwise (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ} (m : ℕ)
          (input : EnhancedAnsatz 𝔤 V),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          VanishesEarly T (1 / 16) input.linearConn →
          VanishesEarly T (1 / 16) input.linearHiggs →
          VanishesEarly T (1 / 16) input.quadraticConn →
          VanishesEarly T (1 / 16) input.quadraticHiggsCurrent →
          VanishesEarly T (1 / 16) input.quadraticMixed →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          max A Rr ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          enhancedDataSize S B ϰ T D ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            (∃ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              let Sd := deterministicConnBlocks S B q χ C H
              let hd := deterministicHiggsBlocks S B p χ C H v
              let Rad := ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
              ∃ u ∈ localBall S B T ϰ Rad (1 / 16),
                localMap S B T ϰ χ q p ρ m D Sd hd u = u ∧
                ∀ u' ∈ localBall S B T ϰ Rad (1 / 16),
                  localMap S B T ϰ χ q p ρ m D Sd hd u' = u' → u' = u :=
  localMap_existsUnique_fixedPoint_of_remainderRows S
    (localMapRemainderRowBound_holds S) (localMapRemainderRowContraction_holds S)

/-- Internal (T7). Convergence of the blockwise fixed points and uniform remainder bounds.
Internal result for the blockwise map (author question AQ1); never reported as the source result. -/
theorem localMap_fixedPoints_tendsto_blockwise (S : YMHSetting n 𝔤 V) :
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
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            (∃ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v) ∧
            ∀ v : ℝ → Torus2 → V,
              IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v →
              let Sd := deterministicConnBlocks S B q χ C H
              let hd := deterministicHiggsBlocks S B p χ C H v
              let Rad := ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
              ∃ (u : ℕ → LocalUnknowns 𝔤 V) (uLim : LocalUnknowns 𝔤 V),
                (∀ m, u m ∈ localBall S B T ϰ Rad (1 / 16) ∧
                  localMap S B T ϰ χ q p ρ m (D m) Sd hd (u m) = u m) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0
                  ((u m).xWhite + (u m).xBlack - (uLim.xWhite + uLim.xBlack))) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0
                  ((u m).xHiggs - uLim.xHiggs)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ)
                  (-lambdaOf ϰ) ((u m).yConn - uLim.yConn)) atTop (𝓝 0) ∧
                Tendsto (fun m => solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
                  ((u m).yHiggs - uLim.yHiggs)) atTop (𝓝 0) ∧
                ∀ m,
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
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) :=
  localMap_fixedPoints_tendsto_of_remainderRows S
    (localMapRemainderRowBound_holds S) (localMapRemainderRowContraction_holds S)
    (localMapRemainderRowDataDifference_holds S)

end YangMillsGlobal.Proofs
