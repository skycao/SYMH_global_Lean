module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SolNorm
public import YangMillsGlobal.Frozen.Local.YKernel
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.Lambda1Of
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Params.LambdaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Params.Reg1Of
public import YangMillsGlobal.Frozen.Params.Reg2Of
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Renorm.MollifierClass
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Section8.CutoffEnhancedAnsatz
public import YangMillsGlobal.Frozen.Section8.DeterministicConnBlocks
public import YangMillsGlobal.Frozen.Section8.DeterministicHiggsBlocks
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.LocalBall
public import YangMillsGlobal.Frozen.Section8.LocalMap
public import YangMillsGlobal.Frozen.Section8.LocalMapGuards
public import YangMillsGlobal.Frozen.Section8.LocalUnknowns
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Frozen.Setting.OneFormVal
public import YangMillsGlobal.Frozen.Setting.Torus2
public import YangMillsGlobal.Frozen.Setting.YMHSetting
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMainCombined
import YangMillsGlobal.LocalTheory.SolutionNormSeries
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.Stochastic.CylindricalKernelTerminalRegulator

/-!
# Provider for the frozen anchor `localPropMain_v1`

Registered provider of the SEALED anchor `YangMillsGlobal.localPropMain`
(`YangMillsGlobal/Frozen/Section8/LocalPropMain.lean`; A-034, R-046, R-049).
It applies the internal theorem
`YangMillsGlobal.Proofs.localMap_fixedPoints_tendsto_combined_blockwise`
(`LocalTheory/LocalMainCombined.lean`) to the concrete cutoff ansatz, whose five input families
vanish on their early strips for every noise path.
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.Section8

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" F => (ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F)

/-! ## Support and cap identities for the concrete inputs -/

private theorem pathwiseResponse_eq_zero (w : ℝ → TestDual E)
    (K : ℝ → Torus2 → E →L[ℝ] E) {t : ℝ}
    (hK : ∀ s ∈ Icc 0 t, ∀ y, K s y = 0) :
    pathwiseResponse w K t = 0 := by
  by_cases ht : 0 < t
  · rw [pathwiseResponse, ite_eq_left ht]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioc_mem_nhdsGT ht] with r hr
    rw [noisePathIntegral_eq_of_zero_upper_strip w K le_rfl hr.2
      (fun s hs y => hK s ⟨hr.1.le.trans hs.1, hs.2⟩ y)]
    simp [noisePathIntegral]
  · simp [pathwiseResponse, ht]

private theorem cutoffLinearBlock_eq_lagLocalized (K : Kernel E) (χ ρ : ℝ → ℝ)
    (w : ℝ → TestDual E) (m j : ℕ) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x =
      pathwiseResponse w
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ m) ((2 : ℝ) ^ j) t x) t := by
  have hε : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by
    rw [← inv_pow, one_div]
  rw [cutoffLinearBlock, hε]
  congr 1
  funext s y
  exact (lagLocalizedCovariantHeatKernel_eq_rhoEps_smul_dyadicKernel K ρ χ
    ((1 / 2 : ℝ) ^ m) ((2 : ℝ) ^ j) t x s y).symm

private theorem cutoffLinearBlock_vanishesEarly (K : Kernel E) (w : ℝ → TestDual E)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (T : ℝ) (m : ℕ) :
    VanishesEarly T (1 / 16) (cutoffLinearBlock K χ ρ w m) := by
  intro j _ t _ ht
  funext x
  rw [cutoffLinearBlock_eq_lagLocalized]
  apply pathwiseResponse_eq_zero
  intro s hs y
  apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hχ.2.2.1
  intro h
  have hN : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have ht' := (lt_div_iff₀ hN).mp ht
  have h' := mul_le_mul_of_nonneg_left (sub_le_self t hs.1) hN.le
  rw [mul_comm t] at ht'
  exact (not_lt_of_ge h.1) (h'.trans_lt ht')

private theorem cutoffLinearBlock_eq_zero_high (K : Kernel E) (w : ℝ → TestDual E)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {m j : ℕ} (hj : m + 2 ≤ j) (t : ℝ) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  rw [cutoffLinearBlock_eq_lagLocalized]
  apply pathwiseResponse_eq_zero
  intro s _ y
  exact congrFun (congrFun (lagLocalizedCovariantHeatKernel_dyadic_eq_zero
    K hρ hχ.2.2.1 hj t x) s) y

/-- The cutoff linear block vanishes on `[0,T]` at scales below `N_lo`. -/
private theorem cutoffLinearBlock_eq_zero_low (K : Kernel E) (w : ℝ → TestDual E)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ)
    {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1 / 128) (m : ℕ)
    {j : ℕ} (hj : (2 : ℝ) ^ j < lowDyadicScale T) {t : ℝ} (ht : t ≤ T) (x : Torus2) :
    cutoffLinearBlock K χ ρ w m j t x = 0 := by
  unfold cutoffLinearBlock
  apply pathwiseResponse_eq_zero
  intro s hs y
  have hlag : t - s ≤ T := (sub_le_self t hs.1).trans ht
  simp only [dyadicKernel, dyadicCutoffN_eq_zero_of_lt_lowDyadicScale hχ hT hT' hlag hj,
    zero_smul, smul_zero]

/-- Each of the five concrete input families vanishes on its early strip for every path. -/
private theorem ansatz_vanishesEarly (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn) (T : ℝ)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (ρ : ℝ → ℝ)
    (q : Kernel Conn) (p : Kernel V) (w : ℝ → TestDual Y) :
    (∀ m, VanishesEarly T (1 / 16) (cutoffEnhancedAnsatz S B T χ ρ q p w m).linearConn) ∧
    (∀ m, VanishesEarly T (1 / 16) (cutoffEnhancedAnsatz S B T χ ρ q p w m).linearHiggs) ∧
    (∀ m, VanishesEarly T (1 / 16) (cutoffEnhancedAnsatz S B T χ ρ q p w m).quadraticConn) ∧
    (∀ m, VanishesEarly T (1 / 16) (cutoffEnhancedAnsatz S B T χ ρ q p w m).quadraticHiggsCurrent) ∧
    (∀ m, VanishesEarly T (1 / 16) (cutoffEnhancedAnsatz S B T χ ρ q p w m).quadraticMixed) := by
  refine ⟨fun m => cutoffLinearBlock_vanishesEarly q (fun s => noiseConn (w s)) hχ T m,
    fun m => cutoffLinearBlock_vanishesEarly p (fun s => noiseHiggs (w s)) hχ T m, ?_, ?_, ?_⟩
  · intro m j _ t _ ht
    funext x
    dsimp only [cutoffEnhancedAnsatz, cutoffQuadraticConn]
    exact dyadicDuhamel_eq_zero_of_le hχ q _ _ (by simpa only [div_div] using ht.le) x
  · intro m j _ t _ ht
    funext x
    dsimp only [cutoffEnhancedAnsatz, cutoffQuadraticHiggsCurrent]
    exact dyadicDuhamel_eq_zero_of_le hχ q _ _ (by simpa only [div_div] using ht.le) x
  · intro m j _ t _ ht
    funext x
    dsimp only [cutoffEnhancedAnsatz, cutoffQuadraticMixed]
    exact dyadicDuhamel_eq_zero_of_le hχ p _ _ (by simpa only [div_div] using ht.le) x

/-- Provider of `local:prop-main` (L9218–9235): the statement of the frozen anchor
`YangMillsGlobal.localPropMain`, proved from the blockwise fixed-point theorem. -/
theorem localPropMain (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ χ ∈ dyadicCutoffClass, ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          (w : ℝ → TestDual (NoiseSpace 𝔤 V)),
          ρ ∈ mollifierClass →
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' →
          IsCovHeatKernel (higgsAct S) T B p →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let Rr := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let D := fun m : ℕ => makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m
            (cutoffEnhancedAnsatz S B T χ ρ q p w m)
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
  filter_upwards [Proofs.localMap_fixedPoints_tendsto_combined_blockwise S] with C₀ hC₀
  filter_upwards [hC₀] with γ₀ hγ₀
  filter_upwards [hγ₀] with ϰ hϰ
  intro χ hχ
  obtain ⟨T₀, hT₀, K, hK, hMain⟩ := hϰ χ hχ
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ w hρ hT hTT hFlow hLoss hq hp' hp hSplit
    κ A Rr D hData hSize hCauchy
  obtain ⟨hLc, hLh, hQc, hQh, hQm⟩ := ansatz_vanishesEarly S B T hχ ρ q p w
  exact hMain (cutoffEnhancedAnsatz S B T χ ρ q p w) hρ hT hTT hFlow hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm hData hSize hCauchy

end YangMillsGlobal.Proofs.Section8

end
