/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalSelfMapPower
import YangMillsGlobal.LocalTheory.LocalSelfMapX
import YangMillsGlobal.LocalTheory.LocalSelfMapY
import YangMillsGlobal.LocalTheory.LocalSelfMapYTwo
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Assembly of the local self-map estimate

The five output components satisfy the six-term bound conditional on the remainder row (G7).
Source `Yang-Mills_Global.tex`, L10611–10625.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The G7 bound for the joint remainder-pair contribution to the smooth output. -/
@[expose] def localMapRemainderRowBound (S : YMHSetting n 𝔤 V) : Prop :=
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
          let K := yKernel q p
          let W := localW Sd hd D u
          let Wd := localDetY Sd hd
          let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
          let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let h := detBlockSize S B T ϰ Sd hd
          let R := remainderNorm S B T ϰ D u
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
              (pairDuhamel K χ (fun v : AdmissiblePairs T =>
                remainderPairForcing S B W Wd v.1.1 v.1.2)) ≤
            ENNReal.ofReal C * (a * R * (h + r * R))

private theorem localSelfMap_yBlocks_eq_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (j : ℕ) (t : ℝ) (x : Torus2)
    (ht : t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2) :
    localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x = 0 := by
  -- Each dyadic Duhamel block vanishes at early output times, including in the pair sums.
  have hBlock (F : ℝ → Torus2 → Y) : blockDuhamel (yKernel q p) χ F j t x = 0 :=
    dyadicDuhamel_eq_zero_of_le hχ _ _ F (by simpa only [div_div] using ht) x
  have hPair {ι : Type} (F : ι → ℝ → Torus2 → Y) :
      pairDuhamel (yKernel q p) χ F j t x = 0 := by
    change (∑' v : ι, blockDuhamel (yKernel q p) χ (F v) j t x) = 0
    simp only [hBlock, tsum_zero]
  simp only [localYBlocks, hBlock, hPair, add_zero]

private theorem localSelfMap_guardedProjection_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (φ : ℕ → ℝ → Torus2 → Y)
    (hEarly : ∀ j t x, t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 → φ j t x = 0)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y → E) (hL0 : L 0 = 0)
    (hL : ∀ (N : ℝ) (f : ℝ → Torus2 → Y),
      solBlockNorm act B T α η N (fun t x => L (f t x)) ≤ solBlockNorm (yAct S) B T α η N f) :
    solNorm act B T α η (localBlockGuard T (1 / 16) fun j t x => L (φ j t x)) ≤
      solNorm (yAct S) B T α η φ := by
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have heq := localBlockGuard_eq_on_Ioc_of_early (T := T) (j := j) (c := 1 / 16)
    (φ := fun j t x => L (φ j t x)) hj fun t _ ht => by
      funext x
      exact (congrArg L (hEarly j t x ht)).trans hL0
  exact (solBlockNorm_congr_Ioc (act := act) (B := B) α η _ heq).trans_le
    ((hL ((2 : ℝ) ^ j) (φ j)).trans ((solNorm_le_iff α η φ).1 le_rfl j hj))

/-- Internal. Conditional on the G7 row bound. This helper is never reported as the
source result. -/
theorem localMap_selfMap_le_of_remainderRow (S : YMHSetting n 𝔤 V)
    (hG7 : localMapRemainderRowBound S) :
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
                (remainderNorm S B T ϰ D u) (smoothNorm S B T ϰ u) := by
  unfold localMapRemainderRowBound at hG7
  filter_upwards [localMap_xRows_le S, localMap_selfMapY_data_le S,
    localMap_selfMapY_paracontrolled_le S, localMap_selfMapY_resonant_le S,
    localMap_totalDerivativeRows_le S, localMap_stochasticLowRows_le S,
    localMap_nonresonantRows_le S, hG7, localMap_selfMapY_power_le S,
    localMap_selfMapY_counterterm_le S] with C₀ hX h1 h2 h3 h4 h5 h6 h7 h8 h9
  filter_upwards [hX, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    with ϰ hX h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro χ hχ
  obtain ⟨TX, hTX, hTXmax, CX, hCX, hX⟩ := hX χ hχ
  obtain ⟨T1, hT1, _, C1, hC1, h1⟩ := h1 χ hχ
  obtain ⟨T2, hT2, _, C2, hC2, h2⟩ := h2 χ hχ
  obtain ⟨T3, hT3, _, C3, hC3, h3⟩ := h3 χ hχ
  obtain ⟨T4, hT4, _, C4, hC4, h4⟩ := h4 χ hχ
  obtain ⟨T5, hT5, _, C5, hC5, h5⟩ := h5 χ hχ
  obtain ⟨T6, hT6, _, C6, hC6, h6⟩ := h6 χ hχ
  obtain ⟨T7, hT7, _, C7, hC7, h7⟩ := h7 χ hχ
  obtain ⟨T8, hT8, _, C8, hC8, h8⟩ := h8 χ hχ
  obtain ⟨T9, hT9, _, C9, hC9, h9⟩ := h9 χ hχ
  let T₀ := min TX (min T1 (min T2 (min T3 (min T4 (min T5 (min T6 (min T7 (min T8 T9))))))))
  let CY := C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9
  have hCY : 0 < CY := by dsimp only [CY]; positivity
  refine ⟨T₀, ?_, (min_le_left _ _).trans hTXmax, CX + CY, add_pos hCX hCY, ?_⟩
  · simpa only [T₀, lt_min_iff] using ⟨hTX, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9⟩
  intro T A₀ B q p' p ρ m input Sd hd u hρ hT hT₀ hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hTimes := hT₀
  simp only [T₀, le_min_iff] at hTimes
  obtain ⟨hXTime, h1Time, h2Time, h3Time, h4Time, h5Time, h6Time, h7Time, h8Time, h9Time⟩ :=
    hTimes
  obtain ⟨hxWhite, hxBlack, hxHiggs⟩ := hX m input Sd hd u hρ hT hXTime hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy1 := h1 m input Sd hd u hρ hT h1Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy2 := h2 m input Sd hd u hρ hT h2Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy3 := h3 m input Sd hd u hρ hT h3Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy4 := h4 m input Sd hd u hρ hT h4Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy5 := h5 m input Sd hd u hρ hT h5Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy6 := h6 m input Sd hd u hρ hT h6Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy7 := h7 m input Sd hd u hρ hT h7Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy8 := h8 m input Sd hd u hρ hT h8Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  have hy9 := h9 m input Sd hd u hρ hT h9Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd huWhite huBlack huHiggs huConn huYHiggs
  let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
  let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
  let a := ENNReal.ofReal (T ^ ((1 / 2 : ℝ) - lambda1Of ϰ))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let r := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let ξ := enhancedDataSize S B ϰ T D
  let h := detBlockSize S B T ϰ Sd hd
  let R := remainderNorm S B T ϰ D u
  let Yn := smoothNorm S B T ϰ u
  let bound := mainSelfMapBound T ϰ ξ h R Yn
  let term1 := a * ξ ^ 3
  let term2 := b * ξ * (h + r * R + r * Yn)
  let term3 := a * R * (h + r * R)
  let term4 := a * (ξ + r * R) * (h + ξ + r * R) ^ 2
  let term5 := a * (h + ξ + r * R)
  let term6 := a * ξ ^ 2 * (h + r * R)
  have hTerms : term1 ≤ bound ∧ term2 ≤ bound ∧ term3 ≤ bound ∧
      term4 ≤ bound ∧ term5 ≤ bound ∧ term6 ≤ bound := by
    change _ ≤ term1 + term2 + term3 + term4 + term5 + term6 ∧
      _ ≤ term1 + term2 + term3 + term4 + term5 + term6 ∧
      _ ≤ term1 + term2 + term3 + term4 + term5 + term6 ∧
      _ ≤ term1 + term2 + term3 + term4 + term5 + term6 ∧
      _ ≤ term1 + term2 + term3 + term4 + term5 + term6 ∧
      _ ≤ term1 + term2 + term3 + term4 + term5 + term6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · iterate 5 apply le_add_right
      exact le_rfl
    · iterate 4 apply le_add_right
      exact le_add_self
    · iterate 3 apply le_add_right
      exact le_add_self
    · iterate 2 apply le_add_right
      exact le_add_self
    · exact le_add_right le_add_self
    · exact le_add_self
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := hTerms
  have hWeaken {z w : ℝ≥0∞} {C : ℝ} (hz : z ≤ ENNReal.ofReal C * w) (hw : w ≤ bound) :
      z ≤ ENNReal.ofReal C * bound :=
    hz.trans (mul_le_mul_right hw _)
  -- Group the twelve smooth-output blocks in the order of the nine row estimates.
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := σ + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun : ℝ → Torus2 → Y := fun t x => linSum T J g t x + blockSum T W t x
  let sFun : ℝ → Torus2 → Y := blockSum T Wd
  let dataRow := blockDuhamel K χ (dataRowForcing D)
  let paraOne := blockDuhamel K χ (paraRowOne S B T θ J g W K χ cst)
  let paraTwo := blockDuhamel K χ (paraRowTwo S B T θ J g W K χ cst)
  let paraThree := blockDuhamel K χ (paraRowThree S B T θ J g W K χ cst)
  let paraFour := blockDuhamel K χ (paraRowFour S B T θ J g W K χ)
  let paraRow := paraOne + paraTwo + paraThree + paraFour
  let resonantRow := pairDuhamel K χ (fun v : ResonantPairs T θ =>
    highHighPairForcing S B g Ws v.1.1 v.1.2)
  let derivativeRow := pairDuhamel K χ (fun v : ResonantPairs T θ =>
    totalDerivativePairForcing S B g W v.1.1 v.1.2)
  let stochasticLowRow := pairDuhamel K χ (fun v : LowHighPairs T θ =>
    stochasticLowPairForcing S B g W v.1.1 v.1.2)
  let nonresonantRow := pairDuhamel K χ (fun v : NonresonantPairs T θ =>
    nonresonantPairForcing S B g W v.1.1 v.1.2)
  let remainderRow := pairDuhamel K χ (fun v : AdmissiblePairs T =>
    remainderPairForcing S B W Wd v.1.1 v.1.2)
  let powerRow := blockDuhamel K χ (powerRowForcing S σ uFun sFun)
  let countertermRow := blockDuhamel K χ (countertermRowForcing S uFun)
  let yBlocks := localYBlocks S B T ϰ χ q p ρ m D Sd hd u
  let α := 1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let normY := solNorm (yAct S) B T α η
  have hRows : yBlocks = dataRow + paraRow + resonantRow + derivativeRow +
      stochasticLowRow + nonresonantRow + remainderRow + powerRow + countertermRow := by
    funext k t x
    change dataRow k t x + paraOne k t x + paraTwo k t x + paraThree k t x + paraFour k t x +
        resonantRow k t x + derivativeRow k t x + stochasticLowRow k t x +
        nonresonantRow k t x + remainderRow k t x + powerRow k t x + countertermRow k t x =
      dataRow k t x + (paraOne k t x + paraTwo k t x + paraThree k t x + paraFour k t x) +
        resonantRow k t x + derivativeRow k t x + stochasticLowRow k t x +
        nonresonantRow k t x + remainderRow k t x + powerRow k t x + countertermRow k t x
    simp only [add_assoc]
  have hAdd {f g : ℕ → ℝ → Torus2 → Y} {z w : ℝ≥0∞}
      (hf : normY f ≤ z) (hg : normY g ≤ w) : normY (f + g) ≤ z + w :=
    (solNorm_add_le α η f g).trans (add_le_add hf hg)
  change normY dataRow ≤ ENNReal.ofReal C1 * term1 at hy1
  change normY paraRow ≤ ENNReal.ofReal C2 * term6 at hy2
  change normY resonantRow ≤ ENNReal.ofReal C3 * term2 at hy3
  change normY derivativeRow ≤ ENNReal.ofReal C4 * term2 at hy4
  change normY stochasticLowRow ≤ ENNReal.ofReal C5 * term2 at hy5
  change normY nonresonantRow ≤ ENNReal.ofReal C6 * term2 at hy6
  change normY remainderRow ≤ ENNReal.ofReal C7 * term3 at hy7
  change normY powerRow ≤ ENNReal.ofReal C8 * term4 at hy8
  change normY countertermRow ≤ ENNReal.ofReal C9 * term5 at hy9
  have hy : normY yBlocks ≤ ENNReal.ofReal CY * bound := by
    rw [hRows]
    have hsum := hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd (hAdd
      (hWeaken hy1 ht1) (hWeaken hy2 ht6)) (hWeaken hy3 ht2)) (hWeaken hy4 ht2))
      (hWeaken hy5 ht2)) (hWeaken hy6 ht2)) (hWeaken hy7 ht3)) (hWeaken hy8 ht4))
      (hWeaken hy9 ht5)
    dsimp only [CY]
    rw [ENNReal.ofReal_add (by positivity) hC9.le, ENNReal.ofReal_add (by positivity) hC8.le,
      ENNReal.ofReal_add (by positivity) hC7.le, ENNReal.ofReal_add (by positivity) hC6.le,
      ENNReal.ofReal_add (by positivity) hC5.le, ENNReal.ofReal_add (by positivity) hC4.le,
      ENNReal.ofReal_add (by positivity) hC3.le, ENNReal.ofReal_add hC1.le hC2.le]
    simpa only [add_mul] using hsum
  have hEarly := localSelfMap_yBlocks_eq_zero S B T ϰ hχ q p ρ m D Sd hd u
  have hConn : solNorm (oneFormAct S.bracket) B T α η Γ.yConn ≤ normY yBlocks :=
    localSelfMap_guardedProjection_le S B T α η yBlocks hEarly (oneFormAct S.bracket)
      (fun y => y.fst) rfl (solBlockNorm_y_fst_le S B T α η)
  have hHiggs : solNorm (higgsAct S) B T α η Γ.yHiggs ≤ normY yBlocks :=
    localSelfMap_guardedProjection_le S B T α η yBlocks hEarly (higgsAct S)
      (fun y => y.snd) rfl (solBlockNorm_y_snd_le S B T α η)
  have hCXle : ENNReal.ofReal CX * bound ≤ ENNReal.ofReal (CX + CY) * bound :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCY.le)) _
  have hCYle : ENNReal.ofReal CY * bound ≤ ENNReal.ofReal (CX + CY) * bound :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCX.le)) _
  change localUnknownsDist S B T ϰ Γ LocalUnknowns.zero ≤ ENNReal.ofReal (CX + CY) * bound
  simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff]
  exact ⟨⟨⟨⟨(hWeaken hxWhite ht2).trans hCXle, (hWeaken hxBlack ht2).trans hCXle⟩,
    (hWeaken hxHiggs ht2).trans hCXle⟩, hConn.trans (hy.trans hCYle)⟩,
    hHiggs.trans (hy.trans hCYle)⟩

end YangMillsGlobal.Proofs
