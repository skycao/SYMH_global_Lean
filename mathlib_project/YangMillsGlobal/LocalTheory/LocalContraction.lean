/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalContractionLinear
import YangMillsGlobal.LocalTheory.LocalContractionPower
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Assembly of the local contraction estimate

The five outputs of the local fixed-point map satisfy the contraction bound conditional on
the joint remainder-pair row (G7).
Source `Yang-Mills_Global.tex`, L10610.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. The G7 contraction row bound for the joint remainder-pair contribution.
This is an unproved hypothesis. -/
@[expose] def localMapRemainderRowContraction (S : YMHSetting n 𝔤 V) : Prop :=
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
          let K := yKernel q p
          let W := localW Sd hd D
          let Wd := localDetY Sd hd
          let ξ := enhancedDataSize S B ϰ T D
          let h := detBlockSize S B T ϰ Sd hd
          let R₁ := remainderNorm S B T ϰ D u
          let R₂ := remainderNorm S B T ϰ D u'
          let G7 v := pairDuhamel K χ (fun j : AdmissiblePairs T =>
            remainderPairForcing S B (W v) Wd j.1.1 j.1.2)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G7 u - G7 u') ≤
            ENNReal.ofReal C * contractionFactor T ϰ ξ h R₁ R₂ *
              localUnknownsDist S B T ϰ u u'

private theorem localContraction_yBlocks_eq_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (ρ : ℝ → ℝ) (m : ℕ) (D : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (j : ℕ) (t : ℝ) (x : Torus2)
    (ht : t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2) :
    localYBlocks S B T ϰ χ q p ρ m D Sd hd u j t x = 0 := by
  have hBlock (F : ℝ → Torus2 → Y) : blockDuhamel (yKernel q p) χ F j t x = 0 :=
    dyadicDuhamel_eq_zero_of_le hχ _ _ F (by simpa only [div_div] using ht) x
  have hPair {ι : Type} (F : ι → ℝ → Torus2 → Y) :
      pairDuhamel (yKernel q p) χ F j t x = 0 := by
    change (∑' v : ι, blockDuhamel (yKernel q p) χ (F v) j t x) = 0
    simp only [hBlock, tsum_zero]
  simp only [localYBlocks, hBlock, hPair, add_zero]

private theorem localContraction_blockGuard_sub {E : Type*} [AddGroup E] (T c : ℝ)
    (φ ψ : ℕ → ℝ → Torus2 → E) :
    localBlockGuard T c φ - localBlockGuard T c ψ = localBlockGuard T c (φ - ψ) := by
  funext j t x
  by_cases h : lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ c / ((2 : ℝ) ^ j) ^ 2 < t ∧ t ≤ T
  · simp only [Pi.sub_apply, localBlockGuard, ite_eq_left h]
  · simp only [Pi.sub_apply, localBlockGuard, ite_eq_right h, sub_zero]

private theorem localContraction_guardedProjection_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (φ ψ : ℕ → ℝ → Torus2 → Y)
    (hEarly : ∀ j t x, t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 → (φ - ψ) j t x = 0)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y →ₗ[ℝ] E)
    (hL : ∀ (N : ℝ) (f : ℝ → Torus2 → Y),
      solBlockNorm act B T α η N (fun t x => L (f t x)) ≤ solBlockNorm (yAct S) B T α η N f) :
    solNorm act B T α η
        (localBlockGuard T (1 / 16) (fun j t x => L (φ j t x)) -
          localBlockGuard T (1 / 16) (fun j t x => L (ψ j t x))) ≤
      solNorm (yAct S) B T α η (φ - ψ) := by
  rw [localContraction_blockGuard_sub]
  have hSub : (fun j t x => L (φ j t x)) - (fun j t x => L (ψ j t x)) =
      (fun j t x => L ((φ - ψ) j t x)) := by
    funext j t x
    exact (L.map_sub _ _).symm
  rw [hSub]
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have heq := localBlockGuard_eq_on_Ioc_of_early (T := T) (c := 1 / 16)
    (φ := fun j t x => L ((φ - ψ) j t x)) hj fun t _ ht => by
      funext x
      exact (congrArg L (hEarly j t x ht)).trans L.map_zero
  exact (solBlockNorm_congr_Ioc (act := act) (B := B) α η _ heq).trans_le
    ((hL ((2 : ℝ) ^ j) ((φ - ψ) j)).trans ((solNorm_le_iff α η (φ - ψ)).1 le_rfl j hj))

/-- Internal. Conditional on the G7 contraction row. This helper is never reported as the
source result. -/
theorem localMap_contraction_le_of_remainderRow (S : YMHSetting n 𝔤 V)
    (hG7 : localMapRemainderRowContraction S) :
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
              localUnknownsDist S B T ϰ u u' := by
  unfold localMapRemainderRowContraction at hG7
  filter_upwards [localMap_xRows_contraction_le S, localMap_paraRows_contraction_le S,
    localMap_pairRows_contraction_le S, hG7, localMap_powerRow_contraction_le S,
    localMap_countertermRow_contraction_le S] with C₀ hX h2 hPairs h7 h8 h9
  filter_upwards [hX, h2, hPairs, h7, h8, h9] with ϰ hX h2 hPairs h7 h8 h9
  intro χ hχ
  obtain ⟨TX, hTX, hTXmax, CX, hCX, hX⟩ := hX χ hχ
  obtain ⟨T2, hT2, _, C2, hC2, h2⟩ := h2 χ hχ
  obtain ⟨TPairs, hTPairs, _, CPairs, hCPairs, hPairs⟩ := hPairs χ hχ
  obtain ⟨T7, hT7, _, C7, hC7, h7⟩ := h7 χ hχ
  obtain ⟨T8, hT8, _, C8, hC8, h8⟩ := h8 χ hχ
  obtain ⟨T9, hT9, _, C9, hC9, h9⟩ := h9 χ hχ
  let T₀ := min TX (min T2 (min TPairs (min T7 (min T8 T9))))
  let CY := C2 + CPairs + CPairs + CPairs + CPairs + C7 + C8 + C9
  have hCY : 0 < CY := by dsimp only [CY]; positivity
  refine ⟨T₀, ?_, (min_le_left _ _).trans hTXmax, CX + CY, add_pos hCX hCY, ?_⟩
  · simpa only [T₀, lt_min_iff] using ⟨hTX, hT2, hTPairs, hT7, hT8, hT9⟩
  intro T A₀ B q p' p ρ m input Sd hd u u' radius hRadius hρ hT hTime hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  simp only [T₀, le_min_iff] at hTime
  obtain ⟨hXTime, h2Time, hPairsTime, h7Time, h8Time, h9Time⟩ := hTime
  obtain ⟨hxWhite, hxBlack, hxHiggs⟩ :=
    hX m input Sd hd u u' radius hRadius hρ hT hXTime hFlow hLoss hq hp' hp
      hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  have hy2 := h2 m input Sd hd u u' radius hRadius hρ hT h2Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  obtain ⟨hy3, hy4, hy5, hy6⟩ :=
    hPairs m input Sd hd u u' radius hRadius hρ hT hPairsTime hFlow hLoss hq hp' hp
      hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  have hy7 := h7 m input Sd hd u u' radius hRadius hρ hT h7Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  have hy8 := h8 m input Sd hd u u' radius hRadius hρ hT h8Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  have hy9 := h9 m input Sd hd u u' radius hRadius hρ hT h9Time hFlow hLoss hq hp' hp
    hgConn hgHiggs hqConn hqCurrent hqMixed hSd hhd hu hu'
  let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
  let Γ := localMap S B T ϰ χ q p ρ m D Sd hd
  let factor := contractionFactor T ϰ (enhancedDataSize S B ϰ T D) (detBlockSize S B T ϰ Sd hd)
    (remainderNorm S B T ϰ D u) (remainderNorm S B T ϰ D u')
  let dist := localUnknownsDist S B T ϰ u u'
  let bound (C : ℝ) := ENNReal.ofReal C * factor * dist
  let α := 1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let normY := solNorm (yAct S) B T α η
  let yBlocks := localYBlocks S B T ϰ χ q p ρ m D Sd hd
  let θ := thetaOf ϰ
  let ε : ℝ := ((2 : ℝ) ^ m)⁻¹
  let σ := sigmaSq ρ ε
  let cst := σ + cRho ρ ε
  let K := yKernel q p
  let J := m + 1
  let g := D.ansatz.linear
  let W := localW Sd hd D
  let Wd := localDetY Sd hd
  let uFun (v : LocalUnknowns 𝔤 V) := linSum T J g + blockSum T (W v)
  let G1 := blockDuhamel K χ (dataRowForcing D)
  let F (v : LocalUnknowns 𝔤 V) : Fin 4 → ℝ → Torus2 → Y :=
    ![paraRowOne S B T θ J g (W v) K χ cst, paraRowTwo S B T θ J g (W v) K χ cst,
      paraRowThree S B T θ J g (W v) K χ cst, paraRowFour S B T θ J g (W v) K χ]
  let G2 v := ∑ i, blockDuhamel K χ (F v i)
  let G3 v := pairDuhamel K χ (fun j : ResonantPairs T θ =>
    highHighPairForcing S B g (localDetSmoothY Sd hd v) j.1.1 j.1.2)
  let G4 v := pairDuhamel K χ (fun j : ResonantPairs T θ =>
    totalDerivativePairForcing S B g (W v) j.1.1 j.1.2)
  let G5 v := pairDuhamel K χ (fun j : LowHighPairs T θ =>
    stochasticLowPairForcing S B g (W v) j.1.1 j.1.2)
  let G6 v := pairDuhamel K χ (fun j : NonresonantPairs T θ =>
    nonresonantPairForcing S B g (W v) j.1.1 j.1.2)
  let G7 v := pairDuhamel K χ (fun j : AdmissiblePairs T =>
    remainderPairForcing S B (W v) Wd j.1.1 j.1.2)
  let G8 v := blockDuhamel K χ (powerRowForcing S σ (uFun v) (blockSum T Wd))
  let G9 v := blockDuhamel K χ (countertermRowForcing S (uFun v))
  have hRows (v : LocalUnknowns 𝔤 V) :
      yBlocks v = G1 + G2 v + G3 v + G4 v + G5 v + G6 v + G7 v + G8 v + G9 v := by
    funext j t x
    simp only [G2, Fin.sum_univ_four, Pi.add_apply]
    change G1 j t x +
        blockDuhamel K χ (F v 0) j t x + blockDuhamel K χ (F v 1) j t x +
        blockDuhamel K χ (F v 2) j t x + blockDuhamel K χ (F v 3) j t x +
        G3 v j t x + G4 v j t x + G5 v j t x + G6 v j t x +
        G7 v j t x + G8 v j t x + G9 v j t x = _
    simp only [add_assoc]
  have hDiff : yBlocks u - yBlocks u' =
      (G2 u - G2 u') + (G3 u - G3 u') + (G4 u - G4 u') + (G5 u - G5 u') +
        (G6 u - G6 u') + (G7 u - G7 u') + (G8 u - G8 u') + (G9 u - G9 u') := by
    rw [hRows u, hRows u']
    -- The data row is identical at the two inputs.
    simp only [add_sub_add_comm, sub_self, zero_add]
  change normY (G2 u - G2 u') ≤ bound C2 at hy2
  change normY (G3 u - G3 u') ≤ bound CPairs at hy3
  change normY (G4 u - G4 u') ≤ bound CPairs at hy4
  change normY (G5 u - G5 u') ≤ bound CPairs at hy5
  change normY (G6 u - G6 u') ≤ bound CPairs at hy6
  change normY (G7 u - G7 u') ≤ bound C7 at hy7
  change normY (G8 u - G8 u') ≤ bound C8 at hy8
  change normY (G9 u - G9 u') ≤ bound C9 at hy9
  have hAdd {f g : ℕ → ℝ → Torus2 → Y} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : normY f ≤ bound a) (hg : normY g ≤ bound b) : normY (f + g) ≤ bound (a + b) := by
    rw [show bound (a + b) = bound a + bound b by
      simp only [bound, ENNReal.ofReal_add ha hb, add_mul]]
    exact (solNorm_add_le α η f g).trans (add_le_add hf hg)
  have hy : normY (yBlocks u - yBlocks u') ≤ bound CY := by
    rw [hDiff]
    apply hAdd (by positivity) hC9.le _ hy9
    apply hAdd (by positivity) hC8.le _ hy8
    apply hAdd (by positivity) hC7.le _ hy7
    apply hAdd (by positivity) hCPairs.le _ hy6
    apply hAdd (by positivity) hCPairs.le _ hy5
    apply hAdd (by positivity) hCPairs.le _ hy4
    exact hAdd hC2.le hCPairs.le hy2 hy3
  have hEarly j t x (ht : t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2) :
      (yBlocks u - yBlocks u') j t x = 0 := by
    simp only [Pi.sub_apply, yBlocks, localContraction_yBlocks_eq_zero S B T ϰ hχ q p
      ρ m D Sd hd _ j t x ht, sub_zero]
  have hConn : solNorm (oneFormAct S.bracket) B T α η ((Γ u).yConn - (Γ u').yConn) ≤
      normY (yBlocks u - yBlocks u') :=
    localContraction_guardedProjection_sub_le S B T α η _ _ hEarly (oneFormAct S.bracket)
      (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_fst_le S B T α η)
  have hHiggs : solNorm (higgsAct S) B T α η ((Γ u).yHiggs - (Γ u').yHiggs) ≤
      normY (yBlocks u - yBlocks u') :=
    localContraction_guardedProjection_sub_le S B T α η _ _ hEarly (higgsAct S)
      (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_snd_le S B T α η)
  have hMono {a b : ℝ} (hab : a ≤ b) : bound a ≤ bound b :=
    mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hab) _) _
  have hCXle : bound CX ≤ bound (CX + CY) := hMono (le_add_of_nonneg_right hCY.le)
  have hCYle : bound CY ≤ bound (CX + CY) := hMono (le_add_of_nonneg_left hCX.le)
  change localUnknownsDist S B T ϰ (Γ u) (Γ u') ≤ bound (CX + CY)
  simp only [localUnknownsDist, max_le_iff]
  exact ⟨⟨⟨⟨hxWhite.trans hCXle, hxBlack.trans hCXle⟩, hxHiggs.trans hCXle⟩,
    hConn.trans (hy.trans hCYle)⟩, hHiggs.trans (hy.trans hCYle)⟩

end YangMillsGlobal.Proofs
