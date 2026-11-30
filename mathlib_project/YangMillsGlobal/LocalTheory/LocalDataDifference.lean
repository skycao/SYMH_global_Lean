/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.EnhancedDataSize
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Tactic.Positivity
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalDataDifferenceParaMain
import YangMillsGlobal.LocalTheory.LocalDataDifferencePower
import YangMillsGlobal.LocalTheory.LocalDataDifferenceRows
import YangMillsGlobal.LocalTheory.LocalDataDifferenceRowsTwo
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Assembly of the local data-difference estimate

The five outputs of the local fixed-point map satisfy the two-packet data-difference bound
conditional on the joint remainder-pair row (G7).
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

/-- Internal. The G7 data-difference row bound. This is an unproved hypothesis. -/
@[expose] def localMapRemainderRowDataDifference (S : YMHSetting n 𝔤 V) : Prop :=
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
          let ξ := enhancedDataSize S B ϰ T D
          let ξ' := enhancedDataSize S B ϰ T D'
          let h := detBlockSize S B T ϰ Sd hd
          let K := yKernel q p
          let W := fun D => localW Sd hd D u
          let Wd := localDetY Sd hd
          let G7 D := pairDuhamel K χ (fun j : AdmissiblePairs T =>
            remainderPairForcing S B (W D) Wd j.1.1 j.1.2)
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G7 D - G7 D') ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D'

private theorem localDataDifference_yBlocks_eq_zero (S : YMHSetting n 𝔤 V)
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

private theorem localDataDifference_blockGuard_sub {E : Type*} [AddGroup E] (T c : ℝ)
    (φ ψ : ℕ → ℝ → Torus2 → E) :
    localBlockGuard T c φ - localBlockGuard T c ψ = localBlockGuard T c (φ - ψ) := by
  funext j t x
  by_cases h : lowDyadicScale T ≤ (2 : ℝ) ^ j ∧ c / ((2 : ℝ) ^ j) ^ 2 < t ∧ t ≤ T
  · simp only [Pi.sub_apply, localBlockGuard, ite_eq_left h]
  · simp only [Pi.sub_apply, localBlockGuard, ite_eq_right h, sub_zero]

private theorem localDataDifference_guardedProjection_sub_le {E : Type*}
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
  rw [localDataDifference_blockGuard_sub]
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

/-- Internal. Conditional on the G7 data-difference row. This helper is never reported as the
source result. -/
theorem localMap_dataDifference_le_of_remainderRow (S : YMHSetting n 𝔤 V)
    (hG7 : localMapRemainderRowDataDifference S) :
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
              enhancedDataDistance S B ϰ T D D' := by
  unfold localMapRemainderRowDataDifference at hG7
  filter_upwards [localMap_xRows_dataDifference_le S, localMap_dataRow_dataDifference_le S,
    localMap_paraRows_dataDifference_le S, localMap_pairRows_dataDifference_le S, hG7,
    localMap_powerRow_dataDifference_le S, localMap_countertermRow_dataDifference_le S]
    with C₀ hX h1 h2 hPairs h7 h8 h9
  filter_upwards [hX, h1, h2, hPairs, h7, h8, h9] with ϰ hX h1 h2 hPairs h7 h8 h9
  intro χ hχ
  obtain ⟨TX, hTX, hTXmax, CX, hCX, hX⟩ := hX χ hχ
  obtain ⟨T1, hT1, _, C1, hC1, h1⟩ := h1 χ hχ
  obtain ⟨T2, hT2, _, C2, hC2, h2⟩ := h2 χ hχ
  obtain ⟨TPairs, hTPairs, _, CPairs, hCPairs, hPairs⟩ := hPairs χ hχ
  obtain ⟨T7, hT7, _, C7, hC7, h7⟩ := h7 χ hχ
  obtain ⟨T8, hT8, _, C8, hC8, h8⟩ := h8 χ hχ
  obtain ⟨T9, hT9, _, C9, hC9, h9⟩ := h9 χ hχ
  let T₀ := min TX (min T1 (min T2 (min TPairs (min T7 (min T8 T9)))))
  let CY := C1 + C2 + CPairs + CPairs + CPairs + CPairs + C7 + C8 + C9
  have hCY : 0 < CY := by dsimp only [CY]; positivity
  refine ⟨T₀, ?_, (min_le_left _ _).trans hTXmax, CX + CY, add_pos hCX hCY, ?_⟩
  · simpa only [T₀, lt_min_iff] using ⟨hTX, hT1, hT2, hTPairs, hT7, hT8, hT9⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R hρ hT hTime hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu D D' hsize hsize'
  simp only [T₀, le_min_iff] at hTime
  obtain ⟨hXTime, h1Time, h2Time, hPairsTime, h7Time, h8Time, h9Time⟩ := hTime
  obtain ⟨hxWhite, hxBlack, hxHiggs⟩ :=
    hX m m' input input' Sd hd u R hρ hT hXTime hFlow hLoss hq hp' hp
      hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  have hy1 := h1 m m' input input' Sd hd u R hρ hT h1Time hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  have hy2 := h2 m m' input input' Sd hd u R hρ hT h2Time hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  obtain ⟨hy3, hy4, hy5, hy6⟩ :=
    hPairs m m' input input' Sd hd u R hρ hT hPairsTime hFlow hLoss hq hp' hp
      hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  have hy7 := h7 m m' input input' Sd hd u R hρ hT h7Time hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  have hy8 := h8 m m' input input' Sd hd u R hρ hT h8Time hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  have hy9 := h9 m m' input input' Sd hd u R hρ hT h9Time hFlow hLoss hq hp' hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu hsize hsize'
  let scale := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let size := (1 + enhancedDataSize S B ϰ T D + enhancedDataSize S B ϰ T D' +
    detBlockSize S B T ϰ Sd hd + R) ^ 3
  let dist := enhancedDataDistance S B ϰ T D D'
  let bound (C : ℝ) := ENNReal.ofReal C * scale * size * dist
  let α := 1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let normY := solNorm (yAct S) B T α η
  let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
  let Γ' := localMap S B T ϰ χ q p ρ m' D' Sd hd u
  let yBlocks (m : ℕ) (D : EnhancedData 𝔤 V) := localYBlocks S B T ϰ χ q p ρ m D Sd hd u
  let θ := thetaOf ϰ
  let σ (m : ℕ) := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
  let cst (m : ℕ) := σ m + cRho ρ (((2 : ℝ) ^ m)⁻¹)
  let K := yKernel q p
  let W (D : EnhancedData 𝔤 V) := localW Sd hd D u
  let Wd := localDetY Sd hd
  let Ws := localDetSmoothY Sd hd u
  let uFun (m : ℕ) (D : EnhancedData 𝔤 V) :=
    fun t x => linSum T (m + 1) D.ansatz.linear t x + blockSum T (W D) t x
  let G1 (D : EnhancedData 𝔤 V) := blockDuhamel K χ (dataRowForcing D)
  let G2 (m : ℕ) (D : EnhancedData 𝔤 V) :=
    blockDuhamel K χ (paraRowOne S B T θ (m + 1) D.ansatz.linear (W D) K χ (cst m)) +
    blockDuhamel K χ (paraRowTwo S B T θ (m + 1) D.ansatz.linear (W D) K χ (cst m)) +
    blockDuhamel K χ (paraRowThree S B T θ (m + 1) D.ansatz.linear (W D) K χ (cst m)) +
    blockDuhamel K χ (paraRowFour S B T θ (m + 1) D.ansatz.linear (W D) K χ)
  let G3 (D : EnhancedData 𝔤 V) := pairDuhamel K χ (fun j : ResonantPairs T θ =>
    highHighPairForcing S B D.ansatz.linear Ws j.1.1 j.1.2)
  let G4 (D : EnhancedData 𝔤 V) := pairDuhamel K χ (fun j : ResonantPairs T θ =>
    totalDerivativePairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
  let G5 (D : EnhancedData 𝔤 V) := pairDuhamel K χ (fun j : LowHighPairs T θ =>
    stochasticLowPairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
  let G6 (D : EnhancedData 𝔤 V) := pairDuhamel K χ (fun j : NonresonantPairs T θ =>
    nonresonantPairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
  let G7 (D : EnhancedData 𝔤 V) := pairDuhamel K χ (fun j : AdmissiblePairs T =>
    remainderPairForcing S B (W D) Wd j.1.1 j.1.2)
  let G8 (m : ℕ) (D : EnhancedData 𝔤 V) :=
    blockDuhamel K χ (powerRowForcing S (σ m) (uFun m D) (blockSum T Wd))
  let G9 (m : ℕ) (D : EnhancedData 𝔤 V) :=
    blockDuhamel K χ (countertermRowForcing S (uFun m D))
  have hRows (k : ℕ) (data : EnhancedData 𝔤 V) :
      yBlocks k data = G1 data + G2 k data + G3 data + G4 data + G5 data + G6 data + G7 data +
        G8 k data + G9 k data := by
    funext j t x
    -- All four B rows of G2 occur in the map in the same order.
    simp only [yBlocks, localYBlocks, G1, G2, G3, G4, G5, G6, G7, G8, G9,
      K, θ, σ, cst, W, Wd, Ws, uFun, Pi.add_apply, add_assoc]
  have hDiff : yBlocks m D - yBlocks m' D' =
      (G1 D - G1 D') + (G2 m D - G2 m' D') + (G3 D - G3 D') + (G4 D - G4 D') +
        (G5 D - G5 D') + (G6 D - G6 D') + (G7 D - G7 D') + (G8 m D - G8 m' D') +
        (G9 m D - G9 m' D') := by
    rw [hRows m D, hRows m' D']
    simp only [add_sub_add_comm]
  change normY (G1 D - G1 D') ≤ bound C1 at hy1
  change normY (G2 m D - G2 m' D') ≤ bound C2 at hy2
  change normY (G3 D - G3 D') ≤ bound CPairs at hy3
  change normY (G4 D - G4 D') ≤ bound CPairs at hy4
  change normY (G5 D - G5 D') ≤ bound CPairs at hy5
  change normY (G6 D - G6 D') ≤ bound CPairs at hy6
  change normY (G7 D - G7 D') ≤ bound C7 at hy7
  change normY (G8 m D - G8 m' D') ≤ bound C8 at hy8
  change normY (G9 m D - G9 m' D') ≤ bound C9 at hy9
  have hAdd {f g : ℕ → ℝ → Torus2 → Y} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : normY f ≤ bound a) (hg : normY g ≤ bound b) : normY (f + g) ≤ bound (a + b) := by
    -- Distributivity applies also when a common factor is zero or infinite.
    rw [show bound (a + b) = bound a + bound b by
      simp only [bound, ENNReal.ofReal_add ha hb, add_mul]]
    exact (solNorm_add_le α η f g).trans (add_le_add hf hg)
  have hy : normY (yBlocks m D - yBlocks m' D') ≤ bound CY := by
    rw [hDiff]
    apply hAdd (by positivity) hC9.le _ hy9
    apply hAdd (by positivity) hC8.le _ hy8
    apply hAdd (by positivity) hC7.le _ hy7
    apply hAdd (by positivity) hCPairs.le _ hy6
    apply hAdd (by positivity) hCPairs.le _ hy5
    apply hAdd (by positivity) hCPairs.le _ hy4
    apply hAdd (by positivity) hCPairs.le _ hy3
    exact hAdd hC1.le hC2.le hy1 hy2
  have hEarly j t x (ht : t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2) :
      (yBlocks m D - yBlocks m' D') j t x = 0 := by
    simp only [Pi.sub_apply, yBlocks,
      localDataDifference_yBlocks_eq_zero S B T ϰ hχ q p ρ _ _ Sd hd u j t x ht, sub_zero]
  have hConn : solNorm (oneFormAct S.bracket) B T α η (Γ.yConn - Γ'.yConn) ≤
      normY (yBlocks m D - yBlocks m' D') :=
    localDataDifference_guardedProjection_sub_le S B T α η _ _ hEarly (oneFormAct S.bracket)
      (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_fst_le S B T α η)
  have hHiggs : solNorm (higgsAct S) B T α η (Γ.yHiggs - Γ'.yHiggs) ≤
      normY (yBlocks m D - yBlocks m' D') :=
    localDataDifference_guardedProjection_sub_le S B T α η _ _ hEarly (higgsAct S)
      (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_snd_le S B T α η)
  have hMono {a b : ℝ} (hab : a ≤ b) : bound a ≤ bound b :=
    mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hab) _) _) _
  have hCXle : bound CX ≤ bound (CX + CY) := hMono (le_add_of_nonneg_right hCY.le)
  have hCYle : bound CY ≤ bound (CX + CY) := hMono (le_add_of_nonneg_left hCX.le)
  change localUnknownsDist S B T ϰ Γ Γ' ≤ bound (CX + CY)
  simp only [localUnknownsDist, max_le_iff]
  exact ⟨⟨⟨⟨hxWhite.trans hCXle, hxBlack.trans hCXle⟩, hxHiggs.trans hCXle⟩,
    hConn.trans (hy.trans hCYle)⟩, hHiggs.trans (hy.trans hCYle)⟩

end YangMillsGlobal.Proofs
