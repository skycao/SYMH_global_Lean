/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Params.Lambda2Of
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.LocalTheory.LocalContraction
public import YangMillsGlobal.LocalTheory.LocalDataDifference
public import YangMillsGlobal.LocalTheory.LocalSelfMap

import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.LocalFixedPoint
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Convergence of the local fixed points

Cutoff fixed points with a common §8.2 deterministic pair are Cauchy on the supported
§8.5 ball. Their four reconstructed components converge in the sequence norms, and
the remainders have uniform sequence and reconstruction bounds, conditional on the
three G7 row bounds. See `Yang-Mills_Global.tex` L9218–9235 and L10575–10652.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (T7, `local:prop-main` L9218–9235 under R-046 (2)–(4)).
For inputs satisfying the data size and Cauchy conditions, the cutoff fixed points
exist, the four printed coordinates converge, and the two remainder estimates hold
uniformly in the cutoff. Conditional on the three G7 row bounds. This helper is
never reported as the source result. -/
theorem localMap_fixedPoints_tendsto_of_remainderRows (S : YMHSetting n 𝔤 V)
    (hG7 : localMapRemainderRowBound S) (hG7c : localMapRemainderRowContraction S)
    (hG7d : localMapRemainderRowDataDifference S) :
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
                    ENNReal.ofReal K * ENNReal.ofReal (T ^ (-(1 / γ₀) - lambda2Of ϰ)) := by
  filter_upwards [localFixedPoint_deterministic_witness S,
    localMap_selfMap_le_of_remainderRow S hG7, localMap_contraction_le_of_remainderRow S hG7c,
    localMap_dataDifference_le_of_remainderRow S hG7d] with C₀ hWitness hSelf hContr hDiff
  filter_upwards [hWitness, self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)]
    with γ₀ hWitness hγ₀
  have hγ : 0 < γ₀ := by have : 2 < γ₀ := hγ₀; linarith
  have hg : 0 < γ₀⁻¹ := inv_pos.mpr hγ
  have hg' : γ₀⁻¹ < 1 / 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hγ₀
  filter_upwards [hWitness, hSelf, hContr, hDiff, localFixedPoint_eventually_small hg hg',
    solNorm_reconstruction_le_of_mem_localBall (n := n) (𝔤 := 𝔤) (V := V)]
    with ϰ hWitness hSelf hContr hDiff hSmall hRec
  obtain ⟨hϰ, hϰ', hϰg, hgap⟩ := hSmall
  intro χ hχ
  obtain ⟨Tw, hTw, K, hK, hWitness⟩ := hWitness χ hχ
  obtain ⟨Ts, hTs, _, Cs, hCs, hSelf⟩ := hSelf χ hχ
  obtain ⟨Tc, hTc, _, Cc, hCc, hContr⟩ := hContr χ hχ
  obtain ⟨Td, hTd, _, Cd, _, hDiff⟩ := hDiff χ hχ
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hLambda : lambdaOf ϰ < 1 := pow_lt_one₀ hϰ.le (by linarith) (by decide)
  have hregLambda : reg1Of ϰ ≤ lambdaOf ϰ := pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  have hκreg : 2 * kappaOf ϰ ≤ reg1Of ϰ := by
    have hr : reg1Of ϰ ≤ ϰ := pow_le_of_le_one hϰ.le hϰ₁ (by decide)
    change 2 * ϰ ^ 64 ≤ ϰ ^ 32
    rw [show ϰ ^ (64 : ℕ) = (ϰ ^ (32 : ℕ)) ^ (2 : ℕ) by rw [← pow_mul]]
    change 2 * (reg1Of ϰ) ^ 2 ≤ reg1Of ϰ
    rw [pow_two, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hϰ.le _) (by linarith)
  obtain ⟨Cr, hCr, hRec⟩ := hRec (1 / 16) (by norm_num)
  obtain ⟨Lconn, hLconn⟩ :=
    iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := OneFormVal 𝔤) hLambda
  obtain ⟨Lhiggs, hLhiggs⟩ := iSup_enorm_tsum_le_rpow_mul_solNorm (𝔤 := 𝔤) (E := V) hLambda
  let L := max 1 (max Lconn Lhiggs)
  have hL₁ : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let P := 3 + 2 * Cr
  have hP : 0 < P := by dsimp [P]; positivity
  have hl : lambda1Of ϰ ≤ ϰ / 64 := by
    simpa only [lambda1Of, pow_two, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left hϰ'.le hϰ.le
  have hd : deltaLossOf ϰ ≤ lambda1Of ϰ := pow_le_pow_of_le_one hϰ.le hϰ₁ (by decide)
  obtain ⟨τ, hτ, hClose⟩ := localFixedPoint_exponent_closure hϰ hϰg hgap
    (by linarith) (by linarith) (K := 28 * K) (by positivity) hCs hCc
  let T₀ := min Tw (min Ts (min Tc (min Td τ)))
  refine ⟨T₀, ⟨lt_min hTw.1 (lt_min hTs (lt_min hTc (lt_min hTd hτ))),
    (min_le_left _ _).trans hTw.2⟩, L * P, mul_pos hL hP, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ q p' p ρ input hρ hT hTT₀ hB hLoss hq hp' hp hSplit
    hLc hLh hQc hQh hQm κ A Rr D hData hSize hCauchy
  have ⟨hTTw, hTTs, hTTc, hTTd, hTTτ⟩ :
      T ≤ Tw ∧ T ≤ Ts ∧ T ≤ Tc ∧ T ≤ Td ∧ T ≤ τ := by
    simpa only [T₀, le_min_iff] using hTT₀
  have hT₁₂₈ := hTTw.trans hTw.2
  have hT₁ : T ≤ 1 := hT₁₂₈.trans (by norm_num)
  let ξ := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  have hΞ (m : ℕ) : enhancedDataSize S B ϰ T (D m) ≤ ξ := (le_iSup _ m).trans hSize
  obtain ⟨C, H, hSol, hNS, hNh, hProp, hDet⟩ :=
    hWitness hT hTTw hB hLoss hq hp hSplit hData
  refine ⟨C, H, hSol, hNS, hNh, hProp, ?_⟩
  intro v hv Sd hd Rad
  let Γ (m : ℕ) := localMap S B T ϰ χ q p ρ m (D m) Sd hd
  have hSd : VanishesEarly T (1 / 16) Sd :=
    deterministicConnBlocks_vanishesEarly S B q hχ C H T
  have hHd : VanishesEarly T (1 / 16) hd :=
    deterministicHiggsBlocks_vanishesEarly S B p hχ C H v T
  have hdata_add : A + Rr ≤ 2 * ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    rw [two_mul]
    exact add_le_add ((le_max_left _ _).trans hData) ((le_max_right _ _).trans hData)
  have hHsize : detBlockSize S B T ϰ Sd hd ≤
      ENNReal.ofReal (28 * K) * ENNReal.ofReal (T ^ (-γ₀⁻¹ - 3 * deltaLossOf ϰ)) := by
    calc
      _ ≤ ENNReal.ofReal (14 * K) * ENNReal.ofReal (T ^ (-3 * deltaLossOf ϰ)) *
          (2 * ENNReal.ofReal (T ^ (-γ₀⁻¹))) := (hDet v hv).trans (by gcongr)
      _ = _ := by
        rw [sub_eq_add_neg, localFixedPoint_timePower_add hT,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 14),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 28)]
        simp only [ENNReal.ofReal_ofNat, neg_mul]
        ring
  have hRad : Rad = ENNReal.ofReal (T ^ (-γ₀⁻¹ - ϰ)) := by
    simp only [Rad, one_div, lambda2Of]
  have hΞ₂ (m : ℕ) : enhancedDataSize S B ϰ T (D m) ^ 2 ≤ Rad := by
    calc
      _ ≤ ξ ^ 2 := pow_le_pow_left' (hΞ m) _
      _ = ENNReal.ofReal (T ^ (-lambda1Of ϰ + -lambda1Of ϰ)) := by
        rw [localFixedPoint_timePower_add hT, pow_two]
      _ ≤ Rad := by
        rw [hRad]
        exact localFixedPoint_timePower_le hT hT₁ (by linarith)
  have hParts (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ localBall S B T ϰ Rad (1 / 16)) :
      remainderNorm S B T ϰ (D m) u ≤ 8 * Rad ∧ smoothNorm S B T ϰ u ≤ 2 * Rad := by
    obtain ⟨hr, hy⟩ := localFixedPoint_remainder_smooth_le S B hT₁ hϰ hϰ' (D m) u
    exact ⟨hr.trans ((add_le_add (mul_le_mul_right (hΞ₂ m) 3) (mul_le_mul_right hu.1 5)).trans_eq
      (by ring)), hy.trans (mul_le_mul_right hu.1 2)⟩
  have hRat : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, one_div, ENNReal.coe_inv_two]
  let ball := localBall S B T ϰ Rad (1 / 16)
  have hContraction (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ ball)
      (w : LocalUnknowns 𝔤 V) (hw : w ∈ ball) :
      localUnknownsDist S B T ϰ (Γ m u) (Γ m w) ≤ (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) *
        localUnknownsDist S B T ϰ u w := by
    have ⟨hr, hy⟩ := hParts m u hu
    have ⟨hr', _⟩ := hParts m w hw
    rw [hRad] at hr hr' hy
    have hLipschitz := hContr m (input m) Sd hd u w Rad ENNReal.ofReal_ne_top
      hρ hT hTTc hB hLoss hq hp' hp (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hSd hHd hu hw
    have hFactor := (hClose T hT hTTτ _ _ _ _ _ (hΞ m) hHsize hr hr' hy).2
    rw [hRat] at hFactor
    exact hLipschitz.trans (mul_le_mul_left hFactor _)
  have hSelfMap (m : ℕ) (u : LocalUnknowns 𝔤 V) (hu : u ∈ ball) : Γ m u ∈ ball := by
    have hSupported := localMap_isLocalBlockSupported S B T ϰ χ q p ρ m (D m) Sd hd u
    refine ⟨?_, hSupported⟩
    have ⟨hr, hy⟩ := hParts m u hu
    rw [hRad] at hr hy
    have hMap := hSelf m (input m) Sd hd u hρ hT hTTs hB hLoss hq hp' hp
      (hLc m) (hLh m) (hQc m) (hQh m) (hQm m) hSd hHd
      hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2
    change localUnknownsDist S B T ϰ (Γ m u) LocalUnknowns.zero ≤ Rad
    rw [hRad]
    exact hMap.trans (hClose T hT hTTτ _ _ _ _ _ (hΞ m) hHsize hr hr hy).1
  let rad : ℝ≥0 := Real.toNNReal (T ^ (-(1 / γ₀) - lambda2Of ϰ))
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hFixed (m : ℕ) : ∃ u ∈ ball, Γ m u = u := by
    obtain ⟨u, hu, hfix, _⟩ := existsUnique_fixedPoint_localBall S
      (B := B) (R := rad) (c := 1 / 16) (by norm_num) hB.2.1.exists_bound
      (Γ m) (hSelfMap m) hhalf (hContraction m)
    exact ⟨u, hu, hfix⟩
  choose u hu hfix using hFixed
  let det := detBlockSize S B T ϰ Sd hd
  let M := ENNReal.ofReal Cd * ξ * (1 + ξ + ξ + det + Rad) ^ 3
  have hM : M ≠ ⊤ := by
    have hdet : det ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hHsize
    have hξ : ξ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrad : Rad ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hξ)
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hξ⟩, hξ⟩, hdet⟩, hrad⟩))
  let defect (mm : ℕ × ℕ) := M * enhancedDataDistance S B ϰ T (D mm.1) (D mm.2)
  have hDefect (mm : ℕ × ℕ) (w : LocalUnknowns 𝔤 V) (hw : w ∈ ball) :
      localUnknownsDist S B T ϰ (Γ mm.1 w) (Γ mm.2 w) ≤ defect mm := by
    refine (hDiff mm.1 mm.2 (input mm.1) (input mm.2) Sd hd w Rad
      hρ hT hTTd hB hLoss hq hp' hp (hLc mm.1) (hLh mm.1) (hQc mm.1) (hQh mm.1) (hQm mm.1)
      (hLc mm.2) (hLh mm.2) (hQc mm.2) (hQh mm.2) (hQm mm.2) hSd hHd hw (hΞ mm.1)
      (hΞ mm.2)).trans ?_
    dsimp only [defect, M]
    gcongr <;> exact hΞ _
  have hDefectLim : Tendsto defect (atTop ×ˢ atTop) (𝓝 0) := by
    rw [prod_atTop_atTop_eq]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := M) hCauchy (Or.inr hM)
  have hCauchy' := tendsto_localUnknownsDist_fixedPoints_of_uniform_defect S Γ u hu hfix
    hhalf hContraction defect hDefect hDefectLim
  obtain ⟨uLim, _, hLim⟩ := exists_tendsto_of_cauchy_localBall S (R := rad)
    hB.2.1.exists_bound u hu hCauchy'
  have hComponents (m : ℕ) :
      let A := oneFormAct S.bracket
      let H := higgsAct S
      let a := 1 - reg1Of ϰ
      let d := localUnknownsDist S B T ϰ (u m) uLim
      solNorm A B T a 0 ((u m).xWhite - uLim.xWhite) ≤ d ∧
      solNorm A B T a 0 ((u m).xBlack - uLim.xBlack) ≤ d ∧
      solNorm H B T a 0 ((u m).xHiggs - uLim.xHiggs) ≤ d ∧
      solNorm A B T (1 + reg2Of ϰ) (-lambdaOf ϰ) ((u m).yConn - uLim.yConn) ≤ d ∧
      solNorm H B T (1 + reg2Of ϰ) (-lambdaOf ϰ) ((u m).yHiggs - uLim.yHiggs) ≤ d := by
    simpa only [localUnknownsDist, max_le_iff, and_assoc] using
      (le_rfl : localUnknownsDist S B T ϰ (u m) uLim ≤ localUnknownsDist S B T ϰ (u m) uLim)
  have hZero {f g : ℕ → ℝ≥0∞} (hfg : ∀ m, f m ≤ g m) (hg : Tendsto g atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) hfg
  refine ⟨u, uLim, fun m => ⟨hu m, hfix m⟩, ?_, hZero (fun m => (hComponents m).2.2.1) hLim,
    hZero (fun m => (hComponents m).2.2.2.1) hLim,
    hZero (fun m => (hComponents m).2.2.2.2) hLim, ?_⟩
  · have hlim₂ := hLim.add hLim
    rw [add_zero] at hlim₂
    apply hZero _ hlim₂
    intro m
    rw [add_sub_add_comm]
    exact (solNorm_add_le _ _ _ _).trans (add_le_add (hComponents m).1 (hComponents m).2.1)
  · intro m
    let Ac := oneFormAct S.bracket
    let Ah := higgsAct S
    let a := 1 - lambdaOf ϰ
    let Rconn := (D m).ansatz.quadraticConn + (D m).ansatz.quadraticHiggsCurrent +
      (u m).xWhite + (u m).xBlack + (u m).yConn
    let Rhiggs := (D m).ansatz.quadraticMixed + (u m).xHiggs + (u m).yHiggs
    let Nc := solNorm Ac B T a 0 Rconn
    let Nh := solNorm Ah B T a 0 Rhiggs
    have hα : a ≤ 1 - 2 * kappaOf ϰ := sub_le_sub_left (hκreg.trans hregLambda) 1
    obtain ⟨hq₁, hq₂, hq₃⟩ := localFixedPoint_quadratic_le S B T ϰ (D m)
    have hq₁' := (localFixedPoint_solNorm_le Ac B hT₁ hα le_rfl _).trans (hq₁.trans (hΞ₂ m))
    have hq₂' := (localFixedPoint_solNorm_le Ac B hT₁ hα le_rfl _).trans (hq₂.trans (hΞ₂ m))
    have hq₃' := (localFixedPoint_solNorm_le Ah B hT₁ hα le_rfl _).trans (hq₃.trans (hΞ₂ m))
    obtain ⟨hRecConn, hRecHiggs⟩ := hRec S B T Rad (u m) hT hT₁₂₈ (hu m)
    have hNc : Nc ≤ Rad + Rad + ENNReal.ofReal Cr * Rad := by
      dsimp only [Nc, Rconn]
      rw [add_assoc (_ + _) ((u m).xWhite) ((u m).xBlack), add_assoc (_ + _) _ ((u m).yConn)]
      exact (solNorm_add_le a 0 _ _).trans
        (add_le_add ((solNorm_add_le a 0 _ _).trans (add_le_add hq₁' hq₂')) hRecConn)
    have hNh : Nh ≤ Rad + ENNReal.ofReal Cr * Rad := by
      dsimp only [Nh, Rhiggs]
      rw [add_assoc]
      exact (solNorm_add_le a 0 _ _).trans (add_le_add hq₃' hRecHiggs)
    have hNorm : Nc + Nh ≤ ENNReal.ofReal P * Rad := by
      refine (add_le_add hNc hNh).trans_eq ?_
      dsimp only [P]
      rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_ofNat]
      ring
    constructor
    · let weight := ENNReal.ofReal (T ^ (a / 2))
      have hL₁' : Lconn ≤ L := (le_max_left _ _).trans (le_max_right _ _)
      have hL₂' : Lhiggs ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      change (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Rconn j t x‖ₑ) +
        (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
          ‖∑' j : {j : ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ j}, Rhiggs j t x‖ₑ) ≤ _
      calc
        _ ≤ ENNReal.ofReal Lconn * weight * Nc + ENNReal.ofReal Lhiggs * weight * Nh :=
          add_le_add (hLconn Ac B T Rconn hT hT₁₂₈) (hLhiggs Ah B T Rhiggs hT hT₁₂₈)
        _ ≤ ENNReal.ofReal L * weight * (Nc + Nh) := by
          rw [mul_add]
          gcongr
        _ ≤ ENNReal.ofReal L * weight * (ENNReal.ofReal P * Rad) := mul_le_mul_right hNorm _
        _ = _ := by
          rw [ENNReal.ofReal_mul hL.le]
          have hWeight : weight * Rad =
              ENNReal.ofReal (T ^ ((1 - lambdaOf ϰ) / 2 - 1 / γ₀ - lambda2Of ϰ)) := by
            dsimp only [weight, Rad, a]
            rw [← localFixedPoint_timePower_add hT]
            congr 2
            ring
          rw [← hWeight]
          ac_rfl
    · exact hNorm.trans (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hP.le hL₁)) Rad)

end YangMillsGlobal.Proofs
