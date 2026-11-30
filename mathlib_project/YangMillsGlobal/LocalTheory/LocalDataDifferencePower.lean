/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalDataDifferenceRowsTwo
import YangMillsGlobal.LocalTheory.LocalSelfMapPower
import YangMillsGlobal.LocalTheory.NonlinearPower
import YangMillsGlobal.LocalTheory.NonlinearPowerRemainder
import YangMillsGlobal.LocalTheory.NonlinearPowerStochastic
import YangMillsGlobal.LocalTheory.ParacontrolledStructure
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Two-packet power row of the local fixed-point map

The Wick and remainder power terms of `Yang-Mills_Global.tex`, L8155–8158,
L8186–8188 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Y₃" => Y₂ ⊗[ℝ] Y
local notation "Blocks" => ℕ → ℝ → Torus2 → Y
local notation "Field" => ℝ → Torus2 → Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem dataPower_solNorm_pair_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (v : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (w : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (v j t x) + yInr (w j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η v + solNorm (higgsAct S) B T α η w := by
  refine (solNorm_le_iff _ _ _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η ((2 : ℝ) ^ j)
    (fun t x => yInl (v j t x)) (fun t x => yInr (w j t x))).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η v).1 le_rfl j hj)
    ((solNorm_le_iff α η w).1 le_rfl j hj)

omit [FiniteDimensional ℝ 𝔤] in
private theorem dataPower_norm_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α α' η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η')
    (z : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η z ≤ solNorm act B T α' η' z := by
  refine (solNorm_le_iff α η z).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ hη hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ hα (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' z).1 le_rfl j hj

private theorem dataPower_square_le {v a : ℝ≥0∞} (h : v ^ (1 / 2 : ℝ) ≤ a) : v ≤ a ^ 2 := by
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

private theorem dataPower_root_bound {v a b dist : ℝ≥0∞}
    (hv : v ≤ a ^ 2 + b ^ 2) (hd : v ^ (1 / 2 : ℝ) ≤ dist) : v ≤ (a + b) * dist := by
  have hsum : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    simp only [pow_two, add_mul, mul_add]
    exact add_le_add (le_self_add) (le_add_self)
  have hroot := ENNReal.rpow_le_rpow (hv.trans hsum) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hroot
  calc
    v = v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) := by
      rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    _ ≤ (a + b) * dist := mul_le_mul' hroot hd

private theorem dataPower_quadratic_roots (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticConn ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (oneFormAct S.bracket) B T α 0 D.ansatz.quadraticHiggsCurrent ^ (1 / 2 : ℝ) ≤ ξ ∧
    solNorm (higgsAct S) B T α 0 D.ansatz.quadraticMixed ^ (1 / 2 : ℝ) ≤ ξ := by
  dsimp only [enhancedDataSize]
  exact ⟨le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (le_self_add.trans le_self_add))))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
      (le_self_add.trans le_self_add)))),
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))⟩


omit [FiniteDimensional ℝ 𝔤] in
private theorem dataPower_solNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) (f g : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (f - g) ≤ solNorm act B T α η f + solNorm act B T α η g := by
  refine (solNorm_le_iff α η (f - g)).2 fun j hj => ?_
  exact (solBlockNorm_sub_le α η (d j) (f j) (g j)).trans
    (add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj))


private noncomputable def dataPower_dataSub (D D' : EnhancedData 𝔤 V) : EnhancedData 𝔤 V :=
  { ansatz :=
      { linearConn := D.ansatz.linearConn - D'.ansatz.linearConn
        linearHiggs := D.ansatz.linearHiggs - D'.ansatz.linearHiggs
        quadraticConn := D.ansatz.quadraticConn - D'.ansatz.quadraticConn
        quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent
        quadraticMixed := D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed }
    derivative :=
      { connBracket := D.derivative.connBracket - D'.derivative.connBracket
        higgsCurrentBracket :=
          D.derivative.higgsCurrentBracket - D'.derivative.higgsCurrentBracket
        mixedCurrent := D.derivative.mixedCurrent - D'.derivative.mixedCurrent
        connHiggs := D.derivative.connHiggs - D'.derivative.connHiggs
        higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - D'.derivative.higgsCurrentHiggs
        divConnMixed := D.derivative.divConnMixed - D'.derivative.divConnMixed }
    paracontrolled := D.paracontrolled - D'.paracontrolled
    powerTwo := D.powerTwo - D'.powerTwo
    powerThree := D.powerThree - D'.powerThree }

private theorem dataPower_entryDiff_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D D' : EnhancedData 𝔤 V) :
    let α := 1 - 2 * kappaOf ϰ
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    let A := oneFormAct S.bracket
    let H := higgsAct S
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) (D.ansatz.linear - D'.ansatz.linear) ≤ dist ∧
    solNorm A B T α 0 (D.ansatz.quadraticConn - D'.ansatz.quadraticConn) ≤ (ξ + ξ') * dist ∧
    solNorm A B T α 0 (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent) ≤
      (ξ + ξ') * dist ∧
    solNorm H B T α 0 (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) ≤ (ξ + ξ') * dist := by
  intro α ξ ξ' dist A H
  let Δ := dataPower_dataSub D D'
  obtain ⟨hc, hh, hm⟩ := dataPower_quadratic_roots S B ϰ T D
  obtain ⟨hc', hh', hm'⟩ := dataPower_quadratic_roots S B ϰ T D'
  obtain ⟨hcd, hhd, hmd⟩ := dataPower_quadratic_roots S B ϰ T Δ
  have hlin : Δ.ansatz.linear = D.ansatz.linear - D'.ansatz.linear := by
    funext j t x
    simp only [Δ, dataPower_dataSub, EnhancedAnsatz.linear, Pi.sub_apply, map_sub, sub_add_sub_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlin]
    exact (enhancedDataSize_linear_and_para_le S B ϰ T Δ 0 0).1
  · exact dataPower_root_bound ((dataPower_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (dataPower_square_le hc) (dataPower_square_le hc'))) hcd
  · exact dataPower_root_bound ((dataPower_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (dataPower_square_le hh) (dataPower_square_le hh'))) hhd
  · exact dataPower_root_bound ((dataPower_solNorm_sub_le H B T α 0 _ _).trans
      (add_le_add (dataPower_square_le hm) (dataPower_square_le hm'))) hmd

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataPower_remSub_eq (D D' : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    localRemY D u - localRemY D' u =
      localDetY
        ((D.ansatz.quadraticConn - D'.ansatz.quadraticConn) +
          (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent))
        (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) := by
  funext j t x
  simp only [localRemY, localDetY, Pi.add_apply, Pi.sub_apply, map_sub, map_add]
  abel

private theorem dataPower_quadratic_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    let β := 1 - reg1Of ϰ
    let η := -lambdaOf ϰ
    let α := 1 - 2 * kappaOf ϰ
    (∀ (f : ℕ → ℝ → Torus2 → OneFormVal 𝔤),
      solNorm (oneFormAct S.bracket) B T β η f ≤ solNorm (oneFormAct S.bracket) B T α 0 f) ∧
    (∀ (f : ℕ → ℝ → Torus2 → V),
      solNorm (higgsAct S) B T β η f ≤ solNorm (higgsAct S) B T α 0 f) := by
  intro β η α
  have hone : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hpow : ϰ ^ (32 : ℕ) ≤ 1 / 2 := by
    rw [show (32 : ℕ) = 31 + 1 by decide, pow_succ]
    exact (mul_le_of_le_one_left hϰ.1.le (pow_le_one₀ hϰ.1.le hone)).trans hϰ.2.le
  have hα : β ≤ α := by
    dsimp [β, α, reg1Of, kappaOf]
    rw [show (64 : ℕ) = 32 + 32 by decide, pow_add]
    nlinarith [mul_nonneg (pow_nonneg hϰ.1.le 32) (sub_nonneg.mpr hpow)]
  have hη : η ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  exact ⟨dataPower_norm_shift _ B hT hα hη, dataPower_norm_shift _ B hT hα hη⟩

private theorem dataPower_remNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞} (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
    let ξ := enhancedDataSize S B ϰ T D
    Z (localRemY D u) ≤ 3 * ξ ^ 2 + 5 * R := by
  intro Z ξ
  obtain ⟨hc, hh, hm⟩ := dataPower_quadratic_roots S B ϰ T D
  obtain ⟨hshiftA, hshiftH⟩ := dataPower_quadratic_le S B hT hϰ
  have hη : -lambdaOf ϰ ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  have hα : 1 - reg1Of ϰ ≤ 1 + reg2Of ϰ := by linarith
  have hb := hu.1
  simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff, and_assoc] at hb
  obtain ⟨hw, hb, hx, hy, hz⟩ := hb
  have hw' := (dataPower_norm_shift _ B hT le_rfl hη _).trans hw
  have hb' := (dataPower_norm_shift _ B hT le_rfl hη _).trans hb
  have hx' := (dataPower_norm_shift _ B hT le_rfl hη _).trans hx
  have hy' := (dataPower_norm_shift _ B hT hα le_rfl _).trans hy
  have hz' := (dataPower_norm_shift _ B hT hα le_rfl _).trans hz
  refine (dataPower_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine le_trans ?_ (show (ξ ^ 2 + ξ ^ 2 + R + R + R) + (ξ ^ 2 + R + R) ≤ _ from ?_)
  · apply add_le_add
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hy')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hb')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hw')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftA _).trans (dataPower_square_le hc))
          ((hshiftA _).trans (dataPower_square_le hh)))
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hz')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftH _).trans (dataPower_square_le hm)) hx')
  · apply le_of_eq
    ring

private theorem dataPower_remSubNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D D' : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) :
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u - localRemY D' u) ≤
      3 * ((ξ + ξ') * dist) := by
  intro ξ ξ' dist
  obtain ⟨_, hc, hh, hm⟩ := dataPower_entryDiff_le S B ϰ T D D'
  obtain ⟨hshiftA, hshiftH⟩ := dataPower_quadratic_le S B hT hϰ
  rw [dataPower_remSub_eq]
  refine (dataPower_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine (add_le_add ((solNorm_add_le _ _ _ _).trans
    (add_le_add ((hshiftA _).trans hc) ((hshiftA _).trans hh))) ((hshiftH _).trans hm)).trans_eq ?_
  simp only [ξ, ξ', dist, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, one_mul]

private theorem dataPower_time {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    1 ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) ∧
      ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) ≤ 1 := by
  have hlam : 0 ≤ lambda1Of ϰ := sq_nonneg _
  have hlam' : lambda1Of ϰ ≤ 1 := pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num))
  rw [← ENNReal.ofReal_one]
  constructor
  · exact ENNReal.ofReal_le_ofReal ((Real.rpow_zero T).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (neg_nonpos.mpr hlam)))
  · exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_ge hT hT₁
      (show 0 ≤ (1 - lambda1Of ϰ) / 2 by linarith)).trans_eq (Real.rpow_zero T))

private theorem dataPower_finite {C b ξ ξ' h R dist : ℝ≥0∞} (hC : C ≠ 0) (hb : 1 ≤ b)
    (hd : dist ≠ 0) (hfin : C * b * (1 + ξ + ξ' + h + R) ^ 3 * dist ≠ ⊤) :
    h ≠ ⊤ ∧ R ≠ ⊤ ∧ dist ≠ ⊤ := by
  let M := 1 + ξ + ξ' + h + R
  have hM : 1 ≤ M :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hcb : C * b ≠ 0 := mul_ne_zero hC (ne_of_gt (zero_lt_one.trans_le hb))
  have hcM : C * b * M ^ 3 ≠ 0 :=
    mul_ne_zero hcb (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans_le hM)))
  constructor
  · intro he
    exact hfin (by simp [he, ENNReal.mul_top hcb, ENNReal.top_mul hd])
  · constructor
    · intro he
      exact hfin (by simp [he, ENNReal.mul_top hcb, ENNReal.top_mul hd])
    · intro he
      exact hfin (he ▸ ENNReal.mul_top hcM)





private theorem dataPower_dyadic_sub (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    {j : ℕ} (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) (x : Torus2)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (γ η : ℝ) (F F' : ℝ → Torus2 → Y)
    (hF : nlNorm (yAct S) B K χ T γ η F ≠ ⊤)
    (hF' : nlNorm (yAct S) B K χ T γ η F' ≠ ⊤) :
    dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x - dyadicDuhamel K χ ((2 : ℝ) ^ j) F' t x =
      dyadicDuhamel K χ ((2 : ℝ) ^ j) (F - F') t x := by
  have h₁ := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hF ((nlNorm_le_iff K χ γ η F).1 le_rfl j hj)) t ht x
  have h₂ := integrableOn_of_nlBlockNorm_ne_top
    (ne_top_of_le_ne_top hF' ((nlNorm_le_iff K χ γ η F').1 le_rfl j hj)) t ht x
  simp only [dyadicDuhamel, Pi.sub_apply, map_sub, integral_sub h₁ h₂]

private theorem dataPower_block_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F F' Δ : ℝ → Torus2 → Y) (bound : ℝ≥0∞) :
    let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
    N F ≠ ⊤ → N F' ≠ ⊤ → N Δ ≤ bound →
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x, F t x - F' t x = Δ t x) →
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (blockDuhamel K χ F - blockDuhamel K χ F') ≤ bound := by
  intro N hF hF' hΔ he
  let γ := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  let α := 1 + reg2Of ϰ
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have heq t (ht : t ∈ Ioc (0 : ℝ) T) :
      (blockDuhamel K χ F - blockDuhamel K χ F') j t = blockDuhamel K χ Δ j t := by
    funext x
    change dyadicDuhamel K χ _ F t x - dyadicDuhamel K χ _ F' t x = dyadicDuhamel K χ _ Δ t x
    rw [dataPower_dyadic_sub S B ht hj x K χ γ η F F' hF hF']
    apply dyadicDuhamel_congr_Ioo
    intro s hs
    funext y
    exact he s ⟨hs.1, hs.2.le.trans ht.2⟩ y
  rw [solBlockNorm_congr_Ioc α η _ heq]
  refine le_trans ?_ ((nlNorm_le_iff K χ γ η Δ).1 hΔ j hj)
  by_cases H : nlBlockNorm (yAct S) B K χ T γ η ((2 : ℝ) ^ j) Δ = ⊤
  · exact H ▸ le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ γ η _ (integrableOn_of_nlBlockNorm_ne_top H)]
    rw [show γ + 2 = α by dsimp [γ, α]; ring]
    rfl

private theorem dataPower_cap (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {k : ℕ} (hk : m + 1 < k) :
    (makeEnhancedData S B ϰ T K χ ρ m input).ansatz.linear k = 0 := by
  funext t x
  simp [makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge]

omit [FiniteDimensional ℝ 𝔤] in
private theorem dataPower_solNorm_le_of_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ)
    (L L' : ℕ → ℝ → Torus2 → E)
    (h : ∀ j, lowDyadicScale T ≤ d j → EqOn (L j) (L' j) (Ioc 0 T)) (bound : ℝ≥0∞) :
    solNorm act B T α η (L - L') ≤ bound := by
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have he : EqOn ((L - L') j) (0 : ℝ → Torus2 → E) (Ioc 0 T) :=
    fun t ht => sub_eq_zero.mpr (h j hj ht)
  rw [solBlockNorm_congr_Ioc α η _ he, solBlockNorm_zero]
  exact zero_le

omit [FiniteDimensional ℝ 𝔤] in
private theorem dataPower_solNorm_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) :
    solNorm act B T α η (0 : ℕ → ℝ → Torus2 → E) = 0 :=
  le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
    (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le

private theorem dataPower_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  refine (dataPower_solNorm_pair_le S B T _ _ Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  simp

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataPower_linSum_promote {T : ℝ} {J J' : ℕ} (hJJ : J ≤ J')
    (g : ℕ → ℝ → Torus2 → Y) (hg : ∀ k, J < k → g k = 0) :
    linSum T J g = linSum T J' g := by
  funext t x
  unfold linSum
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)
  · simp only [cappedScales, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1.trans_le (Nat.succ_le_succ hJJ), hk.2⟩
  · have hlt : J < k := by
      have hadm := (Finset.mem_filter.mp hk).2
      by_contra! hle
      exact hnk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hadm⟩)
    simp [hg k hlt]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataPower_linSum_sub (T : ℝ) (J : ℕ) (g g' : ℕ → ℝ → Torus2 → Y) :
    linSum T J g - linSum T J g' = linSum T J (g - g') := by
  funext t x
  simp [linSum, Finset.sum_sub_distrib]

private theorem dataPower_remEarly (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞}
    (hc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hm : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    VanishesEarly T (1 / 16) (localRemY (makeEnhancedData S B ϰ T K χ ρ m input) u) := by
  obtain ⟨_, hw, hb, hx, hy, hz⟩ := hu
  intro j hj t ht he
  have hout : ¬ lowDyadicScale T ≤ d j ∨
      t ≤ (1 / 16) / (d j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
  funext x
  simp [localRemY, makeEnhancedData, hc j hj t ht he, hh j hj t ht he, hm j hj t ht he,
    hw j t hout, hb j t hout, hx j t hout, hy j t hout, hz j t hout]

private noncomputable def dataPower_stochSize (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) : ℝ≥0∞ :=
  let κ := kappaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  modSolNorm (yAct S) B ϰ T (-κ) D.ansatz.linear +
    timeRegLrENorm T (-κ) r D.powerTwo ^ (1 / 2 : ℝ) +
    timeRegLrENorm T (-3 * κ / 2) r D.powerThree ^ (1 / 3 : ℝ)

private theorem dataPower_stochSize_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    dataPower_stochSize S B T ϰ D ≤ enhancedDataSize S B ϰ T D := by
  unfold dataPower_stochSize enhancedDataSize
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  repeat' (first | exact le_rfl | apply le_add_right)

private theorem dataPower_wickRootsDiff (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D D' : EnhancedData 𝔤 V) :
    let κ := kappaOf ϰ
    let r := ENNReal.ofReal (rOf ϰ)
    let dist := enhancedDataDistance S B ϰ T D D'
    timeRegLrENorm T (-κ) r (D.powerTwo - D'.powerTwo) ^ (1 / 2 : ℝ) ≤ dist ∧
    timeRegLrENorm T (-3 * κ / 2) r (D.powerThree - D'.powerThree) ^ (1 / 3 : ℝ) ≤ dist := by
  intro κ r dist
  unfold dist enhancedDataDistance enhancedDataSize
  exact ⟨le_add_self.trans le_self_add, le_add_self⟩

private theorem dataPower_time_half_mul {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal (T ^ (1 / 2 : ℝ)) ≤ 1 ∧
    ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) ≤ 1 := by
  have hsq : lambda1Of ϰ ≤ 1 / 2 := by
    change ϰ ^ 2 ≤ _
    nlinarith [mul_nonneg hϰ.1.le (sub_nonneg.mpr hϰ.2.le)]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
    ← ENNReal.ofReal_one]
  exact ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT₁ (by norm_num)),
    ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT₁ (by linarith))⟩

private theorem dataPower_polynomial {P b ξ ξ' h R dist : ℝ≥0∞} (hP : P ≤ 1)
    (hPb : P * b ≤ 1) (hξ : ξ ≤ b) (hξ' : ξ' ≤ b) :
    let M := 1 + ξ + ξ' + h + R
    1 ≤ M ∧ ξ + ξ' ≤ M ∧
      h + P * (3 * ξ ^ 2 + 5 * R) ≤ 9 * M ∧
      h + P * (3 * ξ' ^ 2 + 5 * R) ≤ 9 * M ∧
      P * (3 * ((ξ + ξ') * dist)) ≤ 6 * dist := by
  intro M
  have hM : 1 ≤ M :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hx : ξ + ξ' ≤ M := by
    dsimp only [M]
    rw [add_assoc 1 ξ ξ']
    exact (le_add_right (show ξ + ξ' ≤ 1 + (ξ + ξ') from le_add_self) :
      ξ + ξ' ≤ 1 + (ξ + ξ') + h).trans le_self_add
  have hh : h ≤ M := le_add_self.trans le_self_add
  have hr : R ≤ M := le_add_self
  have hin {x : ℝ≥0∞} (hx : x ≤ b) : P * x ≤ 1 := (mul_le_mul' le_rfl hx).trans hPb
  have hW {x : ℝ≥0∞} (hx : x ≤ M) (hxb : x ≤ b) :
      h + P * (3 * x ^ 2 + 5 * R) ≤ 9 * M := by
    calc
      _ = h + (3 * ((P * x) * x) + 5 * (P * R)) := by ring
      _ ≤ M + (3 * (1 * M) + 5 * (1 * M)) :=
        add_le_add hh (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (hin hxb) hx))
          (mul_le_mul' le_rfl (mul_le_mul' hP hr)))
      _ = 9 * M := by ring
  refine ⟨hM, hx, hW (le_self_add.trans hx) hξ, hW (le_add_self.trans hx) hξ', ?_⟩
  calc
    _ = 3 * ((P * ξ + P * ξ') * dist) := by ring
    _ ≤ 3 * ((1 + 1) * dist) :=
      mul_le_mul' le_rfl (mul_le_mul' (add_le_add (hin hξ) (hin hξ')) le_rfl)
    _ = 6 * dist := by ring

private noncomputable def dataPower_swap (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L.comp (TensorProduct.map (TensorProduct.comm ℝ Y Y).toLinearMap (LinearMap.id))

private noncomputable def dataPower_rotate (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L.comp ((TensorProduct.comm ℝ Y Y₂).toLinearMap.comp (TensorProduct.assoc ℝ Y Y Y).toLinearMap)

private noncomputable def dataPower_mix (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L + dataPower_swap L + dataPower_rotate L

private noncomputable def dataPower_sym (L : Y₃ →ₗ[ℝ] Y) (P : ℝ → Torus2 → Y₂)
    (w : Field) : Field := fun t x =>
  let z := P t x ⊗ₜ[ℝ] w t x
  L z + L (TensorProduct.rightComm ℝ Y Y Y z) +
    L ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ Y₂ Y z))

private noncomputable def dataPower_tri (L : Y₃ →ₗ[ℝ] Y) (a b c : Field) : Field :=
  fun t x => L ((a t x ⊗ₜ[ℝ] b t x) ⊗ₜ[ℝ] c t x)

private noncomputable def dataPower_terms (L : Y₃ →ₗ[ℝ] Y) (D D' : EnhancedData 𝔤 V)
    (g' dg w w' δ : Field) : Field :=
  let Lₘ := dataPower_mix L
  (fun t x => L (D.powerThree t x - D'.powerThree t x)) +
    dataPower_sym L (D.powerTwo - D'.powerTwo) w + dataPower_sym L D'.powerTwo δ +
    (dataPower_tri Lₘ dg w w + dataPower_tri Lₘ g' δ w +
      dataPower_tri (Lₘ.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap) g' δ w') +
    (dataPower_tri L δ w w + dataPower_tri (dataPower_swap L) δ w' w +
      dataPower_tri (dataPower_rotate L) δ w' w')

private theorem dataPower_terms_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ L : Y₃ →ₗ[ℝ] Y, ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
          (m m' J : ℕ) (input input' : EnhancedAnsatz 𝔤 V)
          {Wd Wr Wr' Δ : Blocks} {Z a : ℝ≥0∞},
          0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) Wd → VanishesEarly T (1 / 16) Wr →
          VanishesEarly T (1 / 16) Wr' → VanishesEarly T (1 / 16) Δ →
          let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
          let D' := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m' input'
          let κ := kappaOf ϰ
          let r := ENNReal.ofReal (rOf ϰ)
          let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
          let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
          let U := D.ansatz.linear - D'.ansatz.linear
          let Vn := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
          let Wn (v : Blocks) := solNorm (yAct S) B T (5 * κ) (-lambdaOf ϰ) Wd + P * Vn v
          dataPower_stochSize S B T ϰ D + dataPower_stochSize S B T ϰ D' ≤ Z →
          Wn Wr ≤ Z → Wn Wr' ≤ Z → P * Vn Δ ≤ a →
          modSolNorm (yAct S) B ϰ T (-κ) U ≤ a →
          timeRegLrENorm T (-κ) r (D.powerTwo - D'.powerTwo) ^ (1 / 2 : ℝ) ≤ a →
          timeRegLrENorm T (-3 * κ / 2) r (D.powerThree - D'.powerThree) ^ (1 / 3 : ℝ) ≤ a →
          nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
            (dataPower_terms L D D' (linSum T (m' + 1) D'.ansatz.linear) (linSum T J U)
              (blockSum T (Wd + Wr)) (blockSum T (Wd + Wr')) (blockSum T Δ)) ≤
            ENNReal.ofReal C * (Q * a * Z ^ 2) := by
  filter_upwards [nlPowerStochastic_diff_le S, nlPowerStochastic_le S,
    nlPowerMixed_trilinear_le S, nlPowerCubic_trilinear_le S] with C₀ hDiff hStoch hMixed hCubic
  filter_upwards [hDiff, hStoch, hMixed, hCubic] with ϰ hDiff hStoch hMixed hCubic
  intro L χ hχ
  let Lₘ := dataPower_mix L
  let Lₘ' := Lₘ.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨Cd, hd, eDiff⟩ := hDiff L χ hχ (1 / 16) hc
  obtain ⟨Cs, hs, eStoch⟩ := hStoch L χ hχ (1 / 16) hc
  obtain ⟨Cm, hm, eMixed⟩ := hMixed Lₘ χ hχ (1 / 16) hc
  obtain ⟨Cm', hm', eMixed'⟩ := hMixed Lₘ' χ hχ (1 / 16) hc
  obtain ⟨Cc, hc₀, eCubic⟩ := hCubic L χ hχ
  obtain ⟨Cc', hc₁, eCubic'⟩ := hCubic (dataPower_swap L) χ hχ
  obtain ⟨Cc'', hc₂, eCubic''⟩ := hCubic (dataPower_rotate L) χ hχ
  let C := Cd + Cd + Cs + (Cm + Cm + Cm') + (Cc + Cc' + Cc'')
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T A₀ B q p' p ρ m m' J input input' Wd Wr Wr' Δ Z a hT hTmax hFlow hLoss hq hp
    hWd hWr hWr' hΔ D D' κ r P Q U Vn Wn hX hW hW' hv hu h₂ h₃
  let σ := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
  let σ' := sigmaSq ρ (((2 : ℝ) ^ m')⁻¹)
  let X := dataPower_stochSize S B T ϰ D
  let X' := dataPower_stochSize S B T ϰ D'
  let K := yKernel q p
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  let w := blockSum T (Wd + Wr)
  let w' := blockSum T (Wd + Wr')
  let δ := blockSum T Δ
  let g' := linSum T (m' + 1) D'.ansatz.linear
  let dg := linSum T J U
  let f₀ : Field := fun t x => L (D.powerThree t x - D'.powerThree t x)
  let f₁ := dataPower_sym L (D.powerTwo - D'.powerTwo) w
  let f₂ := dataPower_sym L D'.powerTwo δ
  let f₃ := dataPower_tri Lₘ dg w w
  let f₄ := dataPower_tri Lₘ g' δ w
  let f₅ := dataPower_tri Lₘ' g' δ w'
  let f₆ := dataPower_tri L δ w w
  let f₇ := dataPower_tri (dataPower_swap L) δ w' w
  let f₈ := dataPower_tri (dataPower_rotate L) δ w' w'
  let H := Q * a * Z ^ 2
  have hX' : X' ≤ Z := le_add_self.trans hX
  have hU' : modSolNorm (yAct S) B ϰ T (-κ) D'.ansatz.linear ≤ Z :=
    le_self_add.trans (le_self_add.trans hX')
  have hcompare {c b z₁ z₂ : ℝ≥0∞} (hb : b ≤ a) (hz₁ : z₁ ≤ Z) (hz₂ : z₂ ≤ Z) :
      c * Q * b * z₁ * z₂ ≤ c * H := by
    calc
      _ ≤ c * Q * a * Z * Z := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hb) hz₁) hz₂
      _ = _ := by dsimp only [H]; rw [pow_two]; ac_rfl
  have h0 : VanishesEarly T (1 / 16) (0 : Blocks) := fun _ _ _ _ _ => rfl
  have hdPair := eDiff (U := D.ansatz.linear) (U' := D'.ansatz.linear) (Wd := Wd) (Wr := Wr)
    σ σ' (m + 1) (m' + 1) hT hTmax hFlow hLoss hp (Or.inl hq) hWd hWr
  have e₀ : N f₀ ≤ ENNReal.ofReal Cd * H := by
    calc
      _ ≤ ENNReal.ofReal Cd * Q *
          timeRegLrENorm T (-3 * κ / 2) r (D.powerThree - D'.powerThree) ^ (1 / 3 : ℝ) *
            (X + X') ^ 2 := hdPair.1
      _ = ENNReal.ofReal Cd * Q *
          timeRegLrENorm T (-3 * κ / 2) r (D.powerThree - D'.powerThree) ^ (1 / 3 : ℝ) *
            (X + X') * (X + X') := by rw [pow_two]; ac_rfl
      _ ≤ _ := hcompare h₃ hX hX
  have e₁ : N f₁ ≤ ENNReal.ofReal Cd * H := hdPair.2.trans (hcompare h₂ hX hW)
  have e₂ : N f₂ ≤ ENNReal.ofReal Cs * H := by
    have e : N f₂ ≤ ENNReal.ofReal Cs * Q * X' ^ 2 * (P * Vn Δ) := by
      simpa only [Pi.zero_apply, zero_add, dataPower_solNorm_zero] using!
        (eStoch (U := D'.ansatz.linear) (Wd := 0) (Wr := Δ)
          σ' (m' + 1) hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ).2
    calc
      _ ≤ _ := e
      _ = ENNReal.ofReal Cs * Q * (P * Vn Δ) * X' * X' := by rw [pow_two]; ac_rfl
      _ ≤ _ := hcompare hv hX' hX'
  have e₃ : N f₃ ≤ ENNReal.ofReal Cm * H :=
    (eMixed (U := U) (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr)
      J hT hTmax hFlow hLoss hp (Or.inl hq) hWd hWr hWd hWr).trans (hcompare hu hW hW)
  have e₄ : N f₄ ≤ ENNReal.ofReal Cm * H := by
    have e : N f₄ ≤ ENNReal.ofReal Cm * Q *
        modSolNorm (yAct S) B ϰ T (-κ) D'.ansatz.linear * (P * Vn Δ) * Wn Wr := by
      simpa only [Pi.zero_apply, zero_add, dataPower_solNorm_zero] using!
        eMixed (U := D'.ansatz.linear) (Wd₁ := 0) (Wr₁ := Δ) (Wd₂ := Wd) (Wr₂ := Wr)
          (m' + 1) hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ hWd hWr
    calc
      _ ≤ _ := e
      _ = ENNReal.ofReal Cm * Q * (P * Vn Δ) *
          modSolNorm (yAct S) B ϰ T (-κ) D'.ansatz.linear * Wn Wr := by ac_rfl
      _ ≤ _ := hcompare hv hU' hW
  have e₅ : N f₅ ≤ ENNReal.ofReal Cm' * H := by
    have e : N f₅ ≤ ENNReal.ofReal Cm' * Q *
        modSolNorm (yAct S) B ϰ T (-κ) D'.ansatz.linear * (P * Vn Δ) * Wn Wr' := by
      simpa only [Pi.zero_apply, zero_add, dataPower_solNorm_zero] using!
        eMixed' (U := D'.ansatz.linear) (Wd₁ := 0) (Wr₁ := Δ) (Wd₂ := Wd) (Wr₂ := Wr')
          (m' + 1) hT hTmax hFlow hLoss hp (Or.inl hq) h0 hΔ hWd hWr'
    calc
      _ ≤ _ := e
      _ = ENNReal.ofReal Cm' * Q * (P * Vn Δ) *
          modSolNorm (yAct S) B ϰ T (-κ) D'.ansatz.linear * Wn Wr' := by ac_rfl
      _ ≤ _ := hcompare hv hU' hW'
  have e₆ : N f₆ ≤ ENNReal.ofReal Cc * H :=
    (eCubic (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr) (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hcompare hv hW hW)
  have e₇ : N f₇ ≤ ENNReal.ofReal Cc' * H :=
    (eCubic' (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr') (Wd₂ := Wd) (Wr₂ := Wr)
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hcompare hv hW' hW)
  have e₈ : N f₈ ≤ ENNReal.ofReal Cc'' * H :=
    (eCubic'' (Wr₀ := Δ) (Wd₁ := Wd) (Wr₁ := Wr') (Wd₂ := Wd) (Wr₂ := Wr')
      hT hTmax hFlow hLoss hp (Or.inl hq)).trans (hcompare hv hW' hW')
  have hadd (f g : Field) : N (f + g) ≤ N f + N g := nlNorm_add_le K χ _ _ f g
  have sum₃ {f g h : Field} {a b c : ℝ≥0∞} (hf : N f ≤ a) (hg : N g ≤ b) (hh : N h ≤ c) :
      N (f + g + h) ≤ a + b + c :=
    (hadd (f + g) h).trans (add_le_add ((hadd f g).trans (add_le_add hf hg)) hh)
  change N (f₀ + f₁ + f₂ + (f₃ + f₄ + f₅) + (f₆ + f₇ + f₈)) ≤ ENNReal.ofReal C * H
  refine (sum₃ (sum₃ e₀ e₁ e₂) (sum₃ e₃ e₄ e₅) (sum₃ e₆ e₇ e₈)).trans_eq ?_
  dsimp only [C]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_add hd.le hd.le, ENNReal.ofReal_add (add_nonneg hd.le hd.le) hs.le,
    ENNReal.ofReal_add hm.le hm.le, ENNReal.ofReal_add (add_nonneg hm.le hm.le) hm'.le,
    ENNReal.ofReal_add hc₀.le hc₁.le, ENNReal.ofReal_add (add_nonneg hc₀.le hc₁.le) hc₂.le,
    add_mul]

private noncomputable def dataPower_wick (σ : ℝ) (v : Y) : Y₃ :=
  let e := stdOrthonormalBasis ℝ Y
  (v ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] v -
    σ • ∑ b, ((e b ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] v + (e b ⊗ₜ[ℝ] v) ⊗ₜ[ℝ] e b +
      (v ⊗ₜ[ℝ] e b) ⊗ₜ[ℝ] e b)

private theorem dataPower_original_nl_finite (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
        {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {ρ : ℝ → ℝ}
        (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {Wd Wr : Blocks},
        0 < T → T ≤ 1 / 128 → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
        lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
        IsCovHeatKernelCurv S S.bracket T B q → IsCovHeatKernel (higgsAct S) T B p →
        VanishesEarly T (1 / 16) Wd → VanishesEarly T (1 / 16) Wr →
        let D := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ m input
        let g := linSum T (m + 1) D.ansatz.linear
        let σ := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
        enhancedDataSize S B ϰ T D ≠ ⊤ →
        solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) Wd ≠ ⊤ →
        solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr ≠ ⊤ →
        nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
          (powerRowForcing S σ (g + blockSum T (Wd + Wr)) (blockSum T Wd)) ≠ ⊤ := by
  filter_upwards [nlPower_trilinear_le S] with C₀ hP
  filter_upwards [hP] with ϰ hP
  intro χ hχ
  let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
  obtain ⟨C, _, e⟩ := hP L χ hχ (1 / 16) (by norm_num)
  intro T A₀ B q p' p ρ m input Wd Wr hT hTmax hFlow hLoss hq hp
    hWd hWr D g σ hD hDet hRem
  let w := blockSum T (Wd + Wr)
  let s := blockSum T Wd
  let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let Rn := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) Wr
  let Dn := solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) Wd
  let X := dataPower_stochSize S B T ϰ D
  let N := nlNorm (yAct S) B (yKernel q p) χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  have hF : powerRowForcing S σ (g + w) s = fun t x =>
      L (dataPower_wick σ (g t x + w t x)) - L ((s t x ⊗ₜ[ℝ] s t x) ⊗ₜ[ℝ] s t x) := by
    rw [localPowerRow_eq_wickCubic]
    funext t x
    simp only [L, dataPower_wick, Pi.add_apply, LinearMap.sum_apply, Finset.sum_sub_distrib]
  have hbound : N (powerRowForcing S σ (g + w) s) ≤
      ENNReal.ofReal C * Q * (X + P * Rn) * (X + (Dn + P * Rn)) ^ 2 := by
    rw [hF]
    exact e (U := D.ansatz.linear) (Wd := Wd) (Wr := Wr)
      σ (m + 1) hT hTmax hFlow hLoss hp (Or.inl hq) hWd hWr
  have hX := ne_top_of_le_ne_top hD (dataPower_stochSize_le S B T ϰ D)
  have hPR := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top : P ≠ ⊤) hRem
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.add_ne_top.mpr ⟨hX, hPR⟩))
      (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
        ⟨hX, ENNReal.add_ne_top.mpr ⟨hDet, hPR⟩⟩))) hbound

/-- Internal (G8, L8155–8158, L8186–8188 and L10610). Data dependence of the power row. -/
theorem localMap_powerRow_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          let sFun := blockSum T (localDetY Sd hd)
          let F := powerRowForcing S (sigmaSq ρ (((2 : ℝ) ^ m)⁻¹))
            (linSum T (m + 1) D.ansatz.linear + blockSum T (localW Sd hd D u)) sFun
          let F' := powerRowForcing S (sigmaSq ρ (((2 : ℝ) ^ m')⁻¹))
            (linSum T (m' + 1) D'.ansatz.linear + blockSum T (localW Sd hd D' u)) sFun
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            (blockDuhamel K χ F - blockDuhamel K χ F') ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D' := by
  filter_upwards [dataPower_terms_le S, dataPower_original_nl_finite S] with C₀ hTerms hOriginal
  filter_upwards [hTerms, hOriginal, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)]
    with ϰ hTerms hOriginal hϰ
  intro χ hχ
  let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
  obtain ⟨C, hC, eTerms⟩ := hTerms L χ hχ
  have hC' : 0 < C * 486 := by positivity
  refine ⟨1 / 128, by norm_num, le_rfl, C * 486, hC', ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu D D' hsize hsize' ξ ξ' h K sFun F F'
  let K₀ := yKernel p' p
  let dist := enhancedDataDistance S B ϰ T D D'
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let M := 1 + ξ + ξ' + h + R
  let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let rhs := ENNReal.ofReal (C * 486) * b * M ^ 3 * dist
  change _ ≤ rhs
  have hξ : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsize
  have hξ' : ξ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsize'
  -- Zero distance gives equality even when a reconstruction takes its default value.
  by_cases hzero : dist = 0
  · apply dataPower_solNorm_le_of_eqOn
    intro j _
    exact localPowerRow_dataDifference_eqOn_of_zero S B K₀ K χ ρ m m' input input'
      Sd hd u hT hϰ hLc hLh hLc' hLh' hξ.lt_top hξ'.lt_top hzero j
  by_cases htop : rhs = ⊤
  · rw [htop]
    exact le_top
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  obtain ⟨hb, hQ⟩ := dataPower_time hT hT₁ hϰ
  obtain ⟨hh, hR, _⟩ := dataPower_finite (ENNReal.ofReal_pos.mpr hC').ne' hb hzero htop
  -- The two size constraints give T^(1/2) ξ ≤ 1 and T^(1/2) ξ' ≤ 1.
  obtain ⟨hP, hPb⟩ := dataPower_time_half_mul hT hT₁ hϰ
  obtain ⟨hM, hξM, hpolyW, hpolyW', hpolyΔ⟩ :=
    dataPower_polynomial (h := h) (R := R) (dist := dist) hP hPb hsize hsize'
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let Wr' := localRemY D' u
  let Δ := Wr - Wr'
  let κ := kappaOf ϰ
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let Dn := solNorm (yAct S) B T (5 * κ) η Wd
  let Vn := solNorm (yAct S) B T β η
  let Wn (w : Blocks) := Dn + P * Vn w
  have hWd : VanishesEarly T (1 / 16) Wd := by
    intro j hj t ht he
    funext x
    simp [Wd, localDetY, hSd j hj t ht he, hhd j hj t ht he]
  have hWr : VanishesEarly T (1 / 16) Wr :=
    dataPower_remEarly S B T ϰ K₀ χ ρ m input u hQc hQh hQm hu
  have hWr' : VanishesEarly T (1 / 16) Wr' :=
    dataPower_remEarly S B T ϰ K₀ χ ρ m' input' u hQc' hQh' hQm' hu
  have hΔ : VanishesEarly T (1 / 16) Δ := by
    intro j hj t ht he
    simp only [Δ, Pi.sub_apply, hWr j hj t ht he, hWr' j hj t ht he, sub_self]
  have hDet := dataPower_det_le S B T ϰ Sd hd
  have hRem := dataPower_remNorm_le S B hT₁ hϰ D u hu
  have hRem' := dataPower_remNorm_le S B hT₁ hϰ D' u hu
  have hRemΔ := dataPower_remSubNorm_le S B hT₁ hϰ D D' u
  have hDetFin := ne_top_of_le_ne_top hh hDet
  have hRemFin {x : ℝ≥0∞} (hx : x ≠ ⊤) : 3 * x ^ 2 + 5 * R ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hx),
      ENNReal.mul_ne_top (by norm_num) hR⟩
  have hWrFin := ne_top_of_le_ne_top (hRemFin hξ) hRem
  have hWr'Fin := ne_top_of_le_ne_top (hRemFin hξ') hRem'
  have hWeighted : Wn Wr ≤ 9 * M :=
    (add_le_add hDet (mul_le_mul' le_rfl hRem)).trans hpolyW
  have hWeighted' : Wn Wr' ≤ 9 * M :=
    (add_le_add hDet (mul_le_mul' le_rfl hRem')).trans hpolyW'
  have hWeightedΔ : P * Vn Δ ≤ 6 * dist :=
    (mul_le_mul' le_rfl hRemΔ).trans hpolyΔ
  have hBase : dataPower_stochSize S B T ϰ D + dataPower_stochSize S B T ϰ D' ≤ 9 * M :=
    ((add_le_add (dataPower_stochSize_le S B T ϰ D)
      (dataPower_stochSize_le S B T ϰ D')).trans hξM).trans
      (le_mul_of_one_le_left' (by norm_num))
  have hd : dist ≤ 6 * dist := le_mul_of_one_le_left' (by norm_num)
  have hU := (dataPower_entryDiff_le S B ϰ T D D').1.trans hd
  obtain ⟨hd₂, hd₃⟩ := dataPower_wickRootsDiff S B T ϰ D D'
  let U := D.ansatz.linear - D'.ansatz.linear
  let J := max (m + 1) (m' + 1)
  let g' := linSum T (m' + 1) D'.ansatz.linear
  let w := blockSum T (Wd + Wr)
  let w' := blockSum T (Wd + Wr')
  let δ := blockSum T Δ
  let f := dataPower_terms L D D' g' (linSum T J U) w w' δ
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) η
  refine dataPower_block_le S B T ϰ K χ F F' f rhs ?_ ?_ ?_ ?_
  · exact hOriginal χ hχ (p' := p') m input hT hTmax hFlow hLoss hq hp
      hWd hWr hξ hDetFin hWrFin
  · exact hOriginal χ hχ (p' := p') m' input' hT hTmax hFlow hLoss hq hp
      hWd hWr' hξ' hDetFin hWr'Fin
  · have e : N f ≤ ENNReal.ofReal C * (Q * (6 * dist) * (9 * M) ^ 2) :=
      eTerms (p' := p') m m' J input input' hT hTmax hFlow hLoss hq hp hWd hWr hWr' hΔ
        hBase hWeighted hWeighted' hWeightedΔ hU (hd₂.trans hd) (hd₃.trans hd)
    have hM₂ : M ^ 2 ≤ M ^ 3 := by
      rw [show M ^ 3 = M ^ 2 * M by ring]
      exact le_mul_of_one_le_right' hM
    calc
      N f ≤ _ := e
      _ = ENNReal.ofReal (C * 486) * Q * M ^ 2 * dist := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]
        ring
      _ ≤ rhs := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hQ.trans hb)) hM₂) le_rfl
  · intro t ht x
    have hκ : 0 < 5 * κ := mul_pos (by norm_num) (pow_pos hϰ.1 _)
    have hβ : 0 < β :=
      sub_pos.mpr (pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide))
    have sd := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hκ Wd
      hDetFin.lt_top ht x).of_norm
    have sr := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hβ Wr
      hWrFin.lt_top ht x).of_norm
    have sr' := (xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hβ Wr'
      hWr'Fin.lt_top ht x).of_norm
    have hδ : w t x - w' t x = δ t x := by
      calc
        _ = ∑' j : {j : ℕ // lowDyadicScale T ≤ d j},
            ((Wd j t x + Wr j t x) - (Wd j t x + Wr' j t x)) :=
          ((sd.add sr).tsum_sub (sd.add sr')).symm
        _ = _ := tsum_congr fun _ => add_sub_add_left_eq_sub _ _ _
    have hlin := dataPower_linSum_promote (T := T) (J' := J) (le_max_left _ _) D.ansatz.linear
      (fun _ => dataPower_cap S B ϰ T K₀ χ ρ m input)
    have hlin' := dataPower_linSum_promote (T := T) (J' := J) (le_max_right _ _) D'.ansatz.linear
      (fun _ => dataPower_cap S B ϰ T K₀ χ ρ m' input')
    have hdg : linSum T (m + 1) D.ansatz.linear - g' = linSum T J U := by
      dsimp only [g', U]
      rw [hlin, hlin', dataPower_linSum_sub]
    have hdg' :
        linSum T (m + 1) (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear t x -
          linSum T (m' + 1) (makeEnhancedData S B ϰ T K₀ χ ρ m' input').ansatz.linear t x =
        linSum T J U t x :=
      congrFun (congrFun hdg t) x
    have hExp := localPowerRow_dataDifference_expansion S B ϰ T K₀ χ ρ m m' input input'
      w w' sFun t x
    simpa only [f, dataPower_terms, dataPower_sym, dataPower_tri, dataPower_mix, dataPower_swap,
      dataPower_rotate, Pi.add_apply, Pi.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.rightComm_tmul,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, LinearMap.id_apply, hδ, hdg'] using! hExp

end YangMillsGlobal.Proofs
