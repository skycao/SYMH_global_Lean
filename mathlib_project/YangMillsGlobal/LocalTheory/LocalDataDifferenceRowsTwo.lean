/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap
public import YangMillsGlobal.LocalTheory.LocalSelfMapPower

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.NonlinearCounterterm
import YangMillsGlobal.LocalTheory.NonlinearDataRows
import YangMillsGlobal.LocalTheory.NonlinearPowerAlgebra
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.ParacontrolledStructure
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Two-packet data dependence of the local fixed-point map

Data, power and linear counterterm rows of `Yang-Mills_Global.tex`, L8136–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₃" => (Y ⊗[ℝ] Y) ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem rowsTwo_solNorm_pair_le (S : YMHSetting n 𝔤 V)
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
private theorem rowsTwo_norm_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α α' η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η')
    (z : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η z ≤ solNorm act B T α' η' z := by
  refine (solNorm_le_iff α η z).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ hη hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ hα (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' z).1 le_rfl j hj

private theorem rowsTwo_linear_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    solNorm (yAct S) B T (-kappaOf ϰ) 0 D.ansatz.linear ≤
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ∧
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ≤
      enhancedDataSize S B ϰ T D := by
  refine ⟨(solNorm_le_iff _ _ _).2 fun j hj =>
    le_self_add.trans ((modSolNorm_le_iff ϰ _ D.ansatz.linear).1 le_rfl j hj), ?_⟩
  unfold enhancedDataSize
  repeat' (first | exact le_rfl | apply le_add_right)

private theorem rowsTwo_square_le {v a : ℝ≥0∞} (h : v ^ (1 / 2 : ℝ) ≤ a) : v ≤ a ^ 2 := by
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

private theorem rowsTwo_root_bound {v a b dist : ℝ≥0∞}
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

private theorem rowsTwo_quadratic_roots (S : YMHSetting n 𝔤 V)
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
private theorem rowsTwo_solNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) (f g : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (f - g) ≤ solNorm act B T α η f + solNorm act B T α η g := by
  refine (solNorm_le_iff α η (f - g)).2 fun j hj => ?_
  exact (solBlockNorm_sub_le α η (d j) (f j) (g j)).trans
    (add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj))


private noncomputable def rowsTwo_dataSub (D D' : EnhancedData 𝔤 V) : EnhancedData 𝔤 V :=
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

private theorem rowsTwo_entryDiff_le (S : YMHSetting n 𝔤 V)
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
  let Δ := rowsTwo_dataSub D D'
  obtain ⟨hc, hh, hm⟩ := rowsTwo_quadratic_roots S B ϰ T D
  obtain ⟨hc', hh', hm'⟩ := rowsTwo_quadratic_roots S B ϰ T D'
  obtain ⟨hcd, hhd, hmd⟩ := rowsTwo_quadratic_roots S B ϰ T Δ
  have hlin : Δ.ansatz.linear = D.ansatz.linear - D'.ansatz.linear := by
    funext j t x
    simp only [Δ, rowsTwo_dataSub, EnhancedAnsatz.linear, Pi.sub_apply, map_sub, sub_add_sub_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlin]
    exact (enhancedDataSize_linear_and_para_le S B ϰ T Δ 0 0).1
  · exact rowsTwo_root_bound ((rowsTwo_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (rowsTwo_square_le hc) (rowsTwo_square_le hc'))) hcd
  · exact rowsTwo_root_bound ((rowsTwo_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (rowsTwo_square_le hh) (rowsTwo_square_le hh'))) hhd
  · exact rowsTwo_root_bound ((rowsTwo_solNorm_sub_le H B T α 0 _ _).trans
      (add_le_add (rowsTwo_square_le hm) (rowsTwo_square_le hm'))) hmd

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem rowsTwo_sub_eq (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) :
    localW Sd hd D u - localW Sd hd D' u =
      localRemY D u - localRemY D' u := by
  funext j t x
  exact add_sub_add_left_eq_sub _ _ _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem rowsTwo_remSub_eq (D D' : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    localRemY D u - localRemY D' u =
      localDetY
        ((D.ansatz.quadraticConn - D'.ansatz.quadraticConn) +
          (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent))
        (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) := by
  funext j t x
  simp only [localRemY, localDetY, Pi.add_apply, Pi.sub_apply, map_sub, map_add]
  abel

private theorem rowsTwo_quadratic_le (S : YMHSetting n 𝔤 V)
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
  exact ⟨rowsTwo_norm_shift _ B hT hα hη, rowsTwo_norm_shift _ B hT hα hη⟩

private theorem rowsTwo_remNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞} (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
    let ξ := enhancedDataSize S B ϰ T D
    Z (localRemY D u) ≤ 3 * ξ ^ 2 + 5 * R := by
  intro Z ξ
  obtain ⟨hc, hh, hm⟩ := rowsTwo_quadratic_roots S B ϰ T D
  obtain ⟨hshiftA, hshiftH⟩ := rowsTwo_quadratic_le S B hT hϰ
  have hη : -lambdaOf ϰ ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  have hα : 1 - reg1Of ϰ ≤ 1 + reg2Of ϰ := by linarith
  have hb := hu.1
  simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff, and_assoc] at hb
  obtain ⟨hw, hb, hx, hy, hz⟩ := hb
  have hw' := (rowsTwo_norm_shift _ B hT le_rfl hη _).trans hw
  have hb' := (rowsTwo_norm_shift _ B hT le_rfl hη _).trans hb
  have hx' := (rowsTwo_norm_shift _ B hT le_rfl hη _).trans hx
  have hy' := (rowsTwo_norm_shift _ B hT hα le_rfl _).trans hy
  have hz' := (rowsTwo_norm_shift _ B hT hα le_rfl _).trans hz
  refine (rowsTwo_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine le_trans ?_ (show (ξ ^ 2 + ξ ^ 2 + R + R + R) + (ξ ^ 2 + R + R) ≤ _ from ?_)
  · apply add_le_add
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hy')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hb')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hw')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftA _).trans (rowsTwo_square_le hc))
          ((hshiftA _).trans (rowsTwo_square_le hh)))
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hz')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftH _).trans (rowsTwo_square_le hm)) hx')
  · apply le_of_eq
    ring

private theorem rowsTwo_remSubNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D D' : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) :
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u - localRemY D' u) ≤
      3 * ((ξ + ξ') * dist) := by
  intro ξ ξ' dist
  obtain ⟨_, hc, hh, hm⟩ := rowsTwo_entryDiff_le S B ϰ T D D'
  obtain ⟨hshiftA, hshiftH⟩ := rowsTwo_quadratic_le S B hT hϰ
  rw [rowsTwo_remSub_eq]
  refine (rowsTwo_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine (add_le_add ((solNorm_add_le _ _ _ _).trans
    (add_le_add ((hshiftA _).trans hc) ((hshiftA _).trans hh))) ((hshiftH _).trans hm)).trans_eq ?_
  simp only [ξ, ξ', dist, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, one_mul]

private theorem rowsTwo_agree (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (h0 : enhancedDataDistance S B ϰ T D D' = 0)
    {j : ℕ} (hj : lowDyadicScale T ≤ d j) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    D.ansatz.linear j t = D'.ansatz.linear j t ∧
      localW Sd hd D u j t = localW Sd hd D' u j t := by
  obtain ⟨hg, hc, hh, hm⟩ := rowsTwo_entryDiff_le S B ϰ T D D'
  rw [h0] at hg hc hh hm
  simp only [mul_zero, nonpos_iff_eq_zero] at hg hc hh hm
  constructor
  · let g := D.ansatz.linear - D'.ansatz.linear
    have hb := (modSolNorm_le_iff (act := yAct S) (B := B) (T := T) ϰ
      (-kappaOf ϰ) g).1 hg.le j hj
    have hs : solBlockNorm (yAct S) B T (-kappaOf ϰ) 0 (d j) (g j) = 0 :=
      le_antisymm (le_self_add.trans hb) zero_le
    exact sub_eq_zero.mp (eq_zero_on_Ioc_of_solBlockNorm_eq_zero S B (by positivity)
      (g j) hs t ht).1
  · have hqc := sub_eq_zero.mp (eq_zero_of_solNorm_eq_zero hc hj t ht)
    have hqh := sub_eq_zero.mp (eq_zero_of_solNorm_eq_zero hh hj t ht)
    have hqm := sub_eq_zero.mp (eq_zero_of_solNorm_eq_zero hm hj t ht)
    funext x
    simp only [localW, localRemY, congrFun hqc x, congrFun hqh x, congrFun hqm x]

private theorem rowsTwo_time {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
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

private theorem rowsTwo_finite {C b ξ ξ' h R dist : ℝ≥0∞} (hC : C ≠ 0) (hb : 1 ≤ b)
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





private theorem rowsTwo_dyadic_sub (S : YMHSetting n 𝔤 V)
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

private theorem rowsTwo_block_le (S : YMHSetting n 𝔤 V)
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
    rw [rowsTwo_dyadic_sub S B ht hj x K χ γ η F F' hF hF']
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

private theorem rowsTwo_cap (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {k : ℕ} (hk : m + 1 < k) :
    (makeEnhancedData S B ϰ T K χ ρ m input).ansatz.linear k = 0 := by
  funext t x
  simp [makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge]

omit [FiniteDimensional ℝ 𝔤] in
private theorem rowsTwo_solNorm_le_of_eqOn {E : Type*}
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
private theorem rowsTwo_solNorm_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) :
    solNorm act B T α η (0 : ℕ → ℝ → Torus2 → E) = 0 :=
  le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
    (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le

private theorem rowsTwo_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (5 * kappaOf ϰ) (-lambdaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  refine (rowsTwo_solNorm_pair_le S B T _ _ Sd hd).trans ?_
  unfold detBlockSize
  apply List.le_sum_of_mem
  simp

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem rowsTwo_linSum_promote {T : ℝ} {J J' : ℕ} (hJJ : J ≤ J')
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
private theorem rowsTwo_linSum_sub (T : ℝ) (J : ℕ) (g g' : ℕ → ℝ → Torus2 → Y) :
    linSum T J g - linSum T J g' = linSum T J (g - g') := by
  funext t x
  simp [linSum, Finset.sum_sub_distrib]

private noncomputable def rowsTwo_countertermMap (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y :=
  let L := LinearMap.pi fun i =>
    (-(1 / (8 * Real.pi)) : ℝ) •
      (casimirGV S (stdOrthonormalBasis ℝ V)).comp (specificLieSlot i)
  (yInl : OneFormVal 𝔤 →L[ℝ] Y).toLinearMap.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp L) +
    (yInr : V →L[ℝ] Y).toLinearMap.comp ((-S.mass.toLinearMap).comp specificHiggsSlot)

/-- Internal (G9, L8160, L8189 and L10610). Data dependence of the linear counterterm row. -/
theorem localMap_countertermRow_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          let F := countertermRowForcing S
            (linSum T (m + 1) D.ansatz.linear + blockSum T (localW Sd hd D u))
          let F' := countertermRowForcing S
            (linSum T (m' + 1) D'.ansatz.linear + blockSum T (localW Sd hd D' u))
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            (blockDuhamel K χ F - blockDuhamel K χ F') ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D' := by
  filter_upwards [nlCounterterm_linear_le S] with C₀ hP
  filter_upwards [hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hP hϰ
  intro χ hχ
  let L := rowsTwo_countertermMap S
  obtain ⟨C, hC, hP⟩ := hP L χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C * 4, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    _ _ _ _ _ _ _ _ _ _ _ _ hu D D' hsize hsize' ξ ξ' h K F F'
  let dist := enhancedDataDistance S B ϰ T D D'
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let M := 1 + ξ + ξ' + h + R
  let P := ENNReal.ofReal (T ^ (1 / 2 : ℝ))
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let Wd := localDetY Sd hd
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  let Z := solNorm (yAct S) B T β η
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) η
  let J := max (m + 1) (m' + 1)
  have hlin := rowsTwo_linSum_promote (T := T) (J' := J) (le_max_left _ _) D.ansatz.linear
    (fun _ => rowsTwo_cap S B ϰ T (yKernel p' p) χ ρ m input)
  have hlin' := rowsTwo_linSum_promote (T := T) (J' := J) (le_max_right _ _) D'.ansatz.linear
    (fun _ => rowsTwo_cap S B ϰ T (yKernel p' p) χ ρ m' input')
  by_cases hzero : dist = 0
  · apply rowsTwo_solNorm_le_of_eqOn
    intro j _ t ht
    funext x
    apply dyadicDuhamel_congr_Ioo
    intro s hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hag j (hj : lowDyadicScale T ≤ d j) := rowsTwo_agree S B D D' Sd hd u hzero hj hs'
    have hg : linSum T J D.ansatz.linear s = linSum T J D'.ansatz.linear s := by
      funext x
      exact Finset.sum_congr rfl fun k hk => congrFun (hag k (Finset.mem_filter.mp hk).2).1 x
    funext y
    change L (linSum T (m + 1) D.ansatz.linear s y + blockSum T (localW Sd hd D u) s y) =
      L (linSum T (m' + 1) D'.ansatz.linear s y + blockSum T (localW Sd hd D' u) s y)
    rw [hlin, hlin', hg]
    congr 2
    exact tsum_congr fun k => congrFun (hag k k.property).2 y
  by_cases htop : ENNReal.ofReal (C * 4) * b * M ^ 3 * dist = ⊤
  · change _ ≤ ENNReal.ofReal (C * 4) * b * M ^ 3 * dist
    rw [htop]
    exact le_top
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  have ⟨hb, hQ⟩ := rowsTwo_time hT hT₁ hϰ
  obtain ⟨hh, hR, _⟩ := rowsTwo_finite (ENNReal.ofReal_pos.mpr (by positivity)).ne' hb hzero htop
  have hξ : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsize
  have hξ' : ξ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsize'
  have hWd := ne_top_of_le_ne_top hh (rowsTwo_det_le S B T ϰ Sd hd)
  have hWr (A : EnhancedData 𝔤 V) (hA : enhancedDataSize S B ϰ T A ≠ ⊤) :
      Z (localRemY A u) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (rowsTwo_remNorm_le S B hT₁ hϰ A u hu)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hA),
      ENNReal.mul_ne_top (by norm_num) hR⟩
  have hF (A : EnhancedData 𝔤 V) (hA : enhancedDataSize S B ϰ T A ≠ ⊤) (j : ℕ) :
      N (countertermRowForcing S
        (linSum T j A.ansatz.linear + blockSum T (localW Sd hd A u))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hP (U := A.ansatz.linear) (Wd := Wd)
      (Wr := localRemY A u) j hT hTmax hFlow hLoss hp (Or.inl hq))
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ne_top_of_le_ne_top hA (rowsTwo_linear_le S B T ϰ A).2, hWd⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hWr A hA)⟩)
  let Δg := D.ansatz.linear - D'.ansatz.linear
  let Δw := localRemY D u - localRemY D' u
  let Δ := fun t x => L (linSum T J Δg t x + blockSum T Δw t x)
  refine rowsTwo_block_le S B T ϰ K χ F F' Δ _
    (hF D hξ (m + 1)) (hF D' hξ' (m' + 1)) ?_ ?_
  · have e := hP (U := Δg) (Wd := 0) (Wr := Δw) J hT hTmax hFlow hLoss hp (Or.inl hq)
    dsimp only at e
    simp only [Pi.zero_apply, zero_add, add_zero, rowsTwo_solNorm_zero] at e
    have hg := (rowsTwo_entryDiff_le S B ϰ T D D').1
    have hw := rowsTwo_remSubNorm_le S B hT₁ hϰ D D' u
    have hP₁ : P ≤ 1 := by
      exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hT.le hT₁ (by norm_num))).trans_eq
        (by rw [Real.one_rpow, ENNReal.ofReal_one])
    have hM : 1 ≤ M := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have hξM : ξ + ξ' ≤ M := by
      dsimp only [M]
      rw [add_assoc 1 ξ ξ']
      exact (le_add_right (show ξ + ξ' ≤ 1 + (ξ + ξ') from le_add_self) :
        ξ + ξ' ≤ 1 + (ξ + ξ') + h).trans le_self_add
    have hM₃ : M ≤ M ^ 3 := by
      rw [show M ^ 3 = M * M * M by ring]
      exact (le_mul_of_one_le_right' hM).trans (le_mul_of_one_le_right' hM)
    refine e.trans ?_
    change _ ≤ ENNReal.ofReal (C * 4) * b * M ^ 3 * dist
    calc
      _ ≤ ENNReal.ofReal C * 1 * (dist + 1 * (3 * (M * dist))) :=
        mul_le_mul' (mul_le_mul' le_rfl hQ)
          (add_le_add hg (mul_le_mul' hP₁ (hw.trans (by gcongr))))
      _ ≤ ENNReal.ofReal C * 1 * (M * dist + 1 * (3 * (M * dist))) := by
        gcongr
        exact le_mul_of_one_le_left' hM
      _ = ENNReal.ofReal (C * 4) * 1 * M * dist := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hb) hM₃) le_rfl
  · intro t ht x
    have hκ : 0 < 5 * kappaOf ϰ := mul_pos (by norm_num) (pow_pos hϰ.1 _)
    have hβ : 0 < β := sub_pos.mpr (pow_lt_one₀ hϰ.1.le (hϰ.2.trans (by norm_num)) (by decide))
    have sum (A : EnhancedData 𝔤 V) (hA : enhancedDataSize S B ϰ T A ≠ ⊤) :
        Summable fun j : {j : ℕ // lowDyadicScale T ≤ d j} => localW Sd hd A u j t x :=
      let sd := xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hκ Wd
        hWd.lt_top ht x
      let sr := xStructure_weighted_reconstruction_summable (yAct S) hT hTmax hβ _
        (hWr A hA).lt_top ht x
      sd.of_norm.add sr.of_norm
    have heq : blockSum T (localW Sd hd D u) t x - blockSum T (localW Sd hd D' u) t x =
        blockSum T Δw t x := by
      dsimp only [Δw]
      rw [← rowsTwo_sub_eq D D' Sd hd u]
      exact ((sum D hξ).tsum_sub (sum D' hξ')).symm
    have hlinSub (g g' : ℕ → ℝ → Torus2 → Y) :
        linSum T J g t x - linSum T J g' t x = linSum T J (g - g') t x :=
      congrFun (congrFun (rowsTwo_linSum_sub T J g g') t) x
    change L (linSum T (m + 1) D.ansatz.linear t x + blockSum T (localW Sd hd D u) t x) -
      L (linSum T (m' + 1) D'.ansatz.linear t x + blockSum T (localW Sd hd D' u) t x) =
      L (linSum T J (D.ansatz.linear - D'.ansatz.linear) t x + blockSum T Δw t x)
    rw [← map_sub, add_sub_add_comm, heq, hlin, hlin', hlinSub]

private noncomputable def rowsTwo_derivativeSize (ϰ T : ℝ) (D : EnhancedData 𝔤 V) : ℝ≥0∞ :=
  let a := -thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let A := D.derivative
  timeRegLrENorm T a r A.connBracket + timeRegLrENorm T a r A.higgsCurrentBracket +
    timeRegLrENorm T a r A.mixedCurrent + timeRegLrENorm T a r A.connHiggs +
    timeRegLrENorm T a r A.higgsCurrentHiggs + timeRegLrENorm T a r A.divConnMixed

private theorem rowsTwo_derivativeSize_root_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ) (D : EnhancedData 𝔤 V) :
    rowsTwo_derivativeSize ϰ T D ^ (1 / 3 : ℝ) ≤ enhancedDataSize S B ϰ T D := by
  unfold enhancedDataSize
  exact (le_add_left le_rfl).trans (le_self_add.trans (le_self_add.trans le_self_add))

private theorem rowsTwo_cube_le {v a : ℝ≥0∞}
    (h : v ^ (1 / 3 : ℝ) ≤ a) : v ≤ a ^ 3 := by
  have hc := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 3)
  rwa [← ENNReal.rpow_mul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hc

private theorem rowsTwo_continuousOn_closed {E : Type*} [NormedAddCommGroup E]
    {T c : ℝ} {f : ℝ × Torus2 → E} (hc : 0 < c)
    (hf : ContinuousOn f (Ioc (0 : ℝ) T ×ˢ univ))
    (hzero : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Torus2), z.1 < c → f z = 0) :
    ContinuousOn f (Icc (0 : ℝ) T ×ˢ univ) := by
  intro z hz
  by_cases hpos : 0 < z.1
  · apply (hf z ⟨⟨hpos, hz.1.2⟩, hz.2⟩).mono_of_mem_nhdsWithin
    have ho : IsOpen {w : ℝ × Torus2 | 0 < w.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hpos)] with w hw hwpos
    exact ⟨⟨hwpos, hw.1.2⟩, hw.2⟩
  · have hlt : z.1 < c := (le_of_not_gt hpos).trans_lt hc
    apply (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq_of_mem _ hz
    have ho : IsOpen {w : ℝ × Torus2 | w.1 < c} := isOpen_lt continuous_fst continuous_const
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hlt)] with w hw hwlt
    exact hzero w hw hwlt

omit [FiniteDimensional ℝ 𝔤] in
private theorem rowsTwo_continuousOn_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {B : ℝ → Torus2 → OneFormVal 𝔤} {T α c M : ℝ}
    {f : ℝ → Torus2 → E} (hc : 0 < c)
    (hf : solBlockNorm act B T α 0 M f ≠ ⊤)
    (hz : ∀ t ∈ Icc (0 : ℝ) T, t < c → f t = 0) :
    ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ) ∧
      ∀ i : Fin 2, ContinuousOn (fun z : ℝ × Torus2 => covD act (B z.1) i (f z.1) z.2)
        (Icc (0 : ℝ) T ×ˢ univ) := by
  have hclass := isParabolicC10On_of_solBlockNorm_ne_top hf
  refine ⟨rowsTwo_continuousOn_closed hc (hclass [] (by decide)).1 ?_, fun i =>
    rowsTwo_continuousOn_closed hc (hclass [some i] (by change 1 ≤ 10; decide)).1 ?_⟩
  · intro z hmem hlt
    change f z.1 z.2 = 0
    rw [hz z.1 hmem.1 hlt]
    rfl
  · intro z hmem hlt
    simp [hz z.1 hmem.1 hlt, covD, torusPartial]

private theorem rowsTwo_continuousOn_resonant {E : Type*} [NormedAddCommGroup E]
    {T θ : ℝ} {J : ℕ} {s : Set (ℝ × Torus2)}
    {f : ResonantPairs T θ → ℝ × Torus2 → E} (hθ : θ ≤ 1 / 2)
    (hf : ∀ v, ContinuousOn (f v) s) (hz : ∀ v, J < v.1.1 → J < v.1.2 → f v = 0) :
    ContinuousOn (fun z => ∑' v, f v z) s := by
  classical
  let L := ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (2 * J + 1))).preimage
    (Subtype.val : ResonantPairs T θ → ℕ × ℕ) Subtype.val_injective.injOn
  have hcap (v : ResonantPairs T θ) (hv : v ∉ L) : J < v.1.1 ∧ J < v.1.2 := by
    have H := paracontrolled_resonant_cap (J := J) hθ v
    constructor
    · by_contra! hv₁
      exact hv (by simp [L, Nat.lt_succ_of_le (by omega : v.1.1 ≤ 2 * J),
        Nat.lt_succ_of_le (H.2 hv₁)])
    · by_contra! hv₂
      exact hv (by simp [L, Nat.lt_succ_of_le (H.1 hv₂),
        Nat.lt_succ_of_le (by omega : v.1.2 ≤ 2 * J)])
  apply (continuousOn_finsetSum L (fun v _ => hf v)).congr
  intro z _
  exact tsum_eq_sum (fun v hv => by rw [hz v (hcap v hv).1 (hcap v hv).2]; rfl)

private theorem rowsTwo_continuousOn_bilinear {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E →ₗ[ℝ] F →ₗ[ℝ] G) {s : Set X} {f : X → E} {g : X → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun z => Q (f z) (g z)) s :=
  Q.toContinuousBilinearMap.continuous₂.comp_continuousOn (hf.prodMk hg)

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem rowsTwo_continuousOn_oneForm {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : Fin 2 → X → 𝔤} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun z => (WithLp.toLp 2 (fun i => f i z) : OneFormVal 𝔤)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hf)

private theorem rowsTwo_continuousOn_entries (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let A := D.ansatz
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearConn j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (oneFormAct S.bracket) (B z.1) i (A.linearConn j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧
      (∀ i, ContinuousOn (fun z : ℝ × Torus2 =>
        covD (higgsAct S) (B z.1) i (A.linearHiggs j z.1) z.2) s)) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticConn j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticHiggsCurrent j)) s) →
    (∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ContinuousOn (Function.uncurry (A.quadraticMixed j)) s) →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D A s hc hh hqc hqh hqm
  let J := m + 1
  let Res := ResonantPairs T (thetaOf ϰ)
  let I := cappedScales T J
  let dc i k (z : ℝ × Torus2) := covD (oneFormAct S.bracket) (B z.1) i (A.linearConn k z.1) z.2
  let dh i k (z : ℝ × Torus2) := covD (higgsAct S) (B z.1) i (A.linearHiggs k z.1) z.2
  let bracket := S.bracket
  let ρlin := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let current := (TensorProduct.mk ℝ V V).compr₂ (bil S)
  have hdc_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dc i k z = 0 := by
    simp [dc, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hdh_zero (i : Fin 2) (k : ℕ) (hk : J < k) (z : ℝ × Torus2) : dh i k z = 0 := by
    simp [dh, A, D, makeEnhancedData, J, not_le_of_gt hk, covD, torusPartial]
  have hform {f : ℝ × Torus2 → OneFormVal 𝔤} (hf : ContinuousOn f s) (i : Fin 2) :
      ContinuousOn (fun z => f z i) s :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hf
  have hlb (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => (WithLp.toLp 2 (fun i : Fin 2 =>
        (2 : ℝ) • ∑ j : Fin 2, ∑' v : Res, (
          bracket (q v.1.1 z.1 z.2 j) ((dc j v.1.2 z i) - (dc i v.1.2 z j)) +
            bracket (q v.1.1 z.1 z.2 i) (dc j v.1.2 z j))) : OneFormVal 𝔤)) s := by
    apply rowsTwo_continuousOn_oneForm
    intro i
    apply ContinuousOn.const_smul _ (2 : ℝ)
    refine continuousOn_finsetSum _ fun j _ => rowsTwo_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      have hqv := hq v.1.1 v.property.1
      have hdv := (hc v.1.2 v.property.2.1).2
      exact (rowsTwo_continuousOn_bilinear bracket (hform hqv j)
        ((hform (hdv j) i).sub (hform (hdv i) j))).add
          (rowsTwo_continuousOn_bilinear bracket (hform hqv i) (hform (hdv j) j))
    · intro v _ hv
      funext z
      simp [bracket, hdc_zero _ _ hv]
  have hda (q : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
      (hq : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → ContinuousOn (Function.uncurry (q j)) s) :
      ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
        ρlin (q v.1.1 z.1 z.2 i) (dh i v.1.2 z)) s := by
    refine continuousOn_finsetSum _ fun i _ => rowsTwo_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact rowsTwo_continuousOn_bilinear ρlin (hform (hq v.1.1 v.property.1) i)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hdiv : ContinuousOn (fun z : ℝ × Torus2 => ∑ i : Fin 2, ∑' v : Res,
      ρlin (dc i v.1.1 z i) (A.quadraticMixed v.1.2 z.1 z.2)) s := by
    refine continuousOn_finsetSum _ fun i _ => rowsTwo_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact rowsTwo_continuousOn_bilinear ρlin (hform ((hc v.1.1 v.property.1).2 i) i)
        (hqm v.1.2 v.property.2.1)
    · intro v hv _
      funext z
      simp [hdc_zero _ _ hv, LinearMap.zero_apply]
  have hmix (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 => ∑' v : Res,
      current (A.quadraticMixed v.1.1 z.1 z.2) (dh i v.1.2 z)) s := by
    refine rowsTwo_continuousOn_resonant (J := J) hθ ?_ ?_
    · intro v
      exact rowsTwo_continuousOn_bilinear current (hqm v.1.1 v.property.1)
        ((hh v.1.2 v.property.2.1).2 i)
    · intro v _ hv
      funext z
      simp [hdh_zero _ _ hv]
  have hScale (j : ℕ) (hj : j ∈ I) : lowDyadicScale T ≤ (2 : ℝ) ^ j :=
    (Finset.mem_filter.mp hj).2
  have hConnSum (i : Fin 2) : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearConn k z.1 z.2 i) s :=
    continuousOn_finsetSum _ fun k hk => hform (hc k (hScale k hk)).1 i
  have hHiggsSum : ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ k ∈ I, A.linearHiggs k z.1 z.2) s :=
    continuousOn_finsetSum _ fun k hk => (hh k (hScale k hk)).1
  let b := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹) + cRho ρ (((2 : ℝ) ^ m)⁻¹)
  have hGG := rowsTwo_continuousOn_oneForm fun i =>
    (casimirGG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)
  have hGV := rowsTwo_continuousOn_oneForm fun i => (hmix i).add
    (((casimirGV S (stdOrthonormalBasis ℝ V)).toContinuousLinearMap.continuous.comp_continuousOn
      (hConnSum i)).const_smul (b / 2))
  have hVG := ((casimirVG S (stdOrthonormalBasis ℝ 𝔤)).toContinuousLinearMap.continuous
    |>.comp_continuousOn hHiggsSum).const_smul (b / 2)
  exact ⟨(hlb A.quadraticConn hqc).add (hGG.const_smul b), hlb A.quadraticHiggsCurrent hqh,
    hGV, hda A.quadraticConn hqc, (hda A.quadraticHiggsCurrent hqh).add hVG, hdiv⟩

private theorem rowsTwo_continuousOn_of_size (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hLc : VanishesEarly T (1 / 16) input.linearConn)
    (hLh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hQc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hQh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hQm : VanishesEarly T (1 / 16) input.quadraticMixed) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    enhancedDataSize S B ϰ T D < ⊤ →
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s ∧
      ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s := by
  intro D s hξ
  let A := D.ansatz
  let α := 1 - 2 * kappaOf ϰ
  let αlin := -kappaOf ϰ
  let qc := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticConn
  let qh := solNorm (oneFormAct S.bracket) B T α 0 A.quadraticHiggsCurrent
  let qm := solNorm (higgsAct S) B T α 0 A.quadraticMixed
  have hlin : modSolNorm (yAct S) B ϰ T αlin A.linear < ⊤ :=
    (enhancedDataSize_linear_and_para_le S B ϰ T D 0 0).1.trans_lt hξ
  have hTriple : qc ^ (1 / 2 : ℝ) + qh ^ (1 / 2 : ℝ) + qm ^ (1 / 2 : ℝ) ≤
      enhancedDataSize S B ϰ T D := by
    unfold enhancedDataSize
    calc
      _ ≤ modSolNorm (yAct S) B ϰ T αlin A.linear + qc ^ (1 / 2 : ℝ) + qh ^ (1 / 2 : ℝ) +
          qm ^ (1 / 2 : ℝ) := add_le_add (add_le_add (le_add_left le_rfl) le_rfl) le_rfl
      _ ≤ _ := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hHalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hQcFin : qc < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_self_add.trans le_self_add).trans_lt (hTriple.trans_lt hξ))
  have hQhFin : qh < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_add_left le_rfl).trans_lt (le_self_add.trans_lt (hTriple.trans_lt hξ)))
  have hQmFin : qm < ⊤ := (ENNReal.rpow_lt_top_iff_of_pos hHalf).1
    ((le_add_left le_rfl).trans_lt (hTriple.trans_lt hξ))
  have hC (j : ℕ) : 0 < (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by positivity
  have hLinBlock (j : ℕ) (hj : lowDyadicScale T ≤ (2 : ℝ) ^ j) :=
    ((solNorm_le_iff αlin 0 A.linear).1 ((rowsTwo_linear_le S B T ϰ D).1) j hj)
      |>.trans_lt hlin
  have hFst (j : ℕ) : (fun t x => (A.linear j t x).fst) = A.linearConn j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  have hSnd (j : ℕ) : (fun t x => (A.linear j t x).snd) = A.linearHiggs j := by
    funext t x
    simp [EnhancedAnsatz.linear, yInl, yInr]
  apply rowsTwo_continuousOn_entries S B T ϰ K₀ χ ρ m input hθ
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearConn j)) s ∧ _
    have hf := (solBlockNorm_y_fst_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hFst] at hf
    refine rowsTwo_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    change A.linearConn j t = 0
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLc j hj t ht he]
  · intro j hj
    change ContinuousOn (Function.uncurry (A.linearHiggs j)) s ∧ _
    have hf := (solBlockNorm_y_snd_le S B T αlin 0 ((2 : ℝ) ^ j) (A.linear j)).trans_lt
      (hLinBlock j hj)
    rw [hSnd] at hf
    refine rowsTwo_continuousOn_block (hC j) hf.ne fun t ht he => ?_
    by_cases hjm : j ≤ m + 1 <;> simp [A, D, makeEnhancedData, hjm, hLh j hj t ht he]
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticConn).1 le_rfl j hj).trans_lt hQcFin
    exact (rowsTwo_continuousOn_block (hC j) hf.ne (hQc j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticHiggsCurrent).1 le_rfl j hj).trans_lt hQhFin
    exact (rowsTwo_continuousOn_block (hC j) hf.ne (hQh j hj)).1
  · intro j hj
    have hf := ((solNorm_le_iff α 0 A.quadraticMixed).1 le_rfl j hj).trans_lt hQmFin
    exact (rowsTwo_continuousOn_block (hC j) hf.ne (hQm j hj)).1

private theorem rowsTwo_integrable_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) T ×ˢ univ)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := by
  have h := hf.integrableOn_compact (μ := (volume : Measure ℝ).prod (volume : Measure Torus2))
    (isCompact_Icc.prod isCompact_univ)
  have h' := h.mono_set (prod_mono Ioc_subset_Icc_self (Subset.refl (univ : Set Torus2)))
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using h'

private theorem rowsTwo_timeRegLrENorm_clm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hL : ∀ v, ‖L v‖ₑ ≤ ‖v‖ₑ) {T a : ℝ} {r : ℝ≥0∞}
    {f : ℝ → Torus2 → E} (ha : a < 0)
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) :
    timeRegLrENorm T a r (fun t x => L (f t x)) ≤ timeRegLrENorm T a r f := by
  have hLf : Integrable (Function.uncurry (fun t x => L (f t x)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) := L.integrable_comp hf
  rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hLf.aestronglyMeasurable, hLf.prod_left_ae⟩,
    timeRegLrENorm, ite_eq_left ha, ite_eq_left ⟨hf.aestronglyMeasurable, hf.prod_left_ae⟩]
  let G (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, f s x
  let H (t : ℝ) (x : Torus2) := ∫ s in (0 : ℝ)..t, L (f s x)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : H t =ᵐ[volume] fun x => L (G t x) := by
    filter_upwards [hf.prod_left_ae] with x hx
    have hx' : IntegrableOn (fun s => f s x) (Ioc 0 T) := hx
    exact L.intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (hx'.mono_set (Ioc_subset_Ioc_right ht.2)))
  have hLp (g : Torus2 → E) : eLpNorm (fun x => L (g x)) r volume ≤ eLpNorm g r volume := by
    by_cases hg : AEStronglyMeasurable g volume
    · exact eLpNorm_mono_enorm_ae (L.continuous.comp_aestronglyMeasurable hg)
        (Eventually.of_forall fun x => hL (g x))
    · rw [eLpNorm_of_not_aestronglyMeasurable hg]
      exact le_top
  change timeHolderLrENorm T (1 + a) r H ≤ timeHolderLrENorm T (1 + a) r G
  unfold timeHolderLrENorm
  refine add_le_add (iSup₂_le fun t ht => ?_) (iSup₂_le fun s hs => iSup₂_le fun t ht => ?_)
  · rw [eLpNorm_congr_ae (heq t ht)]
    exact le_iSup₂_of_le t ht (hLp (G t))
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨hs.1.trans ht.1.le, ht.2⟩
    have hdiff : H t - H s =ᵐ[volume] fun x => L ((G t - G s) x) := by
      filter_upwards [heq t ht', heq s hs] with x htx hsx
      simp only [Pi.sub_apply, map_sub, htx, hsx]
    rw [eLpNorm_congr_ae hdiff]
    refine le_iSup₂_of_le s hs (le_iSup₂_of_le t ht ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (hLp (G t - G s)) le_rfl

private theorem rowsTwo_forcing_estimates (T ϰ : ℝ) (D : EnhancedData 𝔤 V)
    (hθ : 0 < thetaOf ϰ) (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) :
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    ContinuousOn (Function.uncurry (D.derivative.connBracket)) s →
    ContinuousOn (Function.uncurry (D.derivative.higgsCurrentBracket)) s →
    ContinuousOn (Function.uncurry (D.derivative.mixedCurrent)) s →
    ContinuousOn (Function.uncurry (D.derivative.connHiggs)) s →
    ContinuousOn (Function.uncurry (D.derivative.higgsCurrentHiggs)) s →
    ContinuousOn (Function.uncurry (D.derivative.divConnMixed)) s →
    Integrable (Function.uncurry (dataRowForcing D))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod volume) ∧
    timeRegLrENorm T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ)) (dataRowForcing D) ≤
      2 * rowsTwo_derivativeSize ϰ T D := by
  intro s h₁ h₂ h₃ h₄ h₅ h₆
  let A := D.derivative
  let f₁ := fun t x => yInl (V := V) (A.connBracket t x)
  let f₂ := fun t x => yInl (V := V) (A.higgsCurrentBracket t x)
  let f₃ := fun t x => yInl (V := V) (A.mixedCurrent t x)
  let f₄ := fun t x => yInr (𝔤 := 𝔤) (A.connHiggs t x)
  let f₅ := fun t x => yInr (𝔤 := 𝔤) (A.higgsCurrentHiggs t x)
  let f₆ := fun t x => yInr (𝔤 := 𝔤) (A.divConnMixed t x)
  have hEq : dataRowForcing D = f₁ + f₂ + (2 : ℝ) • f₃ +
      ((2 : ℝ) • f₄ + (2 : ℝ) • f₅ + (-2 : ℝ) • f₆) := by
    funext t x
    simp [dataRowForcing, A, f₁, f₂, f₃, f₄, f₅, f₆, sub_eq_add_neg]
  rw [hEq]
  constructor
  · have hc₁ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₁
    have hc₂ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₂
    have hc₃ := (yInl (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₃
    have hc₄ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₄
    have hc₅ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₅
    have hc₆ := (yInr (𝔤 := 𝔤) (V := V)).continuous.comp_continuousOn h₆
    exact rowsTwo_integrable_of_continuousOn
      (((hc₁.add hc₂).add (hc₃.const_smul (2 : ℝ))).add
        (((hc₄.const_smul (2 : ℝ)).add (hc₅.const_smul (2 : ℝ))).add (hc₆.const_smul (-2 : ℝ))))
  let a := -thetaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  let N := timeRegLrENorm (E := Y) T a r
  let Nc := timeRegLrENorm (E := OneFormVal 𝔤) T a r
  let Nh := timeRegLrENorm (E := V) T a r
  have hl (u : OneFormVal 𝔤) : ‖yInl (V := V) u‖ₑ ≤ ‖u‖ₑ := by
    change ‖WithLp.toLp 2 (u, (0 : V))‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inl, le_refl]
  have hh (v : V) : ‖yInr (𝔤 := 𝔤) v‖ₑ ≤ ‖v‖ₑ := by
    change ‖WithLp.toLp 2 ((0 : OneFormVal 𝔤), v)‖ₑ ≤ _
    simp only [enorm_eq_nnnorm, WithLp.nnnorm_toLp_inr, le_refl]
  have hNc {f : ℝ → Torus2 → OneFormVal 𝔤} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInl (V := V) (f t x)) ≤ Nc f :=
    rowsTwo_timeRegLrENorm_clm_le _ hl (neg_neg_of_pos hθ) (rowsTwo_integrable_of_continuousOn hf)
  have hNh {f : ℝ → Torus2 → V} (hf : ContinuousOn (Function.uncurry f) s) :
      N (fun t x => yInr (𝔤 := 𝔤) (f t x)) ≤ Nh f :=
    rowsTwo_timeRegLrENorm_clm_le _ hh (neg_neg_of_pos hθ) (rowsTwo_integrable_of_continuousOn hf)
  have hNadd (f g : ℝ → Torus2 → Y) : N (f + g) ≤ N f + N g := timeRegLrENorm_add_le T a hr f g
  have hNtwo (f : ℝ → Torus2 → Y) : N ((2 : ℝ) • f) = 2 * N f := by
    dsimp only [N]
    rw [timeRegLrENorm_smul]
    norm_num [enorm_eq_nnnorm]
  have hNneg (f : ℝ → Torus2 → Y) : N ((-2 : ℝ) • f) = 2 * N f := by
    dsimp only [N]
    rw [timeRegLrENorm_smul]
    norm_num [enorm_eq_nnnorm, nnnorm_neg]
  let L₁ := Nc A.connBracket
  let L₂ := Nc A.higgsCurrentBracket
  let L₃ := Nc A.mixedCurrent
  let L₄ := Nh A.connHiggs
  let L₅ := Nh A.higgsCurrentHiggs
  let L₆ := Nh A.divConnMixed
  have hTwo (x : ℝ≥0∞) : x ≤ 2 * x := by
    simpa only [one_mul] using mul_le_mul' (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (le_refl x)
  have hLeft : N (f₁ + f₂ + (2 : ℝ) • f₃) ≤ 2 * L₁ + 2 * L₂ + 2 * L₃ := by
    apply (hNadd _ _).trans
    rw [hNtwo]
    exact add_le_add ((hNadd _ _).trans (add_le_add ((hNc h₁).trans (hTwo L₁))
      ((hNc h₂).trans (hTwo L₂)))) (mul_le_mul' le_rfl (hNc h₃))
  have hRight : N ((2 : ℝ) • f₄ + (2 : ℝ) • f₅ + (-2 : ℝ) • f₆) ≤
      2 * L₄ + 2 * L₅ + 2 * L₆ := by
    apply (hNadd _ _).trans
    rw [hNneg]
    refine add_le_add ((hNadd _ _).trans ?_) (mul_le_mul' le_rfl (hNh h₆))
    rw [hNtwo, hNtwo]
    exact add_le_add (mul_le_mul' le_rfl (hNh h₄)) (mul_le_mul' le_rfl (hNh h₅))
  calc
    _ ≤ (2 * L₁ + 2 * L₂ + 2 * L₃) + (2 * L₄ + 2 * L₅ + 2 * L₆) :=
      (hNadd _ _).trans (add_le_add hLeft hRight)
    _ = 2 * rowsTwo_derivativeSize ϰ T D := by
      dsimp only [rowsTwo_derivativeSize, L₁, L₂, L₃, L₄, L₅, L₆, Nc, Nh, A, a, r]
      ring

private theorem rowsTwo_timeReg_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T a : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f g : ℝ → Torus2 → E) :
    timeRegLrENorm T a r (f - g) ≤ timeRegLrENorm T a r f + timeRegLrENorm T a r g := by
  rw [sub_eq_add_neg]
  have h := timeRegLrENorm_add_le T a hr f (-g)
  rw [← neg_one_smul ℝ g, timeRegLrENorm_smul] at h
  simpa [enorm_eq_nnnorm] using h

private theorem rowsTwo_derivativeSize_sub_le (ϰ T : ℝ) (D D' : EnhancedData 𝔤 V)
    (hr : 1 ≤ ENNReal.ofReal (rOf ϰ)) :
    rowsTwo_derivativeSize ϰ T (rowsTwo_dataSub D D') ≤
      rowsTwo_derivativeSize ϰ T D + rowsTwo_derivativeSize ϰ T D' := by
  dsimp only [rowsTwo_derivativeSize, rowsTwo_dataSub]
  calc
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (rowsTwo_timeReg_sub_le hr _ _) (rowsTwo_timeReg_sub_le hr _ _))
      (rowsTwo_timeReg_sub_le hr _ _)) (rowsTwo_timeReg_sub_le hr _ _))
      (rowsTwo_timeReg_sub_le hr _ _)) (rowsTwo_timeReg_sub_le hr _ _)
    _ = _ := by ac_rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem rowsTwo_dataRow_sub (D D' : EnhancedData 𝔤 V) :
    dataRowForcing D - dataRowForcing D' = dataRowForcing (rowsTwo_dataSub D D') := by
  funext t x
  simp only [dataRowForcing, rowsTwo_dataSub, Pi.sub_apply, smul_sub, map_sub, map_add]
  abel

/-- Internal (G1, L8136–8137, L8173 and L10610). Data dependence of the enhanced derivative row. -/
theorem localMap_dataRow_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            (blockDuhamel K χ (dataRowForcing D) - blockDuhamel K χ (dataRowForcing D')) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D' := by
  filter_upwards [nlDataRow_le S] with C₀ hP
  filter_upwards [hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hP hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  have hθ : 0 < thetaOf ϰ := pow_pos hϰ.1 _
  have hθmax : thetaOf ϰ ≤ 1 / 2 := by
    unfold thetaOf
    exact (pow_le_pow_of_le_one hϰ.1.le hϰ₁ (by decide : 1 ≤ 16)).trans
      ((pow_one ϰ).le.trans hϰ.2.le)
  have hr := ENNReal.one_le_ofReal.mpr (one_le_rOf hϰ.1 hϰ₁)
  intro χ hχ
  obtain ⟨C, hC, hP⟩ := hP χ hχ
  refine ⟨1 / 128, by norm_num, le_rfl, C * 2, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' _ _ _ D D' hsize hsize' ξ ξ' h K
  let Δ := rowsTwo_dataSub D D'
  let dist := enhancedDataDistance S B ϰ T D D'
  let Q := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let b := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  let M := 1 + ξ + ξ' + h + R
  have hξ := hsize.trans_lt (ENNReal.ofReal_lt_top : b < ⊤)
  have hξ' := hsize'.trans_lt (ENNReal.ofReal_lt_top : b < ⊤)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := rowsTwo_continuousOn_of_size S B T ϰ
    (yKernel p' p) χ ρ m input hθmax hLc hLh hQc hQh hQm hξ
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := rowsTwo_continuousOn_of_size S B T ϰ
    (yKernel p' p) χ ρ m' input' hθmax hLc' hLh' hQc' hQh' hQm' hξ'
  obtain ⟨hf, hn⟩ := rowsTwo_forcing_estimates T ϰ D hθ hr h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨hf', hn'⟩ := rowsTwo_forcing_estimates T ϰ D' hθ hr h₁' h₂' h₃' h₄' h₅' h₆'
  obtain ⟨hfd, hnd⟩ := rowsTwo_forcing_estimates T ϰ Δ hθ hr
    (h₁.sub h₁') (h₂.sub h₂') (h₃.sub h₃') (h₄.sub h₄') (h₅.sub h₅') (h₆.sub h₆')
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  let N' := timeRegLrENorm (E := Y) T (-thetaOf ϰ) (ENNReal.ofReal (rOf ϰ))
  have hEst (f : ℝ → Torus2 → Y)
      (hf : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume)) :
      N f ≤ ENNReal.ofReal C * Q * N' f :=
    hP f hT hTmax hFlow hLoss hp (Or.inl hq) hf
  have hFin (f : ℝ → Torus2 → Y) (A : EnhancedData 𝔤 V)
      (hf : Integrable (Function.uncurry f) ((volume.restrict (Ioc (0 : ℝ) T)).prod volume))
      (hn : N' f ≤ 2 * rowsTwo_derivativeSize ϰ T A)
      (hA : enhancedDataSize S B ϰ T A ≠ ⊤) : N f ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * Q * (2 * enhancedDataSize S B ϰ T A ^ 3))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.pow_ne_top hA)))
      ((hEst f hf).trans ?_)
    exact mul_le_mul' le_rfl (hn.trans (mul_le_mul' le_rfl
      (rowsTwo_cube_le (rowsTwo_derivativeSize_root_le S B ϰ T A))))
  refine rowsTwo_block_le S B T ϰ K χ _ _ (dataRowForcing Δ) _
    (hFin _ D hf hn hξ.ne) (hFin _ D' hf' hn' hξ'.ne) ?_ ?_
  · have hΔroot : rowsTwo_derivativeSize ϰ T Δ ^ (1 / 3 : ℝ) ≤ dist :=
      rowsTwo_derivativeSize_root_le S B ϰ T Δ
    have hΔraw : rowsTwo_derivativeSize ϰ T Δ ≤ (ξ + ξ') ^ 3 := by
      refine (rowsTwo_derivativeSize_sub_le ϰ T D D' hr).trans ?_
      refine (add_le_add (rowsTwo_cube_le (rowsTwo_derivativeSize_root_le S B ϰ T D))
        (rowsTwo_cube_le (rowsTwo_derivativeSize_root_le S B ϰ T D'))).trans ?_
      calc
        ξ ^ 3 + ξ' ^ 3 = ξ ^ 2 * ξ + ξ' ^ 2 * ξ' := by ring
        _ ≤ (ξ + ξ') ^ 2 * ξ + (ξ + ξ') ^ 2 * ξ' := add_le_add
          (mul_le_mul' (pow_le_pow_left' le_self_add 2) le_rfl)
          (mul_le_mul' (pow_le_pow_left' le_add_self 2) le_rfl)
        _ = (ξ + ξ') ^ 3 := by ring
    have hΔsmall := ENNReal.rpow_le_rpow hΔraw (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hΔsmall
    norm_num at hΔsmall
    have hΔ : rowsTwo_derivativeSize ϰ T Δ ≤ (ξ + ξ') ^ 2 * dist := by
      refine (le_of_eq ?_).trans (mul_le_mul' (pow_le_pow_left' hΔsmall 2) hΔroot)
      rw [← pow_succ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    obtain ⟨hb, hQ⟩ := rowsTwo_time hT (hTmax.trans (by norm_num)) hϰ
    have hM : 1 ≤ M := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have hξM : ξ + ξ' ≤ M := by
      dsimp only [M]
      rw [add_assoc 1 ξ ξ']
      exact (le_add_right (show ξ + ξ' ≤ 1 + (ξ + ξ') from le_add_self) :
        ξ + ξ' ≤ 1 + (ξ + ξ') + h).trans le_self_add
    have hM' : (ξ + ξ') ^ 2 ≤ M ^ 3 := by
      rw [show M ^ 3 = M ^ 2 * M by ring]
      exact (pow_le_pow_left' hξM 2).trans (le_mul_of_one_le_right' hM)
    refine (hEst _ hfd).trans ?_
    change _ ≤ ENNReal.ofReal (C * 2) * b * M ^ 3 * dist
    calc
      _ ≤ ENNReal.ofReal C * b * (2 * (M ^ 3 * dist)) :=
        mul_le_mul' (mul_le_mul' le_rfl (hQ.trans hb))
          (hnd.trans (mul_le_mul' le_rfl (hΔ.trans (mul_le_mul' hM' le_rfl))))
      _ = _ := by rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat]; ring
  · intro t _ x
    exact congrFun (congrFun (rowsTwo_dataRow_sub D D') t) x

private noncomputable def rowsTwo_powerSym (L : Y₃ →ₗ[ℝ] Y) : Y₃ →ₗ[ℝ] Y :=
  L + L.comp (TensorProduct.rightComm ℝ Y Y Y).toLinearMap +
    L.comp ((TensorProduct.assoc ℝ Y Y Y).symm.toLinearMap.comp
      (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y).toLinearMap)

private noncomputable def rowsTwo_powerTri (L : Y₃ →ₗ[ℝ] Y) (a b c : Y) : Y :=
  L ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c)

private theorem rowsTwo_powerExpansion (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V) (w s : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let g := linSum T (m + 1) D.ansatz.linear
    let σ := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
    let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
    let tri := rowsTwo_powerTri L
    powerRowForcing S σ (g + w) s t x =
      L (D.powerThree t x) + rowsTwo_powerSym L (D.powerTwo t x ⊗ₜ[ℝ] w t x) +
        (tri (g t x) (w t x) (w t x) + tri (w t x) (g t x) (w t x) +
          tri (w t x) (w t x) (g t x)) +
        (tri (w t x) (w t x) (w t x) - tri (s t x) (s t x) (s t x)) := by
  intro D g σ L tri
  rw [localPowerRow_eq_wickCubic]
  simpa only [L, tri, rowsTwo_powerSym, rowsTwo_powerTri, LinearMap.add_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply, Finset.sum_sub_distrib,
    Pi.add_apply] using! wickCubic_expand σ L (g t x) (w t x) (s t x)

/-- Internal (G8, L8155–8158, L8186–8188 and L10610). Pointwise power-row difference in whole
Wick entries and polarised cubic terms. -/
theorem localPowerRow_dataDifference_expansion (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m m' : ℕ)
    (input input' : EnhancedAnsatz 𝔤 V) (w w' s : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
    let g := linSum T (m + 1) D.ansatz.linear
    let g' := linSum T (m' + 1) D'.ansatz.linear
    let σ := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
    let σ' := sigmaSq ρ (((2 : ℝ) ^ m')⁻¹)
    let L : Y₃ →ₗ[ℝ] Y := ∑ i : Fin 4, localPowerTensorMap S i
    let sym (z : Y₃) := L z + L (TensorProduct.rightComm ℝ Y Y Y z) +
      L ((TensorProduct.assoc ℝ Y Y Y).symm (TensorProduct.comm ℝ (Y ⊗[ℝ] Y) Y z))
    let tri (a b c : Y) := L ((a ⊗ₜ[ℝ] b) ⊗ₜ[ℝ] c)
    let mix (a b c : Y) := tri a b c + tri b a c + tri b c a
    let G := g t x
    let G' := g' t x
    let W := w t x
    let W' := w' t x
    let δ := W - W'
    powerRowForcing S σ (g + w) s t x - powerRowForcing S σ' (g' + w') s t x =
      L (D.powerThree t x - D'.powerThree t x) +
        sym ((D.powerTwo t x - D'.powerTwo t x) ⊗ₜ[ℝ] W) +
        sym (D'.powerTwo t x ⊗ₜ[ℝ] δ) +
        (mix (G - G') W W + mix G' δ W + mix G' W' δ) +
        (tri δ W W + tri W' δ W + tri W' W' δ) := by
  intro D D' g g' σ σ' L sym tri mix G G' W W' δ
  have h₁ := rowsTwo_powerExpansion S B ϰ T K₀ χ ρ m input w s t x
  have h₂ := rowsTwo_powerExpansion S B ϰ T K₀ χ ρ m' input' w' s t x
  dsimp only at h₁ h₂
  rw [show powerRowForcing S σ (g + w) s t x = _ from h₁,
    show powerRowForcing S σ' (g' + w') s t x = _ from h₂]
  change
    L (D.powerThree t x) + rowsTwo_powerSym L (D.powerTwo t x ⊗ₜ[ℝ] W) +
      mix G W W + (tri W W W - tri (s t x) (s t x) (s t x)) -
    (L (D'.powerThree t x) + rowsTwo_powerSym L (D'.powerTwo t x ⊗ₜ[ℝ] W') +
      mix G' W' W' + (tri W' W' W' - tri (s t x) (s t x) (s t x))) = _
  change _ = L (D.powerThree t x - D'.powerThree t x) +
    rowsTwo_powerSym L ((D.powerTwo t x - D'.powerTwo t x) ⊗ₜ[ℝ] W) +
    rowsTwo_powerSym L (D'.powerTwo t x ⊗ₜ[ℝ] δ) +
    (mix (G - G') W W + mix G' δ W + mix G' W' δ) +
    (tri δ W W + tri W' δ W + tri W' W' δ)
  simp only [δ, mix, tri, TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
  abel

private theorem rowsTwo_continuousOn_tmul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set (ℝ × Torus2)} {f : ℝ × Torus2 → E} {g : ℝ × Torus2 → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => f z ⊗ₜ[ℝ] g z) s :=
  TensorProduct.continuous_tmul.comp_continuousOn (hf.prodMk hg)

private theorem rowsTwo_powerEntries_continuous (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K₀ : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m : ℕ)
    (input : EnhancedAnsatz 𝔤 V)
    (hc : VanishesEarly T (1 / 16) input.linearConn)
    (hh : VanishesEarly T (1 / 16) input.linearHiggs) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let s := Icc (0 : ℝ) T ×ˢ (univ : Set Torus2)
    enhancedDataSize S B ϰ T D < ⊤ →
    ContinuousOn (Function.uncurry D.powerTwo) s ∧
      ContinuousOn (Function.uncurry D.powerThree) s := by
  intro D s hD
  have hlin := (rowsTwo_linear_le S B T ϰ D).1.trans_lt
    ((rowsTwo_linear_le S B T ϰ D).2.trans_lt hD)
  let G := Function.uncurry (linSum T (m + 1) D.ansatz.linear)
  have hg : ContinuousOn G s := by
    change ContinuousOn (fun z : ℝ × Torus2 =>
      ∑ j ∈ cappedScales T (m + 1), D.ansatz.linear j z.1 z.2) s
    refine continuousOn_finsetSum _ fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    have hn := ((solNorm_le_iff _ _ _).1 le_rfl j hj').trans_lt hlin
    refine (rowsTwo_continuousOn_block
      (c := (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2) (by positivity) hn.ne fun t ht he => ?_).1
    funext x
    by_cases hcap : j ≤ m + 1 <;>
      simp [D, makeEnhancedData, EnhancedAnsatz.linear, hcap, hc j hj' t ht he, hh j hj' t ht he]
  let σ := sigmaSq ρ (((2 : ℝ) ^ m)⁻¹)
  let e := stdOrthonormalBasis ℝ Y
  let tensorCubicNormedSpace : NormedSpace ℝ Y₃ :=
    (TensorProduct.instInnerProductSpace (𝕜 := ℝ)).toNormedSpace
  have hcubic := rowsTwo_continuousOn_tmul (rowsTwo_continuousOn_tmul hg hg) hg
  have hterm (i : Fin (Module.finrank ℝ Y)) : ContinuousOn (fun z =>
      ((e i ⊗ₜ[ℝ] e i) ⊗ₜ[ℝ] G z) + ((e i ⊗ₜ[ℝ] G z) ⊗ₜ[ℝ] e i) +
        ((G z ⊗ₜ[ℝ] e i) ⊗ₜ[ℝ] e i)) s := by
    have he : ContinuousOn (fun _ : ℝ × Torus2 => e i) s := continuousOn_const
    have hee : ContinuousOn (fun _ : ℝ × Torus2 => e i ⊗ₜ[ℝ] e i) s := continuousOn_const
    exact ((rowsTwo_continuousOn_tmul hee hg).add
      (rowsTwo_continuousOn_tmul (rowsTwo_continuousOn_tmul he hg) he)).add
        (rowsTwo_continuousOn_tmul (rowsTwo_continuousOn_tmul hg he) he)
  exact ⟨(rowsTwo_continuousOn_tmul hg hg).sub continuousOn_const,
    hcubic.sub ((continuousOn_finsetSum _ fun i _ => hterm i).const_smul σ)⟩

/-- Internal (G8, L8155–8158, L8186–8188 and L10610). Zero enhanced-data distance gives equal
power-row Duhamel blocks on the positive time interval, including non-summable remainders. -/
theorem localPowerRow_dataDifference_eqOn_of_zero (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ}
    (K₀ K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ) (m m' : ℕ)
    (input input' : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V)
    (hT : 0 < T) (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : VanishesEarly T (1 / 16) input.linearConn)
    (hh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hc' : VanishesEarly T (1 / 16) input'.linearConn)
    (hh' : VanishesEarly T (1 / 16) input'.linearHiggs) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
    let F (A : EnhancedData 𝔤 V) (k : ℕ) :=
      powerRowForcing S (sigmaSq ρ (((2 : ℝ) ^ k)⁻¹))
        (linSum T (k + 1) A.ansatz.linear + blockSum T (localW Sd hd A u))
        (blockSum T (localDetY Sd hd))
    enhancedDataSize S B ϰ T D < ⊤ → enhancedDataSize S B ϰ T D' < ⊤ →
    enhancedDataDistance S B ϰ T D D' = 0 →
    ∀ j, EqOn (blockDuhamel K χ (F D m) j) (blockDuhamel K χ (F D' m') j) (Ioc 0 T) := by
  intro D D' F hD hD' hz j t ht
  let Δ := rowsTwo_dataSub D D'
  let κ := kappaOf ϰ
  let r := ENNReal.ofReal (rOf ϰ)
  have hΔ : enhancedDataSize S B ϰ T Δ = 0 := hz
  have hk : 0 ≤ κ := pow_nonneg hϰ.1.le _
  have hk' : κ ≤ 1 / 2 := by
    exact (pow_le_pow_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : 1 ≤ 64)).trans
      ((pow_one ϰ).le.trans hϰ.2.le)
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mpr (one_le_rOf hϰ.1 (hϰ.2.le.trans (by norm_num)))
  have h₂ : timeRegLrENorm T (-κ) r Δ.powerTwo = 0 := by
    have hroot : timeRegLrENorm T (-κ) r Δ.powerTwo ^ (1 / 2 : ℝ) ≤
        enhancedDataSize S B ϰ T Δ := le_add_self.trans le_self_add
    rw [hΔ] at hroot
    exact nonpos_iff_eq_zero.mp (by simpa using rowsTwo_square_le hroot)
  have h₃ : timeRegLrENorm T (-3 * κ / 2) r Δ.powerThree = 0 := by
    have hroot : timeRegLrENorm T (-3 * κ / 2) r Δ.powerThree ^ (1 / 3 : ℝ) ≤
        enhancedDataSize S B ϰ T Δ := le_add_self
    rw [hΔ] at hroot
    exact nonpos_iff_eq_zero.mp (by simpa using rowsTwo_cube_le hroot)
  obtain ⟨hP, hQ⟩ := rowsTwo_powerEntries_continuous S B ϰ T K₀ χ ρ m input hc hh hD
  obtain ⟨hP', hQ'⟩ := rowsTwo_powerEntries_continuous S B ϰ T K₀ χ ρ m' input' hc' hh' hD'
  have hPe := schauderAeZero_of_timeReg_eq_zero hT (by linarith : -1 < -κ) (by linarith)
    hr (rowsTwo_integrable_of_continuousOn (f := Δ.powerTwo) (hP.sub hP')) h₂
  have hQe := schauderAeZero_of_timeReg_eq_zero hT (by linarith : -1 < -3 * κ / 2) (by linarith)
    hr (rowsTwo_integrable_of_continuousOn (f := Δ.powerThree) (hQ.sub hQ')) h₃
  let J := max (m + 1) (m' + 1)
  have hlin := rowsTwo_linSum_promote (T := T) (J' := J) (le_max_left _ _) D.ansatz.linear
    (fun _ => rowsTwo_cap S B ϰ T K₀ χ ρ m input)
  have hlin' := rowsTwo_linSum_promote (T := T) (J' := J) (le_max_right _ _) D'.ansatz.linear
    (fun _ => rowsTwo_cap S B ϰ T K₀ χ ρ m' input')
  rw [schauderCylinder, Measure.restrict_prod_eq_prod_univ] at hPe hQe
  let μ : Measure (ℝ × Torus2) := (volume : Measure ℝ).prod volume
  have hμ : μ.restrict (Ioo 0 t ×ˢ univ) ≤ μ.restrict (Ioc 0 T ×ˢ univ) :=
    Measure.restrict_mono_set μ (prod_mono
      (fun _ hs => ⟨hs.1, hs.2.le.trans ht.2⟩) Subset.rfl)
  funext x
  unfold blockDuhamel dyadicDuhamel
  apply integral_congr_ae
  filter_upwards [ae_mono hμ hPe, ae_mono hμ hQe,
    ae_restrict_mem (μ := μ) (measurableSet_Ioo.prod MeasurableSet.univ)] with z hp hq hz'
  congr 1
  have hPz : D.powerTwo z.1 z.2 - D'.powerTwo z.1 z.2 = 0 := hp
  have hQz : D.powerThree z.1 z.2 - D'.powerThree z.1 z.2 = 0 := hq
  have ht' : z.1 ∈ Ioc 0 T := ⟨hz'.1.1, hz'.1.2.le.trans ht.2⟩
  have hag k (hk : lowDyadicScale T ≤ d k) := rowsTwo_agree S B D D' Sd hd u hz hk ht'
  have hg : linSum T (m + 1) D.ansatz.linear z.1 z.2 =
      linSum T (m' + 1) D'.ansatz.linear z.1 z.2 := by
    rw [hlin, hlin']
    exact Finset.sum_congr rfl fun k hk => congrFun (hag k (Finset.mem_filter.mp hk).2).1 z.2
  have hw : blockSum T (localW Sd hd D u) z.1 z.2 = blockSum T (localW Sd hd D' u) z.1 z.2 :=
    tsum_congr fun k => congrFun (hag k k.property).2 z.2
  dsimp only [D, D'] at hPz hQz hg
  apply sub_eq_zero.mp
  rw [show F D m z.1 z.2 - F D' m' z.1 z.2 = _ from
    localPowerRow_dataDifference_expansion S B ϰ T K₀ χ ρ m m' input input'
      (blockSum T (localW Sd hd D u)) (blockSum T (localW Sd hd D' u))
      (blockSum T (localDetY Sd hd)) z.1 z.2]
  simp only [hPz, hQz, hg, hw, sub_self, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    map_zero, add_zero]

end YangMillsGlobal.Proofs
