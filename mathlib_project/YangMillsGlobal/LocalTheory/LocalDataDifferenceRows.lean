/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.LocalTheory.LocalMap

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.FixedPoint
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalMapRows
import YangMillsGlobal.LocalTheory.NonlinearNonresonant
import YangMillsGlobal.LocalTheory.NonlinearStochasticLow
import YangMillsGlobal.LocalTheory.NonlinearTotalDerivative
import YangMillsGlobal.LocalTheory.NonlinearXTerms
import YangMillsGlobal.LocalTheory.NonlinearYHighHigh
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms

/-!
# Data differences for the X rows and the linear pair rows

The estimates compare two whole enhanced data packets at possibly different cutoffs,
with the deterministic blocks and unknown fixed.

Source `Yang-Mills_Global.tex`, L8136–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

/-! ## Input norms and the whole-entry differences -/

private theorem dataRows_solNorm_pair_le (S : YMHSetting n 𝔤 V)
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
private theorem dataRows_solNorm_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) :
    solNorm act B T α η (0 : ℕ → ℝ → Torus2 → E) = 0 :=
  le_antisymm ((solNorm_le_iff α η _).2 fun j _ =>
    (solBlockNorm_zero α η ((2 : ℝ) ^ j)).le) bot_le

omit [FiniteDimensional ℝ 𝔤] in
private theorem dataRows_norm_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α α' η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ α') (hη : η ≤ η')
    (z : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η z ≤ solNorm act B T α' η' z := by
  refine (solNorm_le_iff α η z).2 fun j hj => ?_
  refine (solBlockNorm_mono_eta α _ _ hη hT).trans ?_
  refine (solBlockNorm_mono_alpha η' _ _ hα (one_le_pow₀ (by norm_num))).trans ?_
  exact (solNorm_le_iff α' η' z).1 le_rfl j hj

private theorem dataRows_early (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (χ ρ : ℝ → ℝ) (m : ℕ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (input : EnhancedAnsatz 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hc : VanishesEarly T (1 / 16) input.linearConn)
    (hh : VanishesEarly T (1 / 16) input.linearHiggs)
    (hqc : VanishesEarly T (1 / 16) input.quadraticConn)
    (hqh : VanishesEarly T (1 / 16) input.quadraticHiggsCurrent)
    (hqm : VanishesEarly T (1 / 16) input.quadraticMixed)
    (hs : VanishesEarly T (1 / 16) Sd) (hd' : VanishesEarly T (1 / 16) hd) :
    let D := makeEnhancedData S B ϰ T K χ ρ m input
    VanishesEarly T (1 / 16) D.ansatz.linear ∧
    VanishesEarly T (1 / 16) (localDetY Sd hd) ∧
    (∀ {R u}, u ∈ localBall S B T ϰ R (1 / 16) → VanishesEarly T (1 / 16) (localRemY D u)) ∧
    (∀ {R u}, u ∈ localBall S B T ϰ R (1 / 16) → VanishesEarly T (1 / 16) (localSmoothY u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj t ht he
    funext x
    by_cases hcap : j ≤ m + 1
    · simp only [EnhancedAnsatz.linear, makeEnhancedData, map_sub, Fin.sum_univ_two,
        Fin.isValue, smul_add, map_sum, ite_smul, zero_smul, hcap, ↓reduceIte,
        hc j hj t ht he, Pi.zero_apply, map_zero, hh j hj t ht he, add_zero]
    · simp only [EnhancedAnsatz.linear, makeEnhancedData, map_sub, Fin.sum_univ_two,
        Fin.isValue, smul_add, map_sum, ite_smul, zero_smul, hcap, ↓reduceIte,
        Pi.zero_apply, map_zero, add_zero]
  · intro j hj t ht he
    funext x
    simp only [localDetY, hs j hj t ht he, Pi.zero_apply, map_zero, hd' j hj t ht he, add_zero]
  · intro R u hu j hj t ht he
    obtain ⟨_, hw, hb, hx, hy, hz⟩ := hu
    have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp only [localRemY, makeEnhancedData, map_sub, Fin.sum_univ_two, Fin.isValue, smul_add,
      map_sum, ite_smul, zero_smul, hqc j hj t ht he, Pi.zero_apply, hqh j hj t ht he, add_zero,
      hw j t hout, hb j t hout, hy j t hout, map_zero, hqm j hj t ht he, hx j t hout, hz j t hout]
  · intro R u hu j _ t _ he
    have hout : ¬ lowDyadicScale T ≤ (2 : ℝ) ^ j ∨
        t ≤ (1 / 16) / ((2 : ℝ) ^ j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp only [localSmoothY, hu.2.2.2.2.1 j t hout, Pi.zero_apply, map_zero,
      hu.2.2.2.2.2 j t hout, add_zero]

private theorem dataRows_det_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ α η : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (hm : (α, η) ∈
      let κ := kappaOf ϰ
      [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
        (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
        (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]) :
    solNorm (yAct S) B T α η (localDetY Sd hd) ≤ detBlockSize S B T ϰ Sd hd := by
  refine (dataRows_solNorm_pair_le S B T α η Sd hd).trans ?_
  let f (p : ℝ × ℝ) :=
    solNorm (oneFormAct S.bracket) B T p.1 p.2 Sd + solNorm (higgsAct S) B T p.1 p.2 hd
  change f (α, η) ≤ _
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := f) hm)
private theorem dataRows_linear_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ) (D : EnhancedData 𝔤 V) :
    solNorm (yAct S) B T (-kappaOf ϰ) 0 D.ansatz.linear ≤
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ∧
    modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear ≤
      enhancedDataSize S B ϰ T D := by
  refine ⟨(solNorm_le_iff _ _ _).2 fun j hj =>
    le_self_add.trans ((modSolNorm_le_iff ϰ _ D.ansatz.linear).1 le_rfl j hj), ?_⟩
  unfold enhancedDataSize
  repeat' (first | exact le_rfl | apply le_add_right)

private theorem dataRows_covD_sub (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {v w : Torus2 → Y} (hv : Differentiable ℝ (v ∘ torusProj))
    (hw : Differentiable ℝ (w ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD (yAct S) A i (v - w) x = covD (yAct S) A i v x - covD (yAct S) A i w x := by
  have hvw : Differentiable ℝ ((v - w) ∘ torusProj) := hv.sub hw
  have h := covD_add_of_differentiable (yAct S) A hvw hw i x
  change covD (yAct S) A i (v - w + w) x = _ at h
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem dataRows_square_le {v a : ℝ≥0∞} (h : v ^ (1 / 2 : ℝ) ≤ a) : v ≤ a ^ 2 := by
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at hs

private theorem dataRows_root_bound {v a b dist : ℝ≥0∞}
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

private theorem dataRows_quadratic_roots (S : YMHSetting n 𝔤 V)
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
private theorem dataRows_solNorm_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T α η : ℝ) (f g : ℕ → ℝ → Torus2 → E) :
    solNorm act B T α η (f - g) ≤ solNorm act B T α η f + solNorm act B T α η g := by
  refine (solNorm_le_iff α η (f - g)).2 fun j hj => ?_
  exact (solBlockNorm_sub_le α η (d j) (f j) (g j)).trans
    (add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj))


private theorem dataRows_entryDiff_le (S : YMHSetting n 𝔤 V)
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
  let Δ : EnhancedData 𝔤 V :=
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
  obtain ⟨hc, hh, hm⟩ := dataRows_quadratic_roots S B ϰ T D
  obtain ⟨hc', hh', hm'⟩ := dataRows_quadratic_roots S B ϰ T D'
  obtain ⟨hcd, hhd, hmd⟩ := dataRows_quadratic_roots S B ϰ T Δ
  have hlin : Δ.ansatz.linear = D.ansatz.linear - D'.ansatz.linear := by
    funext j t x
    simp only [Δ, EnhancedAnsatz.linear, Pi.sub_apply, map_sub, sub_add_sub_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlin]
    exact (enhancedDataSize_linear_and_para_le S B ϰ T Δ 0 0).1
  · exact dataRows_root_bound ((dataRows_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (dataRows_square_le hc) (dataRows_square_le hc'))) hcd
  · exact dataRows_root_bound ((dataRows_solNorm_sub_le A B T α 0 _ _).trans
      (add_le_add (dataRows_square_le hh) (dataRows_square_le hh'))) hhd
  · exact dataRows_root_bound ((dataRows_solNorm_sub_le H B T α 0 _ _).trans
      (add_le_add (dataRows_square_le hm) (dataRows_square_le hm'))) hmd

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataRows_sub_eq (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) :
    localW Sd hd D u - localW Sd hd D' u =
      localRemY D u - localRemY D' u := by
  funext j t x
  exact add_sub_add_left_eq_sub _ _ _

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataRows_remSub_eq (D D' : EnhancedData 𝔤 V) (u : LocalUnknowns 𝔤 V) :
    localRemY D u - localRemY D' u =
      localDetY
        ((D.ansatz.quadraticConn - D'.ansatz.quadraticConn) +
          (D.ansatz.quadraticHiggsCurrent - D'.ansatz.quadraticHiggsCurrent))
        (D.ansatz.quadraticMixed - D'.ansatz.quadraticMixed) := by
  funext j t x
  simp only [localRemY, localDetY, Pi.add_apply, Pi.sub_apply, map_sub, map_add]
  abel

private theorem dataRows_quadratic_le (S : YMHSetting n 𝔤 V)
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
  exact ⟨dataRows_norm_shift _ B hT hα hη, dataRows_norm_shift _ B hT hα hη⟩

private theorem dataRows_remNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) {R : ℝ≥0∞} (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
    let ξ := enhancedDataSize S B ϰ T D
    Z (localRemY D u) ≤ 3 * ξ ^ 2 + 5 * R := by
  intro Z ξ
  obtain ⟨hc, hh, hm⟩ := dataRows_quadratic_roots S B ϰ T D
  obtain ⟨hshiftA, hshiftH⟩ := dataRows_quadratic_le S B hT hϰ
  have hη : -lambdaOf ϰ ≤ 0 := neg_nonpos.mpr (pow_nonneg hϰ.1.le _)
  have hreg₁ : 0 ≤ reg1Of ϰ := pow_nonneg hϰ.1.le _
  have hreg₂ : 0 ≤ reg2Of ϰ := pow_nonneg hϰ.1.le _
  have hα : 1 - reg1Of ϰ ≤ 1 + reg2Of ϰ := by linarith
  have hb := hu.1
  simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff, and_assoc] at hb
  obtain ⟨hw, hb, hx, hy, hz⟩ := hb
  have hw' := (dataRows_norm_shift _ B hT le_rfl hη _).trans hw
  have hb' := (dataRows_norm_shift _ B hT le_rfl hη _).trans hb
  have hx' := (dataRows_norm_shift _ B hT le_rfl hη _).trans hx
  have hy' := (dataRows_norm_shift _ B hT hα le_rfl _).trans hy
  have hz' := (dataRows_norm_shift _ B hT hα le_rfl _).trans hz
  refine (dataRows_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine le_trans ?_ (show (ξ ^ 2 + ξ ^ 2 + R + R + R) + (ξ ^ 2 + R + R) ≤ _ from ?_)
  · apply add_le_add
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hy')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hb')
      refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hw')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftA _).trans (dataRows_square_le hc))
          ((hshiftA _).trans (dataRows_square_le hh)))
    · refine (solNorm_add_le _ _ _ _).trans (add_le_add ?_ hz')
      exact (solNorm_add_le _ _ _ _).trans
        (add_le_add ((hshiftH _).trans (dataRows_square_le hm)) hx')
  · apply le_of_eq
    ring

private theorem dataRows_remSubNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (hT : T ≤ 1)
    (hϰ : ϰ ∈ Ioo (0 : ℝ) (1 / 2)) (D D' : EnhancedData 𝔤 V)
    (u : LocalUnknowns 𝔤 V) :
    let ξ := enhancedDataSize S B ϰ T D
    let ξ' := enhancedDataSize S B ϰ T D'
    let dist := enhancedDataDistance S B ϰ T D D'
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ) (localRemY D u - localRemY D' u) ≤
      3 * ((ξ + ξ') * dist) := by
  intro ξ ξ' dist
  obtain ⟨_, hc, hh, hm⟩ := dataRows_entryDiff_le S B ϰ T D D'
  obtain ⟨hshiftA, hshiftH⟩ := dataRows_quadratic_le S B hT hϰ
  rw [dataRows_remSub_eq]
  refine (dataRows_solNorm_pair_le S B T _ _ _ _).trans ?_
  refine (add_le_add ((solNorm_add_le _ _ _ _).trans
    (add_le_add ((hshiftA _).trans hc) ((hshiftA _).trans hh))) ((hshiftH _).trans hm)).trans_eq ?_
  simp only [ξ, ξ', dist, show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, one_mul]

private theorem dataRows_agree (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {ϰ T : ℝ} (D D' : EnhancedData 𝔤 V)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V)
    (u : LocalUnknowns 𝔤 V) (h0 : enhancedDataDistance S B ϰ T D D' = 0)
    {j : ℕ} (hj : lowDyadicScale T ≤ d j) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    D.ansatz.linear j t = D'.ansatz.linear j t ∧
      localW Sd hd D u j t = localW Sd hd D' u j t := by
  obtain ⟨hg, hc, hh, hm⟩ := dataRows_entryDiff_le S B ϰ T D D'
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

private theorem dataRows_time {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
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

private theorem dataRows_finite {C b ξ ξ' h R dist : ℝ≥0∞} (hC : C ≠ 0) (hb : 1 ≤ b)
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

private theorem dataRows_polynomial (ξ ξ' h R dist : ℝ≥0∞) :
    let M := 1 + ξ + ξ' + h + R
    (h + (3 * ξ ^ 2 + 5 * R)) ≤ 9 * M ^ 2 ∧
      dist * (9 * M ^ 2) + ξ' * (3 * ((ξ + ξ') * dist)) ≤ 12 * M ^ 3 * dist := by
  intro M
  have h1 : 1 ≤ M :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hx : ξ ≤ M := le_add_self.trans
    (le_self_add.trans (le_self_add.trans le_self_add))
  have hxx' : ξ + ξ' ≤ M := by
    have hm : 1 + ξ + ξ' = 1 + (ξ + ξ') := add_assoc _ _ _
    dsimp only [M]
    rw [hm]
    exact le_add_self.trans (le_self_add.trans le_self_add)
  have hx' : ξ' ≤ M := le_add_self.trans hxx'
  have hh : h ≤ M := le_add_self.trans le_self_add
  have hr : R ≤ M := le_add_self
  have h2 : M ≤ M ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left' h1
  have h3 : M ^ 2 ≤ M ^ 3 := by
    rw [show M ^ 3 = M ^ 2 * M by ring]
    exact le_mul_of_one_le_right' h1
  have hgen {z : ℝ≥0∞} (hz : z ≤ M) : h + (3 * z ^ 2 + 5 * R) ≤ 9 * M ^ 2 := calc
    _ ≤ M ^ 2 + (3 * M ^ 2 + 5 * M ^ 2) :=
      add_le_add (hh.trans h2) (add_le_add (mul_le_mul_right (pow_le_pow_left' hz _) _)
        (mul_le_mul_right (hr.trans h2) _))
    _ = _ := by ring
  refine ⟨hgen hx, ?_⟩
  calc
    _ ≤ dist * (9 * M ^ 2) + M * (3 * (M * dist)) := by gcongr
    _ = 12 * M ^ 2 * dist := by ring
    _ ≤ _ := by gcongr

private theorem dataRows_slice (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T α η : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (z : ℕ → ℝ → Torus2 → Y)
    (hf : solNorm (yAct S) B T α η z ≠ ⊤) (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
    schauderSliceC1 T (z j) :=
  schauderSliceC1_of_solBlockNorm_lt_top S hB
    (((solNorm_le_iff α η z).1 le_rfl j hj).trans_lt (lt_top_iff_ne_top.mpr hf))

/-! ## The capped X rows -/

private theorem dataRows_cap (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (ϰ T : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) {k : ℕ} (hk : m + 1 < k) :
    (makeEnhancedData S B ϰ T K χ ρ m input).ansatz.linear k = 0 := by
  funext t x
  simp [makeEnhancedData, EnhancedAnsatz.linear, hk.not_ge]

private noncomputable def dataRows_directionForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (Q : Fin 2 → Bilin) (i : Fin 2) : ℝ → Torus2 → Y :=
  fun t x => ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
    Q i (W l t x) (linDeriv S B g i k t x)

private theorem dataRows_forcings_eq_sum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) :
    let F := dataRows_directionForcing S B T θ J g W
    xWhiteForcing S B T θ J g W = (∑ i, F (specificWhite S) i) ∧
    xBlackForcing S B T θ J g W = (∑ i, F (specificBlack S) i) ∧
    xHiggsForcing S B T θ J g W = (∑ i, F (specificPhi S) i) := by
  classical
  have hsplit (Q : Fin 2 → Bilin) (t : ℝ) (x : Torus2) :
      (∑ i, dataRows_directionForcing S B T θ J g W Q i) t x =
        ∑ k ∈ cappedScales T J, ∑ l ∈ lowScales T θ k,
          ∑ i, Q i (W l t x) (linDeriv S B g i k t x) := by
    simp only [Finset.sum_apply, dataRows_directionForcing]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hslot (w : Y) (v : Fin 2 → Y) (a : Fin 2)
      (f : Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) :
      (∑ i : Fin 2, ((if a = i then f else 0) w) (v i)) = f w (v a) := by
    have h (i : Fin 2) : ((if a = i then f else 0) w) (v i) =
        if i = a then f w (v a) else 0 := by
      by_cases hi : i = a
      · subst i
        simp
      · simp [hi, Ne.symm hi]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hExt {u v : Y} (hLie : ∀ i, specificLieSlot i u = specificLieSlot i v)
      (hHiggs : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
    exact Prod.ext (PiLp.ext hLie) hHiggs
  refine ⟨?_, ?_, ?_⟩
  · funext t x
    rw [hsplit]
    unfold xWhiteForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl,
        LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply, Finset.sum_sub_distrib]
      rw [hslot]
      simp only [LinearMap.sum_apply, specificBracket_apply]
      rfl
    · change _ = specificHiggsSlot (∑ i, specificWhite S i w (v i))
      simp only [map_sum, specificWhite, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xBlackForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    let w := W l t x
    let v := fun i => linDeriv S B g i k t x
    apply hExt
    · intro a
      change _ = specificLieSlot a (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificLieSlot (V := V) a (yInl z) = z a from fun _ => rfl]
      rw [hslot, specificBil_apply]
    · change _ = specificHiggsSlot (∑ i, specificBlack S i w (v i))
      simp only [map_sum, specificBlack, specificOneForm_apply,
        show ∀ z : OneFormVal 𝔤, specificHiggsSlot (V := V) (yInl z) = 0 from fun _ => rfl,
        Finset.sum_const_zero]
  · funext t x
    rw [hsplit]
    unfold xHiggsForcing
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
    rw [← map_sum, ← Finset.smul_sum]

private noncomputable def dataRows_xMap (S : YMHSetting n 𝔤 V) : Fin 3 → Fin 2 → Bilin :=
  ![specificWhite S, specificBlack S, specificPhi S]

private noncomputable def dataRows_xForcing (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (a : Fin 3) : ℝ → Torus2 → Y :=
  ∑ i, dataRows_directionForcing S B T θ J g W (dataRows_xMap S a) i

private theorem dataRows_promote (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T θ : ℝ) {J J' : ℕ} (hJJ : J ≤ J')
    (g W : ℕ → ℝ → Torus2 → Y) (hg : ∀ k, J < k → g k = 0) (Q : Fin 2 → Bilin) (i : Fin 2) :
    dataRows_directionForcing S B T θ J g W Q i =
      dataRows_directionForcing S B T θ J' g W Q i := by
  funext t x
  unfold dataRows_directionForcing
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnk => ?_)
  · simp only [cappedScales, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1.trans_le (Nat.succ_le_succ hJJ), hk.2⟩
  · have hlt : J < k := by
      have hadm := (Finset.mem_filter.mp hk).2
      by_contra! hle
      exact hnk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hadm⟩)
    simp [linDeriv, hg k hlt, covD, torusPartial]

private theorem dataRows_dyadic_sub (S : YMHSetting n 𝔤 V)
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

private theorem dataRows_project_row {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (F F' : ℝ → Torus2 → Y) (bound : ℝ≥0∞)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y →L[ℝ] E)
    (hL : ∀ (j : ℝ) (z : ℝ → Torus2 → Y),
      solBlockNorm act B T (1 - reg1Of ϰ) 0 j (fun t x => L (z t x)) ≤
        solBlockNorm (yAct S) B T (1 - reg1Of ϰ) 0 j z) :
    let N := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
    N F ≠ ⊤ → N F' ≠ ⊤ → N (F - F') ≤ bound →
    solNorm act B T (1 - reg1Of ϰ) 0
        ((localBlockGuard T (1 / 16) fun j t x =>
          L (dyadicDuhamel K χ ((2 : ℝ) ^ j) F t x)) -
        (localBlockGuard T (1 / 16) fun j t x =>
          L (dyadicDuhamel K χ ((2 : ℝ) ^ j) F' t x))) ≤ bound := by
  intro N hu hu' hDiff
  let α := 1 - reg1Of ϰ
  let γ := -1 - reg1Of ϰ
  let row f j t x := L (dyadicDuhamel K χ ((2 : ℝ) ^ j) f t x)
  let guarded f := localBlockGuard T (1 / 16) (row f)
  change solNorm act B T α 0 (guarded F - guarded F') ≤ bound
  refine (solNorm_le_iff α 0 _).2 fun j hj => ?_
  have hguard (f : ℝ → Torus2 → Y) : EqOn (guarded f j) (row f j) (Ioc 0 T) :=
    localBlockGuard_eq_on_Ioc_of_early hj fun s _ hs => funext fun x =>
      (congrArg L (dyadicDuhamel_eq_zero_of_le hχ K _ f
        (by simpa only [div_div] using hs) x)).trans L.map_zero
  have hd t (ht : t ∈ Ioc (0 : ℝ) T) : (guarded F - guarded F') j t = row (F - F') j t := by
    simp only [Pi.sub_apply, hguard F ht, hguard F' ht]
    funext x
    dsimp only [row, Pi.sub_apply]
    rw [← map_sub, dataRows_dyadic_sub S B ht hj x K χ γ 0 F F' hu hu']
  rw [solBlockNorm_congr_Ioc α 0 _ hd]
  refine (hL _ _).trans (le_trans ?_ ((nlNorm_le_iff K χ γ 0 _).1 hDiff j hj))
  by_cases h : nlBlockNorm (yAct S) B K χ T γ 0 ((2 : ℝ) ^ j) (F - F') = ⊤
  · exact h ▸ le_top
  · rw [nlBlockNorm_eq_of_integrableOn K χ γ 0 _ (integrableOn_of_nlBlockNorm_ne_top h)]
    rw [show γ + 2 = α by dsimp [γ, α]; ring]

omit [FiniteDimensional ℝ 𝔤] in
private theorem dataRows_solNorm_le_of_eqOn {E : Type*}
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

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataRows_zeros_project {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) (F F' : ℝ → Torus2 → Y)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (L : Y →L[ℝ] E)
    (hF : EqOn F F' (Ioc 0 T)) (bound : ℝ≥0∞) :
    solNorm act B T (1 - reg1Of ϰ) 0
      ((localBlockGuard T (1 / 16) fun j t x =>
        L (dyadicDuhamel K χ (d j) F t x)) -
      (localBlockGuard T (1 / 16) fun j t x =>
        L (dyadicDuhamel K χ (d j) F' t x))) ≤ bound := by
  refine dataRows_solNorm_le_of_eqOn act B T _ _ _ _ (fun j _ t ht => ?_) bound
  unfold localBlockGuard
  split_ifs with he
  · funext x
    exact congrArg L (dyadicDuhamel_congr_Ioo K χ (d j)
      (fun s hs => hF ⟨hs.1, hs.2.le.trans ht.2⟩) x)
  · rfl

private theorem dataRows_xDet_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (2 * kappaOf ϰ) (-3 * kappaOf ϰ) (localDetY Sd hd) +
    solNorm (yAct S) B T (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  refine (add_le_add (dataRows_solNorm_pair_le S B T _ _ Sd hd)
    (dataRows_solNorm_pair_le S B T _ _ Sd hd)).trans ?_
  simp only [detBlockSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_le_add_right (le_self_add : (_ : ℝ≥0∞) ≤ _ + _) _

/-- Internal (X rows, L8124–8127 and L10610). The white, black and Higgs outputs of the local map
obey the data-difference bound. -/
theorem localMap_xRows_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          let Γ := localMap S B T ϰ χ q p ρ m D Sd hd u
          let Γ' := localMap S B T ϰ χ q p ρ m' D' Sd hd u
          let bound := ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
            (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D'
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xWhite - Γ'.xWhite) ≤ bound ∧
          solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 (Γ.xBlack - Γ'.xBlack) ≤ bound ∧
          solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 (Γ.xHiggs - Γ'.xHiggs) ≤ bound := by
  classical
  filter_upwards [nlXterms_bilinear_le S] with C₀ hP
  filter_upwards [hP, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hP hϰ
  intro χ hχ
  let Q := dataRows_xMap S
  have hQ (a : Fin 3) (i : Fin 2) : IsYEquivariant S (Q a i) := by
    fin_cases a
    · exact (specific_equivariant S).1 i
    · exact (specific_equivariant S).2.1 i
    · exact (specific_equivariant S).2.2.1 i
  choose C hC hP1 using fun (a : Fin 3 × Fin 2) =>
    hP (Q a.1 a.2) (hQ a.1 a.2) χ hχ (1 / 16) (by norm_num)
  let Csum := ∑ a, C a
  have hCsum : 0 < Csum := Finset.sum_pos (fun a _ => hC a) Finset.univ_nonempty
  refine ⟨1 / 128, by norm_num, le_rfl, Csum * 12, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu D D' hSize hSize' ξ ξ' h Γ Γ' bound
  let dist := enhancedDataDistance S B ϰ T D D'
  let θ := thetaOf ϰ
  let K := yKernel q p
  let g := D.ansatz.linear
  let g' := D'.ansatz.linear
  let W := localW Sd hd D u
  let W' := localW Sd hd D' u
  let J := max (m + 1) (m' + 1)
  let F := dataRows_xForcing S B T θ J
  let fd := dataRows_directionForcing S B T θ J
  obtain ⟨hWh, hBl, hHi⟩ := dataRows_forcings_eq_sum S B T θ (m + 1) g W
  obtain ⟨hWh', hBl', hHi'⟩ := dataRows_forcings_eq_sum S B T θ (m' + 1) g' W'
  have hc (a : Fin 3) :
      dataRows_xForcing S B T θ (m + 1) g W a = F g W a := by
    apply Finset.sum_congr rfl
    intro i _
    exact dataRows_promote S B T θ (le_max_left _ _) g W
      (fun _ hk => dataRows_cap S B ϰ T (yKernel p' p) χ ρ m input hk) (Q a) i
  have hc' (a : Fin 3) :
      dataRows_xForcing S B T θ (m' + 1) g' W' a = F g' W' a := by
    apply Finset.sum_congr rfl
    intro i _
    exact dataRows_promote S B T θ (le_max_right _ _) g' W'
      (fun _ hk => dataRows_cap S B ϰ T (yKernel p' p) χ ρ m' input' hk) (Q a) i
  change xWhiteForcing S B T θ (m + 1) g W = dataRows_xForcing S B T θ (m + 1) g W 0 at hWh
  change xBlackForcing S B T θ (m + 1) g W = dataRows_xForcing S B T θ (m + 1) g W 1 at hBl
  change xHiggsForcing S B T θ (m + 1) g W = dataRows_xForcing S B T θ (m + 1) g W 2 at hHi
  change xWhiteForcing S B T θ (m' + 1) g' W' = dataRows_xForcing S B T θ (m' + 1) g' W' 0 at hWh'
  change xBlackForcing S B T θ (m' + 1) g' W' = dataRows_xForcing S B T θ (m' + 1) g' W' 1 at hBl'
  change xHiggsForcing S B T θ (m' + 1) g' W' = dataRows_xForcing S B T θ (m' + 1) g' W' 2 at hHi'
  dsimp only [Γ, Γ', localMap]
  rw [hWh.trans (hc 0), hWh'.trans (hc' 0), hBl.trans (hc 1), hBl'.trans (hc' 1),
    hHi.trans (hc 2), hHi'.trans (hc' 2)]
  by_cases hd₀ : dist = 0
  · have heq (a : Fin 3) : EqOn (F g W a) (F g' W' a) (Ioc 0 T) := by
      intro t ht
      funext x
      simp only [F, dataRows_xForcing, Finset.sum_apply, dataRows_directionForcing]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk =>
        Finset.sum_congr rfl fun l hl => ?_
      have hk' := (dataRows_agree S B D D' Sd hd u hd₀ (Finset.mem_filter.mp hk).2 ht).1
      have hl' := (dataRows_agree S B D D' Sd hd u hd₀ (Finset.mem_filter.mp hl).2.1 ht).2
      simp only [g, g', W, W', linDeriv, hk', hl']
    exact ⟨dataRows_zeros_project B T ϰ K χ _ _ (oneFormAct S.bracket)
        (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (heq 0) bound,
      dataRows_zeros_project B T ϰ K χ _ _ (oneFormAct S.bracket)
        (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (heq 1) bound,
      dataRows_zeros_project B T ϰ K χ _ _ (higgsAct S)
        (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (heq 2) bound⟩
  by_cases hbound : bound = ⊤
  · simp only [hbound, le_top, and_self]
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  obtain ⟨hb, hτ⟩ := dataRows_time hT hT₁ hϰ
  obtain ⟨hhfin, hRfin, hdFin⟩ := dataRows_finite
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < Csum * 12)) hb hd₀ hbound
  have hξfin : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSize
  have hξfin' : ξ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSize'
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let Wr' := localRemY D' u
  let Δ := Wr - Wr'
  let τ := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let H w := solNorm (yAct S) B T (2 * kappaOf ϰ) (-3 * kappaOf ϰ) w +
    solNorm (yAct S) B T (1 - 3 * kappaOf ϰ) (-1 + 2 * kappaOf ϰ) w
  let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-lambdaOf ϰ)
  let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ)
  let N := nlNorm (yAct S) B K χ T (-1 - reg1Of ϰ) 0
  obtain ⟨hg, hWd, hr, _⟩ := dataRows_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd
    hLc hLh hQc hQh hQm hSd hhd
  obtain ⟨hg', _, hr', _⟩ := dataRows_early S B T ϰ χ ρ m' (yKernel p' p) input' Sd hd
    hLc' hLh' hQc' hQh' hQm' hSd hhd
  have earlySub {v w : ℕ → ℝ → Torus2 → Y}
      (hv : VanishesEarly T (1 / 16) v) (hw : VanishesEarly T (1 / 16) w) :
      VanishesEarly T (1 / 16) (v - w) := by
    intro j hj t ht he
    change v j t - w j t = 0
    rw [hv j hj t ht he, hw j hj t ht he, sub_self]
  have hWdNorm : H Wd ≤ h := dataRows_xDet_le S B T ϰ Sd hd
  have hRem := dataRows_remNorm_le S B hT₁ hϰ D u hu
  have hRem' := dataRows_remNorm_le S B hT₁ hϰ D' u hu
  have hΔ := dataRows_remSubNorm_le S B hT₁ hϰ D D' u
  obtain ⟨hgSol, hgNorm⟩ := dataRows_linear_le S B T ϰ D
  obtain ⟨hgSol', hgNorm'⟩ := dataRows_linear_le S B T ϰ D'
  have hgDiff := (dataRows_entryDiff_le S B ϰ T D D').1
  have hgC1 := dataRows_slice S B hFlow.2.1 g (ne_top_of_le_ne_top hξfin (hgSol.trans hgNorm))
  have hgC1' := dataRows_slice S B hFlow.2.1 g' (ne_top_of_le_ne_top hξfin' (hgSol'.trans hgNorm'))
  have hSum (v w r : ℕ → ℝ → Torus2 → Y)
      (hv : VanishesEarly T (1 / 16) v) (hw : VanishesEarly T (1 / 16) w)
      (hr₀ : VanishesEarly T (1 / 16) r) (a : Fin 3) :
      N (F v (w + r) a) ≤ ENNReal.ofReal Csum * (X v * (H w + τ * Z r)) := by
    have hDir (i : Fin 2) :
        N (fd v (w + r) (Q a) i) ≤ ENNReal.ofReal (C (a, i)) * (X v * (H w + τ * Z r)) := by
      rw [← mul_assoc]
      exact hP1 (a, i) J hT hTmax hFlow hLoss hp hq hv hw hr₀ i
    dsimp only [F, dataRows_xForcing]
    rw [Fin.sum_univ_two]
    refine (nlNorm_add_le K χ _ _ _ _).trans ((add_le_add (hDir 0) (hDir 1)).trans ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (hC (a, 0)).le (hC (a, 1)).le]
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← Fin.sum_univ_two (fun i => C (a, i))]
    change _ ≤ ∑ a, C a
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => (hC (j, i)).le)
      (Finset.mem_univ a)
  have fin {v r : ℝ≥0∞} (hv : v ≠ ⊤) (hr₀ : r ≠ ⊤) :
      ENNReal.ofReal Csum * (v * (H Wd + τ * r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hv
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hhfin hWdNorm,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr₀⟩))
  have remFin {r z : ℝ≥0∞} (hr₀ : r ≤ 3 * z ^ 2 + 5 * R) (hz : z ≠ ⊤) : r ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hr₀
  have hOrig (a : Fin 3) : N (F g W a) ≠ ⊤ :=
    ne_top_of_le_ne_top (fin (ne_top_of_le_ne_top hξfin hgNorm) (remFin hRem hξfin))
      (hSum g Wd Wr hg hWd (hr hu) a)
  have hOrig' (a : Fin 3) : N (F g' W' a) ≠ ⊤ :=
    ne_top_of_le_ne_top (fin (ne_top_of_le_ne_top hξfin' hgNorm') (remFin hRem' hξfin'))
      (hSum g' Wd Wr' hg' hWd (hr' hu) a)
  have hAlg (a : Fin 3) :
      EqOn (F g W a - F g' W' a) (F (g - g') W a + F g' Δ a) (Ioc 0 T) := by
    intro t ht
    funext x
    simp only [F, dataRows_xForcing, Finset.sum_apply, Pi.sub_apply, Pi.add_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, dataRows_directionForcing]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk =>
      Finset.sum_congr rfl fun l _ => ?_
    have hk' := (Finset.mem_filter.mp hk).2
    have hD : linDeriv S B (g - g') i k t x =
        linDeriv S B g i k t x - linDeriv S B g' i k t x :=
      dataRows_covD_sub S _ (v := g k t) (w := g' k t)
        ((hgC1 k hk' t ht).differentiable one_ne_zero)
        ((hgC1' k hk' t ht).differentiable one_ne_zero) i x
    have hW : Δ l t x = W l t x - W' l t x :=
      (congrFun (congrFun (congrFun (dataRows_sub_eq D D' Sd hd u) l) t) x).symm
    rw [hD, hW]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have hDiff (a : Fin 3) : N (F g W a - F g' W' a) ≤ bound := by
    have hN : N (F g W a - F g' W' a) = N (F (g - g') W a + F g' Δ a) := by
      unfold N nlNorm
      exact iSup_congr fun k => iSup_congr fun _ => nlBlockNorm_congr_Ioc K χ _ _ _ (hAlg a)
    rw [hN]
    let M := 1 + ξ + ξ' + h + R
    obtain ⟨hpoly, hpolyΔ⟩ := dataRows_polynomial ξ ξ' h R dist
    have hZ : H Wd + τ * Z Wr ≤ 9 * M ^ 2 :=
      (add_le_add hWdNorm ((mul_le_mul' hτ hRem).trans_eq (one_mul _))).trans hpoly
    have hZΔ : τ * Z Δ ≤ 3 * ((ξ + ξ') * dist) :=
      (mul_le_mul' hτ hΔ).trans_eq (one_mul _)
    have h1 := hSum (g - g') Wd Wr (earlySub hg hg') hWd (hr hu) a
    have h2 := hSum g' 0 Δ hg' (fun _ _ _ _ _ => rfl) (earlySub (hr hu) (hr' hu)) a
    have hzero : H 0 = 0 := by simp only [H, dataRows_solNorm_zero, add_zero]
    rw [zero_add, hzero, zero_add] at h2
    calc
      _ ≤ _ := nlNorm_add_le K χ _ _ _ _
      _ ≤ ENNReal.ofReal Csum * (dist * (9 * M ^ 2)) +
          ENNReal.ofReal Csum * (ξ' * (3 * ((ξ + ξ') * dist))) :=
        add_le_add (h1.trans (mul_le_mul_right (mul_le_mul' hgDiff hZ) _))
          (h2.trans (mul_le_mul_right (mul_le_mul' hgNorm' hZΔ) _))
      _ ≤ ENNReal.ofReal Csum * (12 * M ^ 3 * dist) := by
        rw [← mul_add]
        exact mul_le_mul_right hpolyΔ _
      _ = (ENNReal.ofReal Csum * 12) * 1 * M ^ 3 * dist := by simp only [mul_one]; ac_rfl
      _ ≤ bound := by
        change _ ≤ ENNReal.ofReal (Csum * 12) * _ * M ^ 3 * dist
        rw [ENNReal.ofReal_mul hCsum.le, show ENNReal.ofReal 12 = 12 by norm_num]
        gcongr
  exact ⟨dataRows_project_row S B T ϰ K hχ _ _ bound (oneFormAct S.bracket)
      (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_fst_le S B T _ _) (hOrig 0)
      (hOrig' 0) (hDiff 0),
    dataRows_project_row S B T ϰ K hχ _ _ bound (oneFormAct S.bracket)
      (WithLp.fstL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_fst_le S B T _ _) (hOrig 1)
      (hOrig' 1) (hDiff 1),
    dataRows_project_row S B T ϰ K hχ _ _ bound (higgsAct S)
      (WithLp.sndL 2 ℝ (OneFormVal 𝔤) V) (solBlockNorm_y_snd_le S B T _ _) (hOrig 2)
      (hOrig' 2) (hDiff 2)⟩

/-! ## The pair series after Duhamel integration -/

private abbrev dataRows_pairBound {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (F : ι → ℝ → Torus2 → Y) (size : ℝ≥0∞) : Prop :=
  solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (pairDuhamel K χ F) ≤ size ∧
  (size ≠ ⊤ → ∀ k : ℕ, lowDyadicScale T ≤ d k →
    (∀ v, nlBlockNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
      (d k) (F v) ≠ ⊤) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v => ‖dyadicDuhamel K χ (d k) (F v) t x‖))

private theorem dataRows_pair_difference_le {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    (G G' : ι → ℝ → Torus2 → Y) (F F' L L' : Fin 2 → ι → ℝ → Torus2 → Y)
    (s s' z z' : Fin 2 → ℝ≥0∞)
    (hs : ∀ i, s i ≠ ⊤) (hs' : ∀ i, s' i ≠ ⊤) (hz : ∀ i, z i ≠ ⊤) (hz' : ∀ i, z' i ≠ ⊤)
    (hF : ∀ i, dataRows_pairBound S B T ϰ K χ (F i) (s i))
    (hF' : ∀ i, dataRows_pairBound S B T ϰ K χ (F' i) (s' i))
    (hL : ∀ i, dataRows_pairBound S B T ϰ K χ (L i) (z i))
    (hL' : ∀ i, dataRows_pairBound S B T ϰ K χ (L' i) (z' i))
    (hG : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G v t x = ∑ i, F i v t x)
    (hG' : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G' v t x = ∑ i, F' i v t x)
    (hSub : ∀ i v t, t ∈ Ioc (0 : ℝ) T → ∀ x,
      F i v t x - F' i v t x = L i v t x + L' i v t x) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (pairDuhamel K χ G - pairDuhamel K χ G') ≤ ∑ i, (z i + z' i) := by
  let α := 1 + reg2Of ϰ
  let γ := -1 + reg2Of ϰ
  let η := -lambdaOf ϰ
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  have split (P : ι → ℝ → Torus2 → Y) (Q : Fin 2 → ι → ℝ → Torus2 → Y)
      (b : Fin 2 → ℝ≥0∞) (hb : ∀ i, b i ≠ ⊤)
      (hQ : ∀ i, dataRows_pairBound S B T ϰ K χ (Q i) (b i))
      (hP : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, P v t x = ∑ i, Q i v t x)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      pairDuhamel K χ P j t x = ∑ i, pairDuhamel K χ (Q i) j t x := by
    have heq : pairDuhamel K χ P j t x =
        pairDuhamel K χ (fun v => ∑ i, Q i v) j t x := by
      apply tsum_congr
      intro v
      apply dyadicDuhamel_congr_Ioo
      intro r hr
      funext y
      simpa only [Finset.sum_apply] using hP v r ⟨hr.1, hr.2.le.trans ht.2⟩ y
    exact heq.trans (pairDuhamel_finset_sum S B K χ Finset.univ Q γ η j
      (fun i _ => ((hQ i).2 (hb i) j hj).1)
      (fun i _ => ((hQ i).2 (hb i) j hj).2) t ht x)
  have hRow (i : Fin 2) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
      pairDuhamel K χ (F i) j t x - pairDuhamel K χ (F' i) j t x =
        pairDuhamel K χ (L i) j t x + pairDuhamel K χ (L' i) j t x := by
    have ha := (hF i).2 (hs i) j hj
    have hb := (hF' i).2 (hs' i) j hj
    have hc := (hL i).2 (hz i) j hj
    have hd := (hL' i).2 (hz' i) j hj
    unfold pairDuhamel
    rw [← ((ha.2 t ht x).of_norm).tsum_sub ((hb.2 t ht x).of_norm),
      ← ((hc.2 t ht x).of_norm).tsum_add ((hd.2 t ht x).of_norm)]
    apply tsum_congr
    intro v
    have he : dyadicDuhamel K χ (d j) (F i v - F' i v) t x =
        dyadicDuhamel K χ (d j) (L i v + L' i v) t x := by
      apply dyadicDuhamel_congr_Ioo
      intro r hr
      funext y
      exact hSub i v r ⟨hr.1, hr.2.le.trans ht.2⟩ y
    simpa only [dyadicDuhamel, Pi.add_apply, Pi.sub_apply, map_add, map_sub,
      integral_sub (integrableOn_of_nlBlockNorm_ne_top (ha.1 v) t ht x)
        (integrableOn_of_nlBlockNorm_ne_top (hb.1 v) t ht x),
      integral_add (integrableOn_of_nlBlockNorm_ne_top (hc.1 v) t ht x)
        (integrableOn_of_nlBlockNorm_ne_top (hd.1 v) t ht x)] using he
  have heq (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
      (pairDuhamel K χ G - pairDuhamel K χ G') j t =
        (∑ i, (pairDuhamel K χ (L i) j + pairDuhamel K χ (L' i) j)) t := by
    funext x
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply]
    rw [split G F s hs hF hG t ht x, split G' F' s' hs' hF' hG' t ht x,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hRow i t ht x
  rw [solBlockNorm_congr_Ioc α η _ heq]
  refine (solBlockNorm_sum_le α η _ Finset.univ _).trans ?_
  refine Finset.sum_le_sum fun i _ => (solBlockNorm_add_le α η _ _ _).trans ?_
  exact add_le_add ((solNorm_le_iff α η _).1 (hL i).1 j hj)
    ((solNorm_le_iff α η _).1 (hL' i).1 j hj)

private theorem dataRows_pair_bilinear_le {ι : Type*} (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T ϰ : ℝ)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ)
    {ξ ξ' h R dist τ b : ℝ≥0∞} (hτ : τ ≤ 1) (hb : 1 ≤ b)
    (hξ : ξ ≠ ⊤) (hξ' : ξ' ≠ ⊤) (hh : h ≠ ⊤) (hR : R ≠ ⊤) (hd : dist ≠ ⊤)
    (g g' Wd Wr Wr' : ℕ → ℝ → Torus2 → Y)
    (X A Z : (ℕ → ℝ → Torus2 → Y) → ℝ≥0∞)
    (hX : X g ≤ ξ) (hX' : X g' ≤ ξ') (hXd : X (g - g') ≤ dist)
    (hA : A Wd ≤ h) (hA₀ : A 0 = 0)
    (hZ : Z Wr ≤ 3 * ξ ^ 2 + 5 * R) (hZ' : Z Wr' ≤ 3 * ξ' ^ 2 + 5 * R)
    (hZd : Z (Wr - Wr') ≤ 3 * ((ξ + ξ') * dist))
    (hg : VanishesEarly T (1 / 16) g) (hg' : VanishesEarly T (1 / 16) g')
    (hWd : VanishesEarly T (1 / 16) Wd) (hWr : VanishesEarly T (1 / 16) Wr)
    (hWr' : VanishesEarly T (1 / 16) Wr')
    (F : (ℕ → ℝ → Torus2 → Y) → (ℕ → ℝ → Torus2 → Y) → Fin 2 → ι → ℝ → Torus2 → Y)
    (G G' : ι → ℝ → Torus2 → Y) (C : Fin 2 → ℝ) (hC : ∀ i, 0 < C i)
    {Csum : ℝ} (hCsum : C 0 + C 1 ≤ Csum)
    (hEst : ∀ v w r, VanishesEarly T (1 / 16) v → VanishesEarly T (1 / 16) w →
      VanishesEarly T (1 / 16) r → ∀ i,
      dataRows_pairBound S B T ϰ K χ (F v (w + r) i)
        (ENNReal.ofReal (C i) * X v * (A w + τ * Z r)))
    (hG : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G v t x = ∑ i, F g (Wd + Wr) i v t x)
    (hG' : ∀ v t, t ∈ Ioc (0 : ℝ) T → ∀ x, G' v t x = ∑ i, F g' (Wd + Wr') i v t x)
    (hSub : ∀ i v t, t ∈ Ioc (0 : ℝ) T → ∀ x,
      F g (Wd + Wr) i v t x - F g' (Wd + Wr') i v t x =
        F (g - g') (Wd + Wr) i v t x + F g' (Wr - Wr') i v t x) :
    solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
      (pairDuhamel K χ G - pairDuhamel K χ G') ≤
      ENNReal.ofReal (Csum * 12) * b * (1 + ξ + ξ' + h + R) ^ 3 * dist := by
  have earlySub {v w : ℕ → ℝ → Torus2 → Y}
      (hv : VanishesEarly T (1 / 16) v) (hw : VanishesEarly T (1 / 16) w) :
      VanishesEarly T (1 / 16) (v - w) := by
    intro j hj t ht he
    change v j t - w j t = 0
    rw [hv j hj t ht he, hw j hj t ht he, sub_self]
  have hΔ₁ := hEst (g - g') Wd Wr (earlySub hg hg') hWd hWr
  have hΔ₂ := hEst g' 0 (Wr - Wr') hg' (fun _ _ _ _ _ => rfl) (earlySub hWr hWr')
  simp only [zero_add, hA₀] at hΔ₂
  have hτfin := ne_top_of_le_ne_top ENNReal.one_ne_top hτ
  have hXfin := ne_top_of_le_ne_top hξ hX
  have hXfin' := ne_top_of_le_ne_top hξ' hX'
  have hXdfin := ne_top_of_le_ne_top hd hXd
  have hAfin := ne_top_of_le_ne_top hh hA
  have hZfin := ne_top_of_le_ne_top (by finiteness) hZ
  have hZfin' := ne_top_of_le_ne_top (by finiteness) hZ'
  have hZdfin := ne_top_of_le_ne_top (by finiteness) hZd
  refine (dataRows_pair_difference_le S B T ϰ K χ G G' _ _ _ _ _ _ _ _
    (fun _ => by finiteness) (fun _ => by finiteness) (fun _ => by finiteness)
    (fun _ => by finiteness) (hEst g Wd Wr hg hWd hWr) (hEst g' Wd Wr' hg' hWd hWr')
    hΔ₁ hΔ₂ hG hG' hSub).trans ?_
  let M := 1 + ξ + ξ' + h + R
  obtain ⟨hpoly, hpolyΔ⟩ := dataRows_polynomial ξ ξ' h R dist
  have hW : A Wd + τ * Z Wr ≤ 9 * M ^ 2 :=
    (add_le_add hA ((mul_le_mul' hτ hZ).trans_eq (one_mul _))).trans hpoly
  have hΔ : τ * Z (Wr - Wr') ≤ 3 * ((ξ + ξ') * dist) :=
    (mul_le_mul' hτ hZd).trans_eq (one_mul _)
  calc
    _ ≤ ∑ i : Fin 2, (ENNReal.ofReal (C i) * (dist * (9 * M ^ 2) +
        ξ' * (3 * ((ξ + ξ') * dist)))) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ENNReal.ofReal (C i) *
            (X (g - g') * (A Wd + τ * Z Wr) + X g' * (τ * Z (Wr - Wr'))) := by ring
        _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_mul' hXd hW) (mul_le_mul' hX' hΔ)) _
    _ ≤ ENNReal.ofReal Csum * (12 * M ^ 3 * dist) := by
      rw [Fin.sum_univ_two, ← add_mul, ← ENNReal.ofReal_add (hC 0).le (hC 1).le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCsum) hpolyΔ
    _ = ENNReal.ofReal (Csum * 12) * 1 * M ^ 3 * dist := by
      rw [ENNReal.ofReal_mul ((add_pos (hC 0) (hC 1)).le.trans hCsum),
        show ENNReal.ofReal 12 = 12 by norm_num]
      simp only [mul_one]
      ac_rfl
    _ ≤ _ := by gcongr

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem dataRows_pair_eq_on {ι : Type*}
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) {T : ℝ}
    (F F' : ι → ℝ → Torus2 → Y) (h : ∀ v, EqOn (F v) (F' v) (Ioc 0 T))
    (j : ℕ) : EqOn (pairDuhamel K χ F j) (pairDuhamel K χ F' j) (Ioc 0 T) := by
  intro t ht
  funext x
  apply tsum_congr
  intro v
  exact dyadicDuhamel_congr_Ioo K χ (d j) (fun r hr => h v ⟨hr.1, hr.2.le.trans ht.2⟩) x

private theorem dataRows_totalDerivative_sub (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ} (Q : Bilin)
    (a a' w w' : ℝ → Torus2 → Y)
    (ha : schauderSliceC1 T a) (ha' : schauderSliceC1 T a')
    (hw : schauderSliceC1 T w) (hw' : schauderSliceC1 T w')
    {t : ℝ} (ht : t ∈ Ioc 0 T) (i : Fin 2) (x : Torus2) :
    let D := fun u v => covD (yAct S) (B t) i (fun y => Q (u t y) (v t y)) x
    D a w - D a' w' = D (a - a') w + D a' (w - w') := by
  intro D
  let f (u v : ℝ → Torus2 → Y) := fun y => Q (u t y) (v t y)
  have diff {u v : ℝ → Torus2 → Y} (hu : schauderSliceC1 T u) (hv : schauderSliceC1 T v) :
      Differentiable ℝ (f u v ∘ torusProj) :=
    (schauderSliceC1_bilinear Q hu hv t ht).differentiable one_ne_zero
  have h₁ := diff ha hw
  have h₂ := diff ha' hw'
  have h₃ := diff (u := a - a') (fun s hs => (ha s hs).sub (ha' s hs)) hw
  have h₄ := diff (v := w - w') ha' (fun s hs => (hw s hs).sub (hw' s hs))
  dsimp only [D]
  rw [← dataRows_covD_sub S (B t) (v := f a w) (w := f a' w') h₁ h₂ i x,
    ← covD_add_of_differentiable (yAct S) (B t)
      (u := f (a - a') w) (v := f a' (w - w')) h₃ h₄ i x]
  congr 1
  funext y
  simp only [f, Pi.sub_apply, map_sub, LinearMap.sub_apply]
  abel

/-- Internal (G3–G6, L8141–8150, L8177–8183 and L10610). The four linear pair rows of
the local map obey the data-difference bound. -/
theorem localMap_pairRows_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          let Ws := localDetSmoothY Sd hd u
          let G3 D := pairDuhamel K χ (fun j : ResonantPairs T (thetaOf ϰ) =>
            highHighPairForcing S B D.ansatz.linear Ws j.1.1 j.1.2)
          let G4 D := pairDuhamel K χ (fun j : ResonantPairs T (thetaOf ϰ) =>
            totalDerivativePairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
          let G5 D := pairDuhamel K χ (fun j : LowHighPairs T (thetaOf ϰ) =>
            stochasticLowPairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
          let G6 D := pairDuhamel K χ (fun j : NonresonantPairs T (thetaOf ϰ) =>
            nonresonantPairForcing S B D.ansatz.linear (W D) j.1.1 j.1.2)
          let bound := ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
            (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D'
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G3 D - G3 D') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G4 D - G4 D') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G5 D - G5 D') ≤ bound ∧
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) (G6 D - G6 D') ≤ bound := by
  filter_upwards [nlYHighHigh_bilinear_le S, nlTotalDerivative_bilinear_le S,
    nlStochasticLow_bilinear_le S, nlNonres_bilinear_le S] with C₀ h3 h4 h5 h6
  filter_upwards [h3, h4, h5, h6, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with
    ϰ h3 h4 h5 h6 hϰ
  intro χ hχ
  let Q3 (i : Fin 2) := (specificOutputOne S i + specificOutputTwo S i +
    specificOutputThree S i + specificOutputFour S i).flip
  choose C3 hC3 hEst3 using fun i =>
    h3 (Q3 i) (highHighPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q4 (i : Fin 2) := totalDerivativeMap S i
  choose C4 hC4 hEst4 using fun i =>
    h4 (Q4 i) (totalDerivativeMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q5 (i : Fin 2) := (specificWhite S i + specificBlack S i + specificPhi S i).flip
  choose C5 hC5 hEst5 using fun i =>
    h5 (Q5 i) (stochasticLowPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Q6 (i : Fin 2) := specificWhite S i + specificBlack S i + specificPhi S i
  choose C6 hC6 hEst6 using fun i =>
    h6 (Q6 i) (nonresonantPairMap_equivariant S i) χ hχ (1 / 16) (by norm_num)
  let Csum := (C3 0 + C3 1) + (C4 0 + C4 1) + (C5 0 + C5 1) + (C6 0 + C6 1)
  have hp3 := add_pos (hC3 0) (hC3 1)
  have hp4 := add_pos (hC4 0) (hC4 1)
  have hp5 := add_pos (hC5 0) (hC5 1)
  have hp6 := add_pos (hC6 0) (hC6 1)
  have hpos : 0 < Csum := by dsimp [Csum]; linarith
  have hc3 : C3 0 + C3 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc4 : C4 0 + C4 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc5 : C5 0 + C5 1 ≤ Csum := by dsimp [Csum]; linarith
  have hc6 : C6 0 + C6 1 ≤ Csum := by dsimp [Csum]; linarith
  refine ⟨1 / 128, by norm_num, le_rfl, Csum * 12, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R _ hT hTmax hFlow hLoss hq _ hp
    hLc hLh hQc hQh hQm hLc' hLh' hQc' hQh' hQm' hSd hhd hu
    D D' hSize hSize' ξ ξ' h K W Ws G3 G4 G5 G6 bound
  let dist := enhancedDataDistance S B ϰ T D D'
  let θ := thetaOf ϰ
  let g := D.ansatz.linear
  let g' := D'.ansatz.linear
  let β := 1 - reg1Of ϰ
  let η := -lambdaOf ϰ
  by_cases hd₀ : dist = 0
  · dsimp only [G3, G4, G5, G6, W]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply dataRows_solNorm_le_of_eqOn <;>
      intro k _ <;> apply dataRows_pair_eq_on <;> intro v t ht
    all_goals
      have hg := (dataRows_agree S B D D' Sd hd u hd₀ v.2.1 ht).1
      have hw := (dataRows_agree S B D D' Sd hd u hd₀ v.2.2.1 ht).2
      funext x
      simp only [highHighPairForcing, totalDerivativePairForcing,
        stochasticLowPairForcing, nonresonantPairForcing, linDeriv, hg, hw]
  by_cases hbound : bound = ⊤
  · simp only [hbound, le_top, and_self]
  have hT₁ : T ≤ 1 := hTmax.trans (by norm_num)
  obtain ⟨hb, hτ⟩ := dataRows_time hT hT₁ hϰ
  obtain ⟨hhfin, hRfin, hdFin⟩ := dataRows_finite
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < Csum * 12)) hb hd₀ hbound
  have hξfin : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSize
  have hξfin' : ξ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSize'
  let Wd := localDetY Sd hd
  let Wr := localRemY D u
  let Wr' := localRemY D' u
  let Z := solNorm (yAct S) B T β η
  let Zs := solNorm (yAct S) B T (1 + reg2Of ϰ) η
  let X := solNorm (yAct S) B T (-kappaOf ϰ) 0
  let Xm := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ)
  have hXZ (v : ℕ → ℝ → Torus2 → Y) : X v ≤ Xm v :=
    (solNorm_le_iff _ _ _).2 fun j hj =>
      le_self_add.trans ((modSolNorm_le_iff ϰ _ v).1 le_rfl j hj)
  obtain ⟨hg, hWd, hr, hs⟩ := dataRows_early S B T ϰ χ ρ m (yKernel p' p) input Sd hd
    hLc hLh hQc hQh hQm hSd hhd
  obtain ⟨hg', _, hr', _⟩ := dataRows_early S B T ϰ χ ρ m' (yKernel p' p) input' Sd hd
    hLc' hLh' hQc' hQh' hQm' hSd hhd
  obtain ⟨hgX, hXm⟩ := dataRows_linear_le S B T ϰ D
  obtain ⟨hgX', hXm'⟩ := dataRows_linear_le S B T ϰ D'
  have hXmd := (dataRows_entryDiff_le S B ϰ T D D').1
  have hX := hgX.trans hXm
  have hX' := hgX'.trans hXm'
  have hXd := (hXZ (g - g')).trans hXmd
  have hZ := dataRows_remNorm_le S B hT₁ hϰ D u hu
  have hZ' := dataRows_remNorm_le S B hT₁ hϰ D' u hu
  have hZd := dataRows_remSubNorm_le S B hT₁ hϰ D D' u
  have hdet (a z : ℝ) (hm : (a, z) ∈
      let κ := kappaOf ϰ
      [(2 * κ, -3 * κ), (1 - 3 * κ, -1 + 2 * κ), (1 + 2 * κ, -1 - 3 * κ),
        (lambdaOf ϰ - κ, -lambdaOf ϰ), (1 - reg1Of ϰ, -1 + reg1Of ϰ - κ),
        (reg1Of ϰ + κ, -reg1Of ϰ - 2 * κ), (5 * κ, -lambdaOf ϰ)]) :=
    dataRows_det_le S B T ϰ a z Sd hd hm
  have hgC1 := dataRows_slice S B hFlow.2.1 g (ne_top_of_le_ne_top hξfin hX)
  have hgC1' := dataRows_slice S B hFlow.2.1 g' (ne_top_of_le_ne_top hξfin' hX')
  have hWdC1 := dataRows_slice S B hFlow.2.1 Wd
    (ne_top_of_le_ne_top hhfin (hdet (lambdaOf ϰ - kappaOf ϰ) η (by simp [η])))
  have hWC1 (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
      schauderSliceC1 T ((Wd + Wr) j) := by
    have hrC1 := dataRows_slice (α := β) (η := η) S B hFlow.2.1 Wr
      (ne_top_of_le_ne_top (by finiteness) hZ) j hj
    exact fun t ht => (hWdC1 j hj t ht).add (hrC1 t ht)
  have hWC1' (j : ℕ) (hj : lowDyadicScale T ≤ d j) :
      schauderSliceC1 T ((Wd + Wr') j) := by
    have hrC1 := dataRows_slice (α := β) (η := η) S B hFlow.2.1 Wr'
      (ne_top_of_le_ne_top (by finiteness) hZ') j hj
    exact fun t ht => (hWdC1 j hj t ht).add (hrC1 t ht)
  refine ⟨?row3, ?row4, ?row5, ?row6⟩
  case row5 =>
    let A := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ)
    let F (v w : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (j : LowHighPairs T θ) t x :=
      Q5 i (linDeriv S B v i j.1.1 t x) (w j.1.2 t x)
    refine dataRows_pair_bilinear_le S B T ϰ K χ hτ hb hξfin hξfin' hhfin hRfin hdFin
      g g' Wd Wr Wr' X A Z hX hX' hXd (hdet β _ (by simp [β]))
      (dataRows_solNorm_zero _ _ _ _ _) hZ hZ' hZd hg hg' hWd (hr hu) (hr' hu)
      F _ _ C5 hC5 hc5 (fun _ _ _ hv hw hz i => hEst5 i hT hTmax hFlow hLoss hp hq hv hw hz i)
      (fun j => stochasticLowPairForcing_eq_sum S B g _ j.1.1 j.1.2)
      (fun j => stochasticLowPairForcing_eq_sum S B g' _ j.1.1 j.1.2) ?_
    intro i j t ht x
    have hD : linDeriv S B (g - g') i j.1.1 t x =
        linDeriv S B g i j.1.1 t x - linDeriv S B g' i j.1.1 t x :=
      dataRows_covD_sub S _ (v := g j.1.1 t) (w := g' j.1.1 t)
        ((hgC1 _ j.2.1 t ht).differentiable one_ne_zero)
        ((hgC1' _ j.2.1 t ht).differentiable one_ne_zero) i x
    simp only [F, hD, Pi.add_apply, Pi.sub_apply, map_add, map_sub, LinearMap.sub_apply]
    abel
  case row6 =>
    let A := solNorm (yAct S) B T β (-1 + reg1Of ϰ - kappaOf ϰ)
    let F (v w : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (j : NonresonantPairs T θ) t x :=
      Q6 i (v j.1.1 t x) (covD (yAct S) (B t) i (w j.1.2 t) x)
    refine dataRows_pair_bilinear_le S B T ϰ K χ hτ hb hξfin hξfin' hhfin hRfin hdFin
      g g' Wd Wr Wr' Xm A Z hXm hXm' hXmd (hdet β _ (by simp [β]))
      (dataRows_solNorm_zero _ _ _ _ _) hZ hZ' hZd hg hg' hWd (hr hu) (hr' hu)
      F _ _ C6 hC6 hc6 (fun _ _ _ hv hw hz i => hEst6 i hT hTmax hFlow hLoss hp hq hv hw hz i)
      (fun j => nonresonantPairForcing_eq_sum S B g _ j.1.1 j.1.2)
      (fun j => nonresonantPairForcing_eq_sum S B g' _ j.1.1 j.1.2) ?_
    intro i j t ht x
    have hW : (Wr - Wr') j.1.2 t = (Wd + Wr) j.1.2 t - (Wd + Wr') j.1.2 t :=
      (add_sub_add_left_eq_sub _ _ _).symm
    have hD := dataRows_covD_sub S (B t) (v := (Wd + Wr) j.1.2 t) (w := (Wd + Wr') j.1.2 t)
      ((hWC1 _ j.2.2.1 t ht).differentiable one_ne_zero)
      ((hWC1' _ j.2.2.1 t ht).differentiable one_ne_zero) i x
    simp only [F, hW, hD, Pi.sub_apply, map_sub, LinearMap.sub_apply]
    abel
  case row3 =>
    let A := solNorm (yAct S) B T (1 + 2 * kappaOf ϰ) (-1 - 3 * kappaOf ϰ)
    let U := localSmoothY u
    let F (v w : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (j : ResonantPairs T θ) t x :=
      Q3 i (linDeriv S B v i j.1.1 t x) (w j.1.2 t x)
    have hball := hu.1
    simp only [localUnknownsDist, LocalUnknowns.zero, sub_zero, max_le_iff, and_assoc] at hball
    have hSmooth : Zs U ≤ R + R :=
      (dataRows_solNorm_pair_le S B T _ _ _ _).trans (add_le_add hball.2.2.2.1 hball.2.2.2.2)
    have hUs (v : ℝ≥0∞) : Zs U ≤ 3 * v ^ 2 + 5 * R := by
      refine hSmooth.trans (le_add_self.trans' ?_)
      rw [← two_mul]
      exact mul_le_mul_left (by norm_num) _
    have hUd : Zs (U - U) ≤ 3 * ((ξ + ξ') * dist) := by
      simp only [Zs, sub_self, dataRows_solNorm_zero, zero_le]
    refine dataRows_pair_bilinear_le S B T ϰ K χ hτ hb hξfin hξfin' hhfin hRfin hdFin
      g g' Wd U U X A Zs hX hX' hXd (hdet _ _ (by simp))
      (dataRows_solNorm_zero _ _ _ _ _) (hUs ξ) (hUs ξ') hUd hg hg' hWd (hs hu) (hs hu)
      F _ _ C3 hC3 hc3 ?_
      (fun j => highHighPairForcing_eq_sum S B g _ j.1.1 j.1.2)
      (fun j => highHighPairForcing_eq_sum S B g' _ j.1.1 j.1.2) ?_
    · intro v w r hv hw hz i
      have e := hEst3 i hT hTmax hFlow hLoss hp hq hv hw hz i
      exact ⟨le_self_add.trans e.1, fun he j hj =>
        let z := e.2 he j hj
        ⟨z.1, z.2.2.1⟩⟩
    · intro i j t ht x
      have hD : linDeriv S B (g - g') i j.1.1 t x =
          linDeriv S B g i j.1.1 t x - linDeriv S B g' i j.1.1 t x :=
        dataRows_covD_sub S _ (v := g j.1.1 t) (w := g' j.1.1 t)
          ((hgC1 _ j.2.1 t ht).differentiable one_ne_zero)
          ((hgC1' _ j.2.1 t ht).differentiable one_ne_zero) i x
      simp only [F, hD, sub_self, Pi.zero_apply, map_sub, map_zero, LinearMap.sub_apply, add_zero]
  case row4 =>
    let A := solNorm (yAct S) B T (lambdaOf ϰ - kappaOf ϰ) η
    let F (v w : ℕ → ℝ → Torus2 → Y) (i : Fin 2) (j : ResonantPairs T θ) t x :=
      covD (yAct S) (B t) i (fun y => Q4 i (v j.1.1 t y) (w j.1.2 t y)) x
    refine dataRows_pair_bilinear_le S B T ϰ K χ hτ hb hξfin hξfin' hhfin hRfin hdFin
      g g' Wd Wr Wr' X A Z hX hX' hXd (hdet _ η (by simp [η]))
      (dataRows_solNorm_zero _ _ _ _ _) hZ hZ' hZd hg hg' hWd (hr hu) (hr' hu)
      F _ _ C4 hC4 hc4 (fun _ _ _ hv hw hz i => hEst4 i hT hTmax hFlow hLoss hp hq hv hw hz i)
      (fun j => totalDerivativePairForcing_eq_sum S B g _ _ _
        (hgC1 _ j.2.1) (hWC1 _ j.2.2.1))
      (fun j => totalDerivativePairForcing_eq_sum S B g' _ _ _
        (hgC1' _ j.2.1) (hWC1' _ j.2.2.1)) ?_
    intro i j t ht x
    have hw : (Wd + Wr) j.1.2 - (Wd + Wr') j.1.2 = (Wr - Wr') j.1.2 :=
      add_sub_add_left_eq_sub _ _ _
    exact (dataRows_totalDerivative_sub S B (Q4 i) (g j.1.1) (g' j.1.1)
      ((Wd + Wr) j.1.2) ((Wd + Wr') j.1.2) (hgC1 _ j.2.1) (hgC1' _ j.2.1)
      (hWC1 _ j.2.2.1) (hWC1' _ j.2.2.1) ht i x).trans (by rw [hw]; rfl)

end YangMillsGlobal.Proofs

end
