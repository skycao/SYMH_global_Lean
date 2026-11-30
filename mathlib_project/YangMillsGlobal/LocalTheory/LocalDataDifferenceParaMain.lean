/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalDataDifferencePara

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.ParacontrolledEstimate
import YangMillsGlobal.LocalTheory.ParacontrolledReconstruction
import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Prelim.CovarianceIdentities

/-!
# Data dependence of the paracontrolled rows of the local map

The G2 term of §8.5, using whole-entry differences in the projected A-028 estimate.
Source `Yang-Mills_Global.tex`, L8136–8189 and L10610.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)
local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y
local notation "Blocks" => (ℕ → ℝ → Torus2 → Y)
local notation "Kernel" => (ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_duhamel_sum {ι : Type*} [Fintype ι] (K : Kernel)
    (χ : ℝ → ℝ) {T N : ℝ} (hRows : DyadicRowsPreserveL1 K χ T N)
    (F : ι → ℝ → Torus2 → Y) (hF : ∀ i, Integrable (Function.uncurry (F i)) (schauderCylinder T))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    dyadicDuhamel K χ N (∑ i, F i) t x = ∑ i, dyadicDuhamel K χ N (F i) t x := by
  simp only [dyadicDuhamel, Finset.sum_apply, map_sum]
  exact integral_finsetSum _ fun i _ => hRows (F i) (hF i) t ht x
private noncomputable def paraMain_Projected (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : Kernel) (χ : ℝ → ℝ) (T θ : ℝ)
    (J : ℕ) (Q P : Bilin) (i l : Fin 2) (cst : ℝ) (W g : ℕ → ℝ → Torus2 → Y) :
    ℝ → Torus2 → Y :=
  fun t x => TensorProduct.lift P (paracontrolledResonantTensor T θ
      (fun k => dyadicDuhamel K χ (d k) (xStructureLowSource S B T θ J Q i W g))
      (fun k t x => covD (yAct S) (B t) l (g k t) x) t x) -
    (if i = l then cst / 4 else 0) • ∑ a,
      P (Q (xStructureReconstruct T W t x) (stdOrthonormalBasis ℝ Y a))
        (stdOrthonormalBasis ℝ Y a)
private theorem paraMain_tsum_eq_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T2Space E] {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (f : ParacontrolledResonantPairs T θ → E) (hf : ∀ v, J < v.1.2 → f v = 0) :
    ∑' v, f v = ∑ v ∈ paracontrolledResonantFinset T θ J, f v := by
  classical
  refine tsum_eq_sum fun v hv => hf v ?_
  by_contra! h
  have h' := (paracontrolled_resonant_cap hθ v).1 h
  exact hv (by
    simp [paracontrolledResonantFinset, Nat.lt_succ_of_le h, Nat.lt_succ_of_le h'])
private theorem paraMain_dg_cap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (K₀ : Kernel) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    (j : ℕ) (hj : m + 1 < j) (l : Fin 2) (t : ℝ) (x : Torus2) :
    covD (yAct S) (B t) l ((makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear j t) x = 0 := by
  rw [(makeEnhancedData_linear_cap S B ϰ T K₀ χ ρ m input).1]
  simp [xStructureCappedBlocks, hj.not_ge, covD, torusPartial]
private theorem paraMain_sum_pointwise (S : YMHSetting n 𝔤 V) {ι : Type*} [Fintype ι]
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : Kernel) (χ : ℝ → ℝ) (T θ : ℝ)
    (J : ℕ) (Q : ι → Bilin) (i : ι → Fin 2) (P : Fin 2 → Bilin) (cst : ℝ)
    (W g : ℕ → ℝ → Torus2 → Y) (t : ℝ) (x : Torus2)
    (hθ : θ ≤ 1 / 2)
    (hcap : ∀ k, J < k → ∀ l, covD (yAct S) (B t) l (g k t) x = 0) :
    let dg := fun l k => covD (yAct S) (B t) l (g k t) x
    let U := xStructureReconstruct T W t x
    let e := stdOrthonormalBasis ℝ Y
    let X := fun k => ∑ a, dyadicDuhamel K χ (d k)
      (xStructureLowSource S B T θ J (Q a) (i a) W g) t x
    (∑ a : ι × Fin 2, paraMain_Projected S B K χ T θ J (Q a.1) (P a.2) (i a.1) a.2 cst W g t x) =
      (∑' v : ParacontrolledResonantPairs T θ, ∑ l, P l (X v.1.1) (dg l v.1.2)) -
        cst • ∑ a, (1 / 4 : ℝ) • ∑ b, P (i a) (Q a U (e b)) (e b) := by
  classical
  intro dg U e X
  let F := fun a => xStructureLowSource S B T θ J (Q a) (i a) W g
  let s := paracontrolledResonantFinset T θ J
  have htensor (a : ι) (l : Fin 2) :
      paracontrolledResonantTensor T θ (fun k => dyadicDuhamel K χ (d k)
        (xStructureLowSource S B T θ J (Q a) (i a) W g))
        (fun k t x => covD (yAct S) (B t) l (g k t) x) t x =
        ∑ v ∈ s, dyadicDuhamel K χ (d v.1.1) (F a) t x ⊗ₜ[ℝ] dg l v.1.2 :=
    paraMain_tsum_eq_sum hθ _ fun v hv => by
      change _ ⊗ₜ[ℝ] dg l v.1.2 = _
      simp [dg, hcap _ hv]
  have hright :
      (∑' v : ParacontrolledResonantPairs T θ, ∑ l, P l (X v.1.1) (dg l v.1.2)) =
        ∑ v ∈ s, ∑ l, P l (X v.1.1) (dg l v.1.2) :=
    paraMain_tsum_eq_sum hθ _ fun v hv => by simp [dg, hcap _ hv]
  rw [hright, Fintype.sum_prod_type]
  simp only [paraMain_Projected, htensor, map_sum, TensorProduct.lift.tmul, Finset.sum_sub_distrib]
  congr 1
  · change (∑ a, ∑ l, ∑ v ∈ s, P l (dyadicDuhamel K χ (d v.1.1) (F a) t x) (dg l v.1.2)) = _
    simp only [X, map_sum, LinearMap.sum_apply]
    let term (a : ι) (l : Fin 2) (v : ParacontrolledResonantPairs T θ) :=
      P l (dyadicDuhamel K χ (d v.1.1) (F a) t x) (dg l v.1.2)
    change (∑ a, ∑ l, ∑ v ∈ s, term a l v) = ∑ v ∈ s, ∑ l, ∑ a, term a l v
    calc
      _ = ∑ a, ∑ v ∈ s, ∑ l, term a l v :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ v ∈ s, ∑ a, ∑ l, term a l v := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ l, (if i a = l then cst / 4 else 0) •
      ∑ b, P l (Q a U (e b)) (e b)) = _
    have hc (l : Fin 2) :
        (if i a = l then cst / 4 else 0) • (∑ b, P l (Q a U (e b)) (e b)) =
          if l = i a then cst • ((1 / 4 : ℝ) • ∑ b, P l (Q a U (e b)) (e b)) else 0 := by
      by_cases h : l = i a
      · subst l
        simp [smul_smul, div_eq_mul_inv]
      · simp [h, Ne.symm h]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_ext {u v : Y} (h₁ : ∀ i, specificLieSlot i u = specificLieSlot i v)
    (h₂ : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
  exact Prod.ext (PiLp.ext h₁) h₂
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_slot_one (u : OneFormVal 𝔤) (i : Fin 2) :
    specificLieSlot (V := V) i (yInl u) = u i := rfl
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_slot_zero (u : OneFormVal 𝔤) :
    specificHiggsSlot (yInl (V := V) u) = 0 := rfl
private theorem paraMain_White_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificWhite S j w (v j)) = yInl (WithLp.toLp 2 fun a =>
      ∑ j, ((2 : ℝ) • S.bracket (w.fst j) ((v j).fst a) -
        S.bracket (w.fst j) ((v a).fst j))) := by
  apply paraMain_ext
  · intro a
    simp only [specificWhite, specificOneForm_apply, map_sum, paraMain_slot_one,
      LinearMap.sub_apply, LinearMap.smul_apply, specificBracket_apply,
      Finset.sum_sub_distrib]
    congr 1
    have h (j : Fin 2) :
        ((if a = j then ∑ k, specificBracket S k k else 0) w) (v j) =
          if j = a then ∑ k, S.bracket (w.fst k) ((v a).fst k) else 0 := by
      by_cases hj : j = a
      · subst j
        simp only [↓reduceIte, LinearMap.sum_apply, specificBracket_apply]
      · simp only [ite_eq_right hj, ite_eq_right (Ne.symm hj), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificWhite, specificOneForm_apply, map_sum, paraMain_slot_zero,
      Finset.sum_const_zero]
private theorem paraMain_Black_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificBlack S j w (v j)) = yInl (WithLp.toLp 2 fun a =>
      bil S (w.snd ⊗ₜ[ℝ] (v a).snd)) := by
  apply paraMain_ext
  · intro a
    simp only [specificBlack, specificOneForm_apply, map_sum, paraMain_slot_one]
    have h (j : Fin 2) :
        ((if a = j then specificBil S else 0) w) (v j) =
          if j = a then bil S (w.snd ⊗ₜ[ℝ] (v a).snd) else 0 := by
      by_cases hj : j = a
      · subst j
        simp only [↓reduceIte, specificBil_apply]
      · simp only [ite_eq_right hj, ite_eq_right (Ne.symm hj), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificBlack, specificOneForm_apply, map_sum, paraMain_slot_zero,
      Finset.sum_const_zero]
private theorem paraMain_OutputOne_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputOne S l u (v l)) = yInl (WithLp.toLp 2 fun i =>
      ∑ j, ((2 : ℝ) • S.bracket (u.fst j) ((v j).fst i - (v i).fst j) +
        (2 : ℝ) • S.bracket (u.fst i) ((v j).fst j))) := by
  apply paraMain_ext
  · intro i
    simp only [specificOutputOne, specificOneForm_apply, map_sum, paraMain_slot_one,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      specificBracket_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_sub, smul_sub]
    congr 2
    have h (l : Fin 2) :
        ((if i = l then (2 : ℝ) • ∑ k, specificBracket S k k else 0) u) (v l) =
          if l = i then ∑ k, (2 : ℝ) • S.bracket (u.fst k) ((v i).fst k) else 0 := by
      by_cases hl : l = i
      · subst l
        simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.sum_apply,
          specificBracket_apply, Finset.smul_sum]
      · simp only [ite_eq_right hl, ite_eq_right (Ne.symm hl), LinearMap.zero_apply]
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [specificOutputOne, specificOneForm_apply, map_sum, paraMain_slot_zero,
      Finset.sum_const_zero]
private theorem paraMain_White_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (w y : Y) :
    (specificWhite S l w y).fst a = (2 : ℝ) • S.bracket (w.fst l) (y.fst a) -
      if a = l then ∑ k, S.bracket (w.fst k) (y.fst k) else 0 := by
  by_cases h : a = l <;>
    simp [specificWhite, specificOneForm_apply, yInl, specificBracket_apply, h]
private theorem paraMain_Black_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (w y : Y) :
    (specificBlack S l w y).fst a = if a = l then bil S (w.snd ⊗ₜ[ℝ] y.snd) else 0 := by
  by_cases h : a = l <;>
    simp [specificBlack, specificOneForm_apply, yInl, specificBil_apply, h]
private theorem paraMain_OutputOne_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (u v : Y) :
    specificLieSlot a (specificOutputOne S l u v) =
      (2 : ℝ) • S.bracket (u.fst l) (v.fst a) -
        (if a = l then (2 : ℝ) • ∑ k, S.bracket (u.fst k) (v.fst k) else 0) +
        (2 : ℝ) • S.bracket (u.fst a) (v.fst l) := by
  by_cases h : a = l <;>
    simp [specificOutputOne, specificOneForm_apply, paraMain_slot_one, specificBracket_apply, h]
private theorem paraMain_one_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
        specificOutputOne S a.2 (specificWB S a w (e b)) (e b)) =
      -(yInl (WithLp.toLp 2 (fun i => casimirGG S (stdOrthonormalBasis ℝ 𝔤) (w.fst i)))) := by
  intro e
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  apply paraMain_ext
  · intro i
    simp only [specificWB, Bool.false_eq_true, ite_false, ite_true, map_add, map_sum, map_smul,
      map_neg, paraMain_slot_one, paraMain_OutputOne_component]
    rw [show (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
        ((2 : ℝ) • S.bracket ((specificWhite S l w (e b)).fst l) ((e b).fst i) -
          (if i = l then (2 : ℝ) • ∑ k, S.bracket ((specificWhite S l w (e b)).fst k) ((e b).fst k)
            else 0) +
          (2 : ℝ) • S.bracket ((specificWhite S l w (e b)).fst i) ((e b).fst l))) =
        -casimirGG S (stdOrthonormalBasis ℝ 𝔤) (w.fst i) from by
      simp only [paraMain_White_component]
      exact paracontrolled_specific_one_counterterm S e (stdOrthonormalBasis ℝ 𝔤) w i]
    apply add_eq_right.mpr
    apply Finset.sum_eq_zero
    intro l _
    have hz := paracontrolled_specific_one_black_counterterm_eq_zero S e w
    have htrace : (∑ b, ∑ k : Fin 2, S.bracket ((specificBlack S l w (e b)).fst k)
        ((e b).fst k)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = l <;> simp [paraMain_Black_component, hk, hz]
    by_cases h : i = l
    · subst i
      simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.smul_sum, htrace]
      simp [paraMain_Black_component, hz]
    · simp [paraMain_Black_component, h, hz, ← Finset.smul_sum]
  · simp only [map_add, map_sum, map_smul, map_neg, specificOutputOne, specificOneForm_apply,
      paraMain_slot_zero, Finset.sum_const_zero, smul_zero, add_zero, neg_zero]
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_inl_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 2 → 𝔤) :
    (∑ a ∈ s, (yInl (V := V) (WithLp.toLp 2 (f a)))) =
      yInl (WithLp.toLp 2 (fun i => ∑ a ∈ s, f a i)) := by
  apply paraMain_ext
  · intro i
    simp only [map_sum, paraMain_slot_one]
  · simp only [map_sum, paraMain_slot_zero, Finset.sum_const_zero]
private theorem paraMain_Phi_sum (S : YMHSetting n 𝔤 V) (w : Y) (v : Fin 2 → Y) :
    (∑ j, specificPhi S j w (v j)) =
      yInr ((2 : ℝ) • ∑ j, S.ρStar (w.fst j) (v j).snd) := by
  simp only [specificPhi, specificHiggs_apply, LinearMap.smul_apply, specificRho_apply]
  rw [← map_sum, ← Finset.smul_sum]
private theorem paraMain_OutputTwo_component (S : YMHSetting n 𝔤 V) (l a : Fin 2) (u v : Y) :
    specificLieSlot a (specificOutputTwo S l u v) =
      if a = l then (2 : ℝ) • bil S (u.snd ⊗ₜ[ℝ] v.snd) else 0 := by
  by_cases h : a = l <;>
    simp [specificOutputTwo, specificOneForm_apply, paraMain_slot_one, specificBil_apply, h]
private theorem paraMain_OutputTwo_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputTwo S l u (v l)) =
      yInl (WithLp.toLp 2 fun a => (2 : ℝ) • bil S (u.snd ⊗ₜ[ℝ] (v a).snd)) := by
  apply paraMain_ext
  · intro a
    simp only [map_sum, paraMain_OutputTwo_component, paraMain_slot_one, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  · simp only [specificOutputTwo, specificOneForm_apply, map_sum, paraMain_slot_zero,
      Finset.sum_const_zero]
private theorem paraMain_two_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b, specificOutputTwo S l (specificPhi S l w (e b)) (e b)) =
      -(yInl (WithLp.toLp 2 (fun i => casimirGV S (stdOrthonormalBasis ℝ V) (w.fst i)))) := by
  intro e
  apply paraMain_ext
  · intro i
    simp only [map_sum, map_smul, map_neg, paraMain_slot_one, paraMain_OutputTwo_component]
    have h (l : Fin 2) :
        (1 / 4 : ℝ) • (∑ b,
          if i = l then (2 : ℝ) • bil S ((specificPhi S l w (e b)).snd ⊗ₜ[ℝ] (e b).snd)
          else 0) =
        if i = l then -casimirGV S (stdOrthonormalBasis ℝ V) (w.fst i) else 0 := by
      by_cases hl : i = l
      · subst l
        simpa only [↓reduceIte, specificPhi, specificHiggs_snd, LinearMap.smul_apply,
          specificRho_apply] using
          paracontrolled_specific_two_counterterm S e (stdOrthonormalBasis ℝ V) w i
      · simp [hl]
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [map_sum, map_smul, map_neg, specificOutputTwo, specificOneForm_apply,
      paraMain_slot_zero, smul_zero, Finset.sum_const_zero, neg_zero]
private theorem paraMain_OutputThree_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputThree S l u (v l)) =
      yInr ((2 : ℝ) • ∑ l, S.ρStar (u.fst l) (v l).snd) := by
  simp only [specificOutputThree_apply]
  rw [← map_sum, ← Finset.smul_sum]
private theorem paraMain_three_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
        specificOutputThree S a.2 (specificWB S a w (e b)) (e b)) =
      -yInr (casimirVG S (stdOrthonormalBasis ℝ 𝔤) w.snd) := by
  intro e
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [specificWB, Bool.false_eq_true, ite_false, ite_true, specificOutputThree_apply,
    ← map_sum (yInr (𝔤 := 𝔤)), ← map_smul (yInr (𝔤 := 𝔤)), ← map_add (yInr (𝔤 := 𝔤)),
    ← map_neg (yInr (𝔤 := 𝔤))]
  congr 1
  rw [show (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      (2 : ℝ) • S.ρStar ((specificBlack S l w (e b)).fst l) (e b).snd) =
        -casimirVG S (stdOrthonormalBasis ℝ 𝔤) w.snd from by
    simpa only [paraMain_Black_component, ↓reduceIte] using
      paracontrolled_specific_three_counterterm S e (stdOrthonormalBasis ℝ 𝔤) w]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro l _
  have hz := paracontrolled_specific_three_white_counterterm_eq_zero S e w
  simp only [paraMain_White_component, ↓reduceIte, map_sub, sub_apply,
    map_smul, smul_apply, map_sum, sum_apply, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hz, smul_zero, zero_sub]
  rw [Finset.sum_comm]
  simp [hz]
private theorem paraMain_OutputFour_sum (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ l, specificOutputFour S l u (v l)) =
      yInr (-((2 : ℝ) • ∑ l, S.ρStar ((v l).fst l) u.snd)) := by
  simp only [specificOutputFour_apply]
  rw [← map_sum, Finset.sum_neg_distrib, ← Finset.smul_sum]
private theorem paraMain_four_covariance (S : YMHSetting n 𝔤 V) (w : Y) :
    let e := stdOrthonormalBasis ℝ Y
    (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b, specificOutputFour S l (specificPhi S l w (e b)) (e b)) =
      0 := by
  intro e
  have hz := paracontrolled_specific_four_counterterm_eq_zero S e w
  apply Finset.sum_eq_zero
  intro l _
  simp only [specificOutputFour_apply, specificPhi, specificHiggs_snd, LinearMap.smul_apply,
    specificRho_apply, map_smul, ← map_sum (yInr (𝔤 := 𝔤)), Finset.sum_neg_distrib,
    ← Finset.smul_sum, hz, smul_zero, neg_zero, map_zero]
private theorem paraMain_projected_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (Q P : Bilin) (i l : Fin 2) (W : Blocks)
    (t : ℝ) (x : Torus2) :
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    paraMain_Projected S B K χ T (thetaOf ϰ) (m + 1) Q P i l cst W g t x =
      TensorProduct.lift P (paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W t x) := by
  intro g cst
  simp only [paraMain_Projected, paracontrolledEstimateSource, paracontrolledRawTensor,
    map_sub, map_smul, map_sum, TensorProduct.lift.tmul]
  rfl
private theorem paraMain_XWB (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (KF : Kernel) (χ : ℝ → ℝ) (T θ : ℝ) (J : ℕ) (W g : Blocks) (t : ℝ) (x : Torus2)
    (htime : t ∈ Ioc 0 T) (hRows : ∀ k, DyadicRowsPreserveL1 KF χ T (d k))
    (hInt : ∀ a : Bool × Fin 2, Integrable (Function.uncurry
      (xStructureLowSource S B T θ J (specificWB S a) a.2 W g)) (schauderCylinder T)) :
    ∀ k : ℕ, (∑ a, dyadicDuhamel KF χ (d k)
      (xStructureLowSource S B T θ J (specificWB S a) a.2 W g) t x) =
      xOp S B T θ J g W KF χ k t x := by
  let cap := cappedScales T J
  let low := lowScales T θ
  let dg := linDeriv S B g
  let Fwh := xWhiteForcing S B T θ J g W
  let Fbl := xBlackForcing S B T θ J g W
  let X := xOp S B T θ J g W KF χ
  let F (a : Bool × Fin 2) := xStructureLowSource S B T θ J (specificWB S a) a.2 W g
  have hFwh : (∑ j : Fin 2, F (false, j)) = Fwh := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, Bool.false_eq_true, ite_false]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificWhite S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => paraMain_White_sum S (W l s y) (fun j => dg j k s y)
  have hFbl : (∑ j : Fin 2, F (true, j)) = Fbl := by
    funext s y
    simp only [Finset.sum_apply, F, xStructureLowSource, specificWB, ite_true]
    change (∑ j : Fin 2, ∑ k ∈ cap, ∑ l ∈ low k, specificBlack S j (W l s y) (dg j k s y)) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => paraMain_Black_sum S (W l s y) (fun j => dg j k s y)
  have hX (k : ℕ) : (∑ a, dyadicDuhamel KF χ (d k) (F a) t x) = X k t x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [add_comm]
    change _ = dyadicDuhamel KF χ (d k) Fwh t x + dyadicDuhamel KF χ (d k) Fbl t x
    rw [← hFwh, ← hFbl,
      paraMain_duhamel_sum KF χ (hRows k) (fun j => F (false, j))
        (fun j => hInt (false, j)) htime x,
      paraMain_duhamel_sum KF χ (hRows k) (fun j => F (true, j)) (fun j => hInt (true, j)) htime x]
  exact hX

private theorem paraMain_rowOne_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (KF K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (W : Blocks)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hRows : ∀ k, DyadicRowsPreserveL1 KF χ T (d k))
    (hInt : ∀ a : Bool × Fin 2, Integrable (Function.uncurry (xStructureLowSource S B T
      (thetaOf ϰ) (m + 1) (specificWB S a) a.2 W
      (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear)) (schauderCylinder T))
    (t : ℝ) (htime : t ∈ Ioc 0 T) (x : Torus2) :
    let θ := thetaOf ϰ
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    paraRowOne S B T θ (m + 1) g W KF χ cst t x =
      ∑ a : (Bool × Fin 2) × Fin 2, TensorProduct.lift (specificOutputOne S a.2)
        (paracontrolledEstimateSource S B KF K₀ χ ρ ϰ T m input
          (specificWB S a.1) a.1.2 a.2 W t x) := by
  classical
  intro θ g cst
  let dg := linDeriv S B g
  let Wsum := blockSum T W
  let Res := ResonantPairs T θ
  let X := xOp S B T θ (m + 1) g W KF χ
  let term := paraRowOne S B T θ (m + 1) g W KF χ cst
  change term t x = _
  simp_rw [← paraMain_projected_eq]
  let F (a : Bool × Fin 2) := xStructureLowSource S B T θ (m + 1) (specificWB S a) a.2 W g
  have hX : ∀ k, (∑ a, dyadicDuhamel KF χ (d k) (F a) t x) = X k t x :=
    paraMain_XWB S B KF χ T θ (m + 1) W g t x htime hRows hInt
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    paraMain_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  rw [paraMain_sum_pointwise S B KF χ T θ (m + 1) (specificWB S) Prod.snd
    (specificOutputOne S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputOne S l (∑ a, dyadicDuhamel KF χ (d v.1.1) (F a) t x) (dg l v.1.2 t x)) -
    cst • (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputOne S a.2 (specificWB S a (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [paraMain_one_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, paraMain_OutputOne_sum]
  let f (v : Res) (i : Fin 2) := ∑ j : Fin 2,
    ((2 : ℝ) • S.bracket ((X v.1.1 t x).fst j)
        ((dg j v.1.2 t x).fst i - (dg i v.1.2 t x).fst j) +
      (2 : ℝ) • S.bracket ((X v.1.1 t x).fst i) ((dg j v.1.2 t x).fst j))
  let s := paracontrolledResonantFinset T θ (m + 1)
  have hf (v : Res) (hv : m + 1 < v.1.2) (i : Fin 2) : f v i = 0 := by
    simp [f, hcap _ hv]
  change term t x = (∑' v : Res, yInl (WithLp.toLp 2 (f v))) + _
  rw [paraMain_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by
    rw [show f v = 0 from funext (hf v hv)]
    exact map_zero _), paraMain_inl_sum]
  apply paraMain_ext
  · intro i
    simp only [term, paraRowOne, map_add, map_smul, paraMain_slot_one]
    rw [paraMain_tsum_eq_sum hθ (fun v => f v i) (fun v hv => hf v hv i)]
  · simp only [term, paraRowOne, map_add, map_smul, paraMain_slot_zero, smul_zero, add_zero]
private theorem paraMain_XPhi (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : Kernel) (χ : ℝ → ℝ) (T θ : ℝ) (J : ℕ) (W g : Blocks)
    (t : ℝ) (x : Torus2) (ht : t ∈ Ioc 0 T) (hRows : ∀ k, DyadicRowsPreserveL1 K χ T (d k))
    (hInt : ∀ j, Integrable (Function.uncurry (xStructureLowSource S B T θ J
      (specificPhi S j) j W g)) (schauderCylinder T)) (k : ℕ) :
    (∑ j, dyadicDuhamel K χ (d k) (xStructureLowSource S B T θ J (specificPhi S j) j W g) t x) =
      xHiggsOp S B T θ J g W K χ k t x := by
  let F j := xStructureLowSource S B T θ J (specificPhi S j) j W g
  rw [← paraMain_duhamel_sum K χ (hRows k) F hInt ht x]
  congr 1
  funext s y
  simp only [Finset.sum_apply, F, xStructureLowSource]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => paraMain_Phi_sum S (W l s y)
    (fun j => linDeriv S B g j r s y)
private theorem paraMain_rowTwo_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (KF K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (W : Blocks)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hRows : ∀ k, DyadicRowsPreserveL1 KF χ T (d k))
    (hInt : ∀ a : Fin 2, Integrable (Function.uncurry (xStructureLowSource S B T
      (thetaOf ϰ) (m + 1) (specificPhi S a) a W
      (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear)) (schauderCylinder T))
    (t : ℝ) (htime : t ∈ Ioc 0 T) (x : Torus2) :
    let θ := thetaOf ϰ
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    paraRowTwo S B T θ (m + 1) g W KF χ cst t x =
      ∑ a : Fin 2 × Fin 2, TensorProduct.lift (specificOutputTwo S a.2)
        (paracontrolledEstimateSource S B KF K₀ χ ρ ϰ T m input
          (specificPhi S a.1) a.1 a.2 W t x) := by
  classical
  intro θ g cst
  let dg := linDeriv S B g
  let Wsum := blockSum T W
  let Res := ResonantPairs T θ
  let Xφ := xHiggsOp S B T θ (m + 1) g W KF χ
  let term := paraRowTwo S B T θ (m + 1) g W KF χ cst
  change term t x = _
  simp_rw [← paraMain_projected_eq]
  let F (j : Fin 2) := xStructureLowSource S B T θ (m + 1) (specificPhi S j) j W g
  have hX (k : ℕ) : (∑ j, dyadicDuhamel KF χ (d k) (F j) t x) = Xφ k t x :=
    paraMain_XPhi S B KF χ T θ (m + 1) W g t x htime hRows hInt k
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    paraMain_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  change term t x = ∑ a : Fin 2 × Fin 2, paraMain_Projected S B KF χ T θ (m + 1)
    (specificPhi S a.1) (specificOutputTwo S a.2) (id a.1) a.2 cst W g t x
  rw [paraMain_sum_pointwise S B KF χ T θ (m + 1) (specificPhi S) id
    (specificOutputTwo S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputTwo S l (∑ j, dyadicDuhamel KF χ (d v.1.1) (F j) t x) (dg l v.1.2 t x)) -
    cst • (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputTwo S l (specificPhi S l (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [paraMain_two_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, paraMain_OutputTwo_sum]
  let f (v : Res) (i : Fin 2) := bil S ((Xφ v.1.1 t x).snd ⊗ₜ[ℝ] (dg i v.1.2 t x).snd)
  have hf (v : Res) (hv : m + 1 < v.1.2) (i : Fin 2) : f v i = 0 := by
    simp [f, hcap _ hv]
  change term t x = (∑' v : Res, yInl (WithLp.toLp 2 (fun i => (2 : ℝ) • f v i))) + _
  rw [paraMain_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by
    rw [show (fun i => (2 : ℝ) • f v i) = 0 from funext (fun i => by simp [hf v hv i])]
    exact map_zero _), paraMain_inl_sum]
  apply paraMain_ext
  · intro i
    simp only [term, paraRowTwo, map_add, map_smul, paraMain_slot_one]
    rw [paraMain_tsum_eq_sum hθ (fun v => f v i) (fun v hv => hf v hv i), Finset.smul_sum]
  · simp only [term, paraRowTwo, map_add, map_smul, paraMain_slot_zero, smul_zero, add_zero]
private theorem paraMain_rowThree_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (KF K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (W : Blocks)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hRows : ∀ k, DyadicRowsPreserveL1 KF χ T (d k))
    (hInt : ∀ a : Bool × Fin 2, Integrable (Function.uncurry (xStructureLowSource S B T
      (thetaOf ϰ) (m + 1) (specificWB S a) a.2 W
      (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear)) (schauderCylinder T))
    (t : ℝ) (htime : t ∈ Ioc 0 T) (x : Torus2) :
    let θ := thetaOf ϰ
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    paraRowThree S B T θ (m + 1) g W KF χ cst t x =
      ∑ a : (Bool × Fin 2) × Fin 2, TensorProduct.lift (specificOutputThree S a.2)
        (paracontrolledEstimateSource S B KF K₀ χ ρ ϰ T m input
          (specificWB S a.1) a.1.2 a.2 W t x) := by
  classical
  intro θ g cst
  let dg := linDeriv S B g
  let Wsum := blockSum T W
  let Res := ResonantPairs T θ
  let X := xOp S B T θ (m + 1) g W KF χ
  let term := paraRowThree S B T θ (m + 1) g W KF χ cst
  change term t x = _
  simp_rw [← paraMain_projected_eq]
  let F (a : Bool × Fin 2) := xStructureLowSource S B T θ (m + 1) (specificWB S a) a.2 W g
  have hX : ∀ k, (∑ a, dyadicDuhamel KF χ (d k) (F a) t x) = X k t x :=
    paraMain_XWB S B KF χ T θ (m + 1) W g t x htime hRows hInt
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    paraMain_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  rw [paraMain_sum_pointwise S B KF χ T θ (m + 1) (specificWB S) Prod.snd
    (specificOutputThree S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputThree S l (∑ a, dyadicDuhamel KF χ (d v.1.1) (F a) t x) (dg l v.1.2 t x)) -
    cst • (∑ a : Bool × Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputThree S a.2 (specificWB S a (Wsum t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [paraMain_three_covariance S (Wsum t x), smul_neg, sub_neg_eq_add]
  simp_rw [hX, paraMain_OutputThree_sum]
  let f (v : Res) := ∑ j : Fin 2, S.ρStar ((X v.1.1 t x).fst j) (dg j v.1.2 t x).snd
  have hf (v : Res) (hv : m + 1 < v.1.2) : f v = 0 := by simp [f, hcap _ hv]
  change yInr ((2 : ℝ) • (∑' v : Res, f v) + _) =
    (∑' v : Res, yInr (𝔤 := 𝔤) ((2 : ℝ) • f v)) + _
  rw [paraMain_tsum_eq_sum hθ f hf,
    paraMain_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by simp [hf v hv]), ← map_sum,
    ← Finset.smul_sum, ← map_smul (yInr (𝔤 := 𝔤)), ← map_add (yInr (𝔤 := 𝔤))]
private theorem paraMain_rowFour_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (KF K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (W : Blocks)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hRows : ∀ k, DyadicRowsPreserveL1 KF χ T (d k))
    (hInt : ∀ a : Fin 2, Integrable (Function.uncurry (xStructureLowSource S B T
      (thetaOf ϰ) (m + 1) (specificPhi S a) a W
      (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear)) (schauderCylinder T))
    (t : ℝ) (htime : t ∈ Ioc 0 T) (x : Torus2) :
    let θ := thetaOf ϰ
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    paraRowFour S B T θ (m + 1) g W KF χ t x =
      ∑ a : Fin 2 × Fin 2, TensorProduct.lift (specificOutputFour S a.2)
        (paracontrolledEstimateSource S B KF K₀ χ ρ ϰ T m input
          (specificPhi S a.1) a.1 a.2 W t x) := by
  classical
  intro θ g
  let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
  let dg := linDeriv S B g
  let Wsum := blockSum T W
  let Res := ResonantPairs T θ
  let Xφ := xHiggsOp S B T θ (m + 1) g W KF χ
  let term := paraRowFour S B T θ (m + 1) g W KF χ
  change term t x = _
  simp_rw [← paraMain_projected_eq]
  let F (j : Fin 2) := xStructureLowSource S B T θ (m + 1) (specificPhi S j) j W g
  have hX (k : ℕ) : (∑ j, dyadicDuhamel KF χ (d k) (F j) t x) = Xφ k t x :=
    paraMain_XPhi S B KF χ T θ (m + 1) W g t x htime hRows hInt k
  have hcap (k : ℕ) (hk : m + 1 < k) (l : Fin 2) : dg l k t x = 0 :=
    paraMain_dg_cap S B ϰ T _ χ ρ m input k hk l t x
  change term t x = ∑ a : Fin 2 × Fin 2, paraMain_Projected S B KF χ T θ (m + 1)
    (specificPhi S a.1) (specificOutputFour S a.2) (id a.1) a.2 cst W g t x
  rw [paraMain_sum_pointwise S B KF χ T θ (m + 1) (specificPhi S) id
    (specificOutputFour S) cst W g t x hθ hcap]
  change term t x = (∑' v : Res, ∑ l,
    specificOutputFour S l (∑ j, dyadicDuhamel KF χ (d v.1.1) (F j) t x) (dg l v.1.2 t x)) -
    cst • (∑ l : Fin 2, (1 / 4 : ℝ) • ∑ b,
      specificOutputFour S l
        (specificPhi S l (xStructureReconstruct T W t x) (stdOrthonormalBasis ℝ Y b))
        (stdOrthonormalBasis ℝ Y b))
  rw [paraMain_four_covariance, smul_zero, sub_zero]
  simp_rw [hX, paraMain_OutputFour_sum]
  let f (v : Res) := ∑ j : Fin 2, S.ρStar ((dg j v.1.2 t x).fst j) (Xφ v.1.1 t x).snd
  have hf (v : Res) (hv : m + 1 < v.1.2) : f v = 0 := by simp [f, hcap _ hv]
  change yInr (-((2 : ℝ) • ∑' v : Res, f v)) = ∑' v : Res, yInr (𝔤 := 𝔤) (-(2 • f v))
  rw [paraMain_tsum_eq_sum hθ f hf,
    paraMain_tsum_eq_sum (J := m + 1) hθ _ (fun v hv => by simp [hf v hv]), ← map_sum,
    Finset.sum_neg_distrib, ← Finset.smul_sum]

private theorem paraMain_norm_congr (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : Kernel) (χ : ℝ → ℝ) (T α η : ℝ) {F G : ℝ → Torus2 → Y}
    (h : ∀ t ∈ Ioc 0 T, F t = G t) :
    nlNorm (yAct S) B K χ T α η F = nlNorm (yAct S) B K χ T α η G := by
  unfold nlNorm
  simp only [nlBlockNorm_congr_Ioc K χ α η _ h]
private theorem paraMain_cap (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (K₀ : Kernel) (χ ρ : ℝ → ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    {j : ℕ} (hj : m + 1 < j) :
    (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear j = 0 := by
  rw [(makeEnhancedData_linear_cap S B ϰ T K₀ χ ρ m input).1]
  simp [xStructureCappedBlocks, hj.not_ge]
omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem paraMain_resonant_sub (T θ : ℝ) {J : ℕ} (hθ : θ ≤ 1 / 2)
    (e e' g g' : ℕ → ℝ → Torus2 → Y)
    (hg : ∀ j, J < j → g j = 0) (hg' : ∀ j, J < j → g' j = 0) (t : ℝ) (x : Torus2) :
    paracontrolledResonantTensor T θ e g t x - paracontrolledResonantTensor T θ e' g' t x =
      paracontrolledResonantTensor T θ (e - e') g t x +
        paracontrolledResonantTensor T θ e' (g - g') t x := by
  have hsub : ∀ j, J < j → (g - g') j = 0 := by
    intro j hj
    simp [hg j hj, hg' j hj]
  rw [paracontrolledResonantTensor_eq_sum T θ hθ e g hg,
    paracontrolledResonantTensor_eq_sum T θ hθ e' g' hg',
    paracontrolledResonantTensor_eq_sum T θ hθ (e - e') g hg,
    paracontrolledResonantTensor_eq_sum T θ hθ e' (g - g') hsub]
  simp only [Pi.sub_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  abel

private theorem paraMain_src_diff_le (S : YMHSetting n 𝔤 V) (Q : Bilin)
    (hQ : IsYEquivariant S Q) (L : Y₂ →ₗ[ℝ] Y) :
    ∀ᶠ C₀ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ), ∀ χ ∈ dyadicCutoffClass,
      ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ 1 / 128 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {q p' : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} (ρ : ℝ → ℝ) (m m' : ℕ)
          (input input' : EnhancedAnsatz 𝔤 V) (i l : Fin 2) (W W' : Blocks),
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsCovHeatKernelCurv S S.bracket T B q →
          IsCovHeatKernel (oneFormAct S.bracket) T B p' → IsCovHeatKernel (higgsAct S) T B p →
          VanishesEarly T (1 / 16) W → VanishesEarly T (1 / 16) W' →
          let K := yKernel q p
          let K₀ := yKernel p' p
          let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
          let D' := makeEnhancedData S B ϰ T K₀ χ ρ m' input'
          let ξ := enhancedDataSize S B ϰ T D
          let ξ' := enhancedDataSize S B ϰ T D'
          let dist := enhancedDataDistance S B ϰ T D D'
          let Z := solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ)
          ξ < ⊤ → ξ' < ⊤ → dist < ⊤ → Z W < ⊤ → Z W' < ⊤ → Z (W - W') < ⊤ →
          nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ) (fun t x => L
              (paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W t x -
                paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m' input' Q i l W' t x)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2)) *
              (Z (W - W') * ξ ^ 2 + Z W' * (ξ + ξ') * dist) := by
  filter_upwards [localMap_paraStructure_resonantDifference_le S Q hQ L,
    localMap_paraContraction_entryDifference_le S Q L, localMap_paraContraction_le S Q L,
    xStructure_duhamel_regular_of_bounded S] with C₀ hs hd hc he
  filter_upwards [hs, hd, hc, he, paracontrolled_estimate_exponents] with ϰ hs hd hc he hpar
  obtain ⟨_, _, hθ, _, _, ha, hr, _⟩ := hpar
  have ha₀ : 0 < 1 - reg1Of ϰ := by linarith
  have hr₀ := ENNReal.one_le_ofReal.mpr hr
  intro χ hχ
  obtain ⟨T₀, hT₀, hTm, Cs, hCs, hs⟩ := hs χ hχ
  obtain ⟨Cd, hCd, hd⟩ := hd χ hχ
  obtain ⟨Cc, hCc, hc⟩ := hc χ hχ
  refine ⟨T₀, hT₀, hTm, Cs + Cc + Cd, by positivity, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' i l W W' hT hT' hB hLoss hq hp' hp hW hW'
    K K₀ D D' ξ ξ' dist Z hξ hξ' hdist hz hz' hzΔ
  have ht := hT'.trans hTm
  let θ := thetaOf ϰ
  let g := D.ansatz.linear
  let g' := D'.ansatz.linear
  let X := modSolNorm (yAct S) B ϰ T (-kappaOf ϰ)
  let J := max m m' + 1
  have hJ₁ : m + 1 ≤ J := Nat.succ_le_succ (le_max_left _ _)
  have hJ₂ : m' + 1 ≤ J := Nat.succ_le_succ (le_max_right _ _)
  have hg : ∀ j, m + 1 < j → g j = 0 := fun _ => paraMain_cap S B ϰ T K₀ χ ρ m input
  have hg' : ∀ j, m' + 1 < j → g' j = 0 := fun _ => paraMain_cap S B ϰ T K₀ χ ρ m' input'
  have hgJ : ∀ j, J < j → g j = 0 := fun j hj => hg j (hJ₁.trans_lt hj)
  have hgJ' : ∀ j, J < j → g' j = 0 := fun j hj => hg' j (hJ₂.trans_lt hj)
  obtain ⟨hx, hv⟩ := enhancedDataSize_linear_and_para_le S B ϰ T D i l
  have hx' := (enhancedDataSize_linear_and_para_le S B ϰ T D' i l).1
  have hxΔ := (localMap_paraDataDifference_norms S B ϰ T D D' hr₀).1
  let E := fun U f => paracontrolledStructureError S B K K₀ χ Q i (blockSum T U)
    (linSum T J f) (xStructureLowSource S B T θ J Q i U f)
  let tensor e f := paracontrolledResonantTensor T θ e (fun j s y => linDeriv S B f l j s y)
  let F₁ := fun t x => L (tensor (E W g) g t x - tensor (E W' g') g' t x)
  let v := D.paracontrolled i l
  let v' := D'.paracontrolled i l
  let WΔ := W - W'
  let F₂ := fun t x => L (paracontrolledContraction Q (blockSum T WΔ t x) (v t x))
  let F₃ := fun t x => L (paracontrolledContraction Q (blockSum T W' t x) ((v - v') t x))
  let N := nlNorm (yAct S) B K χ T (-1 + reg2Of ϰ) (-lambdaOf ϰ)
  let A := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let M := Z WΔ * ξ ^ 2 + Z W' * (ξ + ξ') * dist
  have h₁ : N F₁ ≤ ENNReal.ofReal Cs * A * M := by
    have h := hs J i l W W' g g' hT hT' hB hLoss hq hp' hp hW hW' hgJ hgJ' hz hz'
      (hx.trans_lt hξ) (hx'.trans_lt hξ') (hxΔ.trans_lt hdist)
    have h' : N F₁ ≤ ENNReal.ofReal Cs * A *
        (Z WΔ * X g ^ 2 + Z W' * (X g + X g') * X (g - g')) := by
      have he : F₁ = (fun t x => L (tensor (E W g) g t x)) -
          (fun t x => L (tensor (E W' g') g' t x)) := by
        funext t x
        exact map_sub L _ _
      rw [he]
      exact h
    exact h'.trans (mul_le_mul_right (add_le_add
      (mul_le_mul_right (pow_le_pow_left' hx 2) _)
      (mul_le_mul' (mul_le_mul_right (add_le_add hx hx') _) hxΔ)) _)
  have hgcap : xStructureCappedBlocks g (m + 1) = g :=
    (makeEnhancedData_linear_cap S B ϰ T K₀ χ ρ m input).2
  have hGs := (xStructure_capped_sources_regular S B (m + 1) Q i W g
    (by norm_num : 0 < (1 / 16 : ℝ))
    (fun j hj t hh => hW j hj t ⟨hh.1.le, hh.2⟩) hz (by rw [hgcap]; exact hx.trans_lt hξ)).1
  obtain ⟨hvc, hvb⟩ := paracontrolled_para_regular S B K₀ χ ρ ϰ T m input i l hθ.le hξ
    (fun j _ hj => (he χ hχ hT ht hB hLoss hq hp' hp hj hGs.1 hGs.2).2.2.1)
  have hWΔ : VanishesEarly T (1 / 16) WΔ := fun j hj t htt hh => by
    simp only [WΔ, Pi.sub_apply, hW j hj t htt hh, hW' j hj t htt hh, sub_zero]
  have hvfin := hv.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hξ.ne))
  have h₂ : N F₂ ≤ ENNReal.ofReal Cc * A * M := by
    have hb := hc WΔ v hT ht hB hLoss hq hp hWΔ hvc hvb hzΔ hvfin
    refine hb.trans ?_
    rw [mul_assoc (ENNReal.ofReal Cc * A)]
    exact mul_le_mul_right ((mul_le_mul_right hv (Z WΔ)).trans le_self_add) _
  have h₃ : N F₃ ≤ ENNReal.ofReal Cd * A * M := by
    have hb := hd ρ m m' input input' W' i l hT ht hB hLoss hq hp' hp hW' hξ hξ' hz'
    refine hb.trans ?_
    rw [mul_assoc (ENNReal.ofReal Cd * A), ← mul_assoc (Z W')]
    exact mul_le_mul_right le_add_self _
  have hsplit (t : ℝ) (x : Torus2) :=
    localMap_paracontrolledSource_sub_eq S B K K₀ χ ρ ϰ T hθ.le m m' input input' Q i l W W' t x
  have hS₁ := localMap_paraStructure_cap_eq S B T θ K K₀ χ Q i W g hJ₁ hg
  have hS₂ := localMap_paraStructure_cap_eq S B T θ K K₀ χ Q i W' g' hJ₂ hg'
  have hEq : ∀ t ∈ Ioc 0 T, (fun s x => L
      (paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input Q i l W s x -
        paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m' input' Q i l W' s x)) t =
        (F₁ + F₂ + F₃) t := by
    intro t htt
    funext x
    have hw := (xStructure_weighted_reconstruction_summable (yAct S) hT ht ha₀ W hz htt x).of_norm
    have hw' :=
      (xStructure_weighted_reconstruction_summable (yAct S) hT ht ha₀ W' hz' htt x).of_norm
    have hsum : blockSum T WΔ t x = blockSum T W t x - blockSum T W' t x := hw.tsum_sub hw'
    have hsplit' := hsplit t x
    dsimp only at hsplit'
    rw [hS₁, hS₂] at hsplit'
    have capDeriv (b : Blocks) (hb : ∀ j, J < j → b j = 0) (j : ℕ) (hj : J < j) :
        (fun s y => linDeriv S B b l j s y) = 0 := by
      funext s y
      simp [linDeriv, hb j hj, covD, torusPartial]
    have heq := paraMain_resonant_sub T θ hθ.le (E W g) (E W' g')
      (fun j s y => linDeriv S B g l j s y) (fun j s y => linDeriv S B g' l j s y)
      (capDeriv g hgJ) (capDeriv g' hgJ') t x
    rw [← heq, ← hsum] at hsplit'
    simp only [hsplit', F₁, F₂, F₃, tensor, Pi.add_apply, Pi.sub_apply, map_add]; rfl
  rw [paraMain_norm_congr S B K χ T _ _ hEq]
  refine (nlNorm_add_le K χ _ _ _ _).trans (add_le_add ((nlNorm_add_le K χ _ _ _ _).trans
    (add_le_add h₁ h₂)) h₃) |>.trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) hCd.le, ENNReal.ofReal_add hCs.le hCc.le]
  simp only [add_mul]; rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem paraMain_sol_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T α β η η' : ℝ} (hT : T ≤ 1) (hα : α ≤ β) (hη : η ≤ η')
    (f : ℕ → ℝ → Torus2 → E) : solNorm act B T α η f ≤ solNorm act B T β η' f := by
  refine (solNorm_le_iff α η f).2 fun j hj => ?_
  exact (solBlockNorm_mono_eta α (d j) (f j) hη hT).trans
    ((solBlockNorm_mono_alpha η' (d j) (f j) hα (one_le_pow₀ (by norm_num))).trans
      ((solNorm_le_iff β η' f).1 le_rfl j hj))
private theorem paraMain_pair_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T α η : ℝ) (f : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (g : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T α η (fun j t x => yInl (f j t x) + yInr (g j t x)) ≤
      solNorm (oneFormAct S.bracket) B T α η f + solNorm (higgsAct S) B T α η g := by
  refine (solNorm_le_iff α η _).2 fun j hj => ?_
  refine (solBlockNorm_add_le α η (d j) _ _).trans ?_
  rw [solBlockNorm_yInl, solBlockNorm_yInr]
  exact add_le_add ((solNorm_le_iff α η f).1 le_rfl j hj) ((solNorm_le_iff α η g).1 le_rfl j hj)
private theorem paraMain_quadratic_roots (S : YMHSetting n 𝔤 V)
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
private theorem paraMain_square_bound {a b : ℝ≥0∞} (h : a ^ (1 / 2 : ℝ) ≤ b) :
    a ≤ b ^ 2 := by
  have h' := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two] at h'
private theorem paraMain_quad_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T α η : ℝ) (D : EnhancedData 𝔤 V) (U : ℝ≥0∞)
    (hT : T ≤ 1) (hb₁ : α ≤ 1 - 2 * kappaOf ϰ) (hb₂ : η ≤ 0)
    (hX : enhancedDataSize S B ϰ T D ≤ U) :
    solNorm (oneFormAct S.bracket) B T α η D.ansatz.quadraticConn ≤ U ^ 2 ∧
    solNorm (oneFormAct S.bracket) B T α η D.ansatz.quadraticHiggsCurrent ≤ U ^ 2 ∧
    solNorm (higgsAct S) B T α η D.ansatz.quadraticMixed ≤ U ^ 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := paraMain_quadratic_roots S B ϰ T D
  let A := oneFormAct S.bracket
  let H := higgsAct S
  exact ⟨(paraMain_sol_mono A B hT hb₁ hb₂ D.ansatz.quadraticConn).trans
      (paraMain_square_bound (h₁.trans hX)),
    (paraMain_sol_mono A B hT hb₁ hb₂ D.ansatz.quadraticHiggsCurrent).trans
      (paraMain_square_bound (h₂.trans hX)),
    (paraMain_sol_mono H B hT hb₁ hb₂ D.ansatz.quadraticMixed).trans
      (paraMain_square_bound (h₃.trans hX))⟩
private theorem paraMain_det_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (hd : ℕ → ℝ → Torus2 → V) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) (localDetY Sd hd) ≤
      detBlockSize S B T ϰ Sd hd := by
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  refine (paraMain_pair_le S B T α η Sd hd).trans ?_
  unfold detBlockSize
  let f (p : ℝ × ℝ) := solNorm (oneFormAct S.bracket) B T p.1 p.2 Sd +
    solNorm (higgsAct S) B T p.1 p.2 hd
  change f (α, η) ≤ _
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := f) (by simp [α, η]))
private theorem paraMain_ball_components (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T ϰ c : ℝ} {R : ℝ≥0∞} {u : LocalUnknowns 𝔤 V}
    (hu : u ∈ localBall S B T ϰ R c) :
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 u.xWhite ≤ R ∧
    solNorm (oneFormAct S.bracket) B T (1 - reg1Of ϰ) 0 u.xBlack ≤ R ∧
    solNorm (higgsAct S) B T (1 - reg1Of ϰ) 0 u.xHiggs ≤ R ∧
    solNorm (oneFormAct S.bracket) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yConn ≤ R ∧
    solNorm (higgsAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ) u.yHiggs ≤ R := by
  have hh := hu.1
  simp only [localUnknownsDist, max_le_iff, and_assoc] at hh
  simpa only [LocalUnknowns.zero, sub_zero] using hh
private theorem paraMain_W_le (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ϰ T : ℝ) (D : EnhancedData 𝔤 V) (Sd : ℕ → ℝ → Torus2 → OneFormVal 𝔤)
    (hd : ℕ → ℝ → Torus2 → V) (u : LocalUnknowns 𝔤 V) (R U : ℝ≥0∞)
    (hT : T ≤ 1) (hreg : 2 * kappaOf ϰ ≤ reg1Of ϰ)
    (hα : 1 - reg1Of ϰ ≤ 1 + reg2Of ϰ)
    (hη : -1 + reg1Of ϰ - kappaOf ϰ ≤ -lambdaOf ϰ) (hη' : -lambdaOf ϰ ≤ 0)
    (hU : 1 ≤ U) (hR : R ≤ U) (hX : enhancedDataSize S B ϰ T D ≤ U)
    (hh : detBlockSize S B T ϰ Sd hd ≤ U) (hu : u ∈ localBall S B T ϰ R (1 / 16)) :
    solNorm (yAct S) B T (1 - reg1Of ϰ) (-1 + reg1Of ϰ - kappaOf ϰ) (localW Sd hd D u) ≤
      9 * U ^ 2 := by
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  let A := oneFormAct S.bracket
  let H := higgsAct S
  let b := U ^ 2
  have hub : U ≤ b := by
    simpa only [b, pow_two, one_mul] using mul_le_mul_left hU U
  have hb₁ : α ≤ 1 - 2 * kappaOf ϰ := by dsimp [α]; linarith
  have hb₂ : η ≤ 0 := hη.trans hη'
  obtain ⟨hxw, hxb, hxh, hyc, hyh⟩ := paraMain_ball_components S hu
  obtain ⟨hq₁, hq₂, hq₃⟩ := paraMain_quad_le S B ϰ T α η D U hT hb₁ hb₂ hX
  have hd₀ := (paraMain_det_le S B ϰ T Sd hd).trans (hh.trans hub)
  have hrb := hR.trans hub
  have haa : α ≤ α := le_rfl
  have hw := (paraMain_sol_mono A B hT haa hb₂ u.xWhite).trans (hxw.trans hrb)
  have hb' := (paraMain_sol_mono A B hT haa hb₂ u.xBlack).trans (hxb.trans hrb)
  have hφ := (paraMain_sol_mono H B hT haa hb₂ u.xHiggs).trans (hxh.trans hrb)
  have hy := (paraMain_sol_mono A B hT hα hη u.yConn).trans (hyc.trans hrb)
  have hy' := (paraMain_sol_mono H B hT hα hη u.yHiggs).trans (hyh.trans hrb)
  let f := D.ansatz.quadraticConn + D.ansatz.quadraticHiggsCurrent + u.xWhite + u.xBlack + u.yConn
  let g := D.ansatz.quadraticMixed + u.xHiggs + u.yHiggs
  have hc : solNorm A B T α η f ≤ b + b + b + b + b :=
    (solNorm_add_le α η _ _).trans (add_le_add ((solNorm_add_le α η _ _).trans
      (add_le_add ((solNorm_add_le α η _ _).trans (add_le_add
        ((solNorm_add_le α η _ _).trans (add_le_add hq₁ hq₂)) hw)) hb')) hy)
  have hg : solNorm H B T α η g ≤ b + b + b :=
    (solNorm_add_le α η _ _).trans (add_le_add ((solNorm_add_le α η _ _).trans
      (add_le_add hq₃ hφ)) hy')
  have hRem := (paraMain_pair_le S B T α η f g).trans (add_le_add hc hg)
  refine ((solNorm_add_le α η (localDetY Sd hd) (localRemY D u)).trans
    (add_le_add hd₀ hRem)).trans_eq ?_
  change _ = 9 * b
  ring

private noncomputable def paraMainQ (S : YMHSetting n 𝔤 V) (r : Fin 4) (a : Bool × Fin 2) :
    Bilin := if r = 0 ∨ r = 2 then specificWB S a else if a.1 then 0 else specificPhi S a.2
private noncomputable def paraMainP (S : YMHSetting n 𝔤 V) (r : Fin 4) (l : Fin 2) : Bilin :=
  ![specificOutputOne S l, specificOutputTwo S l, specificOutputThree S l, specificOutputFour S l] r
private theorem paraMain_Q_equivariant (S : YMHSetting n 𝔤 V) (r : Fin 4) (a : Bool × Fin 2) :
    IsYEquivariant S (paraMainQ S r a) := by
  unfold paraMainQ
  split
  · exact specificWB_equivariant S a
  split
  · intro g u u' v v' hu hv
    simp [IsYRepRelated, IsAdRelated]
  · exact (specific_equivariant S).2.2.1 a.2

private noncomputable def paraMainRow (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T θ : ℝ) (J : ℕ) (g W : Blocks) (K : Kernel) (χ : ℝ → ℝ) (cst : ℝ)
    (r : Fin 4) : ℝ → Torus2 → Y :=
  ![paraRowOne S B T θ J g W K χ cst, paraRowTwo S B T θ J g W K χ cst,
    paraRowThree S B T θ J g W K χ cst, paraRowFour S B T θ J g W K χ] r

private theorem paraMain_src_zero (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V)
    (i l : Fin 2) (W : Blocks) (t : ℝ) (x : Torus2) :
    paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input 0 i l W t x = 0 := by
  simp [paracontrolledEstimateSource, paracontrolledRawTensor, paracontrolledResonantTensor,
    xStructureLowSource, dyadicDuhamel]

private theorem paraMain_rows_eq (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K K₀ : Kernel) (χ ρ : ℝ → ℝ) (ϰ T : ℝ) (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (W : Blocks)
    (hθ : thetaOf ϰ ≤ 1 / 2) (hRows : ∀ k, DyadicRowsPreserveL1 K χ T (d k))
    (hInt : ∀ (Q : Bilin) i, Integrable (Function.uncurry (xStructureLowSource S B T (thetaOf ϰ)
      (m + 1) Q i W (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear)) (schauderCylinder T))
    (r : Fin 4) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let g := (makeEnhancedData S B ϰ T K₀ χ ρ m input).ansatz.linear
    let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
    paraMainRow S B T (thetaOf ϰ) (m + 1) g W K χ cst r t x =
      ∑ a : (Bool × Fin 2) × Fin 2, TensorProduct.lift (paraMainP S r a.2)
        (paracontrolledEstimateSource S B K K₀ χ ρ ϰ T m input (paraMainQ S r a.1) a.1.2 a.2 W t x)
    := by
  intro g cst
  let hwb := fun a : Bool × Fin 2 => hInt (specificWB S a) a.2
  let hφ := fun a : Fin 2 => hInt (specificPhi S a) a
  fin_cases r
  · simpa [paraMainRow, paraMainP, paraMainQ] using
      paraMain_rowOne_eq S B K K₀ χ ρ ϰ T m input W hθ hRows hwb t ht x
  · simp only [paraMainRow, paraMainP, paraMainQ, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [paraMain_src_zero]
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two] using
      paraMain_rowTwo_eq S B K K₀ χ ρ ϰ T m input W hθ hRows hφ t ht x
  · simpa [paraMainRow, paraMainP, paraMainQ] using
      paraMain_rowThree_eq S B K K₀ χ ρ ϰ T m input W hθ hRows hwb t ht x
  · simp only [paraMainRow, paraMainP, paraMainQ, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [paraMain_src_zero]
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two] using
      paraMain_rowFour_eq S B K K₀ χ ρ ϰ T m input W hθ hRows hφ t ht x

private theorem paraMain_sum_le {E ι : Type*} [AddCommMonoid E] (N : E → ℝ≥0∞)
    (h₀ : N 0 = 0) (ha : ∀ f g, N (f + g) ≤ N f + N g) (s : Finset ι) (f : ι → E) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h₀]
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (ha (f i) (∑ j ∈ s, f j)).trans (add_le_add_right ih _)

/-- Internal (G2, L8139–8140, L8174–8175 and L10610). The paracontrolled rows of the
local fixed-point map are Lipschitz in the sealed whole-entry data distance. -/
theorem localMap_paraRows_dataDifference_le (S : YMHSetting n 𝔤 V) :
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
          let θ := thetaOf ϰ
          let K := yKernel q p
          let g := D.ansatz.linear
          let g' := D'.ansatz.linear
          let W := localW Sd hd D u
          let W' := localW Sd hd D' u
          let cst := sigmaSq ρ (d m)⁻¹ + cRho ρ (d m)⁻¹
          let cst' := sigmaSq ρ (d m')⁻¹ + cRho ρ (d m')⁻¹
          let ξ := enhancedDataSize S B ϰ T D
          let ξ' := enhancedDataSize S B ϰ T D'
          let h := detBlockSize S B T ϰ Sd hd
          solNorm (yAct S) B T (1 + reg2Of ϰ) (-lambdaOf ϰ)
            ((blockDuhamel K χ (paraRowOne S B T θ (m + 1) g W K χ cst) +
              blockDuhamel K χ (paraRowTwo S B T θ (m + 1) g W K χ cst) +
              blockDuhamel K χ (paraRowThree S B T θ (m + 1) g W K χ cst) +
              blockDuhamel K χ (paraRowFour S B T θ (m + 1) g W K χ)) -
              (blockDuhamel K χ (paraRowOne S B T θ (m' + 1) g' W' K χ cst') +
                blockDuhamel K χ (paraRowTwo S B T θ (m' + 1) g' W' K χ cst') +
                blockDuhamel K χ (paraRowThree S B T θ (m' + 1) g' W' K χ cst') +
                blockDuhamel K χ (paraRowFour S B T θ (m' + 1) g' W' K χ))) ≤
            ENNReal.ofReal C * ENNReal.ofReal (T ^ (-lambda1Of ϰ)) *
              (1 + ξ + ξ' + h + R) ^ 3 * enhancedDataDistance S B ϰ T D D' := by
  classical
  let I := (Bool × Fin 2) × Fin 2
  let J := Fin 4 × I
  have ep := eventually_all.2 fun a : J => paraMain_src_diff_le S (paraMainQ S a.1 a.2.1)
    (paraMain_Q_equivariant S a.1 a.2.1) (TensorProduct.lift (paraMainP S a.1 a.2.2))
  filter_upwards [ep, localMap_paraRows_nlNorm_lt_top S,
    section7_dyadic_rows_preserveL1_of_finite_loss S] with C₀ ep eg er
  filter_upwards [eventually_all.2 ep, eg, paracontrolled_estimate_exponents,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ ep eg epar small
  obtain ⟨_, hθ, hθ', _, _, _, hr, _⟩ := epar
  have hr₁ := ENNReal.one_le_ofReal.mpr hr
  have hs₁ : ϰ ≤ 1 := small.2.le.trans (by norm_num)
  have hreglam : reg1Of ϰ ≤ lambdaOf ϰ := pow_le_pow_of_le_one small.1.le hs₁ (by decide)
  have hlam : lambdaOf ϰ ≤ 1 / 16 :=
    (pow_le_pow_left₀ small.1.le small.2.le 4).trans (by norm_num)
  have hκ : 0 ≤ kappaOf ϰ := pow_nonneg small.1.le _
  have hr₀ : 0 ≤ reg1Of ϰ := pow_nonneg small.1.le _
  have hreg : 2 * kappaOf ϰ ≤ reg1Of ϰ := by
    have he : kappaOf ϰ = reg1Of ϰ * reg1Of ϰ := by rw [kappaOf, reg1Of, ← pow_add]
    rw [he, ← mul_assoc]
    exact mul_le_of_le_one_left hr₀ (by linarith)
  let α := 1 - reg1Of ϰ
  let η := -1 + reg1Of ϰ - kappaOf ϰ
  have hη : η ≤ -lambdaOf ϰ := by dsimp [η]; linarith
  have hlam₀ : -lambdaOf ϰ ≤ 0 := neg_nonpos.mpr (pow_nonneg small.1.le _)
  have hα : α ≤ 1 + reg2Of ϰ := by
    dsimp [α]
    linarith [show 0 ≤ reg2Of ϰ from pow_nonneg small.1.le _]
  intro χ hχ
  choose tp htp htm cp hcp bp using fun j => ep j χ hχ
  obtain ⟨Tg, hTg, hTgm, eg⟩ := eg χ hχ
  let T₀ := min Tg (Finset.univ.inf' Finset.univ_nonempty tp)
  let C := (∑ j : J, cp j)
  have hC : 0 < C := Finset.sum_pos (fun j _ => hcp j) Finset.univ_nonempty
  let Cf := (384 : ℝ) * C
  have hCf : 0 < Cf := by dsimp [Cf]; positivity
  refine ⟨T₀, lt_min hTg ((Finset.lt_inf'_iff _).2 fun j _ => htp j),
    (min_le_left _ _).trans hTgm, Cf, hCf, ?_⟩
  intro T A₀ B q p' p ρ m m' input input' Sd hd u R hρ hT hT₀ hB hLoss hq hp' hp
    _ _ hqc hqh hqm _ _ hqc' hqh' hqm' hSd hhd hu D D' hξ hξ' θ K g g' W W' cst cst' ξ ξ' h
  let U := 1 + ξ + ξ' + h + R
  let δ := enhancedDataDistance S B ϰ T D D'
  by_cases hf : δ = 0 ∨ U = ⊤ ∨ δ = ⊤
  · exact localMap_paraRows_dataDifference_le_of_degenerate S B ϰ T Cf hT hCf
      ⟨hθ, hθ'.trans (by norm_num)⟩ hr₁ K (yKernel p' p) χ ρ m m' input input' Sd hd u R hf
  have hUfin : U < ⊤ := lt_top_iff_ne_top.mpr fun e => hf (Or.inr (Or.inl e))
  have hδfin : δ < ⊤ := lt_top_iff_ne_top.mpr fun e => hf (Or.inr (Or.inr e))
  have hTg' := hT₀.trans (min_le_left _ _)
  have hTm := hTg'.trans hTgm
  have hT₁ : T ≤ 1 := hTm.trans (by norm_num)
  have hX : ξ < ⊤ := hξ.trans_lt ENNReal.ofReal_lt_top
  have hX' : ξ' < ⊤ := hξ'.trans_lt ENNReal.ofReal_lt_top
  have hU : 1 ≤ U := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have hsum : ξ + ξ' ≤ U := by
    dsimp [U]
    rw [add_assoc (1 : ℝ≥0∞) ξ ξ']
    exact le_add_self.trans (le_self_add.trans le_self_add)
  obtain ⟨ux, ub, uh, uy, uy'⟩ := hu.2
  have early (D₀ : EnhancedData 𝔤 V)
      (e₁ : VanishesEarly T (1 / 16) D₀.ansatz.quadraticConn)
      (e₂ : VanishesEarly T (1 / 16) D₀.ansatz.quadraticHiggsCurrent)
      (e₃ : VanishesEarly T (1 / 16) D₀.ansatz.quadraticMixed) :
      VanishesEarly T (1 / 16) (localW Sd hd D₀ u) := by
    intro j hj t ht he
    have hh : ¬ lowDyadicScale T ≤ d j ∨ t ≤ (1 / 16) / (d j) ^ 2 ∨ T < t := Or.inr (Or.inl he.le)
    funext x
    simp [localW, localDetY, localRemY, hSd j hj t ht he, hhd j hj t ht he, e₁ j hj t ht he,
      e₂ j hj t ht he, e₃ j hj t ht he, ux j t hh, ub j t hh, uh j t hh, uy j t hh, uy' j t hh]
  have hw := early D hqc hqh hqm
  have hw' := early D' hqc' hqh' hqm'
  let Z := solNorm (yAct S) B T α η
  have wz (D₀ : EnhancedData 𝔤 V) (hz : enhancedDataSize S B ϰ T D₀ ≤ U) :
      Z (localW Sd hd D₀ u) ≤ 9 * U ^ 2 :=
    paraMain_W_le S B ϰ T D₀ Sd hd u R U hT₁ hreg hα hη hlam₀ hU le_add_self hz
      (le_add_self.trans le_self_add) hu
  have hzw := wz D (le_self_add.trans hsum)
  have hzw' := wz D' (le_add_self.trans hsum)
  have hbfin : 9 * U ^ 2 < ⊤ := ENNReal.mul_lt_top (by norm_num)
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hUfin.ne))
  have hdZ := localMap_paraW_dataDifference_le S B ϰ T α η D D' Sd hd u hr₁ hT
    (by dsimp [α]; linarith) (hη.trans hlam₀)
  have hdZ' : Z (W - W') ≤ 3 * (U * δ) := by
    have hs : ENNReal.ofReal (T ^ (-η / 2)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT₁ (by linarith [hη.trans hlam₀]))
    simpa only [mul_one] using
      hdZ.trans (mul_le_mul' (mul_le_mul_right hs 3) (mul_le_mul_left hsum δ))
  have hΔfin := hdZ'.trans_lt (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hUfin hδfin))
  let gain := ENNReal.ofReal (T ^ ((1 - lambda1Of ϰ) / 2))
  let loss := ENNReal.ofReal (T ^ (-lambda1Of ϰ))
  have hgain : gain ≤ loss := ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by unfold lambda1Of; linarith [sq_nonneg ϰ]))
  let M := Z (W - W') * ξ ^ 2 + Z W' * (ξ + ξ') * δ
  have hM : M ≤ 12 * (U ^ 3 * δ) := by
    have h₁ := mul_le_mul' hdZ' (pow_le_pow_left' (le_self_add.trans hsum : ξ ≤ U) 2)
    have h₂ := mul_le_mul_left (mul_le_mul' hzw' hsum) δ
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [pow_succ U 2]
    calc
      _ = (3 : ℝ≥0∞) * (U ^ 2 * U * δ) + 9 * (U ^ 2 * U * δ) := by ac_rfl
      _ = _ := by rw [← add_mul, show (3 : ℝ≥0∞) + 9 = 12 by norm_num]
  let γ := -1 + reg2Of ϰ
  let ν := -lambdaOf ϰ
  let N := nlNorm (yAct S) B K χ T γ ν
  let F := paraMainRow S B T θ (m + 1) g W K χ cst
  let F' := paraMainRow S B T θ (m' + 1) g' W' K χ cst'
  have e₀ : ∀ r, N (F r) < ⊤ := by
    have hh := eg m input W hρ hT hTg' hB hLoss hq hp' hp hw hX (hzw.trans_lt hbfin)
    intro r
    fin_cases r
    exacts [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]
  have e₀' : ∀ r, N (F' r) < ⊤ := by
    have hh := eg m' input' W' hρ hT hTg' hB hLoss hq hp' hp hw' hX' (hzw'.trans_lt hbfin)
    intro r
    fin_cases r
    exacts [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2]
  have hRows (k : ℕ) : DyadicRowsPreserveL1 K χ T (d k) :=
    er ϰ χ hχ hT hTm (by positivity) hB.2.1 hp
      (Or.inl ⟨q, hq, rfl⟩) (hLoss.trans_lt ENNReal.ofReal_lt_top)
  have inner (b : ℕ) (pck : EnhancedAnsatz 𝔤 V) (V₀ : Blocks)
      (hV₀ : VanishesEarly T (1 / 16) V₀) (hZ : Z V₀ < ⊤)
      (hf : enhancedDataSize S B ϰ T (makeEnhancedData S B ϰ T (yKernel p' p) χ ρ b pck) < ⊤)
      (Q : Bilin) (i : Fin 2) := by
    let D₀ := makeEnhancedData S B ϰ T (yKernel p' p) χ ρ b pck
    have hg₀ := (enhancedDataSize_linear_and_para_le S B ϰ T D₀ i i).1.trans_lt hf
    have he := (makeEnhancedData_linear_cap S B ϰ T (yKernel p' p) χ ρ b pck).2
    have hb := xStructure_capped_sources_regular S B (b + 1) Q i V₀ D₀.ansatz.linear
      (by norm_num : (0 : ℝ) < 1 / 16)
      (fun k hk t hh => hV₀ k hk t ⟨hh.1.le, hh.2⟩) hZ (by rw [he]; exact hg₀)
    exact paracontrolled_integrable_of_pointwise_bound hT (by norm_num : (-2 : ℝ) < 0)
      _ hb.2.2.2.1 hb.2.2.2.2
  let f (r : Fin 4) (a : I) := fun t x => TensorProduct.lift (paraMainP S r a.2)
    (paracontrolledEstimateSource S B K (yKernel p' p) χ ρ ϰ T m input
      (paraMainQ S r a.1) a.1.2 a.2 W t x -
     paracontrolledEstimateSource S B K (yKernel p' p) χ ρ ϰ T m' input'
      (paraMainQ S r a.1) a.1.2 a.2 W' t x)
  have e (r : Fin 4) (a : I) : N (f r a) ≤ ENNReal.ofReal C * gain * M := by
    let j : J := (r, a)
    have htj := (hT₀.trans (min_le_right _ _)).trans (Finset.inf'_le tp (Finset.mem_univ j))
    have hb := bp j ρ m m' input input' a.1.2 a.2 W W' hT htj hB hLoss hq hp' hp hw hw'
      hX hX' hδfin (hzw.trans_lt hbfin) (hzw'.trans_lt hbfin) hΔfin
    exact hb.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun j _ => (hcp j).le) (Finset.mem_univ j))) _) _)
  have eRow (r : Fin 4) : N (F r - F' r) ≤ 8 * (ENNReal.ofReal C * gain * M) := by
    have heq : ∀ t ∈ Ioc 0 T, (F r - F' r) t = (∑ a : I, f r a) t := by
      intro t ht
      funext x
      have h₁ := paraMain_rows_eq S B K (yKernel p' p) χ ρ ϰ T m input W hθ'.le hRows
        (inner m input W hw (hzw.trans_lt hbfin) hX) r t ht x
      have h₂ := paraMain_rows_eq S B K (yKernel p' p) χ ρ ϰ T m' input' W' hθ'.le hRows
        (inner m' input' W' hw' (hzw'.trans_lt hbfin) hX') r t ht x
      change F r t x - F' r t x = _
      change F r t x = _ at h₁
      change F' r t x = _ at h₂
      rw [h₁, h₂, ← Finset.sum_sub_distrib]
      simp only [Finset.sum_apply, f, map_sub]; rfl
    have hn : N (F r - F' r) = N (∑ a : I, f r a) := paraMain_norm_congr S B K χ T γ ν heq
    rw [hn]
    refine (paraMain_sum_le N (by simp [N, nlNorm, nlBlockNorm_zero])
      (nlNorm_add_le K χ γ ν) _ _).trans ((Finset.sum_le_sum fun a _ => e r a).trans_eq ?_)
    norm_num [I, Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  let Ns := solNorm (yAct S) B T (1 + reg2Of ϰ) ν
  let G (r : Fin 4) := blockDuhamel K χ (F r) - blockDuhamel K χ (F' r)
  have erow (r : Fin 4) : Ns (G r) ≤ 8 * (ENNReal.ofReal C * gain * M) := by
    have hb := localMap_blockDuhamel_sub_solNorm_le S B T γ ν K χ (F r) (F' r) (e₀ r) (e₀' r)
    rw [show γ + 2 = 1 + reg2Of ϰ by dsimp [γ]; ring] at hb
    exact hb.trans (eRow r)
  have et : Ns (∑ r : Fin 4, G r) ≤ 4 * (8 * (ENNReal.ofReal C * gain * M)) := by
    refine (paraMain_sum_le Ns (by simp [Ns, solNorm, solBlockNorm_zero])
      (solNorm_add_le _ _) _ _).trans ((Finset.sum_le_sum fun r _ => erow r).trans_eq ?_)
    norm_num [Finset.sum_const, nsmul_eq_mul]
  have ef : Ns (∑ r : Fin 4, G r) ≤ ENNReal.ofReal Cf * loss * U ^ 3 * δ := by
    refine et.trans ((mul_le_mul_right (mul_le_mul_right
      (mul_le_mul' (mul_le_mul_right hgain _) hM) _) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (384 : ℝ))]
    have he : (4 : ℝ≥0∞) * 8 * 12 = ENNReal.ofReal (384 : ℝ) := by norm_num
    rw [← he]
    ac_rfl
  simpa [G, F, F', Ns, ν, U, δ, loss, paraMainRow, Finset.sum_sub_distrib, Fin.sum_univ_succ,
    add_assoc] using ef

end YangMillsGlobal.Proofs

end
