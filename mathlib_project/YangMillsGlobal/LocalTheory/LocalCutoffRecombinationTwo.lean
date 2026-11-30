/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalMapRows
public import YangMillsGlobal.LocalTheory.LocalCutoffNonlinearity
public import YangMillsGlobal.Frozen.Renorm.RenormA
public import YangMillsGlobal.Frozen.Renorm.RenormPhi

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import YangMillsGlobal.Deterministic.System
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.LocalTheory.CovariantAnsatz
import YangMillsGlobal.LocalTheory.ParacontrolledMap
import YangMillsGlobal.LocalTheory.ParacontrolledTensors
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.YMFlow.Bracket

/-!
# Pointwise algebra for cutoff fixed-point recombination

The two resonant derivative rows sum to the ordinary mixed derivative products
by the covariant Leibniz rule.
-/

public section

open Set
open scoped TensorProduct Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

/-- Internal. Adding the resonant total derivative to the resonant left-derivative row
recovers the two unsplit mixed covariant products. This is an identity for each pair. -/
theorem cutoff_mixedPairForcing_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (g W : ℕ → ℝ → Torus2 → Y)
    (M N : ℕ) {T : ℝ} (hg : schauderSliceC1 T (g M)) (hW : schauderSliceC1 T (W N))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    highHighPairForcing S B g W M N t x + totalDerivativePairForcing S B g W M N t x =
      stochasticLowPairForcing S B g W M N t x + nonresonantPairForcing S B g W M N t x := by
  have hLieInl (a : Fin 2) (v : OneFormVal 𝔤) :
      specificLieSlot (V := V) a (yInl v) = v a := rfl
  have hLieInr (a : Fin 2) (v : V) : specificLieSlot (𝔤 := 𝔤) a (yInr v) = 0 := rfl
  have hHiggsInl (v : OneFormVal 𝔤) : specificHiggsSlot (V := V) (yInl v) = 0 := rfl
  have hHiggsInr (v : V) : specificHiggsSlot (𝔤 := 𝔤) (yInr v) = v := rfl
  have hLie (i a : Fin 2) (u w : Y) :
      specificLieSlot a (totalDerivativeMap S i u w) =
        (-2 : ℝ) • S.bracket (w.fst a) (u.fst i) +
          (if a = i then (∑ j : Fin 2, S.bracket (w.fst j) (u.fst j)) -
            bil S (w.snd ⊗ₜ[ℝ] u.snd) else 0) := by
    simp only [totalDerivativeMap, LinearMap.add_apply, map_add, specificOneForm_apply,
      specificPhi, specificHiggs_apply, hLieInl, hLieInr, add_zero,
      LinearMap.smul_apply, LinearMap.flip_apply, specificBracket_apply]
    congr 1
    by_cases h : a = i
    · simp only [h, ↓reduceIte, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.flip_apply,
        specificBracket_apply, specificBil_apply]
    · simp only [h, ↓reduceIte, LinearMap.zero_apply]
  have hHiggs (i : Fin 2) (u w : Y) :
      specificHiggsSlot (totalDerivativeMap S i u w) =
        (2 : ℝ) • S.ρStar (u.fst i) w.snd := by
    simp only [totalDerivativeMap, LinearMap.add_apply, map_add, specificOneForm_apply,
      specificPhi, specificHiggs_apply, hHiggsInl, hHiggsInr, zero_add,
      LinearMap.smul_apply, specificRho_apply]
  rw [totalDerivativePairForcing_eq_sum S B g W M N hg hW _ ht]
  simp_rw [covD_bilinear_eq_add_of_sliceC1 S (totalDerivativeMap S _)
    (totalDerivativeMap_equivariant S _) B (g M) (W N) hg hW _ _ ht]
  have hslots (u w : Y) (h₁ : ∀ a, specificLieSlot a u = specificLieSlot a w)
      (h₂ : specificHiggsSlot u = specificHiggsSlot w) : u = w := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
    exact Prod.ext (PiLp.ext h₁) h₂
  apply hslots
  · intro a
    simp only [highHighPairForcing, stochasticLowPairForcing, nonresonantPairForcing,
      map_add, map_sum, hLieInl, hLieInr, add_zero, hLie, linDeriv,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sub, smul_sub]
    rw [bil_tmul_swap S
      ((g M t x).snd) ((covD (yAct S) (B t) a (W N t) x).snd)]
    have h₀ (i : Fin 2) :
        S.bracket ((covD (yAct S) (B t) i (W N t) x).fst a) ((g M t x).fst i) =
          -S.bracket ((g M t x).fst i) ((covD (yAct S) (B t) i (W N t) x).fst a) :=
      S.bracket_swap _ _
    have h₁ (i : Fin 2) :
        S.bracket ((covD (yAct S) (B t) a (W N t) x).fst i) ((g M t x).fst i) =
          -S.bracket ((g M t x).fst i) ((covD (yAct S) (B t) a (W N t) x).fst i) :=
      S.bracket_swap _ _
    simp only [h₀, h₁, Fin.sum_univ_two, two_smul, neg_smul, smul_neg]
    abel
  · simp only [highHighPairForcing, stochasticLowPairForcing, nonresonantPairForcing,
      map_add, hHiggsInl, hHiggsInr, zero_add, hHiggs, linDeriv,
      Fin.sum_univ_two, two_smul]
    abel

/-- Internal. The five raw pair forcing norms are bounded by products of individual block
values and first covariant derivatives. The bound is before applying the kernel. -/
theorem cutoff_rawPairForcing_bounds (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ}
      (g W Wd Ws : ℕ → ℝ → Torus2 → Y) (M N : ℕ)
      (_ : schauderSliceC1 T (g M)) (_ : schauderSliceC1 T (W N))
      (t : ℝ) (_ : t ∈ Ioc 0 T) (x : Torus2),
      let d := fun (F : ℕ → ℝ → Torus2 → Y) k =>
        ∑ i : Fin 2, ‖covD (yAct S) (B t) i (F k t) x‖
      ‖highHighPairForcing S B g Ws M N t x‖ ≤ C * (‖Ws N t x‖ * d g M) ∧
      ‖totalDerivativePairForcing S B g W M N t x‖ ≤
        C * (d g M * ‖W N t x‖ + ‖g M t x‖ * d W N) ∧
      ‖stochasticLowPairForcing S B g W M N t x‖ ≤ C * (‖W N t x‖ * d g M) ∧
      ‖nonresonantPairForcing S B g W M N t x‖ ≤ C * (‖g M t x‖ * d W N) ∧
      ‖remainderPairForcing S B W Wd M N t x‖ ≤
        C * (‖W M t x‖ * d W N + ‖Wd M t x‖ * d Wd N) := by
  let P (i : Fin 2) := specificWhite S i + specificBlack S i + specificPhi S i
  let H (i : Fin 2) := specificOutputOne S i + specificOutputTwo S i +
    specificOutputThree S i + specificOutputFour S i
  let Q := totalDerivativeMap S
  let c (i : Fin 2) := ‖(P i).toContinuousBilinearMap‖ + ‖(H i).toContinuousBilinearMap‖ +
    ‖(Q i).toContinuousBilinearMap‖
  let C := ∑ i, c i
  have hsum (i : Fin 2) : ‖(P i).toContinuousBilinearMap‖ +
      ‖(H i).toContinuousBilinearMap‖ + ‖(Q i).toContinuousBilinearMap‖ ≤ C :=
    Finset.single_le_sum (f := c) (fun j _ => by dsimp only [c]; positivity) (Finset.mem_univ i)
  have hP (i : Fin 2) : ‖(P i).toContinuousBilinearMap‖ ≤ C := by
    linarith [hsum i, norm_nonneg (H i).toContinuousBilinearMap,
      norm_nonneg (Q i).toContinuousBilinearMap]
  have hH (i : Fin 2) : ‖(H i).toContinuousBilinearMap‖ ≤ C := by
    linarith [hsum i, norm_nonneg (P i).toContinuousBilinearMap,
      norm_nonneg (Q i).toContinuousBilinearMap]
  have hQ (i : Fin 2) : ‖(Q i).toContinuousBilinearMap‖ ≤ C := by
    linarith [hsum i, norm_nonneg (P i).toContinuousBilinearMap,
      norm_nonneg (H i).toContinuousBilinearMap]
  have hprod (R : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
      (hR : ∀ i, ‖(R i).toContinuousBilinearMap‖ ≤ C) (u v : Fin 2 → Y) (i : Fin 2) :
      ‖R i (u i) (v i)‖ ≤ C * (‖u i‖ * ‖v i‖) := by
    have h := (R i).toContinuousBilinearMap.le_opNorm₂ (u i) (v i)
    rw [mul_assoc] at h
    have h := h.trans
      (mul_le_mul_of_nonneg_right (hR i) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    simpa only [LinearMap.toContinuousBilinearMap_apply] using h
  have hright (R : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
      (hR : ∀ i, ‖(R i).toContinuousBilinearMap‖ ≤ C) (u : Y) (v : Fin 2 → Y) :
      ‖∑ i, R i u (v i)‖ ≤ C * (‖u‖ * ∑ i, ‖v i‖) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hprod R hR (fun _ => u) v i)
  have hleft (R : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
      (hR : ∀ i, ‖(R i).toContinuousBilinearMap‖ ≤ C) (u : Fin 2 → Y) (v : Y) :
      ‖∑ i, R i (u i) v‖ ≤ C * ((∑ i, ‖u i‖) * ‖v‖) := by
    calc
      ‖∑ i, R i (u i) v‖ ≤ ∑ i, C * (‖u i‖ * ‖v‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hprod R hR u (fun _ => v) i)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine ⟨C, by dsimp only [C, c]; positivity, ?_⟩
  intro B T g W Wd Ws M N hg hW t ht x d
  let D (F : ℕ → ℝ → Torus2 → Y) (k : ℕ) (i : Fin 2) := covD (yAct S) (B t) i (F k t) x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [highHighPairForcing_eq_sum S B g Ws M N t ht x]
    exact hright H hH (Ws N t x) (D g M)
  · rw [totalDerivativePairForcing_eq_sum S B g W M N hg hW t ht x]
    simp_rw [covD_bilinear_eq_add_of_sliceC1 S (totalDerivativeMap S _)
      (totalDerivativeMap_equivariant S _) B (g M) (W N) hg hW _ _ ht]
    rw [Finset.sum_add_distrib, mul_add, add_comm (C * (d g M * ‖W N t x‖))]
    exact (norm_add_le _ _).trans
      (add_le_add (hright Q hQ (g M t x) (D W N)) (hleft Q hQ (D g M) (W N t x)))
  · rw [stochasticLowPairForcing_eq_sum S B g W M N t ht x]
    exact hright P hP (W N t x) (D g M)
  · rw [nonresonantPairForcing_eq_sum S B g W M N t ht x]
    exact hright P hP (g M t x) (D W N)
  · rw [remainderPairForcing_eq_sum S B W Wd M N t ht x, Finset.sum_sub_distrib, mul_add]
    exact (norm_sub_le _ _).trans
      (add_le_add (hright P hP (W M t x) (D W N)) (hright P hP (Wd M t x) (D Wd N)))

/-- Internal. The low–high, high–low and resonant sectors partition the admissible
pairs. The two low–high copies use opposite orders of the indices. -/
theorem cutoff_tsum_mixedSectors {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T θ : ℝ} (hT : 0 < T) (hShort : T ≤ 1 / 128) (hθ : 0 < θ) (F : ℕ → ℕ → E)
    (hF : Summable (fun p : AdmissiblePairs T => ‖F p.1.1 p.1.2‖)) :
    (∑' p : AdmissiblePairs T, F p.1.1 p.1.2) =
      (∑' p : LowHighPairs T θ, F p.1.1 p.1.2) +
        ((∑' p : LowHighPairs T θ, F p.1.2 p.1.1) +
          ∑' p : ResonantPairs T θ, F p.1.1 p.1.2) := by
  classical
  let large (a b : ℕ) := (2 : ℝ) ^ a ≤ ((2 : ℝ) ^ b) ^ (1 - θ)
  have hlo := (isGreatest_dyadic_lowScale_bounds hT hShort
    (isGreatest_lowDyadicScale hT hShort)).1
  have hdisj {a b : ℕ} (ha : lowDyadicScale T ≤ (2 : ℝ) ^ a)
      (hb : lowDyadicScale T ≤ (2 : ℝ) ^ b) (hab : large a b) : ¬ large b a := by
    intro hba
    have h1a : 1 < (2 : ℝ) ^ a := (by norm_num : (1 : ℝ) < 2).trans_le (hlo.trans ha)
    have h1b : 1 < (2 : ℝ) ^ b := (by norm_num : (1 : ℝ) < 2).trans_le (hlo.trans hb)
    exact h1a.ne' ((le_rpow_and_le_rpow_iff_eq_one hθ h1a.le h1b.le).1 ⟨hab, hba⟩).1
  let f (p : LowHighPairs T θ) : AdmissiblePairs T :=
    ⟨p.1, p.2.1, p.2.2.1⟩
  let f' (p : LowHighPairs T θ) : AdmissiblePairs T :=
    ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1⟩
  let r (p : ResonantPairs T θ) : AdmissiblePairs T :=
    ⟨p.1, p.2.1, p.2.2.1⟩
  let e : LowHighPairs T θ ⊕ (LowHighPairs T θ ⊕ ResonantPairs T θ) ≃ AdmissiblePairs T :=
    { toFun := Sum.elim f (Sum.elim f' r)
      invFun := fun p =>
        if hab : large p.1.1 p.1.2 then Sum.inl ⟨p.1, p.2.1, p.2.2, hab⟩
        else if hba : large p.1.2 p.1.1 then
          Sum.inr (Sum.inl ⟨(p.1.2, p.1.1), p.2.2, p.2.1, hba⟩)
        else Sum.inr (Sum.inr ⟨p.1, p.2.1, p.2.2, hab, hba⟩)
      left_inv := by
        rintro (p | p | p)
        · have hp : large p.1.1 p.1.2 := p.2.2.2
          dsimp only [Sum.elim_inl, f]
          rw [dite_eq_left hp]
        · have hp : large p.1.1 p.1.2 := p.2.2.2
          have hp' := hdisj p.2.1 p.2.2.1 hp
          dsimp only [Sum.elim_inr, Sum.elim_inl, f']
          rw [dite_eq_right hp', dite_eq_left hp]
        · have hp : ¬ large p.1.1 p.1.2 := p.2.2.2.1
          have hp' : ¬ large p.1.2 p.1.1 := p.2.2.2.2
          dsimp only [Sum.elim_inr, r]
          rw [dite_eq_right hp, dite_eq_right hp']
      right_inv := by
        intro p
        dsimp only
        split_ifs <;> rfl }
  let ff (p : AdmissiblePairs T) := F p.1.1 p.1.2
  let G := ff ∘ e
  have hf (p : LowHighPairs T θ) : G (Sum.inl p) = F p.1.1 p.1.2 := rfl
  have hf' (p : LowHighPairs T θ) : G (Sum.inr (Sum.inl p)) = F p.1.2 p.1.1 := rfl
  have hr (p : ResonantPairs T θ) : G (Sum.inr (Sum.inr p)) = F p.1.1 p.1.2 := rfl
  have hs₁ : Summable (G ∘ Sum.inl) :=
    (hF.comp_injective (e.injective.comp Sum.inl_injective)).of_norm
  have hs₂ : Summable (G ∘ Sum.inr) :=
    (hF.comp_injective (e.injective.comp Sum.inr_injective)).of_norm
  have hs₃ : Summable ((G ∘ Sum.inr) ∘ Sum.inl) := by
    exact (hF.comp_injective ((e.injective.comp Sum.inr_injective).comp Sum.inl_injective)).of_norm
  have hs₄ : Summable ((G ∘ Sum.inr) ∘ Sum.inr) := by
    exact (hF.comp_injective ((e.injective.comp Sum.inr_injective).comp Sum.inr_injective)).of_norm
  change (∑' p, ff p) = _
  rw [← e.tsum_eq ff, show (fun p => ff (e p)) = G from rfl, hs₁.tsum_sum hs₂]
  simpa only [Function.comp_apply, hf, hf', hr] using
    congrArg ((∑' p : LowHighPairs T θ, F p.1.1 p.1.2) + ·) (hs₃.tsum_sum hs₄)

/-- Internal. The two nonresonant sectors together are the complement of resonance. -/
theorem cutoff_tsum_nonresonant_resonant {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T θ : ℝ} (F : ℕ → ℕ → E)
    (hF : Summable (fun p : AdmissiblePairs T => ‖F p.1.1 p.1.2‖)) :
    (∑' p : AdmissiblePairs T, F p.1.1 p.1.2) =
      (∑' p : NonresonantPairs T θ, F p.1.1 p.1.2) +
        ∑' p : ResonantPairs T θ, F p.1.1 p.1.2 := by
  classical
  let P (v : ℕ × ℕ) := (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∨
    (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)
  let e : NonresonantPairs T θ ⊕ ResonantPairs T θ ≃ AdmissiblePairs T :=
    { toFun := Sum.elim (fun v => ⟨v.1, v.2.1, v.2.2.1⟩) (fun v => ⟨v.1, v.2.1, v.2.2.1⟩)
      invFun := fun v => if h : P v.1 then Sum.inl ⟨v.1, v.2.1, v.2.2, h⟩
        else Sum.inr ⟨v.1, v.2.1, v.2.2, (not_or.mp h).1, (not_or.mp h).2⟩
      left_inv := by
        rintro (v | v)
        · exact dite_eq_left (show P v.1 from v.2.2.2)
        · exact dite_eq_right (show ¬ P v.1 from not_or.mpr ⟨v.2.2.2.1, v.2.2.2.2⟩)
      right_inv := by
        intro v
        dsimp only
        split_ifs <;> rfl }
  let f (v : AdmissiblePairs T) := F v.1.1 v.1.2
  let G := f ∘ e
  have h₁ : Summable (G ∘ Sum.inl) :=
    (hF.comp_injective (e.injective.comp Sum.inl_injective)).of_norm
  have h₂ : Summable (G ∘ Sum.inr) :=
    (hF.comp_injective (e.injective.comp Sum.inr_injective)).of_norm
  exact (e.tsum_eq f).symm.trans (h₁.tsum_sum h₂)

/-- Internal. The sector rows sum to both orders of the mixed covariant product. -/
theorem cutoff_mixedRows_recombine (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ}
    (hT : 0 < T) (hShort : T ≤ 1 / 128) (hθ : 0 < θ)
    (g W : ℕ → ℝ → Torus2 → Y)
    (hg : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (g j))
    (hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (W j))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    let A := fun j k => stochasticLowPairForcing S B g W j k t x
    let D := fun j k => nonresonantPairForcing S B g W j k t x
    Summable (fun k : AdmissiblePairs T => ‖A k.1.1 k.1.2‖) →
    Summable (fun k : AdmissiblePairs T => ‖D k.1.1 k.1.2‖) →
    (∑' k : AdmissiblePairs T, A k.1.1 k.1.2) + (∑' k : AdmissiblePairs T, D k.1.1 k.1.2) =
      (∑' k : LowHighPairs T θ, A k.1.1 k.1.2) + (∑' k : LowHighPairs T θ, A k.1.2 k.1.1) +
        (∑' k : NonresonantPairs T θ, D k.1.1 k.1.2) +
        ∑' k : ResonantPairs T θ, (highHighPairForcing S B g W k.1.1 k.1.2 t x +
          totalDerivativePairForcing S B g W k.1.1 k.1.2 t x) := by
  intro A D hA hD
  let e (p : ResonantPairs T θ) : AdmissiblePairs T := ⟨p.1, p.2.1, p.2.2.1⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun j : AdmissiblePairs T => j.1) h)
  have ha : Summable (fun k : ResonantPairs T θ => A k.1.1 k.1.2) :=
    (hA.comp_injective he).of_norm
  have hd : Summable (fun k : ResonantPairs T θ => D k.1.1 k.1.2) :=
    (hD.comp_injective he).of_norm
  have hPair (k : ResonantPairs T θ) :
      highHighPairForcing S B g W k.1.1 k.1.2 t x +
          totalDerivativePairForcing S B g W k.1.1 k.1.2 t x =
        A k.1.1 k.1.2 + D k.1.1 k.1.2 :=
    cutoff_mixedPairForcing_eq S B g W _ _ (hg _ k.2.1) (hW _ k.2.2.1) ht x
  rw [cutoff_tsum_mixedSectors hT hShort hθ A hA,
    cutoff_tsum_nonresonant_resonant (θ := θ) D hD]
  simp_rw [hPair]
  rw [ha.tsum_add hd]
  abel

/-- Internal. The cutoff nonlinearity is the paired derivative product, the cubic
polynomial, and the two renormalization operators. -/
theorem cutoffNonlinearity_eq_pair_power_counterterms (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (U : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2)
    (hU : ∀ i : Fin 2, DifferentiableAt ℝ (fun r : ℝ =>
      U t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) :
    cutoffNonlinearity S B CA CΦ U t x =
      remainderPairProduct S B (fun _ => U) 0 0 t x + powerRowForcing S 0 U 0 t x +
        (yInl (WithLp.toLp 2 fun i => CA ((U t x).fst i)) + yInr (CΦ (U t x).snd)) := by
  have hD (i : Fin 2) := covD_yAct_eq S (B t) i (U t) x (hU i)
  have hLeft (i : Fin 2) (v : OneFormVal 𝔤) :
      (yInl (V := V) v).fst i = v i := rfl
  have hRight (i : Fin 2) (v : V) : (yInr (𝔤 := 𝔤) v).fst i = 0 := rfl
  have hLeft' (v : OneFormVal 𝔤) : (yInl (V := V) v).snd = 0 := rfl
  have hRight' (v : V) : (yInr (𝔤 := 𝔤) v).snd = v := rfl
  have hsnd (v w : Y) : (v + w).snd = v.snd + w.snd := rfl
  have hfst₀ : (0 : Y).fst = 0 := rfl
  have hsnd₀ : (0 : Y).snd = 0 := rfl
  let R := remainderPairProduct S B (fun _ => U) 0 0 t x + powerRowForcing S 0 U 0 t x +
    (yInl (WithLp.toLp 2 fun i => CA ((U t x).fst i)) + yInr (CΦ (U t x).snd))
  change _ = R
  apply WithLp.ofLp_injective 2
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · change (cutoffNonlinearity S B CA CΦ U t x).fst i = R.fst i
    simp [R, cutoffNonlinearity, remainderPairProduct, powerRowForcing, backgroundDeturckForce,
      hLeft, hRight, hD, hfst₀, hsnd₀, covDOneForm, higgsAct, Finset.sum_add_distrib]; abel
  · change (cutoffNonlinearity S B CA CΦ U t x).snd = R.snd
    simp [R, cutoffNonlinearity, remainderPairProduct, powerRowForcing, hsnd,
      hLeft', hRight', hD, hfst₀, hsnd₀, higgsCube, higgsAct]; abel

/-- Internal. A common summable value and derivative coefficient bounds all five raw
pair forcings by a summable pair coefficient times the integrable time power. -/
theorem cutoff_rawPairForcing_summable_majorant (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ}
    (g W Wd Ws : ℕ → ℝ → Torus2 → Y) (a : ℕ → ℝ)
    (ha : Summable a) (ha₀ : ∀ j, 0 ≤ a j)
    (hg : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (g j))
    (hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j → schauderSliceC1 T (W j))
    (hcoeff : ∀ F ∈ [g, W, Wd, Ws], ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ‖F j t x‖ ≤ a j * t ^ (-(1 / 16 : ℝ)) ∧
        (∑ i : Fin 2, ‖covD (yAct S) (B t) i (F j t) x‖) ≤ a j * t ^ (-(11 / 16 : ℝ))) :
    ∃ c : ℕ × ℕ → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧
      ∀ j : AdmissiblePairs T, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ‖highHighPairForcing S B g Ws j.1.1 j.1.2 t x‖ ≤ c j * t ^ (-(3 / 4 : ℝ)) ∧
        ‖totalDerivativePairForcing S B g W j.1.1 j.1.2 t x‖ ≤ c j * t ^ (-(3 / 4 : ℝ)) ∧
        ‖stochasticLowPairForcing S B g W j.1.1 j.1.2 t x‖ ≤ c j * t ^ (-(3 / 4 : ℝ)) ∧
        ‖nonresonantPairForcing S B g W j.1.1 j.1.2 t x‖ ≤ c j * t ^ (-(3 / 4 : ℝ)) ∧
        ‖remainderPairForcing S B W Wd j.1.1 j.1.2 t x‖ ≤ c j * t ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C, hC, hP⟩ := cutoff_rawPairForcing_bounds S
  let c (j : ℕ × ℕ) := (2 * C) * (a j.1 * a j.2)
  refine ⟨c, (summable_mul_of_summable_norm ha.norm ha.norm).mul_left _, fun j => ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (ha₀ _) (ha₀ _))
  intro j t ht x
  let M := j.1.1
  let N := j.1.2
  let r := (a M * a N) * t ^ (-(3 / 4 : ℝ))
  let d (F : ℕ → ℝ → Torus2 → Y) (k : ℕ) :=
    ∑ i : Fin 2, ‖covD (yAct S) (B t) i (F k t) x‖
  have hp : 0 ≤ t ^ (-(1 / 16 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have hq : 0 ≤ t ^ (-(11 / 16 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have hprod (P Q : ℕ → ℝ → Torus2 → Y) (hP : P ∈ [g, W, Wd, Ws])
      (hQ : Q ∈ [g, W, Wd, Ws]) (k l : ℕ)
      (hk : lowDyadicScale T ≤ (2 : ℝ) ^ k) (hl : lowDyadicScale T ≤ (2 : ℝ) ^ l) :
      ‖P k t x‖ * d Q l ≤ (a k * a l) * t ^ (-(3 / 4 : ℝ)) := by
    have h₁ := (hcoeff P hP k hk t ht x).1
    have h₂ := (hcoeff Q hQ l hl t ht x).2
    have h₀ : 0 ≤ d Q l := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      _ ≤ (a k * t ^ (-(1 / 16 : ℝ))) * (a l * t ^ (-(11 / 16 : ℝ))) :=
        mul_le_mul h₁ h₂ h₀ (mul_nonneg (ha₀ _) hp)
      _ = (a k * a l) * (t ^ (-(1 / 16 : ℝ)) * t ^ (-(11 / 16 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht.1]; norm_num
  have hfirst (P Q : ℕ → ℝ → Torus2 → Y) (hP : P ∈ [g, W, Wd, Ws])
      (hQ : Q ∈ [g, W, Wd, Ws]) : ‖P M t x‖ * d Q N ≤ r :=
    hprod P Q hP hQ M N j.2.1 j.2.2
  have hsecond (P Q : ℕ → ℝ → Torus2 → Y) (hP : P ∈ [g, W, Wd, Ws])
      (hQ : Q ∈ [g, W, Wd, Ws]) : ‖P N t x‖ * d Q M ≤ r := by
    simpa only [r, mul_comm (a N) (a M)] using hprod P Q hP hQ N M j.2.2 j.2.1
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg (ha₀ _) (ha₀ _)) (Real.rpow_nonneg ht.1.le _)
  have heq : C * (r + r) = c j * t ^ (-(3 / 4 : ℝ)) := by dsimp [r, c, M, N]; ring
  have h₁ {x : ℝ} (hx : x ≤ r) : C * x ≤ c j * t ^ (-(3 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right hr)) hC).trans_eq heq
  have h₂ {x y : ℝ} (hx : x ≤ r) (hy : y ≤ r) : C * (x + y) ≤ c j * t ^ (-(3 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (add_le_add hx hy) hC).trans_eq heq
  obtain ⟨hh, ht', hl, hn, hr'⟩ := hP B g W Wd Ws M N (hg M j.2.1) (hW N j.2.2) t ht x
  exact ⟨hh.trans (h₁ (hsecond Ws g (by simp) (by simp))),
    ht'.trans (h₂ (by rw [mul_comm]; exact hsecond W g (by simp) (by simp))
      (hfirst g W (by simp) (by simp))),
    hl.trans (h₁ (hsecond W g (by simp) (by simp))),
    hn.trans (h₁ (hfirst g W (by simp) (by simp))),
    hr'.trans (h₂ (hfirst W W (by simp) (by simp)) (hfirst Wd Wd (by simp) (by simp)))⟩

/-- Internal. The bilinear part of the cutoff force takes the value and the two
first covariant derivatives as independent arguments. -/
@[expose] noncomputable def cutoffDerivativeBilin (S : YMHSetting n 𝔤 V) :
    Y →ₗ[ℝ] (Fin 2 → Y) →ₗ[ℝ] Y :=
  ∑ i : Fin 2, (specificWhite S i + specificBlack S i + specificPhi S i).compl₁₂
    LinearMap.id (LinearMap.proj i)

/-- Internal. The connection and Higgs counterterms as one linear operator. -/
@[expose] noncomputable def cutoffLinearCorrection
    (A : 𝔤 →ₗ[ℝ] 𝔤) (H : V →ₗ[ℝ] V) : Y →ₗ[ℝ] Y where
  toFun u := yInl (WithLp.toLp 2 fun i => A (u.fst i)) + yInr (H u.snd)
  map_add' u v := by
    have he : WithLp.toLp 2 (fun i => A ((u + v).fst i)) =
        (WithLp.toLp 2 (fun i => A (u.fst i)) + WithLp.toLp 2 (fun i => A (v.fst i)) :
          OneFormVal 𝔤) := by
      apply PiLp.ext
      intro i
      change A (u.fst i + v.fst i) = A (u.fst i) + A (v.fst i)
      exact A.map_add _ _
    rw [he, map_add]
    change _ + yInr (H (u.snd + v.snd)) = _
    rw [map_add H, map_add]
    abel
  map_smul' c u := by
    have he : WithLp.toLp 2 (fun i => A ((c • u).fst i)) =
        c • (WithLp.toLp 2 (fun i => A (u.fst i)) : OneFormVal 𝔤) := by
      apply PiLp.ext
      intro i
      change A (c • u.fst i) = c • A (u.fst i)
      exact A.map_smul _ _
    rw [he, map_smul]
    change _ + yInr (H (c • u.snd)) = _
    rw [map_smul H, map_smul, smul_add]
    rfl

/-- Internal. Evaluate the derivative bilinear form on genuine covariant derivatives. -/
theorem cutoffDerivativeBilin_eq_pair (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {T : ℝ} (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    cutoffDerivativeBilin S (g M t x) (fun i => covD (yAct S) (B t) i (W N t) x) =
      nonresonantPairForcing S B g W M N t x := by
  rw [nonresonantPairForcing_eq_sum S B g W M N t ht x]
  simp only [cutoffDerivativeBilin, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.id_apply, LinearMap.proj_apply]

/-- Internal. A continuous bilinear map expands into an absolutely summable product
series when both input series are absolutely summable. -/
theorem cutoff_bilinear_hasSum_prod {ι ι' E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) {u : ι → E} {v : ι' → F}
    (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖)) :
    Summable (fun j : ι × ι' => ‖B (u j.1) (v j.2)‖) ∧
      HasSum (fun j : ι × ι' => B (u j.1) (v j.2)) (B (∑' j, u j) (∑' j, v j)) := by
  have hs : Summable (fun j : ι × ι' => ‖B (u j.1) (v j.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (B.le_opNorm₂ (u j.1) (v j.2)).trans_eq (mul_assoc _ _ _))
      ((hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left _)
  refine ⟨hs, ?_⟩
  have hp := hs.of_norm.hasSum
  have ha := hp.prod_fiberwise fun j => (B (u j)).hasSum hv.of_norm.hasSum
  have hb := (B.flip (∑' k, v k)).hasSum hu.of_norm.hasSum
  exact (ha.unique hb) ▸ hp

private theorem cutoff_power_zero_formula (S : YMHSetting n 𝔤 V) (u : Y) :
    powerRowForcing S 0 (fun _ _ => u) 0 0 0 =
      yInl (WithLp.toLp 2 (fun a : Fin 2 =>
        (∑ j : Fin 2, S.bracket (u.fst j) (S.bracket (u.fst j) (u.fst a))) +
          bil S (u.snd ⊗ₜ[ℝ] S.ρStar (u.fst a) u.snd))) +
      yInr ((∑ j : Fin 2, S.ρStar (u.fst j) (S.ρStar (u.fst j) u.snd)) - higgsCube u.snd) := by
  have hf : (0 : Y).fst = 0 := rfl
  have hh : (0 : Y).snd = 0 := rfl
  simp [powerRowForcing, hf, hh, higgsCube]

private theorem cutoff_power_zero_continuous (S : YMHSetting n 𝔤 V) :
    Continuous (fun u : Y => powerRowForcing S 0 (fun _ _ => u) 0 0 0) := by
  simp_rw [cutoff_power_zero_formula]
  have hslot (i : Fin 2) : Continuous (fun u : Y => u.fst i) :=
    (PiLp.continuous_apply 2 _ i).comp (WithLp.continuous_fst 2 _ _)
  have hsnd : Continuous (fun u : Y => u.snd) := WithLp.continuous_snd 2 _ _
  have hbr {f g : Y → 𝔤} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun v => S.bracket (f v) (g v)) := by
    simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply] using
      (S.bracket.toContinuousBilinearMap.continuous.comp hf).clm_apply hg
  have hρ {f : Y → 𝔤} {g : Y → V} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun v => S.ρStar (f v) (g v)) :=
    (S.ρStar.toContinuousLinearMap.continuous.comp hf).clm_apply hg
  have hb {f g : Y → V} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun v => bil S (f v ⊗ₜ[ℝ] g v)) := by
    let β := (TensorProduct.curry (bil S)).toContinuousBilinearMap
    exact (β.continuous.comp hf).clm_apply hg
  apply Continuous.add
  · apply (yInl (𝔤 := 𝔤) (V := V)).continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun a => (continuous_finsetSum _ (fun j _ =>
      hbr (hslot j) (hbr (hslot j) (hslot a)))).add ?_
    exact hb hsnd (hρ (hslot a) hsnd)
  · apply (yInr (𝔤 := 𝔤) (V := V)).continuous.comp
    refine (continuous_finsetSum _ (fun j _ =>
      hρ (hslot j) (hρ (hslot j) hsnd))).sub ?_
    exact (hsnd.norm.pow 2).smul hsnd

private theorem cutoff_power_zero_smul (S : YMHSetting n 𝔤 V) (c : ℝ) (hc : 0 ≤ c) (u : Y) :
    powerRowForcing S 0 (fun _ _ => c • u) 0 0 0 =
      c ^ 3 • powerRowForcing S 0 (fun _ _ => u) 0 0 0 := by
  rw [cutoff_power_zero_formula, cutoff_power_zero_formula, smul_add, ← map_smul, ← map_smul]
  congr 2
  · apply PiLp.ext
    intro i
    have hf (j : Fin 2) : (c • u).fst j = c • u.fst j := rfl
    have hh : (c • u).snd = c • u.snd := rfl
    simp only [PiLp.smul_apply, hf, hh, map_smul,
      LinearMap.smul_apply, smul_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      ← Finset.smul_sum, smul_add, smul_smul]
    ring_nf
  · have hf (j : Fin 2) : (c • u).fst j = c • u.fst j := rfl
    have hh : (c • u).snd = c • u.snd := rfl
    simp only [hf, hh, map_smul, smul_apply, ← Finset.smul_sum,
      higgsCube, norm_smul, Real.norm_of_nonneg hc, smul_sub, smul_smul]
    ring_nf

private theorem cutoff_power_zero_norm_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Y,
      ‖powerRowForcing S 0 (fun _ _ => u) 0 0 0‖ ≤ C * ‖u‖ ^ 3 := by
  let F (u : Y) := powerRowForcing S 0 (fun _ _ => u) 0 0 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Y) 1).exists_bound_of_continuousOn
    (cutoff_power_zero_continuous S).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u = 0
  · subst u
    have hz : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
    simp [cutoff_power_zero_formula, higgsCube, show (0 : Y).fst = 0 from rfl,
      show (0 : Y).snd = 0 from rfl, hz]
  · let w := ‖u‖⁻¹ • u
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hw : w ∈ Metric.closedBall (0 : Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, show w = ‖u‖⁻¹ • u from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hu' : ‖u‖ • w = u := by rw [show w = ‖u‖⁻¹ • u from rfl, smul_smul,
      mul_inv_cancel₀ hnorm.ne', one_smul]
    have he : F u = ‖u‖ ^ 3 • F w := by
      rw [← cutoff_power_zero_smul S ‖u‖ hnorm.le w, hu']
    change ‖F u‖ ≤ _
    rw [he, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC w hw).trans (le_max_left _ _)) (by positivity)

/-- Internal. The reconstructed value and covariant jet bounds give a continuous
cutoff nonlinearity with the integrable time envelope. -/
theorem cutoffNonlinearity_continuousOn_and_bound (S : YMHSetting n 𝔤 V)
    {T : ℝ} (hT : T ≤ 1) (B : ℝ → Torus2 → OneFormVal 𝔤) (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V)
    (U : ℝ → Torus2 → Y)
    (hU : ContinuousOn (Function.uncurry U) (Ioc 0 T ×ˢ univ))
    (hD : ∀ i : Fin 2, ContinuousOn (fun z : ℝ × Torus2 => covD (yAct S) (B z.1) i (U z.1) z.2)
      (Ioc 0 T ×ˢ univ))
    (hDiff : ∀ t ∈ Ioc 0 T, ∀ (x : Torus2) (i : Fin 2),
      DifferentiableAt ℝ (fun r : ℝ => U t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t ∈ Ioc 0 T, ∀ x : Torus2, ‖U t x‖ ≤ M * t ^ (-(1 / 16 : ℝ)) ∧
      ∀ i : Fin 2, ‖covD (yAct S) (B t) i (U t) x‖ ≤ M * t ^ (-(11 / 16 : ℝ))) :
    ContinuousOn (Function.uncurry (cutoffNonlinearity S B CA CΦ U)) (Ioc 0 T ×ˢ univ) ∧
    ∃ A : ℝ, ∀ t ∈ Ioc 0 T, ∀ x,
      ‖cutoffNonlinearity S B CA CΦ U t x‖ ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  let d (t : ℝ) (x : Torus2) (i : Fin 2) := covD (yAct S) (B t) i (U t) x
  let P := (cutoffDerivativeBilin S).toContinuousBilinearMap
  let C (u : Y) := powerRowForcing S 0 (fun _ _ => u) 0 0 0
  let R := (cutoffLinearCorrection CA CΦ).toContinuousLinearMap
  have he (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      cutoffNonlinearity S B CA CΦ U t x = P (U t x) (d t x) + C (U t x) + R (U t x) := by
    rw [cutoffNonlinearity_eq_pair_power_counterterms S B CA CΦ U t x (hDiff t ht x)]
    have hp := cutoffDerivativeBilin_eq_pair S B (fun _ => U) (fun _ => U) 0 0 ht x
    change cutoffDerivativeBilin S (U t x) (d t x) = remainderPairProduct S B (fun _ => U) 0 0 t x
      at hp
    rw [← hp]
    rfl
  obtain ⟨K, hK, hC⟩ := cutoff_power_zero_norm_le S
  refine ⟨?_, ‖P‖ * (M * M) + K * M ^ 3 + ‖R‖ * M, ?_⟩
  · have hd : ContinuousOn (Function.uncurry d) (Ioc 0 T ×ˢ univ) :=
      continuousOn_pi.2 hD
    have hP := (P.continuous.comp_continuousOn hU).clm_apply hd
    have hC := (cutoff_power_zero_continuous S).comp_continuousOn hU
    exact ((hP.add hC).add (R.continuous.comp_continuousOn hU)).congr
      (fun z hz => he z.1 hz.1 z.2)
  intro t ht x
  obtain ⟨hval, hder⟩ := hBound t ht x
  have ht₁ : t ≤ 1 := ht.2.trans hT
  have h₀ : 0 ≤ M * t ^ (-(1 / 16 : ℝ)) := mul_nonneg hM (Real.rpow_nonneg ht.1.le _)
  have h₁ : 0 ≤ M * t ^ (-(11 / 16 : ℝ)) := mul_nonneg hM (Real.rpow_nonneg ht.1.le _)
  have hd' : ‖d t x‖ ≤ M * t ^ (-(11 / 16 : ℝ)) :=
    (pi_norm_le_iff_of_nonneg h₁).2 hder
  have hQuad : ‖P (U t x) (d t x)‖ ≤ (‖P‖ * (M * M)) * t ^ (-(3 / 4 : ℝ)) := by
    calc
      _ ≤ ‖P‖ * (M * t ^ (-(1 / 16 : ℝ))) * (M * t ^ (-(11 / 16 : ℝ))) :=
        (P.le_opNorm₂ _ _).trans (by gcongr)
      _ = (‖P‖ * (M * M)) * (t ^ (-(1 / 16 : ℝ)) * t ^ (-(11 / 16 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht.1]; norm_num
  have hCube : ‖C (U t x)‖ ≤ (K * M ^ 3) * t ^ (-(3 / 4 : ℝ)) := by
    calc
      _ ≤ K * (M * t ^ (-(1 / 16 : ℝ))) ^ 3 :=
        (hC _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hval _) hK)
      _ = (K * M ^ 3) * t ^ (-(3 / 16 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast ht.1.le]
        norm_num only [Nat.cast_ofNat]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by norm_num)) (by positivity)
  have hLin : ‖R (U t x)‖ ≤ (‖R‖ * M) * t ^ (-(3 / 4 : ℝ)) := by
    refine ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hval (norm_nonneg _))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by norm_num)) (by positivity)
  rw [he t ht x, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hQuad hCube)) hLin)

/-- Internal. The covariance counterterms common to the data and para rows. -/
@[expose] noncomputable def cutoffCasimir (S : YMHSetting n 𝔤 V) : Y →ₗ[ℝ] Y :=
  cutoffLinearCorrection (casimirGG S (stdOrthonormalBasis ℝ 𝔤) +
    casimirGV S (stdOrthonormalBasis ℝ V)) (casimirVG S (stdOrthonormalBasis ℝ 𝔤))

/-- Internal. The covariance terms and the power and counterterm rows leave the
difference of the cubics and the renormalization operators. -/
theorem cutoff_powerRows_recombine (S : YMHSetting n 𝔤 V) (ρ : ℝ → ℝ) (ε : ℝ)
    (U D : ℝ → Torus2 → Y) (t : ℝ) (x : Torus2) :
    powerRowForcing S (sigmaSq ρ ε) U D t x + countertermRowForcing S U t x +
        (sigmaSq ρ ε + cRho ρ ε) • cutoffCasimir S (U t x) =
      powerRowForcing S 0 U 0 t x - powerRowForcing S 0 D 0 t x +
        cutoffLinearCorrection (renormA S ρ ε) (renormPhi S ρ ε) (U t x) := by
  let f := powerRowForcing S (sigmaSq ρ ε) U D t x + countertermRowForcing S U t x +
    (sigmaSq ρ ε + cRho ρ ε) • cutoffCasimir S (U t x)
  let g := powerRowForcing S 0 U 0 t x - powerRowForcing S 0 D 0 t x +
    cutoffLinearCorrection (renormA S ρ ε) (renormPhi S ρ ε) (U t x)
  have cutA (z : 𝔤) := counterterms_Y_sum_eq_renormA S ρ ε 0 z
  have cutH (z : V) := counterterms_y_sum_eq_renormPhi S ρ ε 0 z
  simp only [map_zero, smul_zero, zero_add] at cutA cutH
  let fc (i : Fin 2) (z : Y) := z.fst i
  let fh (z : Y) := z.snd
  have fcadd (i : Fin 2) (a b : Y) : fc i (a + b) = fc i a + fc i b := rfl
  have fcsub (i : Fin 2) (a b : Y) : fc i (a - b) = fc i a - fc i b := rfl
  have fcsmul (i : Fin 2) (c : ℝ) (a : Y) : fc i (c • a) = c • fc i a := rfl
  have fcl (i : Fin 2) (a : OneFormVal 𝔤) : fc i (yInl a) = a i := rfl
  have fcr (i : Fin 2) (a : V) : fc i (yInr a) = 0 := rfl
  have fhadd (a b : Y) : fh (a + b) = fh a + fh b := rfl
  have fhsub (a b : Y) : fh (a - b) = fh a - fh b := rfl
  have fhsmul (c : ℝ) (a : Y) : fh (c • a) = c • fh a := rfl
  have fhl (a : OneFormVal 𝔤) : fh (yInl a) = 0 := rfl
  have fhr (a : V) : fh (yInr a) = a := rfl
  change f = g
  apply WithLp.ofLp_injective 2
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · change fc i f = fc i g
    have he := cutA ((U t x).fst i)
    simp only [LinearMap.add_apply] at he
    simp only [f, g, powerRowForcing, countertermRowForcing, cutoffCasimir, cutoffLinearCorrection,
      LinearMap.coe_mk, AddHom.coe_mk, fcadd, fcsub, fcsmul, fcl, fcr,
      LinearMap.add_apply, zero_smul, add_zero, sub_zero, neg_smul]
    rw [← he, smul_add]
    abel
  · change fh f = fh g
    simp only [f, g, powerRowForcing, countertermRowForcing, cutoffCasimir, cutoffLinearCorrection,
      LinearMap.coe_mk, AddHom.coe_mk, fhadd, fhsub, fhsmul, fhl, fhr,
      higgsCube, zero_smul, zero_add, add_zero, sub_zero, mul_zero]
    rw [← cutH (U t x).snd]
    abel

/-- Internal. The forcing for the deterministic blocks is precisely the unrenormalized
cutoff nonlinearity of the deterministic pair. -/
theorem cutoff_deterministicForcing_eq (S : YMHSetting n 𝔤 V)
    (B C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V) (t : ℝ) (x : Torus2)
    (hB : ContDiff ℝ 1 (B t ∘ torusProj)) (hC : ContDiff ℝ 1 (C t ∘ torusProj))
    (hH : ContDiff ℝ 2 (H t ∘ torusProj)) :
    yInl (deterministicConnectionForce S (B t) (C t) (H t) x) +
      yInr (deterministicHiggsOperator S (B t) (C t) (H t) x -
        covLap (higgsAct S) (B t) (H t) x - higgsCube (H t x)) =
      cutoffNonlinearity S B 0 0 (fun s y => yInl (C s y) + yInr (H s y)) t x := by
  have hh := deterministicHiggsOperator_sub_higgsCube_eq S hB hC hH x
  have he : deterministicHiggsOperator S (B t) (C t) (H t) x -
      covLap (higgsAct S) (B t) (H t) x - higgsCube (H t x) =
      deterministicHiggsForce S (B t) (C t) (H t) x := by
    rw [sub_right_comm, hh, add_sub_cancel_left]
  rw [he]
  have hconn : deterministicHiggsCurrent S (B t + C t) (H t) x =
      WithLp.toLp 2 (fun k => bil S (H t x ⊗ₜ[ℝ] covD (higgsAct S) (B t) k (H t) x)) +
        WithLp.toLp 2 (fun k => bil S (H t x ⊗ₜ[ℝ] S.ρStar (C t x k) (H t x))) := by
    apply PiLp.ext
    intro k
    simp only [deterministicHiggsCurrent, PiLp.add_apply, PiLp.toLp_apply, covD_add_connection,
      higgsAct, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply, TensorProduct.tmul_add,
      map_add]
    rfl
  have hv (s : ℝ) : (fun y => (yInl (C s y) + yInr (H s y)).fst) = C s := by
    funext y
    exact add_zero _
  have hw (s : ℝ) : (fun y => (yInl (C s y) + yInr (H s y)).snd) = H s := by
    funext y
    exact zero_add _
  have hz : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
  have hvx := congrFun (hv t) x
  have hwx := congrFun (hw t) x
  simp only [cutoffNonlinearity, hv, hw, hvx, hwx, LinearMap.zero_apply, hz, add_zero,
    deterministicConnectionForce, hconn, deterministicHiggsForce, higgsAct, add_assoc]

/-- Internal. Resonant sums with an input capped at `J` can be evaluated in this square.
Using the square permits either orientation of the two indices. -/
@[expose] noncomputable def cutoffResonantScales (T θ : ℝ) (J : ℕ) :
    Finset (ResonantPairs T θ) :=
  ((Finset.range (2 * J + 1)) ×ˢ Finset.range (2 * J + 1)).preimage
    (Subtype.val : ResonantPairs T θ → ℕ × ℕ) Subtype.val_injective.injOn

/-- Internal. A resonant pair outside the cutoff square has both indices above the cap. -/
theorem cutoffResonantScales_outside {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    {v : ResonantPairs T θ} (hv : v ∉ cutoffResonantScales T θ J) :
    J < v.1.1 ∧ J < v.1.2 := by
  have H := paracontrolled_resonant_cap (J := J) hθ v
  constructor
  · by_contra! h
    exact hv (by simp [cutoffResonantScales, Nat.lt_succ_of_le (by omega : v.1.1 ≤ 2 * J),
      Nat.lt_succ_of_le (H.2 h)])
  · by_contra! h
    exact hv (by simp [cutoffResonantScales, Nat.lt_succ_of_le (H.1 h),
      Nat.lt_succ_of_le (by omega : v.1.2 ≤ 2 * J)])

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem cutoff_noise_ext {u v : Y} (h₁ : ∀ i, specificLieSlot i u = specificLieSlot i v)
    (h₂ : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (PiLp.ext h₁) h₂

private theorem cutoff_covD_zero_slice (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {g : ℕ → ℝ → Torus2 → Y} {j : ℕ}
    (h : g j = 0) (i : Fin 2) (t : ℝ) (x : Torus2) : linDeriv S B g i j t x = 0 := by
  simp [linDeriv, h, covD, torusPartial]

/-- Internal. The four para rows recover the resonant forcing of the X blocks
and the covariance term at the reconstructed `W`. -/
theorem cutoff_paraRows_recombine (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ} (hθ : θ ≤ 1 / 2) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j > J, g j = 0)
    (K : OperatorKernel Y) (χ : ℝ → ℝ) (cst : ℝ) (t : ℝ) (x : Torus2) :
    let X := localDetY (fun j s y => (xOp S B T θ J g W K χ j s y).fst)
      (fun j s y => (xHiggsOp S B T θ J g W K χ j s y).snd)
    paraRowOne S B T θ J g W K χ cst t x +
        paraRowTwo S B T θ J g W K χ cst t x +
        paraRowThree S B T θ J g W K χ cst t x +
        paraRowFour S B T θ J g W K χ t x =
      (∑' v : ResonantPairs T θ, highHighPairForcing S B g X v.1.2 v.1.1 t x) +
        cst • cutoffCasimir S (blockSum T W t x) := by
  intro X
  let s := cutoffResonantScales T θ J
  have hz (v : ResonantPairs T θ) (hv : v ∉ s) (i : Fin 2) :
      linDeriv S B g i v.1.2 t x = 0 :=
    cutoff_covD_zero_slice S B (hcap _ (cutoffResonantScales_outside hθ hv).2) i t x
  have hGeo : (∑' v : ResonantPairs T θ, highHighPairForcing S B g X v.1.2 v.1.1 t x) =
      ∑ v ∈ s, highHighPairForcing S B g X v.1.2 v.1.1 t x := by
    apply tsum_eq_sum
    intro v hv
    have h₀ : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
    simp [highHighPairForcing, hz v hv, h₀]
  have hinl (a : OneFormVal 𝔤) (i : Fin 2) : specificLieSlot (V := V) i (yInl a) = a i := rfl
  have hinr (a : V) (i : Fin 2) : specificLieSlot (𝔤 := 𝔤) i (yInr a) = 0 := rfl
  have hleft (a : OneFormVal 𝔤) : specificHiggsSlot (V := V) (yInl a) = 0 := rfl
  have hright (a : V) : specificHiggsSlot (𝔤 := 𝔤) (yInr a) = a := rfl
  have hXL (j : ℕ) : (X j t x).fst = (xOp S B T θ J g W K χ j t x).fst := add_zero _
  have hXR (j : ℕ) : (X j t x).snd = (xHiggsOp S B T θ J g W K χ j t x).snd := zero_add _
  rw [hGeo]
  apply cutoff_noise_ext
  · intro i
    simp only [paraRowOne, paraRowTwo, paraRowThree, paraRowFour, map_add, map_sum, map_smul,
      cutoffCasimir, cutoffLinearCorrection, LinearMap.coe_mk, AddHom.coe_mk, hinl, hinr,
      highHighPairForcing, hXL, hXR, add_zero, LinearMap.add_apply, smul_zero]
    rw [tsum_eq_sum (s := s), tsum_eq_sum (s := s)]
    · simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      abel
    all_goals exact fun v hv => by simp [hz v hv]
  · simp only [paraRowOne, paraRowTwo, paraRowThree, paraRowFour, map_add, map_sum, map_smul,
      cutoffCasimir, cutoffLinearCorrection, LinearMap.coe_mk, AddHom.coe_mk, hleft, hright,
      highHighPairForcing, hXL, hXR, zero_add]
    rw [tsum_eq_sum (s := s), tsum_eq_sum (s := s)]
    · simp only [Finset.sum_sub_distrib, Finset.smul_sum]
      abel
    all_goals exact fun v hv => by simp [hz v hv]

/-- Internal. The three capped X forcings give the opposite low–high sector of the
mixed product. -/
theorem cutoff_xRows_recombine (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ} (hθ : 0 ≤ θ) (J : ℕ)
    (g W : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j, J < j → g j = 0) (t : ℝ) (x : Torus2) :
    xWhiteForcing S B T θ J g W t x + xBlackForcing S B T θ J g W t x +
        xHiggsForcing S B T θ J g W t x =
      ∑' r : LowHighPairs T θ, stochasticLowPairForcing S B g W r.1.2 r.1.1 t x := by
  let cap := cappedScales T J
  let low (k : ℕ) := lowScales T θ k
  let F (k l : ℕ) := stochasticLowPairForcing S B g W k l t x
  let e : (Σ k : cap, low k) ↪ LowHighPairs T θ :=
    ⟨fun v =>
      ⟨(v.2, v.1), (Finset.mem_filter.mp v.2.property).2.1,
        (Finset.mem_filter.mp v.1.property).2, (Finset.mem_filter.mp v.2.property).2.2⟩,
      by
        intro p q h
        have hp := congrArg (fun v : LowHighPairs T θ => v.1.2) h
        have hq := congrArg (fun v : LowHighPairs T θ => v.1.1) h
        have he : p.1 = q.1 := Subtype.ext hp
        cases p
        cases q
        cases he
        exact congrArg (Sigma.mk _) (Subtype.ext hq)⟩
  let s := (cap.attach.sigma fun k => (low k).attach).map e
  have hzero (r : LowHighPairs T θ) (hr : r ∉ s) : F r.1.2 r.1.1 = 0 := by
    have hJ : J < r.1.2 := by
      by_contra! hJ
      apply hr
      have hK : r.1.2 ∈ cap :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hJ), r.2.2.1⟩
      have hlk : r.1.1 ≤ r.1.2 := by
        have h1 : 1 ≤ (2 : ℝ) ^ r.1.2 := one_le_pow₀ (by norm_num)
        exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp
          (r.2.2.2.trans (Real.rpow_le_self_of_one_le h1 (by linarith)))
      have hL : r.1.1 ∈ low r.1.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlk), r.2.1, r.2.2.2⟩
      exact Finset.mem_map.mpr
        ⟨⟨⟨r.1.2, hK⟩, ⟨r.1.1, hL⟩⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩
    have hD (i : Fin 2) : linDeriv S B g i r.1.2 t x = 0 :=
      cutoff_covD_zero_slice S B (hcap _ hJ) i t x
    have h₀ : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
    simp [F, stochasticLowPairForcing, hD, h₀]
  have hSum : (∑' r : LowHighPairs T θ, F r.1.2 r.1.1) =
      ∑ k ∈ cap, ∑ l ∈ low k, F k l := by
    rw [tsum_eq_sum (s := s) hzero]
    simp only [s, Finset.sum_map, Finset.sum_sigma]
    change (∑ k ∈ cap.attach, ∑ l ∈ (low k).attach, F k l) = _
    simp only [Finset.sum_attach]
    exact Finset.sum_attach cap (fun k => ∑ l ∈ low k, F k l)
  change _ = ∑' r : LowHighPairs T θ, F r.1.2 r.1.1
  rw [hSum]
  simp only [F, cap, low, xWhiteForcing, xBlackForcing, xHiggsForcing,
    stochasticLowPairForcing, ← Finset.sum_add_distrib, ← map_add]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 2

/-- Internal. The sum over resonant pairs is invariant under exchanging the two scales. -/
theorem cutoff_resonant_tsum_swap {E : Type*} [NormedAddCommGroup E] {T θ : ℝ}
    (f : ℕ → ℕ → E) :
    (∑' v : ResonantPairs T θ, f v.1.1 v.1.2) =
      ∑' v : ResonantPairs T θ, f v.1.2 v.1.1 := by
  let e : ResonantPairs T θ ≃ ResonantPairs T θ :=
    { toFun := fun v => ⟨(v.1.2, v.1.1), v.2.2.1, v.2.1, v.2.2.2.2, v.2.2.2.1⟩
      invFun := fun v => ⟨(v.1.2, v.1.1), v.2.2.1, v.2.1, v.2.2.2.2, v.2.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.tsum_eq (fun v => f v.1.1 v.1.2)).symm

/-- Internal. The resonant left-derivative row splits between the quadratic, X,
and deterministic-plus-smooth blocks. -/
theorem cutoff_resonantRows_recombine (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T θ : ℝ} (hθ : θ ≤ 1 / 2) (J : ℕ)
    (g W Ws Q X : ℕ → ℝ → Torus2 → Y) (hcap : ∀ j, J < j → g j = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2)
    (hW : ∀ j : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ j →
      W j t x = Ws j t x + Q j t x + X j t x)
    (hTD : Summable (fun r : ResonantPairs T θ =>
      totalDerivativePairForcing S B g W r.1.1 r.1.2 t x)) :
    (∑' r : ResonantPairs T θ, (highHighPairForcing S B g W r.1.1 r.1.2 t x +
      totalDerivativePairForcing S B g W r.1.1 r.1.2 t x)) =
      (∑' r : ResonantPairs T θ, highHighPairForcing S B g Ws r.1.1 r.1.2 t x) +
      (∑' r : ResonantPairs T θ, highHighPairForcing S B g Q r.1.2 r.1.1 t x) +
      (∑' r : ResonantPairs T θ, highHighPairForcing S B g X r.1.2 r.1.1 t x) +
        ∑' r : ResonantPairs T θ, totalDerivativePairForcing S B g W r.1.1 r.1.2 t x := by
  let res := cutoffResonantScales T θ J
  let f (F : ℕ → ℝ → Torus2 → Y) (r : ResonantPairs T θ) :=
    highHighPairForcing S B g F r.1.1 r.1.2 t x
  have hzero (F : ℕ → ℝ → Torus2 → Y) (r : ResonantPairs T θ) (hr : r ∉ res) :
      f F r = 0 := by
    have hd (i : Fin 2) : linDeriv S B g i r.1.1 t x = 0 :=
      cutoff_covD_zero_slice S B (hcap _ (cutoffResonantScales_outside hθ hr).1) i t x
    have h₀ : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
    simp [f, highHighPairForcing, hd, h₀]
  have hsum (F : ℕ → ℝ → Torus2 → Y) : Summable (f F) :=
    summable_of_ne_finset_zero (hzero F)
  have hf (r : ResonantPairs T θ) : f W r = f Ws r + f Q r + f X r := by
    change highHighPairForcing S B g W r.1.1 r.1.2 t x = _
    simp only [f, highHighPairForcing_eq_sum S B _ _ _ _ t ht x, hW _ r.2.2.1,
      map_add, Finset.sum_add_distrib]
  rw [← cutoff_resonant_tsum_swap (fun k l => highHighPairForcing S B g Q k l t x),
    ← cutoff_resonant_tsum_swap (fun k l => highHighPairForcing S B g X k l t x)]
  let G (r : ResonantPairs T θ) := totalDerivativePairForcing S B g W r.1.1 r.1.2 t x
  change (∑' r, (f W r + G r)) =
    (∑' r, f Ws r) + (∑' r, f Q r) + (∑' r, f X r) + ∑' r, G r
  change Summable G at hTD
  rw [(hsum W).tsum_add hTD]
  simp_rw [hf]
  rw [((hsum Ws).add (hsum Q)).tsum_add (hsum X), (hsum Ws).tsum_add (hsum Q)]

private theorem cutoff_covDOneForm_fst (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → Y) (i : Fin 2) (x : Torus2)
    (h : DifferentiableAt ℝ (fun r : ℝ =>
      u (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) :
    covDOneForm S.bracket A i (fun y => (u y).fst) x =
      covD (oneFormAct S.bracket) A i (fun y => (u y).fst) x := by
  apply PiLp.ext
  intro j
  let f := fun r : ℝ => (u (x + Pi.single i (r : AddCircle (2 * Real.pi)))).fst
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V
  let F := (ContinuousLinearMap.fst ℝ (OneFormVal 𝔤) V).comp E.toContinuousLinearMap
  have hf : DifferentiableAt ℝ f 0 :=
    (F.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt).differentiableAt
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hd := (P.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).deriv
  change deriv (fun r => f r j) 0 + S.bracket (A x i) ((u x).fst j) =
    deriv f 0 j + S.bracket (A x i) ((u x).fst j)
  exact congrArg (fun a : 𝔤 => a + S.bracket (A x i) ((u x).fst j)) hd

/-- Internal. The derivative entries in the enhanced data give the resonant forcing
of the quadratic blocks and the covariance term at the capped linear field. -/
theorem cutoff_dataRow_recombine (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T ϰ : ℝ) (hθ : thetaOf ϰ ≤ 1 / 2) (K₀ : OperatorKernel Y) (χ ρ : ℝ → ℝ)
    (m : ℕ) (input : EnhancedAnsatz 𝔤 V) (t : ℝ) (x : Torus2) :
    let D := makeEnhancedData S B ϰ T K₀ χ ρ m input
    let g := D.ansatz.linear
    let Q := localRemY D LocalUnknowns.zero
    let ε := ((2 : ℝ) ^ m)⁻¹
    let b := sigmaSq ρ ε + cRho ρ ε
    (∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k → ∀ i : Fin 2, DifferentiableAt ℝ
      (fun r : ℝ => g k t (x + Pi.single i (r : AddCircle (2 * Real.pi)))) 0) →
    dataRowForcing D t x =
      (∑' v : ResonantPairs T (thetaOf ϰ), highHighPairForcing S B g Q v.1.2 v.1.1 t x) +
        b • cutoffCasimir S (linSum T (m + 1) g t x) := by
  intro D g Q ε b hDiff
  let θ := thetaOf ϰ
  let Res := ResonantPairs T θ
  let s := cutoffResonantScales T θ (m + 1)
  let A := D.ansatz
  let I := cappedScales T (m + 1)
  let dc (i : Fin 2) (k : ℕ) := covD (oneFormAct S.bracket) (B t) i (A.linearConn k t) x
  let dh (i : Fin 2) (k : ℕ) := covD (higgsAct S) (B t) i (A.linearHiggs k t) x
  let Br (F : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (i j : Fin 2) (v : Res) :=
    S.bracket (F v.1.1 t x j) (dc j v.1.2 i - dc i v.1.2 j) +
      S.bracket (F v.1.1 t x i) (dc j v.1.2 j)
  let Tr (F : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (i : Fin 2) (v : Res) :=
    S.ρStar (F v.1.1 t x i) (dh i v.1.2)
  let Cu (i : Fin 2) (v : Res) :=
    bil S (A.quadraticMixed v.1.1 t x ⊗ₜ[ℝ] dh i v.1.2)
  let Di (i : Fin 2) (v : Res) :=
    S.ρStar (dc i v.1.2 i) (A.quadraticMixed v.1.1 t x)
  have hf (k : ℕ) : (fun y => (g k t y).fst) = A.linearConn k t := by
    funext y
    change A.linearConn k t y + 0 = A.linearConn k t y
    exact add_zero _
  have hh (k : ℕ) : (fun y => (g k t y).snd) = A.linearHiggs k t := by
    funext y
    change 0 + A.linearHiggs k t y = A.linearHiggs k t y
    exact zero_add _
  have hp (k : ℕ) (hk : lowDyadicScale T ≤ (2 : ℝ) ^ k) (i : Fin 2) :
      linDeriv S B g i k t x = WithLp.toLp 2 (dc i k, dh i k) := by
    change covD (yAct S) (B t) i (g k t) x = _
    rw [covD_yAct_eq S (B t) i (g k t) x (hDiff k hk i),
      cutoff_covDOneForm_fst S (B t) (g k t) i x (hDiff k hk i), hf k, hh k]
  have hcv (v : Res) (i : Fin 2) :
      linDeriv S B g i v.1.2 t x = WithLp.toLp 2 (dc i v.1.2, dh i v.1.2) :=
    hp v.1.2 v.2.2.1 i
  have hdzero {v : Res} (hv : v ∉ s) (i : Fin 2) : linDeriv S B g i v.1.2 t x = 0 := by
    apply cutoff_covD_zero_slice S B
    have hc := (cutoffResonantScales_outside hθ hv).2
    funext r y
    simp [g, D, makeEnhancedData, EnhancedAnsatz.linear, not_le.mpr hc]
  have hdcZ (v : Res) (hv : v ∉ s) (i : Fin 2) : dc i v.1.2 = 0 := by
    have h := congrArg WithLp.fst ((hp v.1.2 v.2.2.1 i).symm.trans (hdzero hv i))
    exact h
  have hdhZ (v : Res) (hv : v ∉ s) (i : Fin 2) : dh i v.1.2 = 0 := by
    have h := congrArg WithLp.snd ((hp v.1.2 v.2.2.1 i).symm.trans (hdzero hv i))
    exact h
  have hBr (F : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (i j : Fin 2) :
      (∑' v : Res, Br F i j v) = ∑ v ∈ s, Br F i j v :=
    tsum_eq_sum fun v hv => by simp [Br, hdcZ v hv]
  have hTr (F : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (i : Fin 2) :
      (∑' v : Res, Tr F i v) = ∑ v ∈ s, Tr F i v :=
    tsum_eq_sum fun v hv => by simp [Tr, hdhZ v hv]
  have hCu (i : Fin 2) : (∑' v : Res, Cu i v) = ∑ v ∈ s, Cu i v :=
    tsum_eq_sum fun v hv => by simp [Cu, hdhZ v hv]
  have hDi (i : Fin 2) :
      (∑' v : Res, S.ρStar (dc i v.1.1 i) (A.quadraticMixed v.1.2 t x)) =
        ∑ v ∈ s, Di i v :=
    (cutoff_resonant_tsum_swap (fun k l =>
      S.ρStar (dc i k i) (A.quadraticMixed l t x))).trans
      (tsum_eq_sum fun v hv => by simp [hdcZ v hv])
  have hGeo : (∑' v : Res, highHighPairForcing S B g Q v.1.2 v.1.1 t x) =
      ∑ v ∈ s, highHighPairForcing S B g Q v.1.2 v.1.1 t x := by
    apply tsum_eq_sum
    intro v hv
    have h₀ : WithLp.toLp 2 (fun _ : Fin 2 => (0 : 𝔤)) = (0 : OneFormVal 𝔤) := rfl
    simp [highHighPairForcing, hdzero hv, h₀]
  have hinl (a : OneFormVal 𝔤) (i : Fin 2) : specificLieSlot (V := V) i (yInl a) = a i := rfl
  have hinr (a : V) (i : Fin 2) : specificLieSlot (𝔤 := 𝔤) i (yInr a) = 0 := rfl
  have hleft (a : OneFormVal 𝔤) : specificHiggsSlot (V := V) (yInl a) = 0 := rfl
  have hright (a : V) : specificHiggsSlot (𝔤 := 𝔤) (yInr a) = a := rfl
  have hLc (i : Fin 2) : (linSum T (m + 1) g t x).fst i = ∑ j ∈ I, A.linearConn j t x i := by
    change specificLieSlot i (∑ j ∈ I, g j t x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun z : OneFormVal 𝔤 => z i) (congrFun (hf j) x)
  have hLh : (linSum T (m + 1) g t x).snd = ∑ j ∈ I, A.linearHiggs j t x := by
    change specificHiggsSlot (∑ j ∈ I, g j t x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => congrFun (hh j) x
  have hQc (k : ℕ) : (Q k t x).fst = A.quadraticConn k t x + A.quadraticHiggsCurrent k t x := by
    change A.quadraticConn k t x + A.quadraticHiggsCurrent k t x + 0 + 0 + 0 + 0 = _
    simp only [add_zero]
  have hQh (k : ℕ) : (Q k t x).snd = A.quadraticMixed k t x := by
    change 0 + (A.quadraticMixed k t x + 0 + 0) = _
    simp only [zero_add, add_zero]
  rw [hGeo]
  apply cutoff_noise_ext
  · intro i
    simp only [dataRowForcing, map_add, map_smul, hinl, hinr, add_zero]
    change (2 : ℝ) • (∑ j, ∑' v : Res, Br A.quadraticConn i j v) +
          b • casimirGG S (stdOrthonormalBasis ℝ 𝔤) (∑ k ∈ I, A.linearConn k t x i) +
        (2 : ℝ) • (∑ j, ∑' v : Res, Br A.quadraticHiggsCurrent i j v) +
        (2 : ℝ) • ((∑' v : Res, Cu i v) +
          (b / 2) • casimirGV S (stdOrthonormalBasis ℝ V) (∑ k ∈ I, A.linearConn k t x i)) = _
    simp only [hBr, hCu, Finset.sum_comm (s := Finset.univ) (t := s), smul_add,
      smul_smul, show (2 : ℝ) * (b / 2) = b by ring]
    simp only [map_add, map_sum, highHighPairForcing, hinl, hinr, add_zero, hQc, hQh,
      hcv, WithLp.toLp_fst, WithLp.toLp_snd,
      cutoffCasimir, cutoffLinearCorrection, LinearMap.coe_mk, AddHom.coe_mk, hLc,
      PiLp.add_apply, LinearMap.add_apply, smul_add, Br, Cu,
      Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_const_zero]
    abel
  · simp only [dataRowForcing, map_add, hleft, hright, zero_add]
    change (2 : ℝ) • (∑ i, ∑' v : Res, Tr A.quadraticConn i v) +
        (2 : ℝ) • ((∑ i, ∑' v : Res, Tr A.quadraticHiggsCurrent i v) +
          (b / 2) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) (∑ k ∈ I, A.linearHiggs k t x)) -
        (2 : ℝ) • (∑ i, ∑' v : Res, S.ρStar (dc i v.1.1 i) (A.quadraticMixed v.1.2 t x)) = _
    simp only [hTr, hDi, Finset.sum_comm (s := Finset.univ) (t := s), smul_add,
      smul_smul, show (2 : ℝ) * (b / 2) = b by ring]
    simp only [map_add, map_sum, map_smul, highHighPairForcing, hleft, hright, zero_add,
      hQc, hQh, hcv, WithLp.toLp_fst, WithLp.toLp_snd,
      cutoffCasimir, cutoffLinearCorrection, LinearMap.coe_mk, AddHom.coe_mk,
      hLh, PiLp.add_apply, LinearMap.add_apply, add_apply, smul_add,
      Tr, Di, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum,
      Finset.sum_const_zero, smul_zero]
    abel

end YangMillsGlobal.Proofs

end
