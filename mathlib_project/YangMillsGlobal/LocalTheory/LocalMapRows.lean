/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.LocalTheory.LocalMap
public import YangMillsGlobal.LocalTheory.ParacontrolledSpecific
public import YangMillsGlobal.LocalTheory.SchauderInterfaces

import Mathlib.Analysis.Normed.Group.InfiniteSum
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.LocalTheory.ProductEstimateInputs
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Prelim.CovarianceIdentities

/-!
# Pair forcing decompositions for the local fixed-point map

Split finite sums inside the post-Duhamel pair series and identify the pair forcings with the
bilinear forcings used in the nonlinear estimates.

Source `Yang-Mills_Global.tex`, L8136–8189.
-/

public section

open MeasureTheory Set
open scoped ENNReal TensorProduct

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Y" => NoiseSpace 𝔤 V

section Split

/-- Internal. Split a finite sum of forcings inside a Duhamel pair series on the positive slab.
The individual block norms certify integrability, and the pair series are absolutely summable. -/
theorem pairDuhamel_finset_sum (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y) (χ : ℝ → ℝ) {T : ℝ}
    {ι A : Type*} (s : Finset A) (F : A → ι → ℝ → Torus2 → Y) (α η : ℝ) (k : ℕ)
    (hfin : ∀ a ∈ s, ∀ v, nlBlockNorm (yAct S) B K χ T α η ((2 : ℝ) ^ k) (F a v) ≠ ⊤)
    (hsum : ∀ a ∈ s, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      Summable fun v : ι => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F a v) t x‖) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      pairDuhamel K χ (fun v => ∑ a ∈ s, F a v) k t x =
        ∑ a ∈ s, pairDuhamel K χ (F a) k t x := by
  intro t ht x
  have hD (v : ι) : dyadicDuhamel K χ ((2 : ℝ) ^ k) (∑ a ∈ s, F a v) t x =
      ∑ a ∈ s, dyadicDuhamel K χ ((2 : ℝ) ^ k) (F a v) t x := by
    simp only [dyadicDuhamel, Finset.sum_apply, map_sum]
    exact integral_finsetSum _ fun a ha => integrableOn_of_nlBlockNorm_ne_top (hfin a ha v) t ht x
  simp only [pairDuhamel, hD]
  exact Summable.tsum_finsetSum fun a ha => (hsum a ha t ht x).of_norm

/-- Internal. Bound the solution norm of a split Duhamel pair series by the component norms.
The summability and integrability guards are needed only at admissible scales. -/
theorem solNorm_pairDuhamel_finset_sum_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    (χ : ℝ → ℝ) {T : ℝ}
    {ι A : Type*} (s : Finset A) (F : A → ι → ℝ → Torus2 → Y) (α β η ν : ℝ)
    (hfin : ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k → ∀ a ∈ s, ∀ v,
      nlBlockNorm (yAct S) B K χ T β ν ((2 : ℝ) ^ k) (F a v) ≠ ⊤)
    (hsum : ∀ k : ℕ, lowDyadicScale T ≤ (2 : ℝ) ^ k → ∀ a ∈ s,
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
        Summable fun v : ι => ‖dyadicDuhamel K χ ((2 : ℝ) ^ k) (F a v) t x‖) :
    solNorm (yAct S) B T α η (pairDuhamel K χ (fun v => ∑ a ∈ s, F a v)) ≤
      ∑ a ∈ s, solNorm (yAct S) B T α η (pairDuhamel K χ (F a)) := by
  apply (solNorm_le_iff α η _).2
  intro k hk
  have hEq : ∀ t ∈ Ioc (0 : ℝ) T, pairDuhamel K χ (fun v => ∑ a ∈ s, F a v) k t =
      (∑ a ∈ s, pairDuhamel K χ (F a) k) t := by
    intro t ht
    funext x
    simpa only [Finset.sum_apply] using
      pairDuhamel_finset_sum S B K χ s F β ν k (hfin k hk) (hsum k hk) t ht x
  rw [solBlockNorm_congr_Ioc α η ((2 : ℝ) ^ k) hEq]
  refine (solBlockNorm_sum_le α η ((2 : ℝ) ^ k) s _).trans ?_
  exact Finset.sum_le_sum fun a _ => (solNorm_le_iff α η (pairDuhamel K χ (F a))).1 le_rfl k hk

end Split

section PairForcings

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_value_ext {u v : Y} (hLie : ∀ i, specificLieSlot i u = specificLieSlot i v)
    (hHiggs : specificHiggsSlot u = specificHiggsSlot v) : u = v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (OneFormVal 𝔤) V).injective
  exact Prod.ext (PiLp.ext hLie) hHiggs

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_lie_inl (u : OneFormVal 𝔤) (i : Fin 2) :
    specificLieSlot (V := V) i (yInl u) = u i := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_lie_inr (v : V) (i : Fin 2) :
    specificLieSlot (𝔤 := 𝔤) i (yInr v) = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_higgs_inl (u : OneFormVal 𝔤) :
    specificHiggsSlot (V := V) (yInl u) = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_higgs_inr (v : V) :
    specificHiggsSlot (𝔤 := 𝔤) (yInr v) = v := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem row_slot_ite {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (i j : Fin 2) (L : Y →ₗ[ℝ] Y →ₗ[ℝ] E) (u v : Y) :
    (if i = j then L else 0) u v = if j = i then L u v else 0 := by
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem whiteBlackPhi_sum (S : YMHSetting n 𝔤 V) (u : Y) (d : Fin 2 → Y) :
    (∑ i, (specificWhite S i + specificBlack S i + specificPhi S i) u (d i)) =
      yInl (WithLp.toLp 2 (fun a : Fin 2 =>
        (∑ j : Fin 2, ((2 : ℝ) • S.bracket (u.fst j) ((d j).fst a) -
          S.bracket (u.fst j) ((d a).fst j))) + bil S (u.snd ⊗ₜ[ℝ] (d a).snd))) +
      yInr ((2 : ℝ) • ∑ j : Fin 2, S.ρStar (u.fst j) (d j).snd) := by
  apply row_value_ext
  · intro a
    simp only [LinearMap.add_apply, map_sum, map_add, specificWhite, specificBlack,
      specificPhi, specificOneForm_apply, specificHiggs_apply, row_lie_inl, row_lie_inr,
      add_zero, LinearMap.sub_apply, LinearMap.smul_apply,
      row_slot_ite, specificBracket_apply, specificBil_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, LinearMap.sum_apply,
      Finset.sum_const_zero]
  · simp only [LinearMap.add_apply, map_sum, map_add, specificWhite, specificBlack,
      specificPhi, specificOneForm_apply, specificHiggs_apply, row_higgs_inl, row_higgs_inr,
      LinearMap.smul_apply, specificRho_apply, zero_add, Finset.smul_sum]

private theorem outputMaps_sum (S : YMHSetting n 𝔤 V) (u : Y) (d : Fin 2 → Y) :
    (∑ i, (specificOutputOne S i + specificOutputTwo S i + specificOutputThree S i +
      specificOutputFour S i) u (d i)) =
      yInl (WithLp.toLp 2 (fun a : Fin 2 =>
        (∑ j : Fin 2, ((2 : ℝ) • S.bracket (u.fst j) ((d j).fst a - (d a).fst j) +
          (2 : ℝ) • S.bracket (u.fst a) ((d j).fst j))) +
          (2 : ℝ) • bil S (u.snd ⊗ₜ[ℝ] (d a).snd))) +
      yInr ((2 : ℝ) • (∑ j : Fin 2, S.ρStar (u.fst j) (d j).snd) -
        (2 : ℝ) • ∑ j : Fin 2, S.ρStar ((d j).fst j) u.snd) := by
  apply row_value_ext
  · intro a
    simp only [LinearMap.add_apply, map_sum, map_add, specificOutputOne, specificOutputTwo,
      specificOutputThree, specificOutputFour, specificOneForm_apply, specificHiggs_apply,
      row_lie_inl, row_lie_inr, add_zero, sub_zero, LinearMap.sub_apply,
      LinearMap.smul_apply, row_slot_ite, specificBracket_apply, specificBil_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, LinearMap.sum_apply, map_sub, smul_sub, Finset.smul_sum, Finset.sum_const_zero]
  · simp only [LinearMap.add_apply, map_sum, map_add, specificOutputOne, specificOutputTwo,
      specificOneForm_apply, specificOutputThree_apply, specificOutputFour_apply,
      row_higgs_inl, row_higgs_inr, zero_add, Finset.sum_add_distrib, Finset.smul_sum,
      Finset.sum_neg_distrib, sub_eq_add_neg, Finset.sum_const_zero]

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) {T : ℝ}

/-- Internal (G3). Write the resonant forcing as the sum of the P2 left-derivative forcings. -/
theorem highHighPairForcing_eq_sum (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      highHighPairForcing S B g W M N t x =
        ∑ i : Fin 2, (specificOutputOne S i + specificOutputTwo S i +
          specificOutputThree S i + specificOutputFour S i).flip
            (covD (yAct S) (B t) i (g M t) x) (W N t x) := by
  intro t _ x
  exact (outputMaps_sum S (W N t x) fun i => linDeriv S B g i M t x).symm

/-- Internal (G5). Write the stochastic-low forcing as the sum of the P4 forcings. -/
theorem stochasticLowPairForcing_eq_sum (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      stochasticLowPairForcing S B g W M N t x =
        ∑ i : Fin 2, (specificWhite S i + specificBlack S i + specificPhi S i).flip
          (covD (yAct S) (B t) i (g M t) x) (W N t x) := by
  intro t _ x
  exact (whiteBlackPhi_sum S (W N t x) fun i => linDeriv S B g i M t x).symm

/-- Internal (G6). Write the nonresonant forcing as the sum of the P5 forcings. -/
theorem nonresonantPairForcing_eq_sum (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      nonresonantPairForcing S B g W M N t x =
        ∑ i : Fin 2, (specificWhite S i + specificBlack S i + specificPhi S i)
          (g M t x) (covD (yAct S) (B t) i (W N t) x) := by
  intro t _ x
  exact (whiteBlackPhi_sum S (g M t x) fun i => covD (yAct S) (B t) i (W N t) x).symm

/-- Internal (G7). Keep the remainder forcing as a single row, with the P6b difference in
each direction. -/
theorem remainderPairForcing_eq_sum (W Wd : ℕ → ℝ → Torus2 → Y) (M N : ℕ) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      remainderPairForcing S B W Wd M N t x =
        ∑ i : Fin 2,
          ((specificWhite S i + specificBlack S i + specificPhi S i)
            (W M t x) (covD (yAct S) (B t) i (W N t) x) -
          (specificWhite S i + specificBlack S i + specificPhi S i)
            (Wd M t x) (covD (yAct S) (B t) i (Wd N t) x)) := by
  intro t _ x
  rw [Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·)
    (whiteBlackPhi_sum S (W M t x) fun i => covD (yAct S) (B t) i (W N t) x).symm
    (whiteBlackPhi_sum S (Wd M t x) fun i => covD (yAct S) (B t) i (Wd N t) x).symm

end PairForcings

section Equivariance

local notation "Bilin" => Y →ₗ[ℝ] Y →ₗ[ℝ] Y

private theorem row_rep_iff (S : YMHSetting n 𝔤 V) (g : S.G) (e : 𝔤 ≃ₗᵢ[ℝ] 𝔤)
    (he : ∀ X, S.ι (e X) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι X * (g⁻¹).1)
    (u u' : Y) : IsYRepRelated S g u u' ↔
      (∀ j, u'.fst j = e (u.fst j)) ∧ u'.snd = S.ρ g u.snd := by
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  change S.ι (u'.fst j) = (g.1 : Matrix (Fin n) (Fin n) ℝ) * S.ι (u.fst j) * (g⁻¹).1 ↔ _
  rw [← he, S.ι_injective.eq_iff]

private theorem row_equivariant_add {S : YMHSetting n 𝔤 V} {P Q : Bilin}
    (hP : IsYEquivariant S P) (hQ : IsYEquivariant S Q) : IsYEquivariant S (P + Q) := by
  intro g u u' v v' hu hv
  obtain ⟨e, he⟩ := S.exists_conjLinearIsometryEquiv g
  obtain ⟨hP₁, hP₂⟩ := (row_rep_iff S g e he _ _).mp (hP g u u' v v' hu hv)
  obtain ⟨hQ₁, hQ₂⟩ := (row_rep_iff S g e he _ _).mp (hQ g u u' v v' hu hv)
  refine (row_rep_iff S g e he _ _).mpr ⟨fun j => ?_, ?_⟩
  · change (P u' v').fst j + (Q u' v').fst j = e ((P u v).fst j + (Q u v).fst j)
    rw [hP₁, hQ₁, map_add]
  · change (P u' v').snd + (Q u' v').snd = S.ρ g ((P u v).snd + (Q u v).snd)
    rw [hP₂, hQ₂, map_add]

/-- Internal. The flipped output map in the P2 forcing is equivariant. -/
theorem highHighPairMap_equivariant (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    IsYEquivariant S (specificOutputOne S i + specificOutputTwo S i +
      specificOutputThree S i + specificOutputFour S i).flip := by
  obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := specific_equivariant S
  have h₁₂ := row_equivariant_add (h₁ i) (h₂ i)
  exact isYEquivariant_flip (row_equivariant_add (row_equivariant_add h₁₂ (h₃ i)) (h₄ i))

/-- Internal. The common map in the P5 and P6b forcings is equivariant. -/
theorem nonresonantPairMap_equivariant (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    IsYEquivariant S (specificWhite S i + specificBlack S i + specificPhi S i) := by
  obtain ⟨h₁, h₂, h₃, _⟩ := specific_equivariant S
  exact row_equivariant_add (row_equivariant_add (h₁ i) (h₂ i)) (h₃ i)

/-- Internal. The flipped map in the P4 forcing is equivariant. -/
theorem stochasticLowPairMap_equivariant (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    IsYEquivariant S (specificWhite S i + specificBlack S i + specificPhi S i).flip :=
  isYEquivariant_flip (nonresonantPairMap_equivariant S i)

/-- Internal (G4). The pair product inside the total covariant derivative in direction `i`,
with the stochastic value in the first slot. -/
@[expose] noncomputable def totalDerivativeMap (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  specificOneForm (fun a => (-2 : ℝ) • (specificBracket S a i).flip) +
    specificOneForm (fun a => if a = i then
      (∑ j, (specificBracket S j j).flip) - (specificBil S).flip else 0) + specificPhi S i

private theorem totalTrace_apply (S : YMHSetting n 𝔤 V) (i : Fin 2) (u w : Y) :
    specificOneForm (fun a => if a = i then
      (∑ j, (specificBracket S j j).flip) - (specificBil S).flip else 0) u w =
      yInl (WithLp.toLp 2 (Pi.single i
        ((∑ j : Fin 2, S.bracket (w.fst j) (u.fst j)) - bil S (w.snd ⊗ₜ[ℝ] u.snd)))) := by
  rw [specificOneForm_apply]
  congr 2
  funext a
  by_cases ha : a = i
  · subst a
    simp [specificBracket_apply, specificBil_apply]
  · simp [ha]

/-- Internal. The total-derivative product satisfies the P3 equivariance hypothesis. -/
theorem totalDerivativeMap_equivariant (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    IsYEquivariant S (totalDerivativeMap S i) := by
  intro g u u' w w' hu hw
  obtain ⟨e, he⟩ := S.exists_conjLinearIsometryEquiv g
  obtain ⟨hu₁, hu₂⟩ := (row_rep_iff S g e he _ _).mp hu
  obtain ⟨hw₁, hw₂⟩ := (row_rep_iff S g e he _ _).mp hw
  refine (row_rep_iff S g e he _ _).mpr ⟨fun a => ?_, ?_⟩
  · change specificLieSlot a (totalDerivativeMap S i u' w') =
      e (specificLieSlot a (totalDerivativeMap S i u w))
    simp only [totalDerivativeMap, LinearMap.add_apply, totalTrace_apply]
    simp only [map_add, specificOneForm_apply, specificPhi, specificHiggs_apply, row_lie_inl,
      row_lie_inr, LinearMap.smul_apply, LinearMap.flip_apply, specificBracket_apply, map_zero,
      hw₁, hu₁, hw₂, hu₂, S.bracket_conj g e he, S.bil_conj_tmul g e he, map_smul]
    by_cases ha : a = i
    · subst a
      simp only [Pi.single_eq_same, map_sub, map_sum]
    · simp [Pi.single_eq_of_ne ha]
  · change specificHiggsSlot (totalDerivativeMap S i u' w') =
      S.ρ g (specificHiggsSlot (totalDerivativeMap S i u w))
    simp only [totalDerivativeMap, LinearMap.add_apply, map_add, specificOneForm_apply,
      specificPhi, specificHiggs_apply, row_higgs_inl, row_higgs_inr, LinearMap.smul_apply,
      specificRho_apply, hu₁, hw₂, S.ρStar_conj_apply g e he, zero_add, map_smul]

/-- Internal (G4). With spatially `C¹` slices, merge the covariant derivatives in each direction
into the P3 forcing on the positive slab. -/
theorem totalDerivativePairForcing_eq_sum (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (g W : ℕ → ℝ → Torus2 → Y) (M N : ℕ) {T : ℝ}
    (hg : schauderSliceC1 T (g M)) (hW : schauderSliceC1 T (W N)) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Torus2,
      totalDerivativePairForcing S B g W M N t x =
        ∑ i : Fin 2, covD (yAct S) (B t) i
          (fun y => totalDerivativeMap S i (g M t y) (W N t y)) x := by
  intro t ht x
  have hmerge (i : Fin 2) :
      covD (yAct S) (B t) i (fun y => totalDerivativeMap S i (g M t y) (W N t y)) x =
        covD (yAct S) (B t) i (fun y => yInl (WithLp.toLp 2 (fun a : Fin 2 =>
          (-2 : ℝ) • S.bracket ((W N t y).fst a) ((g M t y).fst i)))) x +
        covD (yAct S) (B t) i (fun y => yInl (WithLp.toLp 2 (Pi.single i
          ((∑ j : Fin 2, S.bracket ((W N t y).fst j) ((g M t y).fst j)) -
            bil S ((W N t y).snd ⊗ₜ[ℝ] (g M t y).snd))))) x +
        covD (yAct S) (B t) i (fun y =>
          yInr ((2 : ℝ) • S.ρStar ((g M t y).fst i) (W N t y).snd)) x := by
    let Q₁ : Bilin := specificOneForm (fun a => (-2 : ℝ) • (specificBracket S a i).flip)
    let Q₂ : Bilin := specificOneForm (fun a => if a = i then
      (∑ j, (specificBracket S j j).flip) - (specificBil S).flip else 0)
    let Q₃ : Bilin := specificPhi S i
    let f (Q : Bilin) (y : Torus2) := Q (g M t y) (W N t y)
    have hd (Q : Bilin) : Differentiable ℝ (f Q ∘ torusProj) :=
      (schauderSliceC1_bilinear Q hg hW t ht).differentiable one_ne_zero
    have hd₁₂ : Differentiable ℝ ((fun y => f Q₁ y + f Q₂ y) ∘ torusProj) :=
      (hd Q₁).add (hd Q₂)
    change covD (yAct S) (B t) i (fun y => (f Q₁ y + f Q₂ y) + f Q₃ y) x = _
    rw [covD_add_of_differentiable _ _ hd₁₂ (hd Q₃),
      covD_add_of_differentiable _ _ (hd Q₁) (hd Q₂)]
    simp only [f, Q₂, totalTrace_apply]
    rfl
  simp_rw [hmerge]
  simp only [totalDerivativePairForcing, Finset.sum_add_distrib]

end Equivariance

end YangMillsGlobal.Proofs
