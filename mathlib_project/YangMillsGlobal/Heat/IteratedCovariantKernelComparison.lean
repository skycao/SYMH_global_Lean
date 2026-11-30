/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.IteratedCovariantKernelGradients

import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Weighted energy comparison for all terminal covariant derivatives -/

public section

namespace YangMillsGlobal

open Set Filter MeasureTheory
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Norm of the order-`i` curvature derivative at a point, multiplied by
the bound for the bilinear curvature action. In dimension two the independent
curvature component is `F₀₁`. -/
@[expose] noncomputable def scalarWordCurvatureRate
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (i : ℕ) (x : Torus2) : ℝ :=
  4 * ‖act.toContinuousBilinearMap‖ *
    Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1) i x)

/-- Spatial supremum of the curvature rate at the given order. -/
@[expose] noncomputable def scalarWordCurvatureSup
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (i : ℕ) (r : ℝ) : ℝ :=
  ⨆ z : Torus2, ‖scalarWordCurvatureRate S act (B r) i z‖

/-- The curvature control for order `k`: the source-relative weighted
`L²` contribution at order zero and the weighted `L¹` contributions at
orders one through `k-1`, including the norm of the curvature action. -/
@[expose] noncomputable def scalarTerminalWordCurvatureControl
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∫ r in s..t, (r - s) * scalarWordCurvatureSup S act B 0 r ^ 2) +
    ∑ i ∈ Finset.Ico 1 k,
      (∫ r in s..t, Real.sqrt (r - s) ^ i * scalarWordCurvatureSup S act B i r)

/-- Sum of the derivative energies up to order `k`, with coefficient
`η ^ j / j!` at order `j`. -/
@[expose] noncomputable def weightedCovariantWordEnergy
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (η : ℝ) (k : ℕ) (x : Torus2) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), η ^ j / (j.factorial : ℝ) * covariantWordEnergy act A u j x

/-- Ordered terminal covariant differentiation as an operator on the
initial fibre. The connection acts on the output of the kernel. -/
@[expose] noncomputable def covariantDerivativeKernelWord
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (K : Torus2 → E →L[ℝ] E) :
    List (Fin 2) → Torus2 → E →L[ℝ] E
  | [] => K
  | i :: w => covDTerminalKernel (kernelConnection act A i) i
      (covariantDerivativeKernelWord act A K w)

namespace Proofs

private noncomputable abbrev comparisonLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

private theorem list_sum_map_le_length_mul {W : Type*} {L : List W} {f : W → ℝ}
    {M : ℝ} (h : ∀ w ∈ L, f w ≤ M) : (L.map f).sum ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hsum := add_le_add (h w List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem w hx)))
    linarith only [hsum]

private theorem length_flatMap_two (L : List (List (Fin 2))) :
    (L.flatMap (fun w => [0 :: w, 1 :: w])).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil, ih]
    omega

private theorem length_covariantDerivativeWords (j : ℕ) :
    (covariantDerivativeWords j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [covariantDerivativeWords, length_flatMap_two, ih, pow_succ, Nat.mul_comm]

/-- The work of the commutator at order `j` is bounded by the sum over
the curvature orders `i < j`. The field orders are `j` and `j-i`. -/
theorem covariantWordForcingWork_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (j : ℕ) (x : Torus2) :
    covariantWordForcingWork S act A u j x ≤
      (4 : ℝ) ^ j * ∑ i ∈ Finset.range j, scalarWordCurvatureRate S act A i x *
        Real.sqrt (covariantWordEnergy act A u j x) *
        Real.sqrt (covariantWordEnergy act A u (j - i) x) := by
  let c (i : ℕ) := scalarWordCurvatureRate S act A i x
  let X (i : ℕ) := Real.sqrt (covariantWordEnergy act A u i x)
  let M := ∑ i ∈ Finset.range j, c i * X j * X (j - i)
  have hc (i : ℕ) : 0 ≤ c i := by
    dsimp only [c, scalarWordCurvatureRate]
    positivity
  have hX (i : ℕ) : 0 ≤ X i := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hc i) (hX j)) (hX _))
  have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      inner ℝ (covariantDerivativeWord act A u w x) (scalarHeatWordForcing S act A u w x) ≤
        (2 : ℝ) ^ j * M := by
    have hj := mem_covariantDerivativeWords_iff.mp hw
    let L := scalarHeatCommutatorTerms w
    let f (D : CovariantHeatContraction) := c D.curvatureWord.length *
      X (j - D.curvatureWord.length)
    have hnorm : ‖scalarHeatWordForcing S act A u w x‖ ≤ (L.map f).sum := by
      simpa only [L, f, c, X, scalarWordCurvatureRate, hj] using
        norm_scalarHeatWordForcing_le S act A u x w
    have hsingle (D : CovariantHeatContraction) (hD : D ∈ L) : X j * f D ≤ M := by
      let i := D.curvatureWord.length
      have hdegree := scalarHeatCommutatorTerms_orders (w := w) hD 0
      have hi : i < j := by dsimp only [i]; omega
      have hle := Finset.single_le_sum
        (f := fun l => c l * X j * X (j - l))
        (fun l _ => mul_nonneg (mul_nonneg (hc l) (hX j)) (hX _)) (Finset.mem_range.mpr hi)
      calc
        X j * f D = c i * X j * X (j - i) := by dsimp only [f, i]; ring
        _ ≤ M := hle
    have hterms : (L.length : ℝ) ≤ 2 ^ j := by
      have hh := length_scalarHeatCommutatorTerms_add_one w
      rw [hj] at hh
      exact_mod_cast (show L.length ≤ 2 ^ j by dsimp only [L]; omega)
    have hu : ‖covariantDerivativeWord act A u w x‖ ≤ X j := by
      rw [← hj]
      exact Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act A u x w)
    calc
      _ ≤ ‖covariantDerivativeWord act A u w x‖ * ‖scalarHeatWordForcing S act A u w x‖ :=
        real_inner_le_norm _ _
      _ ≤ X j * (L.map f).sum := mul_le_mul hu hnorm (norm_nonneg _) (hX _)
      _ = (L.map (fun D => X j * f D)).sum := by
        induction L with
        | nil => simp
        | cons D L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
      _ ≤ (L.length : ℝ) * M := list_sum_map_le_length_mul hsingle
      _ ≤ (2 : ℝ) ^ j * M := mul_le_mul_of_nonneg_right hterms hM
  calc
    _ ≤ ((covariantDerivativeWords j).length : ℝ) * ((2 : ℝ) ^ j * M) :=
      list_sum_map_le_length_mul hword
    _ = (4 : ℝ) ^ j * M := by
      rw [length_covariantDerivativeWords, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
      norm_num

private theorem factorial_weight_nonneg (σ : ℝ) (j : ℕ) :
    0 ≤ (σ ^ 2) ^ j / (j.factorial : ℝ) := by positivity

private theorem factorial_weight_cross_le (k : ℕ) (σ : ℝ)
    {X : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (σ ^ j * X j * (σ ^ (j - i) * X (j - i))) / (j.factorial : ℝ) ≤
      ∑ l ∈ Finset.range (k + 1), (σ ^ 2) ^ l / (l.factorial : ℝ) * X l ^ 2 := by
  let p (l : ℕ) := (σ ^ 2) ^ l / (l.factorial : ℝ) * X l ^ 2
  let P := ∑ l ∈ Finset.range (k + 1), p l
  have hp (l : ℕ) : 0 ≤ p l := mul_nonneg (factorial_weight_nonneg σ l) (sq_nonneg _)
  have hpP {l : ℕ} (hl : l ≤ k) : p l ≤ P :=
    Finset.single_le_sum (fun a _ => hp a) (Finset.mem_range.mpr (by omega))
  have hd (l : ℕ) : 0 < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hf : ((j - i).factorial : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le j i)
  have he (l : ℕ) : (σ ^ l * X l) ^ 2 / (l.factorial : ℝ) = p l := by
    dsimp only [p]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm l 2]
    ring
  have ha := hpP hjk
  have hb := (div_le_div_of_nonneg_left (sq_nonneg (σ ^ (j - i) * X (j - i)))
    (hd (j - i)) hf).trans ((he (j - i)).trans_le (hpP (by omega)))
  rw [← he] at ha
  have hmid := div_le_div_of_nonneg_right
    (show 2 * (σ ^ j * X j * (σ ^ (j - i) * X (j - i))) ≤
      (σ ^ j * X j) ^ 2 + (σ ^ (j - i) * X (j - i)) ^ 2 by
        nlinarith only [sq_nonneg (σ ^ j * X j - σ ^ (j - i) * X (j - i))])
    (hd j).le
  rw [mul_div_assoc, add_div] at hmid
  linarith only [hmid, ha, hb]

private theorem factorial_weight_work_le (k : ℕ) {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    {c X W : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hW : ∀ j ≤ k, W j ≤ B * ∑ i ∈ Finset.range j, c i * X j * X (j - i)) :
    ∑ j ∈ Finset.range (k + 1), (σ ^ 2) ^ j / (j.factorial : ℝ) * W j ≤
      B * (k + 1 : ℝ) * (∑ i ∈ Finset.range k, σ ^ i * c i) *
        ∑ j ∈ Finset.range (k + 1), (σ ^ 2) ^ j / (j.factorial : ℝ) * X j ^ 2 := by
  let p (j : ℕ) := (σ ^ 2) ^ j / (j.factorial : ℝ)
  let P := ∑ j ∈ Finset.range (k + 1), p j * X j ^ 2
  let R := ∑ i ∈ Finset.range k, σ ^ i * c i
  have hp (j : ℕ) : 0 ≤ p j := factorial_weight_nonneg σ j
  have hP : 0 ≤ P := Finset.sum_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))
  have hsingle (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : p j * W j ≤ B * R * P := by
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    calc
      _ ≤ p j * (B * ∑ i ∈ Finset.range j, c i * X j * X (j - i)) :=
        mul_le_mul_of_nonneg_left (hW j hjk) (hp j)
      _ = B * ∑ i ∈ Finset.range j, p j * (c i * X j * X (j - i)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ B * ∑ i ∈ Finset.range j, σ ^ i * c i * P := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => ?_)) hB
        have hij : i ≤ j := (Finset.mem_range.mp hi).le
        have he : (σ ^ 2) ^ j = σ ^ i * σ ^ j * σ ^ (j - i) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          omega
        calc
          _ = σ ^ i * c i *
              ((σ ^ j * X j * (σ ^ (j - i) * X (j - i))) / (j.factorial : ℝ)) := by
            dsimp only [p]
            rw [he]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_weight_cross_le k σ hij hjk)
            (mul_nonneg (pow_nonneg hσ _) (hc i))
      _ ≤ B * R * P := by
        rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
            (fun i _ _ => mul_nonneg (pow_nonneg hσ _) (hc i))) hP) hB
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), B * R * P := Finset.sum_le_sum hsingle
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, R, P, p]; ring

private theorem factorial_weight_full_rate_le (k : ℕ) {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    {c X W : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hW : ∀ j ≤ k, W j ≤ B * ∑ i ∈ Finset.range j, c i * X j * X (j - i)) :
    (∑ j ∈ Finset.range k, (σ ^ 2) ^ j / (j.factorial : ℝ) * X (j + 1) ^ 2) +
        ∑ j ∈ Finset.range (k + 1), (σ ^ 2) ^ j / (j.factorial : ℝ) *
          (2 * W j - 2 * X (j + 1) ^ 2) ≤
      (2 * B * (k + 1 : ℝ) * ∑ i ∈ Finset.range k, σ ^ i * c i) *
        ∑ j ∈ Finset.range (k + 1), (σ ^ 2) ^ j / (j.factorial : ℝ) * X j ^ 2 := by
  let p (j : ℕ) := (σ ^ 2) ^ j / (j.factorial : ℝ)
  have hpos (j : ℕ) : 0 ≤ p j * X (j + 1) ^ 2 :=
    mul_nonneg (factorial_weight_nonneg σ _) (sq_nonneg _)
  have hle : ∑ j ∈ Finset.range k, p j * X (j + 1) ^ 2 ≤
      ∑ j ∈ Finset.range (k + 1), p j * X (j + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k)) (fun j _ _ => hpos j)
  have hn : 0 ≤ ∑ j ∈ Finset.range (k + 1), p j * X (j + 1) ^ 2 :=
    Finset.sum_nonneg (fun j _ => hpos j)
  have hwork := factorial_weight_work_le k hσ hB hc hW
  change _ + (∑ j ∈ _, p j * (2 * W j - 2 * X (j + 1) ^ 2)) ≤ _
  simp only [mul_sub, show ∀ (a b : ℝ), a * (2 * b) = 2 * (a * b) from fun a b => by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [p] at hle hn ⊢
  linarith only [hle, hn, hwork]

private theorem contDiffOn_covariantWordEnergy
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift u) (Icc a b ×ˢ univ)) (j : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (comparisonLift (fun t => covariantWordEnergy act (B t) (u t) j)) (Icc a b ×ˢ univ) := by
  unfold covariantWordEnergy
  generalize covariantDerivativeWords j = L
  induction L with
  | nil => exact contDiffOn_const
  | cons w L ih =>
    exact ((contDiffOn_covariantDerivativeWord act hab hB hu w).norm_sq (𝕜 := ℝ)).add ih

private theorem contDiffOn_weightedCovariantWordEnergy
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift u) (Icc a b ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (comparisonLift (fun r => weightedCovariantWordEnergy act (B r) (u r) (r - a) k))
      (Icc a b ×ˢ univ) := by
  apply ContDiffOn.sum
  intro j _
  exact ((((contDiff_fst.sub contDiff_const).pow j).div_const
    (j.factorial : ℝ)).contDiffOn.mul (contDiffOn_covariantWordEnergy act hab hB hu j))

private theorem contDiff_torusPartial_comparison_one {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))

private theorem flatLap_comparison_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (x : Torus2) :
    flatLap (fun z => f z + g z) x = flatLap f x + flatLap g x := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  change torusPartial j (torusPartial j (f + g)) x = _
  rw [funext h]
  exact torusPartial_add_lift ((contDiff_torusPartial_comparison_one hf j).differentiable (by simp))
    ((contDiff_torusPartial_comparison_one hg j).differentiable (by simp)) j x

private theorem flatLap_comparison_mul (c : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    flatLap (fun y => c * f y) x = c * flatLap f x := by
  have h (j : Fin 2) (g : Torus2 → ℝ) :
      torusPartial j (fun y => c * g y) = fun y => c * torusPartial j g y := by
    funext y
    exact deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j f, h j (torusPartial j f)])

private theorem flatLap_finite_weighted_sum (L : Finset ℕ) (c : ℕ → ℝ)
    (f : ℕ → Torus2 → ℝ) (hf : ∀ j, ContDiff ℝ 2 (f j ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => ∑ j ∈ L, c j * f j y) x = ∑ j ∈ L, c j * flatLap (f j) x := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [flatLap, torusPartial]
  | insert j L hj ih =>
    simp only [Finset.sum_insert hj]
    have h₀ : ContDiff ℝ 2 ((fun z => c j * f j z) ∘ torusProj) :=
      contDiff_const.mul (hf j)
    have h₁ : ContDiff ℝ 2 ((fun y => ∑ l ∈ L, c l * f l y) ∘ torusProj) :=
      ContDiff.sum (fun l _ => contDiff_const.mul (hf l))
    rw [flatLap_comparison_add h₀ h₁, flatLap_comparison_mul, ih]

private theorem factorial_weight_derivative_sum (k : ℕ) (e : ℕ → ℝ) (η : ℝ) :
    (∑ j ∈ Finset.range (k + 1),
      (j : ℝ) * η ^ (j - 1) / (j.factorial : ℝ) * e j) =
        ∑ j ∈ Finset.range k, η ^ j / (j.factorial : ℝ) * e (j + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have h : (j + 1 : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [h]

private theorem hasDerivAt_weightedCovariantWordEnergy
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    let E₀ := fun j => covariantWordEnergy act (B r) (u r) j x
    let W := fun j => covariantWordForcingWork S act (B r) (u r) j x
    let P := fun t => weightedCovariantWordEnergy act (B t) (u t) (t - a) k
    HasDerivAt (fun t => P t x)
      (flatLap (P r) x + (∑ j ∈ Finset.range k, (r - a) ^ j / (j.factorial : ℝ) * E₀ (j + 1)) +
        ∑ j ∈ Finset.range (k + 1), (r - a) ^ j / (j.factorial : ℝ) *
          (2 * W j - 2 * E₀ (j + 1))) r := by
  intro E₀ W P
  let η := r - a
  let w (j : ℕ) := η ^ j / (j.factorial : ℝ)
  let dw (j : ℕ) := (j : ℝ) * η ^ (j - 1) / (j.factorial : ℝ)
  let U (j : ℕ) (t : ℝ) := covariantWordEnergy act (B t) (u t) j
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hU (j : ℕ) : ContDiff ℝ 2 (U j r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := U j) (contDiffOn_covariantWordEnergy act hab hB' hu.1 j)
      (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hd (j : ℕ) : HasDerivAt (fun t => ((t - a) ^ j / (j.factorial : ℝ)) * U j t x)
      (dw j * E₀ j + w j * (flatLap (U j r) x + (2 * W j - 2 * E₀ (j + 1)))) r := by
    have hw : HasDerivAt (fun t => (t - a) ^ j / (j.factorial : ℝ)) (dw j) r := by
      simpa only [dw, η, mul_one, id_eq, Pi.pow_apply] using
        (((hasDerivAt_id r).sub_const a).pow j).div_const (j.factorial : ℝ)
    have h := hasDerivAt_covariantWordEnergy_of_isYMFlowOn S act hact hskew ha hab hb hB hu j hr x
    exact (hw.mul h).congr_deriv (by dsimp only [w, η, U, E₀, W]; ring)
  have hsum := HasDerivAt.sum (u := Finset.range (k + 1)) (fun j _ => hd j)
  have hFn : (∑ j ∈ Finset.range (k + 1), fun t => (t - a) ^ j / (j.factorial : ℝ) * U j t x) =
      (fun t => P t x) := by
    funext t
    simp only [P, U, weightedCovariantWordEnergy, Finset.sum_apply]
  rw [hFn] at hsum
  apply hsum.congr_deriv
  have hLap : flatLap (P r) x = ∑ j ∈ Finset.range (k + 1), w j * flatLap (U j r) x :=
    flatLap_finite_weighted_sum _ w (fun j => U j r) hU x
  simp only [mul_add, Finset.sum_add_distrib, hLap]
  rw [show (∑ j ∈ Finset.range (k + 1), dw j * E₀ j) =
    ∑ j ∈ Finset.range k, w j * E₀ (j + 1) from factorial_weight_derivative_sum k E₀ η]
  dsimp only [w, η]
  ring

private theorem scalarWordCurvatureSup_spec
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t : ℝ} (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc s t ×ˢ univ)) (i : ℕ) :
    ContinuousOn (scalarWordCurvatureSup S act B i) (Icc s t) ∧
      ∀ r ∈ Icc s t, ∀ z, scalarWordCurvatureRate S act (B r) i z ≤
        scalarWordCurvatureSup S act B i r := by
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift F) (Icc s t ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hst (m := (⊤ : ℕ∞)) (by simpa using hB) 0 1
  have hEnergy := contDiffOn_covariantWordEnergy S.bracket hst hB hF i
  have hrate : ContinuousOn (comparisonLift (fun r => scalarWordCurvatureRate S act (B r) i))
      (Icc s t ×ˢ univ) :=
    continuousOn_const.mul hEnergy.continuousOn.sqrt
  let C : C(Icc s t × Torus2, ℝ) :=
    ⟨_, continuous_torusLift_slab (f := fun r => scalarWordCurvatureRate S act (B r) i) hrate⟩
  have hnorm (r : Icc s t) : ‖C.curry r‖ = scalarWordCurvatureSup S act B i r :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc s t => scalarWordCurvatureSup S act B i r)
    rw [show (fun r : Icc s t => scalarWordCurvatureSup S act B i r) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hnorm r).symm)]
    exact C.curry.continuous.norm
  · rw [← hnorm ⟨r, hr⟩]
    exact (Real.le_norm_self _).trans (ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) z)

private theorem scalarWordCurvatureRate_nonneg
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (i : ℕ) (z : Torus2) :
    0 ≤ scalarWordCurvatureRate S act A i z := by
  unfold scalarWordCurvatureRate
  positivity

private theorem integral_mono_word_subinterval {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b)
    (hbt : b ≤ t) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t))
    (hn : ∀ r ∈ Icc s t, 0 ≤ f r) : (∫ r in a..b, f r) ≤ ∫ r in s..t, f r := by
  refine intervalIntegral.integral_mono_interval hsa hab hbt ?_
    (hf.intervalIntegrable_of_Icc (hsa.trans (hab.trans hbt)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hn r (Ioc_subset_Icc_self hr)

private theorem terminal_word_window {c : ℕ → ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hc : ∀ i, ContinuousOn (c i) (Icc s t)) (hn : ∀ i r, r ∈ Icc s t → 0 ≤ c i r)
    (k : ℕ) :
    let N := Real.sqrt (∫ r in s..t, (r - s) * (c 0 r) ^ 2) +
      ∑ i ∈ Finset.Ico 1 k, (∫ r in s..t, Real.sqrt (r - s) ^ i * c i r)
    0 ≤ N ∧ ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧ t - a = (t - s) / (2 * (1 + N) ^ 2) ∧
      (∫ r in a..t, ∑ i ∈ Finset.range k, Real.sqrt (r - a) ^ i * c i r) ≤ k := by
  intro N
  let d := t - s
  let M₀ := ∫ r in s..t, (r - s) * (c 0 r) ^ 2
  let M (i : ℕ) := ∫ r in s..t, Real.sqrt (r - s) ^ i * c i r
  let ρ := (1 + N)⁻¹
  let δ := d / 2 * ρ ^ 2
  let a := t - δ
  have hd : 0 < d := sub_pos.mpr hst
  have hM (i : ℕ) : 0 ≤ M i := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hn i r hr))
  have hM₀ : 0 ≤ M₀ := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
  have hN : 0 ≤ N := add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => hM i)
  have hden : 0 < 1 + N := by positivity
  have hρ : 0 < ρ := inv_pos.mpr hden
  have hρ₁ : ρ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hN])
  have hρN : ρ * N ≤ 1 := by
    dsimp only [ρ]
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hden).mpr (by linarith)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδd : δ ≤ d / 2 := by
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le hρ₁)
  have ha : (s + t) / 2 ≤ a := by dsimp only [a, d] at *; linarith only [hδd]
  have hat : a < t := sub_lt_self _ hδ
  have hsa : s ≤ a := by linarith only [ha, hst]
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hlen : t - a = δ := by dsimp only [a]; ring
  refine ⟨hN, a, ha, hat, ?_, ?_⟩
  · rw [hlen]
    dsimp only [δ, d, ρ]
    field_simp
  have hInt (i : ℕ) : IntervalIntegrable (fun r => Real.sqrt (r - a) ^ i * c i r) volume a t :=
    ((((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).pow i).continuousOn).mul
      ((hc i).mono hsub)).intervalIntegrable_of_Icc hat.le
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt i)]
  suffices hterm : ∀ i ∈ Finset.range k, (∫ r in a..t, Real.sqrt (r - a) ^ i * c i r) ≤ 1 by
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  intro i hi
  by_cases hi₀ : i = 0
  · subst i
    simp only [pow_zero, one_mul]
    let Q := ∫ r in a..t, (c 0 r) ^ 2
    have hQ : IntervalIntegrable (fun r => (c 0 r) ^ 2) volume a t :=
      (((hc 0).mono hsub).pow 2).intervalIntegrable_of_Icc hat.le
    have hF : ContinuousOn (fun r => (r - s) * (c 0 r) ^ 2) (Icc s t) :=
      (continuousOn_id.sub continuousOn_const).mul ((hc 0).pow 2)
    have hQM : (d / 2) * Q ≤ M₀ := calc
      _ = ∫ r in a..t, (d / 2) * (c 0 r) ^ 2 := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ r in a..t, (r - s) * (c 0 r) ^ 2 :=
        intervalIntegral.integral_mono_on hat.le (hQ.const_mul _)
          ((hF.mono hsub).intervalIntegrable_of_Icc hat.le) (fun r hr =>
            mul_le_mul_of_nonneg_right (by dsimp only [d]; linarith only [ha, hr.1]) (sq_nonneg _))
      _ ≤ M₀ := integral_mono_word_subinterval hsa hat.le le_rfl hF (fun r hr =>
        mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
    have hM₀N : Real.sqrt M₀ ≤ N :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hM j))
    have hρM : ρ * Real.sqrt M₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hM₀N hρ.le).trans hρN
    have hρM₂ := pow_le_pow_left₀ (mul_nonneg hρ.le (Real.sqrt_nonneg _)) hρM 2
    rw [mul_pow, Real.sq_sqrt hM₀, one_pow] at hρM₂
    have hδQ : δ * Q ≤ 1 := calc
      _ = ρ ^ 2 * ((d / 2) * Q) := by dsimp only [δ]; ring
      _ ≤ ρ ^ 2 * M₀ := mul_le_mul_of_nonneg_left hQM (sq_nonneg _)
      _ ≤ 1 := hρM₂
    have hYoung (v : ℝ) : v ≤ 1 / (2 * δ) + (δ / 2) * v ^ 2 := by
      have heq : 1 / (2 * δ) + (δ / 2) * v ^ 2 - v = (δ * v - 1) ^ 2 / (2 * δ) := by
        field_simp [ne_of_gt hδ]; ring
      exact sub_nonneg.mp (heq.symm ▸ div_nonneg (sq_nonneg _) (by positivity))
    calc
      _ ≤ ∫ r in a..t, 1 / (2 * δ) + (δ / 2) * (c 0 r) ^ 2 :=
        intervalIntegral.integral_mono_on hat.le
          (((hc 0).mono hsub).intervalIntegrable_of_Icc hat.le)
          (intervalIntegrable_const.add (hQ.const_mul _)) (fun r _ => hYoung (c 0 r))
      _ = 1 / 2 + (δ / 2) * Q := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hQ.const_mul _),
          intervalIntegral.integral_const, smul_eq_mul, hlen, intervalIntegral.integral_const_mul]
        change δ * (1 / (2 * δ)) + (δ / 2) * Q = _
        field_simp
      _ ≤ 1 := by nlinarith only [hδQ]
  · have hMi : M i ≤ N :=
      (Finset.single_le_sum (fun j _ => hM j)
        (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hi₀, Finset.mem_range.mp hi⟩)).trans
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    have hF : ContinuousOn (fun r => Real.sqrt (r - s) ^ i * c i r) (Icc s t) :=
      (((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).pow i).continuousOn).mul
        (hc i)
    have hScale (r : ℝ) (hr : r ∈ Icc a t) : Real.sqrt (r - a) ≤ ρ * Real.sqrt (r - s) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hρ.le (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.1),
        Real.sq_sqrt (sub_nonneg.mpr (hsa.trans hr.1))]
      calc
        _ ≤ δ := by dsimp only [a] at hr ⊢; linarith only [hr.2]
        _ = ρ ^ 2 * (d / 2) := by dsimp only [δ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by dsimp only [d]; linarith only [ha, hr.1]) (sq_nonneg _)
    calc
      _ ≤ ∫ r in a..t, ρ * (Real.sqrt (r - s) ^ i * c i r) := by
        apply intervalIntegral.integral_mono_on hat.le (hInt i)
          (((hF.mono hsub).const_mul ρ).intervalIntegrable_of_Icc hat.le)
        intro r hr
        have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hScale r hr) i
        rw [mul_pow] at hpow
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpow.trans
          (mul_le_mul_of_nonneg_right (pow_le_of_le_one hρ.le hρ₁ hi₀)
            (pow_nonneg (Real.sqrt_nonneg _) _))) (hn i r (hsub hr))
      _ = ρ * (∫ r in a..t, Real.sqrt (r - s) ^ i * c i r) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ ρ * M i := mul_le_mul_of_nonneg_left
        (integral_mono_word_subinterval hsa hat.le le_rfl hF (fun r hr =>
          mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (hn i r hr))) hρ.le
      _ ≤ ρ * N := mul_le_mul_of_nonneg_left hMi hρ.le
      _ ≤ 1 := hρN

private theorem hasDerivAt_flatHeat_scalar_eq_lap {d : ℝ} (hd : 0 < d)
    (f : C(Torus2, ℝ)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal r) f x)
      (flatLap (flatHeatEvolution (Real.toNNReal d) f) x) d := by
  let δ := Real.toNNReal d
  have hδ : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hδ' : (0 : ℝ) < δ := by rwa [hδ]
  have h₁ (j : Fin 2) (g : C(Torus2, ℝ)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
      torusPartial j (flatHeatEvolution δ g) =
        flatHeatEvolution δ ⟨torusPartial j g, continuous_torusPartial hg j⟩ := by
    funext y
    rw [flatHeatEvolution_torusPartial_eq j hδ' g hg,
      flatHeatEvolutionPartial_eq_torusPartial j hδ' g y]
  let g (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j f, continuous_torusPartial (hf.of_le one_le_two) j⟩
  let h (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j (torusPartial j f), continuous_torusPartial
      (contDiff_torusPartial_comparison_one hf j) j⟩
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatEvolution δ f)) x =
      flatHeatEvolution δ (h j) x := by
    rw [h₁ j f (hf.of_le one_le_two)]
    exact congrFun (h₁ j (g j) (contDiff_torusPartial_comparison_one hf j)) x
  apply (hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hd f x hf).congr_deriv
  change _ = flatLap (flatHeatEvolution δ f) x
  simp only [flatLap, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h₂ j, flatHeatEvolution_apply_pos_kernel_sub hδ', hδ]
    rfl
  · intro j _
    have hk : Continuous (fun z => torusHeatKernel d (x - z)) :=
      (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
    exact (hk.smul (h j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem scalar_flat_max_comparison {a b : ℝ} (hab : a < b)
    {P DP : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (comparisonLift P) (Icc a b ×ˢ univ))
    (hder : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun t => P t y) (DP r y) r)
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hsub : ∀ r ∈ Ioo a b, ∀ y, DP r y - flatLap (P r) y ≤ α r * P r y)
    (x : Torus2) :
    P b x ≤ Real.exp (∫ r in a..b, α r) *
      (∫ y, torusHeatKernel (b - a) (x - y) * P a y) := by
  let d := b - a
  have hd : 0 < d := sub_pos.mpr hab
  let B : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hab.le B
  have hβ : Continuous β := B.continuous.Icc_extend'
  have hval {t : ℝ} (ht : t ∈ Icc a b) : β t = α t := by
    rw [show β = IccExtend hab.le B from rfl, IccExtend_of_mem _ _ ht]
    rfl
  let γ (r : ℝ) := β (a + r)
  have hγ : Continuous γ := hβ.comp (continuous_const.add continuous_id)
  let μ (r : ℝ) := Real.exp (-(∫ t in 0..r, γ t))
  have hμ : Continuous μ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := volume) (fun u v => hγ.intervalIntegrable u v) 0).neg
  have hμd (r : ℝ) : HasDerivAt μ (-γ r * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 r)
      hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  have hBase := contDiff_torusLift_slice (f := P) hP (left_mem_Icc.mpr hab.le)
  let f : C(Torus2, ℝ) := ⟨P a, continuous_of_continuous_comp_torusProj hBase.continuous⟩
  let H (r : ℝ) (y : Torus2) := flatHeatEvolution (Real.toNNReal r) f y
  let Q (r : ℝ) (y : Torus2) := μ r * P (a + r) y - H r y
  let Q' (r : ℝ) (y : Torus2) :=
    μ r * (DP (a + r) y - γ r * P (a + r) y) - flatLap (H r) y
  have hH : Continuous (comparisonLift H) :=
    continuous_eval.comp ((continuous_flatHeatEvolution f).comp
      (continuous_real_toNNReal.comp continuous_fst) |>.prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd))
  have hm (r : ℝ) (hr : r ∈ Icc 0 d) : a + r ∈ Icc a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hi (r : ℝ) (hr : r ∈ Ioo 0 d) : a + r ∈ Ioo a b := by
    constructor <;> dsimp [d] at hr <;> linarith [hr.1, hr.2]
  have hP' : ContinuousOn (comparisonLift (fun r => P (a + r))) (Icc 0 d ×ˢ univ) :=
    hP.continuousOn.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hm p.1 hp.1, hp.2⟩)
  have hQ : ContinuousOn (comparisonLift Q) (Icc 0 d ×ˢ univ) :=
    (((hμ.comp continuous_fst).continuousOn).mul hP').sub hH.continuousOn
  have hHs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (H r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := H) (contDiffOn_flatHeatEvolution_positive f) hr.1).of_le
      (by simp)
  have hPs (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (P (a + r) ∘ torusProj) :=
    contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self (hi r hr))
  have hQsp (r : ℝ) (hr : r ∈ Ioo 0 d) : ContDiff ℝ 2 (Q r ∘ torusProj) :=
    (contDiff_const.mul (hPs r hr)).sub (hHs r hr)
  have hQder (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      HasDerivAt (fun v => Q v y) (Q' r y) r := by
    have h := (hder (a + r) (hi r hr) y).comp r ((hasDerivAt_id r).const_add a)
    have h' := ((hμd r).mul h).sub (hasDerivAt_flatHeat_scalar_eq_lap hr.1 f hBase y)
    simp only [Function.comp_def, mul_one] at h'
    change HasDerivAt (fun v => Q v y)
      (-γ r * μ r * P (a + r) y + μ r * DP (a + r) y - flatLap (H r) y) r at h'
    exact h'.congr_deriv (by dsimp only [Q']; ring)
  have hineq (r : ℝ) (hr : r ∈ Ioo 0 d) (y : Torus2) :
      Q' r y - flatLap (Q r) y ≤ 0 * Q r y + 0 := by
    have hLap : flatLap (Q r) y = μ r * flatLap (P (a + r)) y - flatLap (H r) y := by
      have hPm : ContDiff ℝ 2 ((fun z => μ r * P (a + r) z) ∘ torusProj) :=
        contDiff_const.mul (hPs r hr)
      have hHm : ContDiff ℝ 2 ((fun z => -H r z) ∘ torusProj) := (hHs r hr).neg
      dsimp only [Q]
      simp only [sub_eq_add_neg]
      rw [flatLap_comparison_add hPm hHm,
        flatLap_comparison_mul, show (fun z => -H r z) = (fun z => (-1 : ℝ) * H r z) from
          funext (fun z => by simp), flatLap_comparison_mul]
      ring
    have hsmall := hsub (a + r) (hi r hr) y
    have hres : DP (a + r) y - γ r * P (a + r) y - flatLap (P (a + r)) y ≤ 0 := by
      dsimp only [γ]
      rw [hval (hm r (Ioo_subset_Icc_self hr))]
      linarith only [hsmall]
    rw [hLap]
    dsimp only [Q']
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ r from Real.exp_nonneg _) hres
    nlinarith only [hh]
  have h0 (y : Torus2) : Q 0 y ≤ 0 := by
    simp [Q, H, μ, f]
  have h := heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) (b := d)
    le_rfl le_rfl hQ hQsp hQder hineq h0
  have hlim : ContinuousWithinAt (fun r => Q r x) (Ico 0 d) d := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hcv : ContinuousOn (fun r => Q r (torusProj ξ)) (Icc 0 d) :=
      hQ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    exact (hcv.continuousWithinAt (right_mem_Icc.mpr hd.le)).mono Ico_subset_Icc_self
  have hdmem : d ∈ closure (Ico 0 d) := by
    rw [closure_Ico hd.ne]
    exact ⟨hd.le, le_rfl⟩
  let hn : NeBot (𝓝[Ico 0 d] d) := mem_closure_iff_nhdsWithin_neBot.mp hdmem
  have hmem : ∀ᶠ r in 𝓝[Ico 0 d] d, r ∈ Ico 0 d := self_mem_nhdsWithin
  have hEnd : Q d x ≤ 0 := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (hmem.mono fun r hr => by simpa only [zero_mul, mul_zero, add_zero] using h r hr x)
  have hend : a + d = b := by dsimp only [d]; ring
  have hInt : (∫ t in 0..d, γ t) = ∫ t in a..b, α t := by
    change (∫ t in 0..d, β (a + t)) = _
    rw [intervalIntegral.integral_comp_add_left, add_zero, hend]
    apply intervalIntegral.integral_congr
    intro t ht
    exact hval (by rwa [uIcc_of_le hab.le] at ht)
  have hmul : μ d * P b x ≤ H d x := by
    dsimp only [Q] at hEnd
    rw [hend] at hEnd
    exact sub_nonpos.mp hEnd
  change Real.exp (-(∫ t in 0..d, γ t)) * P b x ≤ H d x at hmul
  rw [hInt] at hmul
  change _ ≤ flatHeatEvolution (Real.toNNReal d) f x at hmul
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hd.le]),
    Real.coe_toNNReal _ hd.le] at hmul
  simp only [f, ContinuousMap.coe_mk, smul_eq_mul] at hmul
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (∫ r in a..b, α r))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem weightedCovariantWordEnergy_zero
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E)
    (k : ℕ) (x : Torus2) :
    weightedCovariantWordEnergy act A u 0 k x = ‖u x‖ ^ 2 := by
  unfold weightedCovariantWordEnergy
  rw [Finset.sum_eq_single 0]
  · simp [covariantWordEnergy, covariantDerivativeWords, covariantDerivativeWord]
  · intro j _ hj
    rw [zero_pow hj, zero_div, zero_mul]
  · simp

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem weightedCovariantWordEnergy_top_le
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E)
    {η : ℝ} (hη : 0 ≤ η) (k : ℕ) (x : Torus2) :
    η ^ k / (k.factorial : ℝ) * covariantWordEnergy act A u k x ≤
      weightedCovariantWordEnergy act A u η k x :=
  Finset.single_le_sum
    (f := fun j => η ^ j / (j.factorial : ℝ) * covariantWordEnergy act A u j x)
    (fun j _ => mul_nonneg (div_nonneg (pow_nonneg hη _) (by positivity))
      (covariantWordEnergy_nonneg act A u j x)) (Finset.mem_range.mpr (Nat.lt_succ_self _))

/-- Comparison of all time-weighted derivative energies with the flat
evolution of the squared initial norm on a smooth positive slab. -/
theorem weightedCovariantWordEnergy_le_flatHeat
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    (k : ℕ) (x : Torus2) :
    weightedCovariantWordEnergy act (B b) (u b) (b - a) k x ≤
      Real.exp (2 * (4 : ℝ) ^ k * (k + 1 : ℝ) *
        (∫ r in a..b, ∑ i ∈ Finset.range k,
          Real.sqrt (r - a) ^ i * scalarWordCurvatureSup S act B i r)) *
      (∫ y, torusHeatKernel (b - a) (x - y) * ‖u a y‖ ^ 2) := by
  let P (r : ℝ) := weightedCovariantWordEnergy act (B r) (u r) (r - a) k
  let E₀ (r : ℝ) (j : ℕ) := covariantWordEnergy act (B r) (u r) j
  let W (r : ℝ) (j : ℕ) := covariantWordForcingWork S act (B r) (u r) j
  let w (r : ℝ) (j : ℕ) := (r - a) ^ j / (j.factorial : ℝ)
  let DP (r : ℝ) (z : Torus2) := flatLap (P r) z +
    (∑ j ∈ Finset.range k, w r j * E₀ r (j + 1) z) +
    ∑ j ∈ Finset.range (k + 1), w r j * (2 * W r j z - 2 * E₀ r (j + 1) z)
  let c (j : ℕ) := scalarWordCurvatureSup S act B j
  let α (r : ℝ) := 2 * (4 : ℝ) ^ k * (k + 1 : ℝ) *
    ∑ j ∈ Finset.range k, Real.sqrt (r - a) ^ j * c j r
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hP : ContDiffOn ℝ 2 (comparisonLift P) (Icc a b ×ˢ univ) :=
    (contDiffOn_weightedCovariantWordEnergy act hab hBs hu.1 k).of_le (by simp)
  have hcSpec (j : ℕ) := scalarWordCurvatureSup_spec S act hab hBs j
  have hRate : ContinuousOn (fun r => ∑ j ∈ Finset.range k, Real.sqrt (r - a) ^ j * c j r)
      (Icc a b) := by
    classical
    generalize Finset.range k = L
    induction L using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc a b))
    | insert j L hj ih =>
      simp only [Finset.sum_insert hj]
      have hw : ContinuousOn (fun r : ℝ => Real.sqrt (r - a) ^ j) (Icc a b) :=
        ((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).pow j).continuousOn
      exact (hw.mul (hcSpec j).1).add ih
  have hα : ContinuousOn α (Icc a b) := hRate.const_mul _
  have hdp (r : ℝ) (hr : r ∈ Ioo a b) (z : Torus2) :
      HasDerivAt (fun t => P t z) (DP r z) r :=
    hasDerivAt_weightedCovariantWordEnergy S act hact hskew ha hab hb hB hu k hr z
  have hsub (r : ℝ) (hr : r ∈ Ioo a b) (z : Torus2) :
      DP r z - flatLap (P r) z ≤ α r * P r z := by
    let X (j : ℕ) := Real.sqrt (E₀ r j z)
    have hSq (j : ℕ) : X j ^ 2 = E₀ r j z :=
      Real.sq_sqrt (covariantWordEnergy_nonneg act (B r) (u r) j z)
    have hη : 0 ≤ r - a := sub_nonneg.mpr hr.1.le
    have hcu (j : ℕ) : scalarWordCurvatureRate S act (B r) j z ≤ c j r :=
      (hcSpec j).2 r (Ioo_subset_Icc_self hr) z
    have hcn (j : ℕ) : 0 ≤ c j r :=
      (scalarWordCurvatureRate_nonneg S act (B r) j z).trans (hcu j)
    have hW (j : ℕ) (hj : j ≤ k) :
        W r j z ≤ (4 : ℝ) ^ k * ∑ i ∈ Finset.range j, c i r * X j * X (j - i) := by
      apply (covariantWordForcingWork_le S act (B r) (u r) j z).trans
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) (Finset.sum_le_sum fun i _ => ?_)
        (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (scalarWordCurvatureRate_nonneg S act (B r) i z)
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hcu i) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have h := factorial_weight_full_rate_le k (σ := Real.sqrt (r - a))
      (Real.sqrt_nonneg _) (show 0 ≤ (4 : ℝ) ^ k by positivity) hcn hW
    simp only [Real.sq_sqrt hη, hSq] at h
    change (flatLap (P r) z + _ + _) - flatLap (P r) z ≤ _
    rw [add_assoc, add_sub_cancel_left]
    exact h
  have h := scalar_flat_max_comparison hab hP hdp hα hsub x
  have h0 (z : Torus2) : P a z = ‖u a z‖ ^ 2 := by
    dsimp only [P]
    rw [sub_self, weightedCovariantWordEnergy_zero]
  simpa only [α, intervalIntegral.integral_const_mul, h0, P] using h

/-- A terminal window on which the integrated curvature rates of every
order below `k` have sum at most `k`. -/
theorem exists_terminal_window_scalarWordCurvatureRate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (k : ℕ) :
    let N := scalarTerminalWordCurvatureControl S act B s t k
    0 ≤ N ∧ ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧ a ∈ Ioc s t ∧
      t - a = (t - s) / (2 * (1 + N) ^ 2) ∧
      (∫ r in a..t, ∑ i ∈ Finset.range k,
        Real.sqrt (r - a) ^ i * scalarWordCurvatureSup S act B i r) ≤ k := by
  intro N
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc s t ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  have hc (i : ℕ) := scalarWordCurvatureSup_spec S act hst hBs i
  have hn (i : ℕ) (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ scalarWordCurvatureSup S act B i r :=
    (scalarWordCurvatureRate_nonneg S act (B r) i (0 : Torus2)).trans ((hc i).2 r hr 0)
  obtain ⟨hN, a, hsa, hat, hlen, hI⟩ :=
    terminal_word_window hst (fun i => (hc i).1) hn k
  exact ⟨hN, a, hsa, hat, ⟨by linarith, hat.le⟩, hlen, hI⟩

private theorem flat_comparison_column_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

/-- Squared all-order kernel estimate with the exact flat heat profile of
the full lag. The curvature control uses indices strictly below `k`. -/
theorem exists_covariantWordEnergy_isCovHeatKernel_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v : E),
      covariantWordEnergy act (B t) (fun z => p s y t z v) k x ≤
        C * (1 + scalarTerminalWordCurvatureControl S act B s t k) ^ (2 * k) * ‖v‖ ^ 2 *
          torusHeatKernel (t - s) (x - y) / (t - s) ^ (k + 1) := by
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let R : ℝ := 2 * (4 : ℝ) ^ k * (k + 1 : ℝ) * k
  let C : ℝ := (2 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * D * Real.exp R
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x v
  let d := t - s
  let N := scalarTerminalWordCurvatureControl S act B s t k
  let A := 1 + N
  let u (r : ℝ) (z : Torus2) := p s y r z v
  let J := covariantWordEnergy act (B t) (u t) k x
  let K := torusHeatKernel d (x - y)
  obtain ⟨hN, a, hmid, hat, hsa, hLen, hSmall⟩ :=
    exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k
  let e := a - s
  let δ := t - a
  have hd : 0 < d := sub_pos.mpr hst
  have he : 0 < e := sub_pos.mpr hsa.1
  have hδ : 0 < δ := sub_pos.mpr hat
  have hA : 0 < A := by dsimp only [A, N]; positivity
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (comparisonLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa.1).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa.1 hat ht hBa hp y v
  let L := 2 * (4 : ℝ) ^ k * (k + 1 : ℝ) *
    ∫ r in a..t, ∑ i ∈ Finset.range k, Real.sqrt (r - a) ^ i * scalarWordCurvatureSup S act B i r
  have hLR : L ≤ R := mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hLoc : δ ^ k / (k.factorial : ℝ) * J ≤ Real.exp L *
      (∫ z, torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2) :=
    (weightedCovariantWordEnergy_top_le act (B t) (u t) hδ.le k x).trans
      (weightedCovariantWordEnergy_le_flatHeat S act hact hskew (hs.trans hsa.1) hat ht hB hu k x)
  let C' := (2 * D / d) * ‖v‖ ^ 2
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hEhalf : d / 2 ≤ e := by dsimp only [d, e]; linarith only [hmid]
  have he₁ : e ≤ 1 := by dsimp only [e]; linarith only [hat, hone]
  have hPoint (z : Torus2) : ‖u a z‖ ^ 2 ≤ C' * torusHeatKernel e (z - y) := by
    let q := torusHeatKernel e (z - y)
    have hq : 0 ≤ q := (torusHeatKernel_pos he _).le
    have hdom : ‖p s y a z‖ ≤ q :=
      norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hskew hp hs hsa.1 (hat.le.trans ht)
        (fun r hr => (contDiff_torusLift_slice (f := B) hB.1
          ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩).of_le (by simp)) y z
    have hnorm : ‖u a z‖ ≤ q * ‖v‖ :=
      ((p s y a z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hdom (norm_nonneg _))
    have hqmax : q ≤ 2 * D / d := calc
      _ ≤ D * Real.exp (-‖z - y‖ ^ 2 / (8 * e)) / e := hFlat he he₁ _
      _ ≤ D / e := by
        have hx : Real.exp (-‖z - y‖ ^ 2 / (8 * e)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hD.le hx) he.le)
      _ ≤ D / (d / 2) := div_le_div_of_nonneg_left hD.le (by positivity) hEhalf
      _ = _ := by field_simp [ne_of_gt hd]
    calc
      _ ≤ (q * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (q * ‖v‖ ^ 2) * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqmax (sq_nonneg ‖v‖)) hq
  have huC : Continuous (u a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hat.le)).continuous
  have hKδ : Continuous (fun z : Torus2 => torusHeatKernel δ (x - z)) :=
    (continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)
  have hKe : Continuous (fun z : Torus2 => torusHeatKernel e (z - y)) :=
    (continuous_torusHeatKernel he).comp (continuous_id.sub continuous_const)
  have hI : (∫ z, torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2) ≤ C' * K := calc
    _ ≤ ∫ z, C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y)) := by
      refine integral_mono
        ((hKδ.mul (huC.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hKδ.mul hKe).const_mul C').integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      change torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2 ≤
        C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y))
      rw [mul_left_comm C']
      exact mul_le_mul_of_nonneg_left (hPoint z) (torusHeatKernel_pos hδ _).le
    _ = _ := by
      rw [integral_const_mul, flat_comparison_column_convolution he hδ x y,
        show e + δ = d by dsimp only [e, δ, d]; ring]
  have hBound : δ ^ k / (k.factorial : ℝ) * J ≤ Real.exp R * (C' * K) :=
    (hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLR)
        (mul_nonneg hC' (torusHeatKernel_pos hd _).le))
  have hFac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hWpos : 0 < δ ^ k / (k.factorial : ℝ) := by positivity
  change J ≤ C * A ^ (2 * k) * ‖v‖ ^ 2 * K / d ^ (k + 1)
  calc
    J ≤ Real.exp R * (C' * K) / (δ ^ k / (k.factorial : ℝ)) :=
      (le_div_iff₀ hWpos).mpr (by simpa only [mul_comm J] using hBound)
    _ = _ := by
      change δ = d / (2 * A ^ 2) at hLen
      rw [hLen, div_pow, mul_pow, ← pow_mul, pow_succ d]
      dsimp only [C, C']
      rw [pow_succ (2 : ℝ) k]
      field_simp [ne_of_gt hd, ne_of_gt hA, ne_of_gt hFac]

private theorem pow_one_add_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ (2 : ℝ) ^ k * (1 + x ^ k) := by
  by_cases h : x ≤ 1
  · exact (pow_le_pow_left₀ (by positivity) (show 1 + x ≤ 2 by linarith) k).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hx _)))
  · have h' : 1 ≤ x := le_of_not_ge h
    calc
      _ ≤ (2 * x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * x ^ k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- All-order Gaussian estimate for the norm of the differentiated kernel
column, with one Gaussian constant for every order. -/
theorem exists_sqrt_covariantWordEnergy_isCovHeatKernel_le_gaussian (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (v : E),
      Real.sqrt (covariantWordEnergy act (B t) (fun z => p s y t z v) k x) ≤
        C * (1 + (scalarTerminalWordCurvatureControl S act B s t k) ^ k) * ‖v‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / Real.sqrt (t - s) ^ (k + 2) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_covariantWordEnergy_isCovHeatKernel_le
    (𝔨 := 𝔨) (V := V) (E := E) (n := n) k
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨(2 : ℝ) ^ k * Real.sqrt (C * D), by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x v
  let d := t - s
  let N := scalarTerminalWordCurvatureControl S act B s t k
  let A := 1 + N
  let J := covariantWordEnergy act (B t) (fun z => p s y t z v) k x
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 0 ≤ N := (exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k).1
  have hA : 0 ≤ A := add_nonneg zero_le_one hN
  have hJ : 0 ≤ J := covariantWordEnergy_nonneg _ _ _ _ _
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hK : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  have hSqD : (Real.sqrt d ^ (k + 2)) ^ 2 = d ^ (k + 2) := by
    rw [← pow_mul, Nat.mul_comm (k + 2) 2, pow_mul, Real.sq_sqrt hd.le]
  have hpt : Real.sqrt J ≤ Real.sqrt (C * D) * A ^ k * ‖v‖ * Q /
      Real.sqrt d ^ (k + 2) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by dsimp only [Q]; positivity)).mp
    rw [Real.sq_sqrt hJ]
    calc
      _ ≤ C * A ^ (2 * k) * ‖v‖ ^ 2 * torusHeatKernel d (x - y) / d ^ (k + 1) :=
        hEnergy S act hact hskew hB hp hs hst ht hone y x v
      _ ≤ C * A ^ (2 * k) * ‖v‖ ^ 2 * (D * Q ^ 2 / d) / d ^ (k + 1) := by gcongr
      _ = _ := by
        simp only [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC.le hD.le), hSqD]
        rw [← pow_mul, Nat.mul_comm k 2, pow_succ d (k + 1)]
        field_simp [ne_of_gt hd]
  apply hpt.trans
  change _ ≤ (2 : ℝ) ^ k * Real.sqrt (C * D) * (1 + N ^ k) * ‖v‖ * Q /
    Real.sqrt d ^ (k + 2)
  calc
    _ ≤ Real.sqrt (C * D) * ((2 : ℝ) ^ k * (1 + N ^ k)) * ‖v‖ * Q /
        Real.sqrt d ^ (k + 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_one_add_le N hN k) (Real.sqrt_nonneg _))
          (norm_nonneg _)) (Real.exp_nonneg _))
        (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = _ := by ring

private theorem contDiff_terminal_word_step
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    {m : ℕ∞ω} (hA : ContDiff ℝ m (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (m + 1) (K ∘ torusProj)) (i : Fin 2) :
    ContDiff ℝ m ((covDTerminalKernel (kernelConnection act A i) i K) ∘ torusProj) := by
  let C := kernelConnection act A i
  let e : Fin 2 → ℝ := Pi.single i 1
  let L := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e
  have hC : ContDiff ℝ m (C ∘ torusProj) := by
    change ContDiff ℝ m ((fun z => act.toContinuousBilinearMap (A z i)) ∘ torusProj)
    exact act.toContinuousBilinearMap.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp hA)
  have hPart : ContDiff ℝ m (torusPartial i K ∘ torusProj) := by
    have h := L.contDiff.comp (hK.fderiv_right (m := m) le_rfl)
    have hK₁ : ContDiff ℝ 1 (K ∘ torusProj) := hK.of_le (by simp)
    rw [show torusPartial i K ∘ torusProj = L ∘ fderiv ℝ (K ∘ torusProj) from
      funext (fun ξ => torusPartial_torusProj (hK₁.differentiable (by simp) ξ) i)]
    exact h
  exact hPart.add (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp hC).clm_apply
    (hK.of_le (by simp)))

omit [FiniteDimensional ℝ 𝔨] in
private theorem terminal_word_step_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (i : Fin 2)
    {K : Torus2 → E →L[ℝ] E} (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (x : Torus2) (w : E) :
    covDTerminalKernel (kernelConnection act A i) i K x w =
      covD act A i (fun z => K z w) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let L := ContinuousLinearMap.apply ℝ E w
  have hK' := (hK.differentiable (by simp) ξ).hasFDerivAt
  have h' := L.hasFDerivAt.comp ξ hK'
  change HasFDerivAt ((fun z => K z w) ∘ torusProj) _ ξ at h'
  change torusPartial i K (torusProj ξ) w + act (A (torusProj ξ) i) (K (torusProj ξ) w) =
    torusPartial i (fun z => K z w) (torusProj ξ) + act (A (torusProj ξ) i) (K (torusProj ξ) w)
  rw [torusPartial_torusProj hK'.differentiableAt, torusPartial_torusProj h'.differentiableAt,
    h'.fderiv]
  rfl

private theorem contDiff_covariantDerivativeKernelWord
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) ((covariantDerivativeKernelWord act A K w) ∘ torusProj) := by
  induction w with
  | nil => exact hK
  | cons j w ih =>
    exact contDiff_terminal_word_step act hA (by simpa using ih) j

/-- Evaluation on an initial vector commutes with ordered terminal
covariant differentiation at every order. -/
theorem covariantDerivativeKernelWord_apply_of_contDiff
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj))
    (w : List (Fin 2)) (x : Torus2) (v : E) :
    covariantDerivativeKernelWord act A K w x v =
      covariantDerivativeWord act A (fun z => K z v) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have h := contDiff_covariantDerivativeKernelWord act hA hK w
    rw [covariantDerivativeKernelWord, terminal_word_step_apply act A i (h.of_le (by simp)),
      funext ih, covariantDerivativeWord]

/-- All-order operator-norm terminal Gaussian bound for the actual
covariant scalar kernel on the positive domain. -/
theorem exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
      ‖covariantDerivativeKernelWord act (B t) (p s y t) w x‖ ≤
        C * (1 + (scalarTerminalWordCurvatureControl S act B s t k) ^ k) *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / Real.sqrt (t - s) ^ (k + 2) := by
  obtain ⟨C, hC, hEnergy⟩ := exists_sqrt_covariantWordEnergy_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔨) (V := V) (E := E) (n := n) k
  refine ⟨C, hC, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w hw
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ (⊤ : ℕ∞) (p s y t ∘ torusProj) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    exact hp'.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht⟩
  have hN := (exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k).1
  have hd : 0 < t - s := sub_pos.mpr hst
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [covariantDerivativeKernelWord_apply_of_contDiff act hA hK w x v]
  have h := Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy
    act (B t) (fun z => p s y t z v) x w)
  rw [hw] at h
  refine h.trans ((hEnergy S act hact hskew hB hp hs hst ht hone y x v).trans_eq ?_)
  ring

end Proofs
end YangMillsGlobal
