/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Ordered Leibniz expansion of the curvature potential

Internal groundwork for `prop:qB-ptwise-bds` (`Yang-Mills_Global.tex` L4560–4568): every
ordered word of `2F_B·u` is the sum over ordered splittings of the word between the
curvature and the section. Unlike the heat commutator, the curvature order reaches `|w|`. -/

public section

namespace YangMillsGlobal

open Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Ordered Leibniz splittings `(curvature word, section word)` of a derivative word.
Each letter goes to exactly one factor and the order inside each factor is kept.
Equal splittings keep their multiplicities. -/
@[expose] def wordLeibnizSplits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | i :: w => (wordLeibnizSplits w).flatMap (fun p => [(p.1, i :: p.2), (i :: p.1, p.2)])

/-- One Leibniz term of `D^w(2F·u)`: the curvature carries `p.1`, the section `p.2`.
The factor two is inside `curvatureContraction`. -/
@[expose] noncomputable def curvaturePotentialWordTerm
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → OneFormVal E) (p : List (Fin 2) × List (Fin 2)) (x : Torus2) :
    OneFormVal E :=
  WithLp.toLp 2 (fun j => curvatureContraction act
    (fun l => covariantDerivativeWord S.bracket A (fun z => curvature S A z j l) p.1 x)
    (fun l => covariantDerivativeWord (oneFormAct act) A u p.2 x l))

/-- The full ordered Leibniz expansion of `D^w(2F·u)`. -/
@[expose] noncomputable def curvaturePotentialWordForcing
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → OneFormVal E) (w : List (Fin 2)) (x : Torus2) : OneFormVal E :=
  ((wordLeibnizSplits w).map (fun p => curvaturePotentialWordTerm S act A u p x)).sum

namespace Proofs

/-! ## Combinatorics of the splittings -/

theorem wordLeibnizSplits_lengths {w : List (Fin 2)} {p : List (Fin 2) × List (Fin 2)}
    (hp : p ∈ wordLeibnizSplits w) : p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil => simp only [wordLeibnizSplits, List.mem_singleton] at hp; subst hp; rfl
  | cons i w ih =>
    simp only [wordLeibnizSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨q, hq, rfl | rfl⟩ := hp <;>
      · have := ih hq; simp only [List.length_cons]; omega

private theorem length_flatMap_split (i : Fin 2) (L : List (List (Fin 2) × List (Fin 2))) :
    (L.flatMap (fun p => [(p.1, i :: p.2), (i :: p.1, p.2)])).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem length_wordLeibnizSplits (w : List (Fin 2)) :
    (wordLeibnizSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordLeibnizSplits, length_flatMap_split, ih, List.length_cons, pow_succ, Nat.mul_comm]

/-- The top curvature order `|w|` occurs: all letters on the curvature. -/
theorem mem_wordLeibnizSplits_all_curvature (w : List (Fin 2)) :
    (w, []) ∈ wordLeibnizSplits w := by
  induction w with
  | nil => simp [wordLeibnizSplits]
  | cons i w ih => exact List.mem_flatMap.2 ⟨(w, []), ih, by simp⟩

/-- The order-zero curvature term occurs: all letters on the section. -/
theorem mem_wordLeibnizSplits_all_section (w : List (Fin 2)) :
    ([], w) ∈ wordLeibnizSplits w := by
  induction w with
  | nil => simp [wordLeibnizSplits]
  | cons i w ih => exact List.mem_flatMap.2 ⟨([], w), ih, by simp⟩

/-! ## Components and smoothness -/

omit [FiniteDimensional ℝ E] in
private theorem torusPartial_component_potential {u : Torus2 → OneFormVal E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y i) x = torusPartial j u x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have hud := hu.differentiable (by simp) y
  have h := P.hasFDerivAt.comp y hud.hasFDerivAt
  change HasFDerivAt ((fun z => u z i) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud, h.fderiv]
  rfl

private theorem contDiff_word_potential {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (act' : 𝔨 →ₗ[ℝ] W →ₗ[ℝ] W)
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → W} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act' A u w ∘ torusProj) := by
  induction w with
  | nil => exact hu
  | cons j w ih => exact contDiff_covD_comp_torusProj act' hA (by simpa using ih) j

/-- One-form words are computed componentwise. -/
theorem covariantDerivativeWord_oneFormAct_apply (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (w : List (Fin 2)) (x : Torus2) (l : Fin 2) :
    covariantDerivativeWord (oneFormAct act) A u w x l =
      covariantDerivativeWord act A (fun z => u z l) w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have hW : ContDiff ℝ 1 (covariantDerivativeWord (oneFormAct act) A u w ∘ torusProj) :=
      (contDiff_word_potential (oneFormAct act) hA hu w).of_le (by simp)
    have hfun : (fun y => covariantDerivativeWord (oneFormAct act) A u w y l) =
        covariantDerivativeWord act A (fun z => u z l) w := funext ih
    change torusPartial i (covariantDerivativeWord (oneFormAct act) A u w) x l +
        act (A x i) (covariantDerivativeWord (oneFormAct act) A u w x l) =
      torusPartial i (covariantDerivativeWord act A (fun z => u z l) w) x +
        act (A x i) (covariantDerivativeWord act A (fun z => u z l) w x)
    rw [← torusPartial_component_potential hW i l x, hfun, ih x]

/-- Component `j` of `2F·v` is the curvature contraction of row `j`. -/
theorem curvatureHeatPotential_apply_component (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (x : Torus2)
    (v : OneFormVal E) (j : Fin 2) :
    curvatureHeatPotential S act A x v j =
      curvatureContraction act (fun l => curvature S A x j l) (fun l => v l) :=
  rfl

private theorem contDiff_curvatureHeatPotential_apply (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvatureHeatPotential S act A z (u z)) ∘ torusProj) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun ξ => curvature S A (torusProj ξ)) :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun l =>
      contDiff_curvature S (m := (⊤ : ℕ∞)) (by simpa using hA) i l
  have h := ((curvatureHeatAction act).contDiff.comp hF).clm_apply hu
  simpa only [curvatureHeatPotential, smul_apply, Function.comp_def]
    using h.const_smul (2 : ℝ)

/-! ## Scalar Leibniz step -/

private noncomputable abbrev potentialScalarTerm (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → OneFormVal E)
    (j : Fin 2) (p : List (Fin 2) × List (Fin 2)) (x : Torus2) : E :=
  curvatureContraction act
    (fun l => covariantDerivativeWord S.bracket A (fun z => curvature S A z j l) p.1 x)
    (fun l => covariantDerivativeWord act A (fun z => u z l) p.2 x)

private theorem contDiff_potentialScalarTerm (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (j : Fin 2) (p : List (Fin 2) × List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (potentialScalarTerm S act A u j p ∘ torusProj) :=
  contDiff_curvatureContraction act
    (fun l => contDiff_word_potential S.bracket hA
      (contDiff_curvature S (m := (⊤ : ℕ∞)) (by simpa using hA) j l) p.1)
    (fun l => contDiff_word_potential act hA
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).contDiff.comp hu) p.2)

private theorem contDiff_potentialScalarTerm_list (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (j : Fin 2) (L : List (List (Fin 2) × List (Fin 2))) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun z => (L.map (fun p => potentialScalarTerm S act A u j p z)).sum) ∘ torusProj) := by
  induction L with
  | nil => exact contDiff_const
  | cons p L ih => exact (contDiff_potentialScalarTerm S act hA hu j p).add ih

/-- One letter: either the section or the curvature is differentiated. -/
private theorem covD_potentialScalarTerm (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (j i : Fin 2) (p : List (Fin 2) × List (Fin 2)) (x : Torus2) :
    covD act A i (potentialScalarTerm S act A u j p) x =
      potentialScalarTerm S act A u j (p.1, i :: p.2) x +
        potentialScalarTerm S act A u j (i :: p.1, p.2) x := by
  have h := covD_curvatureContraction S act hact A
    (F := fun l => covariantDerivativeWord S.bracket A (fun z => curvature S A z j l) p.1)
    (u := fun l => covariantDerivativeWord act A (fun z => u z l) p.2)
    (fun l => (contDiff_word_potential S.bracket hA
      (contDiff_curvature S (m := (⊤ : ℕ∞)) (by simpa using hA) j l) p.1).differentiable
        (by simp))
    (fun l => (contDiff_word_potential act hA
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) l).contDiff.comp hu) p.2).differentiable
        (by simp)) i x
  exact h

private theorem covD_potentialScalarTerm_list (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (j i : Fin 2) (L : List (List (Fin 2) × List (Fin 2))) (x : Torus2) :
    covD act A i (fun z => (L.map (fun p => potentialScalarTerm S act A u j p z)).sum) x =
      ((L.flatMap (fun p => [(p.1, i :: p.2), (i :: p.1, p.2)])).map
        (fun p => potentialScalarTerm S act A u j p x)).sum := by
  induction L with
  | nil => simp [covD, torusPartial]
  | cons p L ih =>
    let G (z : Torus2) := (L.map (fun p => potentialScalarTerm S act A u j p z)).sum
    have ht := (contDiff_potentialScalarTerm S act hA hu j p).differentiable (by simp)
    have hg : Differentiable ℝ (G ∘ torusProj) :=
      (contDiff_potentialScalarTerm_list S act hA hu j L).differentiable (by simp)
    change covD act A i (fun z => potentialScalarTerm S act A u j p z + G z) x = _
    rw [covD_add_of_differentiable act A ht hg, show covD act A i G x = _ from ih,
      covD_potentialScalarTerm S act hact hA hu j i p x]
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]

private theorem covariantDerivativeWord_potential_component (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (j : Fin 2) (w : List (Fin 2)) :
    covariantDerivativeWord act A
        (fun z => curvatureContraction act (fun l => curvature S A z j l) (fun l => u z l)) w =
      fun x => ((wordLeibnizSplits w).map (fun p => potentialScalarTerm S act A u j p x)).sum := by
  induction w with
  | nil =>
    funext x
    simp only [wordLeibnizSplits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rfl
  | cons i w ih =>
    funext x
    rw [covariantDerivativeWord, ih]
    simp only [wordLeibnizSplits]
    exact covD_potentialScalarTerm_list S act hact hA hu j i (wordLeibnizSplits w) x

/-! ## Proved-first identity -/

/-- **Wordwise Leibniz identity.** `D^w(2F·u) = Σ_{(w_F, w_u) ⊑ w} 2 (D^{w_F}F)·(D^{w_u}u)`,
with curvature orders `0 ≤ |w_F| ≤ |w|`. -/
theorem covariantDerivativeWord_curvatureHeatPotential_eq
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord (oneFormAct act) A
        (fun z => curvatureHeatPotential S act A z (u z)) w x =
      curvaturePotentialWordForcing S act A u w x := by
  apply PiLp.ext
  intro j
  rw [covariantDerivativeWord_oneFormAct_apply act hA
    (contDiff_curvatureHeatPotential_apply S act hA hu) w x j]
  have hG : (fun z => curvatureHeatPotential S act A z (u z) j) =
      fun z => curvatureContraction act (fun l => curvature S A z j l) (fun l => u z l) :=
    funext fun z => curvatureHeatPotential_apply_component S act A z (u z) j
  rw [hG, covariantDerivativeWord_potential_component S act hact hA hu j w]
  change _ = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j
    (curvaturePotentialWordForcing S act A u w x)
  rw [curvaturePotentialWordForcing, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  change potentialScalarTerm S act A u j p x = curvatureContraction act _
    (fun l => covariantDerivativeWord (oneFormAct act) A u p.2 x l)
  simp only [potentialScalarTerm, covariantDerivativeWord_oneFormAct_apply act hA hu]

/-! ## Estimates (no regularity needed for the single term) -/

/-- One Leibniz term is bounded by the ordered curvature rate at order `|p.1|` and the
section word energy at order `|p.2|`. -/
theorem norm_curvaturePotentialWordTerm_le (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → OneFormVal E)
    (p : List (Fin 2) × List (Fin 2)) (x : Torus2) :
    ‖curvaturePotentialWordTerm S act A u p x‖ ≤
      scalarWordCurvatureRate S act A p.1.length x *
        Real.sqrt (covariantWordEnergy (oneFormAct act) A u p.2.length x) := by
  set U := covariantDerivativeWord (oneFormAct act) A u p.2 x
  set f := Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1)
    p.1.length x)
  set K := ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := norm_nonneg _
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have hc (j : Fin 2) :
      ‖curvaturePotentialWordTerm S act A u p x j‖ ≤ 2 * K * f * (‖U 0‖ + ‖U 1‖) := by
    have h (l : Fin 2) : ‖act (covariantDerivativeWord S.bracket A
        (fun z => curvature S A z j l) p.1 x) (U l)‖ ≤ K * f * ‖U l‖ :=
      (act.toContinuousBilinearMap.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_curvature_word_le S A j l p.1 x) hK) (norm_nonneg _))
    change ‖curvatureContraction act _ (fun l => U l)‖ ≤ _
    rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc _ ≤ 2 * (‖act _ (U 0)‖ + ‖act _ (U 1)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * (K * f * ‖U 0‖ + K * f * ‖U 1‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
      _ = _ := by ring
  have hU : ‖U‖ ^ 2 = ‖U 0‖ ^ 2 + ‖U 1‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hR : 0 ≤ 4 * K * f * ‖U‖ := by positivity
  have hsq : ‖curvaturePotentialWordTerm S act A u p x‖ ^ 2 ≤ (4 * K * f * ‖U‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow (4 * K * f), hU]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2,
      mul_nonneg (sq_nonneg (K * f)) (sq_nonneg (‖U 0‖ - ‖U 1‖))]
  have hUe : ‖U‖ ≤ Real.sqrt (covariantWordEnergy (oneFormAct act) A u p.2.length x) :=
    Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy (oneFormAct act) A u x p.2)
  calc _ ≤ 4 * K * f * ‖U‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp hsq
    _ ≤ 4 * K * f * Real.sqrt (covariantWordEnergy (oneFormAct act) A u p.2.length x) :=
        mul_le_mul_of_nonneg_left hUe (by positivity)
    _ = _ := rfl  -- scalarWordCurvatureRate unfolds to `4 * K * f`

private theorem norm_list_sum_map_le_length_mul {X W : Type*} [SeminormedAddCommGroup X]
    {L : List W} {f : W → X} {M : ℝ} (h : ∀ p ∈ L, ‖f p‖ ≤ M) :
    ‖(L.map f).sum‖ ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h p List.mem_cons_self
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    linarith [norm_add_le (f p) (L.map f).sum]

/-- **Pointwise estimate.** Curvature orders `i = 0, …, |w|` (inclusive). -/
theorem norm_covariantDerivativeWord_curvatureHeatPotential_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (w : List (Fin 2)) (x : Torus2) :
    ‖covariantDerivativeWord (oneFormAct act) A
        (fun z => curvatureHeatPotential S act A z (u z)) w x‖ ≤
      (2 : ℝ) ^ w.length * ∑ i ∈ Finset.range (w.length + 1),
        scalarWordCurvatureRate S act A i x *
          Real.sqrt (covariantWordEnergy (oneFormAct act) A u (w.length - i) x) := by
  rw [covariantDerivativeWord_curvatureHeatPotential_eq S act hact hA hu w x]
  have hc (i : ℕ) : 0 ≤ scalarWordCurvatureRate S act A i x := by
    unfold scalarWordCurvatureRate; positivity
  have hterm (p) (hp : p ∈ wordLeibnizSplits w) :
      ‖curvaturePotentialWordTerm S act A u p x‖ ≤ ∑ i ∈ Finset.range (w.length + 1),
        scalarWordCurvatureRate S act A i x *
          Real.sqrt (covariantWordEnergy (oneFormAct act) A u (w.length - i) x) := by
    have hl := wordLeibnizSplits_lengths hp
    refine (norm_curvaturePotentialWordTerm_le S act A u p x).trans ?_
    rw [show p.2.length = w.length - p.1.length by omega]
    exact Finset.single_le_sum
      (f := fun i => scalarWordCurvatureRate S act A i x *
        Real.sqrt (covariantWordEnergy (oneFormAct act) A u (w.length - i) x))
      (fun i _ => mul_nonneg (hc i) (Real.sqrt_nonneg _)) (Finset.mem_range.2 (by omega))
  refine (norm_list_sum_map_le_length_mul hterm).trans_eq ?_
  rw [length_wordLeibnizSplits]; push_cast; ring

/-! ## Kernel column: evolution with the forcing expanded -/

theorem hasDerivAt_covariantDerivativeWord_isCovHeatKernelCurv_leibniz
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t < T)
    (y x : Torus2) (v : OneFormVal E) (w : List (Fin 2)) :
    let u := fun r z => q s y r z v
    HasDerivAt (fun r => covariantDerivativeWord (oneFormAct act) (B r) (u r) w x)
      (covLap (oneFormAct act) (B t)
          (covariantDerivativeWord (oneFormAct act) (B t) (u t) w) x +
        (scalarHeatWordForcing S (oneFormAct act) (B t) (u t) w x +
          curvaturePotentialWordForcing S act (B t) (u t) w x)) t := by
  intro u
  let a := (s + t) / 2
  let b := (t + T) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hbT : b ≤ T := by dsimp only [b]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu := isClassicalSolOn_isCovHeatKernelCurv_column S act hskew hs hsa
    (hat.trans htb) hbT hBa hq y v
  have hAt : ContDiff ℝ (⊤ : ℕ∞) (B t ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hs.trans hst, ht.le⟩
  have hut : ContDiff ℝ (⊤ : ℕ∞) (u t ∘ torusProj) :=
    contDiff_torusLift_slice (f := u) hu.1 ⟨hat.le, htb.le⟩
  refine (hasDerivAt_covariantDerivativeWord_isCovHeatKernelCurv_terminal S act hact hskew
    hB hq hs hst ht y x v w).congr_deriv ?_
  beta_reduce
  rw [covariantDerivativeWord_curvatureHeatPotential_eq S act hact hAt hut w x]

end Proofs
end YangMillsGlobal
end
