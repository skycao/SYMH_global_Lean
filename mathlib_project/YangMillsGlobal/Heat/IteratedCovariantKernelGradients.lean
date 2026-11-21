module

public import YangMillsGlobal.Heat.ThirdCovariantKernelGradients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Curvature2d

/-! # Iterated terminal covariant differentiation -/

public section

namespace YangMillsGlobal

open Set MeasureTheory
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Ordered covariant differentiation. The head acts last, so the word
`[k, j, i]` denotes `D_k D_j D_i`. -/
@[expose] noncomputable def covariantDerivativeWord (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) : List (Fin 2) → Torus2 → E
  | [] => u
  | i :: w => covD act A i (covariantDerivativeWord act A u w)

/-- A curvature row and the derivative words of both factors of a heat
commutator. The contracted direction is between the two section words. -/
structure CovariantHeatContraction where
  row : Fin 2
  curvatureWord : List (Fin 2)
  sectionOuter : List (Fin 2)
  sectionInner : List (Fin 2)

/-- Differentiation of a contraction has one term for each differentiated factor. -/
@[expose] def CovariantHeatContraction.derivativeTerms (i : Fin 2)
    (T : CovariantHeatContraction) : List CovariantHeatContraction :=
  [{T with sectionOuter := i :: T.sectionOuter}, {T with curvatureWord := i :: T.curvatureWord}]

/-- Exact contractions in the scalar heat commutator on a forward
Yang–Mills connection. Equal contractions retain their multiplicities. -/
@[expose] def scalarHeatCommutatorTerms : List (Fin 2) → List CovariantHeatContraction
  | [] => []
  | i :: w => ⟨i, [], [], w⟩ ::
      (scalarHeatCommutatorTerms w).flatMap (CovariantHeatContraction.derivativeTerms i)

/-- Evaluation of one curvature contraction, including the factor two from
the covariant heat commutator. -/
@[expose] noncomputable def CovariantHeatContraction.evaluate
    (T : CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E)
    (x : Torus2) : E :=
  curvatureContraction act
    (fun l => covariantDerivativeWord S.bracket A (fun z => curvature S A z T.row l)
      T.curvatureWord x)
    (fun l => covariantDerivativeWord act A u (T.sectionOuter ++ l :: T.sectionInner) x)

/-- Evaluate the full list of scalar heat commutator terms. -/
@[expose] noncomputable def scalarHeatWordForcing
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (w : List (Fin 2)) (x : Torus2) : E :=
  ((scalarHeatCommutatorTerms w).map (fun T => T.evaluate S act A u x)).sum

/-- All ordered words of a given length, enumerated by their tail and then
by their outermost direction. -/
@[expose] def covariantDerivativeWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 => (covariantDerivativeWords k).flatMap (fun w => [0 :: w, 1 :: w])

/-- Sum of the squared norms of all ordered derivatives at one order. -/
@[expose] noncomputable def covariantWordEnergy
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (k : ℕ) (x : Torus2) : ℝ :=
  ((covariantDerivativeWords k).map (fun w => ‖covariantDerivativeWord act A u w x‖ ^ 2)).sum

/-- The contraction of the differentiated field with its exact heat
forcing, summed over the words of the given order. -/
@[expose] noncomputable def covariantWordForcingWork
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (k : ℕ) (x : Torus2) : ℝ :=
  ((covariantDerivativeWords k).map (fun w => inner ℝ (covariantDerivativeWord act A u w x)
    (scalarHeatWordForcing S act A u w x))).sum

namespace Proofs

private noncomputable abbrev wordLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

/-- The section factor always has at least one derivative, and the two
derivative orders add to the length of the commuted word. -/
theorem scalarHeatCommutatorTerms_orders
    {w : List (Fin 2)} {T : CovariantHeatContraction} (hT : T ∈ scalarHeatCommutatorTerms w)
    (l : Fin 2) :
    0 < (T.sectionOuter ++ l :: T.sectionInner).length ∧
      T.curvatureWord.length + (T.sectionOuter ++ l :: T.sectionInner).length = w.length := by
  have hdegree : T.curvatureWord.length + T.sectionOuter.length + T.sectionInner.length + 1 =
      w.length := by
    induction w generalizing T with
    | nil => simp [scalarHeatCommutatorTerms] at hT
    | cons i w ih =>
      simp only [scalarHeatCommutatorTerms, List.mem_cons, List.mem_flatMap] at hT
      rcases hT with rfl | ⟨D, hD, hT⟩
      · simp
      · have h := ih hD
        simp only [CovariantHeatContraction.derivativeTerms, List.mem_cons, List.not_mem_nil,
          or_false] at hT
        rcases hT with rfl | rfl
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
  simp only [List.length_append, List.length_cons]
  omega

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- Coordinate convention checked against the existing third derivative. -/
theorem covariantDerivativeWord_three_eq
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (x : Torus2) (i j k : Fin 2) :
    covariantDerivativeWord act A u [k, j, i] x =
      covariantThirdDerivative act A u x i j k :=
  rfl

/-- Smoothness of a word of ordered covariant derivatives on a closed slab. -/
theorem contDiffOn_covariantDerivativeWord
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (w : List (Fin 2)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      covariantDerivativeWord act (B p.1) (u p.1) w (torusProj p.2))
      (Icc a b ×ˢ univ) := by
  induction w with
  | nil => exact hu
  | cons j w ih =>
    exact contDiffOn_covD_torusLift act hab (m := (⊤ : ℕ∞))
      (u := fun r => covariantDerivativeWord act (B r) (u r) w)
      hB (by simpa using ih) j

private theorem contDiff_covariantDerivativeWord
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) {u : Torus2 → E}
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A u w ∘ torusProj) := by
  induction w with
  | nil => exact hu
  | cons j w ih =>
    exact contDiff_covD_comp_torusProj act hA (by simpa using ih) j

private theorem contDiff_evaluate_contraction
    (T : CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) (T.evaluate S act A u ∘ torusProj) :=
  contDiff_curvatureContraction act
    (fun l => contDiff_covariantDerivativeWord S.bracket hA (hF T.row l) T.curvatureWord)
    (fun l => contDiff_covariantDerivativeWord act hA hu (T.sectionOuter ++ l :: T.sectionInner))

private theorem contDiff_evaluate_contraction_list
    (L : List CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun x => (L.map (fun T => T.evaluate S act A u x)).sum) ∘ torusProj) := by
  induction L with
  | nil => exact contDiff_const
  | cons T L ih =>
    exact (contDiff_evaluate_contraction T S act hA hF hu).add ih

private theorem covD_evaluate_contraction_split
    (T : CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD act A i (T.evaluate S act A u) x =
      ((T.derivativeTerms i).map (fun T => T.evaluate S act A u x)).sum := by
  let F (l : Fin 2) := covariantDerivativeWord S.bracket A (fun z => curvature S A z T.row l)
    T.curvatureWord
  let U (l : Fin 2) := covariantDerivativeWord act A u (T.sectionOuter ++ l :: T.sectionInner)
  have h₁ (l : Fin 2) : Differentiable ℝ (F l ∘ torusProj) :=
    (contDiff_covariantDerivativeWord S.bracket hA (hF T.row l) T.curvatureWord).differentiable
      (by simp)
  have h₂ (l : Fin 2) : Differentiable ℝ (U l ∘ torusProj) :=
    (contDiff_covariantDerivativeWord act hA hu
      (T.sectionOuter ++ l :: T.sectionInner)).differentiable (by simp)
  have h := covD_curvatureContraction S act hact A (F := F) (u := U) h₁ h₂ i x
  exact (show _ = _ by
    simp only [CovariantHeatContraction.derivativeTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact h)

private theorem covD_evaluate_contraction_list
    (L : List CovariantHeatContraction) (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD act A i (fun z => (L.map (fun T => T.evaluate S act A u z)).sum) x =
      ((L.flatMap (CovariantHeatContraction.derivativeTerms i)).map
        (fun T => T.evaluate S act A u x)).sum := by
  induction L with
  | nil => simp [covD, torusPartial]
  | cons T L ih =>
    let G (z : Torus2) := (L.map (fun T => T.evaluate S act A u z)).sum
    have ht : Differentiable ℝ (T.evaluate S act A u ∘ torusProj) :=
      (contDiff_evaluate_contraction T S act hA hF hu).differentiable (by simp)
    have hg : Differentiable ℝ (G ∘ torusProj) :=
      (contDiff_evaluate_contraction_list L S act hA hF hu).differentiable (by simp)
    change covD act A i (fun z => T.evaluate S act A u z + G z) x = _
    rw [covD_add_of_differentiable act A ht hg, show covD act A i G x = _ from ih,
      covD_evaluate_contraction_split T S act hact hA hF hu]
    simp only [List.flatMap_cons, List.map_append, List.sum_append]

/-- The exact recursion when one more derivative is added to a scalar
commutator word. -/
theorem scalarHeatWordForcing_cons
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {A : Torus2 → OneFormVal 𝔨} (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ∀ i l : Fin 2, ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z i l) ∘ torusProj))
    {u : Torus2 → E} (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj))
    (i : Fin 2) (w : List (Fin 2)) (x : Torus2) :
    scalarHeatWordForcing S act A u (i :: w) x =
      curvatureContraction act (fun l => curvature S A x i l)
        (fun l => covD act A l (covariantDerivativeWord act A u w) x) +
      covD act A i (scalarHeatWordForcing S act A u w) x := by
  have h := covD_evaluate_contraction_list (scalarHeatCommutatorTerms w) S act hact hA hF hu i x
  exact congrArg
    (fun z => curvatureContraction act (fun l => curvature S A x i l)
      (fun l => covD act A l (covariantDerivativeWord act A u w) x) + z) h.symm

/-- Exact differentiated scalar heat equation for every word on a forward
Yang–Mills slab. Each forcing term is evaluated from its curvature row and
the two derivative words. -/
theorem hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    (w : List (Fin 2)) {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    HasDerivAt (fun v => covariantDerivativeWord act (B v) (u v) w x)
      (covLap act (B r) (covariantDerivativeWord act (B r) (u r) w) x +
        scalarHeatWordForcing S act (B r) (u r) w x) r := by
  revert x
  have hr' : r ∈ interior (Icc a b) := by rwa [interior_Icc]
  have hrI := Ioo_subset_Icc_self hr
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (wordLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hA := contDiff_torusLift_slice (f := B) hBs hrI
  have hU := contDiff_torusLift_slice (f := u) hu.1 hrI
  have hF (i l : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S (B r) z i l) ∘
      torusProj) :=
    contDiff_torusLift_slice (f := fun t z => curvature S (B t) z i l)
      (contDiffOn_curvature_torusLift S hab (m := (⊤ : ℕ∞)) (by simpa using hBs) i l) hrI
  induction w with
  | nil =>
    intro x
    simpa only [covariantDerivativeWord, scalarHeatWordForcing, scalarHeatCommutatorTerms,
      List.map_nil, List.sum_nil, add_zero] using hu.2 r hr' x
  | cons i w ih =>
    intro x
    let V (t : ℝ) := covariantDerivativeWord act (B t) (u t) w
    have hV : ContDiffOn ℝ (⊤ : ℕ∞) (wordLift V) (Icc a b ×ˢ univ) :=
      contDiffOn_covariantDerivativeWord act hab hBs hu.1 w
    have hVr : ContDiff ℝ 3 (V r ∘ torusProj) :=
      contDiff_torusLift_slice (f := V) (hV.of_le (by simp)) hrI
    let F := scalarHeatWordForcing S act (B r) (u r) w
    have hF' : Differentiable ℝ (F ∘ torusProj) :=
      (contDiff_evaluate_contraction_list (scalarHeatCommutatorTerms w) S act
        hA hF hU).differentiable (by simp)
    have h := hasDerivAt_covD_forced_heat_of_isYMFlowOn S act hact ha hb hr hB
      (u := V) (F := F) (hV.of_le (by simp)) hVr hF' ih i x
    rw [scalarHeatWordForcing_cons S act hact hA hF hU]
    apply h.congr_deriv
    change _ = covLap act (B r) (covD act (B r) i (V r)) x +
      (curvatureContraction act (fun l => curvature S (B r) x i l)
        (fun l => covD act (B r) l (V r) x) + covD act (B r) i F x)
    rw [add_assoc, add_comm (covD act (B r) i F x)]

/-- Every ordered covariant derivative of the actual scalar kernel column
obeys the exact word equation on an interior time of a positive-gap slab. -/
theorem hasDerivAt_covariantDerivativeWord_isCovHeatKernel_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hst : s < t) (ht : t < T)
    (y x : Torus2) (v : E) (w : List (Fin 2)) :
    let u := fun r z => p s y r z v
    HasDerivAt (fun r => covariantDerivativeWord act (B r) (u r) w x)
      (covLap act (B t) (covariantDerivativeWord act (B t) (u t) w) x +
        scalarHeatWordForcing S act (B t) (u t) w x) t := by
  intro u
  let a := (s + t) / 2
  let b := (t + T) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hbT : b ≤ T := by dsimp only [b]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (wordLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa (hat.trans htb) hbT hBa hp y v
  exact hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
    S act hact (hs.trans hsa) (hat.trans htb) hbT hB hu w ⟨hat, htb⟩ x

private theorem length_flatMap_derivativeTerms (i : Fin 2)
    (L : List CovariantHeatContraction) :
    (L.flatMap (CovariantHeatContraction.derivativeTerms i)).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons T L ih =>
    simp only [List.flatMap_cons, List.length_append, CovariantHeatContraction.derivativeTerms,
      List.length_cons, List.length_nil, ih]
    omega

/-- A word of length k generates 2^k−1 contraction terms, with multiplicities. -/
theorem length_scalarHeatCommutatorTerms_add_one (w : List (Fin 2)) :
    (scalarHeatCommutatorTerms w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [scalarHeatCommutatorTerms, List.length_cons,
      length_flatMap_derivativeTerms, pow_succ]
    omega

theorem mem_covariantDerivativeWords_iff {w : List (Fin 2)} {k : ℕ} :
    w ∈ covariantDerivativeWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [covariantDerivativeWords]
  | succ k ih =>
    cases w with
    | nil =>
      simp [covariantDerivativeWords, List.mem_flatMap]
    | cons i w =>
      fin_cases i <;> simp [covariantDerivativeWords, List.mem_flatMap, ih]

private theorem sum_word_cons {W : Type*} [AddMonoid W]
    (L : List (List (Fin 2))) (f : List (Fin 2) → W) :
    ((L.flatMap (fun w => [0 :: w, 1 :: w])).map f).sum =
      (L.map (fun w => f (0 :: w) + f (1 :: w))).sum := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih]

private theorem sum_map_nonneg_of_mem {W : Type*} {L : List W} {f : W → ℝ}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    exact add_nonneg (h x List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem x hz)))

private theorem le_sum_map_of_mem_nonneg {W : Type*} {L : List W} {f : W → ℝ} {x : W}
    (hx : x ∈ L) (h : ∀ y ∈ L, 0 ≤ f y) : f x ≤ (L.map f).sum := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    have hL (z : W) (hz : z ∈ L) : 0 ≤ f z := h z (List.mem_cons_of_mem y hz)
    change f x ≤ f y + (L.map f).sum
    rcases List.mem_cons.mp hx with rfl | hl
    · exact le_add_of_nonneg_right (sum_map_nonneg_of_mem hL)
    · exact (ih hl hL).trans (le_add_of_nonneg_left (h y List.mem_cons_self))

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
theorem covariantWordEnergy_nonneg
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (u : Torus2 → E) (k : ℕ) (x : Torus2) :
    0 ≤ covariantWordEnergy act A u k x :=
  sum_map_nonneg_of_mem (fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
theorem norm_sq_covariantDerivativeWord_le_energy
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E)
    (x : Torus2) (w : List (Fin 2)) :
    ‖covariantDerivativeWord act A u w x‖ ^ 2 ≤ covariantWordEnergy act A u w.length x :=
  le_sum_map_of_mem_nonneg (f := fun w => ‖covariantDerivativeWord act A u w x‖ ^ 2)
    (mem_covariantDerivativeWords_iff.mpr rfl) (fun _ _ => sq_nonneg _)

private theorem differentiable_torusPartial_word_lift {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    Differentiable ℝ (torusPartial j f ∘ torusProj) := by
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)

private theorem flatLap_word_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (x : Torus2) :
    flatLap (fun z => f z + g z) x = flatLap f x + flatLap g x := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  change torusPartial j (torusPartial j (f + g)) x = _
  rw [funext h]
  exact torusPartial_add_lift (differentiable_torusPartial_word_lift hf j)
    (differentiable_torusPartial_word_lift hg j) j x

private theorem hasDerivAt_sum_map_flatLap {W : Type*} (L : List W)
    (f : W → ℝ → Torus2 → ℝ) (G H : W → ℝ) (r : ℝ) (x : Torus2)
    (hf : ∀ w, ContDiff ℝ 2 (f w r ∘ torusProj))
    (hd : ∀ w, HasDerivAt (fun t => f w t x) (flatLap (f w r) x + 2 * G w - 2 * H w) r) :
    HasDerivAt (fun t => (L.map (fun w => f w t x)).sum)
      (flatLap (fun z => (L.map (fun w => f w r z)).sum) x +
        2 * (L.map G).sum - 2 * (L.map H).sum) r := by
  have hSmooth (L' : List W) :
      ContDiff ℝ 2 ((fun z => (L'.map (fun w => f w r z)).sum) ∘ torusProj) := by
    induction L' with
    | nil => exact contDiff_const
    | cons w L' ih => exact (hf w).add ih
  induction L with
  | nil =>
    simpa [flatLap, torusPartial] using (hasDerivAt_const r (c := (0 : ℝ)))
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [flatLap_word_add (hf w) (hSmooth L)]
    have hsum := HasDerivAt.add (hd w) ih
    exact hsum.congr_deriv (by ring)

/-- The exact parabolic Bochner identity for the sum of squared derivatives
at any order. The next-order energy is the full dissipative term. -/
theorem hasDerivAt_covariantWordEnergy_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u)
    (k : ℕ) {r : ℝ} (hr : r ∈ Ioo a b) (x : Torus2) :
    HasDerivAt (fun v => covariantWordEnergy act (B v) (u v) k x)
      (flatLap (covariantWordEnergy act (B r) (u r) k) x +
        2 * covariantWordForcingWork S act (B r) (u r) k x -
        2 * covariantWordEnergy act (B r) (u r) (k + 1) x) r := by
  let U (w : List (Fin 2)) (t : ℝ) := covariantDerivativeWord act (B t) (u t) w
  let G (w : List (Fin 2)) := inner ℝ (U w r x) (scalarHeatWordForcing S act (B r) (u r) w x)
  let H (w : List (Fin 2)) := ∑ j : Fin 2, ‖U (j :: w) r x‖ ^ 2
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (wordLift B) (Icc a b ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2.trans hb⟩, hp.2⟩)
  have hA : ContDiff ℝ 1 (B r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := B) hBs (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hU (w : List (Fin 2)) : ContDiff ℝ 2 (U w r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := U w) (contDiffOn_covariantDerivativeWord act hab hBs hu.1 w)
      (Ioo_subset_Icc_self hr)).of_le (by simp)
  have hd (w : List (Fin 2)) : HasDerivAt (fun t => ‖U w t x‖ ^ 2)
      (flatLap (fun z => ‖U w r z‖ ^ 2) x + 2 * G w - 2 * H w) r := by
    have hP := hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
      S act hact ha hab hb hB hu w hr x
    have h := hasDerivAt_norm_sq_covHeat_of_skew act hskew hA (hU w) x hP
    rw [add_sub_cancel_left] at h
    exact h
  have hH : covariantWordEnergy act (B r) (u r) (k + 1) x =
      ((covariantDerivativeWords k).map H).sum := by
    simp only [covariantWordEnergy, covariantDerivativeWords, sum_word_cons, H, Fin.sum_univ_two, U]
  rw [hH]
  exact hasDerivAt_sum_map_flatLap (covariantDerivativeWords k)
    (fun w t z => ‖U w t z‖ ^ 2) G H r x
    (fun w => (hU w).norm_sq (𝕜 := ℝ)) hd

/-- The exact energy identity on an interior time of a positive-gap slab
for a column of the actual scalar kernel. -/
theorem hasDerivAt_covariantWordEnergy_isCovHeatKernel_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y x : Torus2) (v : E) (k : ℕ) {r : ℝ} (hr : r ∈ Ioo a b) :
    let u := fun t z => p s y t z v
    HasDerivAt (fun t => covariantWordEnergy act (B t) (u t) k x)
      (flatLap (covariantWordEnergy act (B r) (u r) k) x +
        2 * covariantWordForcingWork S act (B r) (u r) k x -
        2 * covariantWordEnergy act (B r) (u r) (k + 1) x) r := by
  intro u
  have ha := hs.trans hsa
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (wordLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨ha.trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa hab hb hBa hp y v
  exact hasDerivAt_covariantWordEnergy_of_isYMFlowOn S act hact hskew ha hab hb hB hu k hr x

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem covariantDerivativeWord_zero (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (w : List (Fin 2)) :
    covariantDerivativeWord act A (fun _ => 0) w = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [covariantDerivativeWord, ih]
    funext x
    simp [covD, torusPartial]

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem covariantDerivativeWord_neg (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (w : List (Fin 2)) :
    covariantDerivativeWord act A (fun z => -u z) w =
      fun z => -covariantDerivativeWord act A u w z := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [covariantDerivativeWord, ih, covariantDerivativeWord]
    funext x
    simp [covD, torusPartial, deriv.fun_neg, add_comm]

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem norm_covariantDerivativeWord_le_sqrt_energy (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) (w : List (Fin 2)) :
    ‖covariantDerivativeWord act A u w x‖ ≤ Real.sqrt (covariantWordEnergy act A u w.length x) :=
  Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act A u x w)

private theorem norm_curvature_word_le (S : YMHSetting n 𝔨 V)
    (A : Torus2 → OneFormVal 𝔨) (i l : Fin 2) (w : List (Fin 2)) (x : Torus2) :
    ‖covariantDerivativeWord S.bracket A (fun z => curvature S A z i l) w x‖ ≤
      Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1) w.length x) := by
  let F (i l : Fin 2) (z : Torus2) := curvature S A z i l
  change ‖covariantDerivativeWord S.bracket A (F i l) w x‖ ≤
    Real.sqrt (covariantWordEnergy S.bracket A (F 0 1) w.length x)
  have hzero (i : Fin 2) : F i i = fun _ => 0 := funext (fun z => curvature_self S A z i)
  have hswap : F 1 0 = fun z => -F 0 1 z := funext (fun z => curvature_swap S A z 0 1)
  have h := norm_covariantDerivativeWord_le_sqrt_energy S.bracket A (F 0 1) x w
  fin_cases i <;> fin_cases l
  · change ‖covariantDerivativeWord S.bracket A (F 0 0) w x‖ ≤ _
    rw [hzero 0, covariantDerivativeWord_zero, norm_zero]
    exact Real.sqrt_nonneg _
  · exact h
  · change ‖covariantDerivativeWord S.bracket A (F 1 0) w x‖ ≤ _
    rwa [hswap, covariantDerivativeWord_neg, norm_neg]
  · change ‖covariantDerivativeWord S.bracket A (F 1 1) w x‖ ≤ _
    rw [hzero 1, covariantDerivativeWord_zero, norm_zero]
    exact Real.sqrt_nonneg _

/-- A single contraction is controlled by exactly its curvature order
and the complementary, positive field order. -/
theorem norm_covariantHeatContraction_evaluate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2)
    {w : List (Fin 2)} {D : CovariantHeatContraction} (hD : D ∈ scalarHeatCommutatorTerms w) :
    ‖D.evaluate S act A u x‖ ≤ 4 * ‖act.toContinuousBilinearMap‖ *
      Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1)
        D.curvatureWord.length x) *
      Real.sqrt (covariantWordEnergy act A u (w.length - D.curvatureWord.length) x) := by
  let F (l : Fin 2) :=
    covariantDerivativeWord S.bracket A (fun z => curvature S A z D.row l) D.curvatureWord x
  let U (l : Fin 2) :=
    covariantDerivativeWord act A u (D.sectionOuter ++ l :: D.sectionInner) x
  let f := Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1)
    D.curvatureWord.length x)
  let v := Real.sqrt (covariantWordEnergy act A u (w.length - D.curvatureWord.length) x)
  have hf (l : Fin 2) : ‖F l‖ ≤ f := norm_curvature_word_le S A D.row l D.curvatureWord x
  have hv (l : Fin 2) : ‖U l‖ ≤ v := by
    have h := norm_covariantDerivativeWord_le_sqrt_energy act A u x
      (D.sectionOuter ++ l :: D.sectionInner)
    have hlen : (D.sectionOuter ++ l :: D.sectionInner).length =
        w.length - D.curvatureWord.length := by
      have hh := (scalarHeatCommutatorTerms_orders hD l).2
      omega
    rwa [hlen] at h
  have h (l : Fin 2) : ‖act (F l) (U l)‖ ≤ ‖act.toContinuousBilinearMap‖ * f * v :=
    (act.toContinuousBilinearMap.le_opNorm₂ (F l) (U l)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf l) (norm_nonneg _)) (hv l)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  change ‖curvatureContraction act F U‖ ≤ 4 * ‖act.toContinuousBilinearMap‖ * f * v
  rw [curvatureContraction, Fin.sum_univ_two, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ 2 * (‖act (F 0) (U 0)‖ + ‖act (F 1) (U 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (‖act.toContinuousBilinearMap‖ * f * v + ‖act.toContinuousBilinearMap‖ * f * v) :=
      mul_le_mul_of_nonneg_left (add_le_add (h 0) (h 1)) (by norm_num)
    _ = _ := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem norm_sum_map_le_sum_map_of_mem
    {W : Type*} {L : List W} {f : W → E} {g : W → ℝ}
    (h : ∀ w ∈ L, ‖f w‖ ≤ g w) :
    ‖(L.map f).sum‖ ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h w List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem w ha))))

/-- Pointwise forcing bound with a distinct curvature weight for each term.
Equal contractions are summed with their exact multiplicities. -/
theorem norm_scalarHeatWordForcing_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) (w : List (Fin 2)) :
    ‖scalarHeatWordForcing S act A u w x‖ ≤ ((scalarHeatCommutatorTerms w).map (fun D =>
      4 * ‖act.toContinuousBilinearMap‖ *
        Real.sqrt (covariantWordEnergy S.bracket A (fun z => curvature S A z 0 1)
          D.curvatureWord.length x) *
        Real.sqrt (covariantWordEnergy act A u (w.length - D.curvatureWord.length) x))).sum :=
  norm_sum_map_le_sum_map_of_mem (fun _ hD => norm_covariantHeatContraction_evaluate_le
    S act A u x hD)

end Proofs
end YangMillsGlobal
