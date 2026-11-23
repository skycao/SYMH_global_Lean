module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord

import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Curvature2d

/-! # Elimination of time letters in covariant heat words

Internal helpers for issue #105, from `Yang-Mills_Global.tex` rev `54eeb35`, L3072–3090.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section TimeLetters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- An application uses the curvature interpretation of its first argument.
private inductive TimeExpr where
  | zero : TimeExpr
  | word : List (Fin 2) → TimeExpr
  | add : TimeExpr → TimeExpr → TimeExpr
  | smul : ℝ → TimeExpr → TimeExpr
  | apply : TimeExpr → TimeExpr → TimeExpr

namespace TimeExpr

private noncomputable def eval (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) :
    TimeExpr → (Torus2 → 𝔤) × (Torus2 → E)
  | .zero => (0, 0)
  | .word w => (covariantDerivativeWord S.bracket A (fun y => curvature S A y 0 1) w,
      covariantDerivativeWord act A u w)
  | .add e f => ((eval S act A u e).1 + (eval S act A u f).1,
      (eval S act A u e).2 + (eval S act A u f).2)
  | .smul c e => (c • (eval S act A u e).1, c • (eval S act A u e).2)
  | .apply e f => (fun x => S.bracket ((eval S act A u e).1 x) ((eval S act A u f).1 x),
      fun x => act ((eval S act A u e).1 x) ((eval S act A u f).2 x))

private def weightOfWord (b : Bool) (w : List (Fin 2)) : ℕ :=
  w.length + if b then 2 else 0

-- In the curvature interpretation each word leaf carries two extra orders.
private def Homogeneous : TimeExpr → Bool → ℕ → Prop
  | .zero, _, _ => True
  | .word w, b, d => weightOfWord b w = d
  | .add e f, b, d => Homogeneous e b d ∧ Homogeneous f b d
  | .smul _ e, b, d => Homogeneous e b d
  | .apply e f, b, d => ∃ i j, i + j = d ∧ Homogeneous e true i ∧ Homogeneous f b j

private def spatial (i : Fin 2) : TimeExpr → TimeExpr
  | .zero => .zero
  | .word w => .word (i :: w)
  | .add e f => .add (spatial i e) (spatial i f)
  | .smul c e => .smul c (spatial i e)
  | .apply e f => .add (.apply (spatial i e) f) (.apply e (spatial i f))

-- The row is zero on the diagonal, positive in row 0 and negative in row 1.
private def curvatureWord (i l : Fin 2) (w : List (Fin 2)) : TimeExpr :=
  if i = l then .zero else if i = 0 then .word w else .smul (-1) (.word w)

private def contraction (d : CovariantHeatContraction) : TimeExpr :=
  .smul 2 (.add
    (.apply (curvatureWord d.row 0 d.curvatureWord)
      (.word (d.sectionOuter ++ 0 :: d.sectionInner)))
    (.apply (curvatureWord d.row 1 d.curvatureWord)
      (.word (d.sectionOuter ++ 1 :: d.sectionInner))))

private def forcing : List CovariantHeatContraction → TimeExpr
  | [] => .zero
  | d :: ds => .add (contraction d) (forcing ds)

private def temporal : TimeExpr → TimeExpr
  | .zero => .zero
  | .word w => .add (.add (.word (0 :: 0 :: w)) (.word (1 :: 1 :: w)))
      (forcing (scalarHeatCommutatorTerms w))
  | .add e f => .add (temporal e) (temporal f)
  | .smul c e => .smul c (temporal e)
  | .apply e f => .add (.apply (temporal e) f) (.apply e (temporal f))

private theorem homogeneous_spatial (i : Fin 2) (e : TimeExpr) {b : Bool} {d : ℕ}
    (he : Homogeneous e b d) : Homogeneous (spatial i e) b (d + 1) := by
  induction e generalizing b d with
  | zero => trivial
  | word w =>
    change weightOfWord b (i :: w) = d + 1
    change weightOfWord b w = d at he
    simp only [weightOfWord, List.length_cons] at he ⊢
    omega
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
  | smul c e ih => exact ih he
  | apply e f ihe ihf =>
    obtain ⟨j, k, hjk, hj, hk⟩ := he
    exact ⟨⟨j + 1, k, by omega, ihe hj, hk⟩, ⟨j, k + 1, by omega, hj, ihf hk⟩⟩

private theorem homogeneous_curvatureWord (i l : Fin 2) (w : List (Fin 2)) :
    Homogeneous (curvatureWord i l w) true (w.length + 2) := by
  unfold curvatureWord
  split
  · trivial
  · split <;> rfl

private theorem homogeneous_forcing {b : Bool} (ds : List CovariantHeatContraction)
    (w : List (Fin 2)) (hds : ∀ d ∈ ds, d ∈ scalarHeatCommutatorTerms w) :
    Homogeneous (forcing ds) b (weightOfWord b w + 2) := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    have hd (l : Fin 2) := Proofs.scalarHeatCommutatorTerms_orders (hds d (by simp)) l
    refine ⟨⟨?_, ?_⟩, ih fun p hp => hds p (List.mem_cons_of_mem _ hp)⟩
    · refine ⟨d.curvatureWord.length + 2, weightOfWord b (d.sectionOuter ++ 0 :: d.sectionInner),
        ?_, homogeneous_curvatureWord _ _ _, rfl⟩
      have := (hd 0).2
      unfold weightOfWord
      omega
    · refine ⟨d.curvatureWord.length + 2, weightOfWord b (d.sectionOuter ++ 1 :: d.sectionInner),
        ?_, homogeneous_curvatureWord _ _ _, rfl⟩
      have := (hd 1).2
      unfold weightOfWord
      omega

private theorem homogeneous_temporal (e : TimeExpr) {b : Bool} {d : ℕ}
    (he : Homogeneous e b d) : Homogeneous (temporal e) b (d + 2) := by
  induction e generalizing b d with
  | zero => trivial
  | word w =>
    change weightOfWord b w = d at he
    subst d
    refine ⟨⟨?_, ?_⟩, homogeneous_forcing _ w fun _ h => h⟩ <;>
      simp [Homogeneous, weightOfWord, Nat.add_right_comm]
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
  | smul c e ih => exact ih he
  | apply e f ihe ihf =>
    obtain ⟨j, k, hjk, hj, hk⟩ := he
    exact ⟨⟨j + 2, k, by omega, ihe hj, hk⟩, ⟨j, k + 2, by omega, hj, ihf hk⟩⟩

section Evaluation

variable (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  {a T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → E}

private noncomputable abbrev evalAt (B : ℝ → Torus2 → OneFormVal 𝔤)
    (v : ℝ → Torus2 → E) (e : TimeExpr) (t : ℝ) := eval S act (B t) (v t) e

private theorem smooth_eval (haT : a < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
      (Icc a T ×ˢ univ)) (e : TimeExpr) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      (evalAt S act B v e p.1).1 (torusProj p.2)) (Icc a T ×ˢ univ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      (evalAt S act B v e p.1).2 (torusProj p.2)) (Icc a T ×ˢ univ) := by
  induction e with
  | zero => exact ⟨contDiffOn_const, contDiffOn_const⟩
  | word w =>
    have hF := Proofs.contDiffOn_curvature_torusLift S haT (m := (⊤ : ℕ∞))
      (by simpa using hB) 0 1
    exact ⟨Proofs.contDiffOn_covariantDerivativeWord S.bracket haT hB
        (u := fun r y => curvature S (B r) y 0 1) hF w,
      Proofs.contDiffOn_covariantDerivativeWord act haT hB hv w⟩
  | add e f ihe ihf => exact ⟨ihe.1.add ihf.1, ihe.2.add ihf.2⟩
  | smul c e ih => exact ⟨ih.1.const_smul c, ih.2.const_smul c⟩
  | apply e f ihe ihf =>
    exact ⟨(S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn ihe.1).clm_apply ihf.1,
      (act.toContinuousBilinearMap.contDiff.comp_contDiffOn ihe.1).clm_apply ihf.2⟩

private theorem eval_spatial
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (haT : a < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
      (Icc a T ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc a T) (i : Fin 2) (x : Torus2) (e : TimeExpr) :
    covD S.bracket (B t) i (evalAt S act B v e t).1 x =
      (evalAt S act B v (spatial i e) t).1 x ∧
    covD act (B t) i (evalAt S act B v e t).2 x =
      (evalAt S act B v (spatial i e) t).2 x := by
  let ev := eval S act (B t) (v t)
  change covD S.bracket (B t) i (ev e).1 x = (ev (spatial i e)).1 x ∧
    covD act (B t) i (ev e).2 x = (ev (spatial i e)).2 x
  have hF (p : TimeExpr) : Differentiable ℝ ((ev p).1 ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun r => (evalAt S act B v p r).1)
      (smooth_eval S act haT hB hv p).1 ht).differentiable (by simp)
  have hU (p : TimeExpr) : Differentiable ℝ ((ev p).2 ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun r => (evalAt S act B v p r).2)
      (smooth_eval S act haT hB hv p).2 ht).differentiable (by simp)
  induction e with
  | zero => simp [ev, eval, spatial, covD, torusPartial]
  | word w => exact ⟨rfl, rfl⟩
  | add e f ihe ihf =>
    constructor
    · change covD S.bracket (B t) i (fun y => (ev e).1 y + (ev f).1 y) x = _
      rw [Proofs.covD_add_of_differentiable S.bracket (B t) (hF e) (hF f), ihe.1, ihf.1]
      rfl
    · change covD act (B t) i (fun y => (ev e).2 y + (ev f).2 y) x = _
      rw [Proofs.covD_add_of_differentiable act (B t) (hU e) (hU f), ihe.2, ihf.2]
      rfl
  | smul c e ih =>
    simp only [ev, covD, torusPartial] at ih
    simp only [ev, eval, spatial, covD, torusPartial, Pi.smul_apply,
      deriv_fun_const_smul_field, map_smul, ← smul_add, ih.1, ih.2, and_self]
  | apply e f ihe ihf =>
    constructor
    · change covD S.bracket (B t) i (fun y => S.bracket ((ev e).1 y) ((ev f).1 y)) x = _
      rw [covD_act_apply S S.bracket S.bracket_act (B t) (hF e) (hF f), ihe.1, ihf.1]
      rfl
    · change covD act (B t) i (fun y => act ((ev e).1 y) ((ev f).2 y)) x = _
      rw [covD_act_apply S act hact (B t) (hF e) (hU f), ihe.1, ihf.2]
      rfl

omit [FiniteDimensional ℝ E] in
private theorem eval_curvatureWord (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (i l : Fin 2) (w : List (Fin 2)) (x : Torus2) :
    (eval S act A u (curvatureWord i l w)).1 x =
      covariantDerivativeWord S.bracket A (fun y => curvature S A y i l) w x := by
  have hzero (q : List (Fin 2)) :
      covariantDerivativeWord S.bracket A (fun _ => 0) q = 0 := by
    induction q with
    | nil => rfl
    | cons j q ih =>
      funext y
      simp only [covariantDerivativeWord, ih, covD, torusPartial, Pi.zero_apply, deriv_const,
        map_zero, add_zero]
  have hneg (q : List (Fin 2)) (f : Torus2 → 𝔤) :
      covariantDerivativeWord S.bracket A (fun y => -f y) q =
        fun y => -covariantDerivativeWord S.bracket A f q y := by
    induction q with
    | nil => rfl
    | cons j q ih =>
      funext y
      simp only [covariantDerivativeWord, ih, covD, torusPartial, deriv.fun_neg, map_neg, neg_add]
  fin_cases i <;> fin_cases l
  · change (eval S act A u .zero).1 x =
      covariantDerivativeWord S.bracket A (fun y => curvature S A y 0 0) w x
    simp only [eval, Pi.zero_apply, curvature_self, hzero]
  · rfl
  · change (eval S act A u (.smul (-1) (.word w))).1 x =
      covariantDerivativeWord S.bracket A (fun y => curvature S A y 1 0) w x
    simp only [eval, neg_one_smul, Pi.neg_apply, curvature_swap S A _ 0 1, hneg]
  · change (eval S act A u .zero).1 x =
      covariantDerivativeWord S.bracket A (fun y => curvature S A y 1 1) w x
    simp only [eval, Pi.zero_apply, curvature_self, hzero]

omit [FiniteDimensional ℝ E] in
private theorem eval_forcing (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (ds : List CovariantHeatContraction) (x : Torus2) :
    (eval S act A u (forcing ds)).1 x =
      (ds.map fun d => d.evaluate S S.bracket A (fun y => curvature S A y 0 1) x).sum ∧
    (eval S act A u (forcing ds)).2 x = (ds.map fun d => d.evaluate S act A u x).sum := by
  induction ds with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    simp only [forcing, contraction, eval, Pi.add_apply, Pi.smul_apply, List.map_cons,
      List.sum_cons, CovariantHeatContraction.evaluate, curvatureContraction, Fin.sum_univ_two,
      eval_curvatureWord, ih.1, ih.2, and_self]

private theorem eval_temporal
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (ha : 0 < a) (haT : a < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hv : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v)
    (e : TimeExpr) (t : ℝ) (ht : t ∈ Ioo a T) (x : Torus2) :
    HasDerivAt (fun r => (evalAt S act B v e r).1 x)
      ((evalAt S act B v (temporal e) t).1 x) t ∧
    HasDerivAt (fun r => (evalAt S act B v e r).2 x)
      ((evalAt S act B v (temporal e) t).2 x) t := by
  induction e with
  | zero => exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  | word w =>
    have hF := isClassicalSolOn_curvature01 S ha haT le_rfl hB
    have h₁ := Proofs.hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
      S S.bracket S.bracket_act ha haT le_rfl hB hF w ht x
    have h₂ := Proofs.hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
      S act hact ha haT le_rfl hB hv w ht x
    have hf := eval_forcing S act (B t) (v t) (scalarHeatCommutatorTerms w) x
    constructor
    · simpa only [evalAt, temporal, eval, Pi.add_apply, hf.1, covLap, Fin.sum_univ_two,
        scalarHeatWordForcing, covariantDerivativeWord] using h₁
    · simpa only [evalAt, temporal, eval, Pi.add_apply, hf.2, covLap, Fin.sum_univ_two,
        scalarHeatWordForcing, covariantDerivativeWord] using h₂
  | add e f ihe ihf => exact ⟨ihe.1.add ihf.1, ihe.2.add ihf.2⟩
  | smul c e ih => exact ⟨ih.1.const_smul c, ih.2.const_smul c⟩
  | apply e f ihe ihf =>
    constructor
    · simpa only [evalAt, temporal, eval, Pi.add_apply, Function.comp_apply,
        LinearMap.toContinuousBilinearMap_apply] using
        (S.bracket.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt t ihe.1).clm_apply ihf.1
    · simpa only [evalAt, temporal, eval, Pi.add_apply, Function.comp_apply,
        LinearMap.toContinuousBilinearMap_apply] using
        (act.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt t ihe.1).clm_apply ihf.2

private theorem eval_temporal_within
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (ha : 0 < a) (haT : a < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hv : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v)
    (e : TimeExpr) (t : ℝ) (ht : t ∈ Ioc a T) (x : Torus2) :
    HasDerivWithinAt (fun r => (evalAt S act B v e r).2 x)
      ((evalAt S act B v (temporal e) t).2 x) (Ioc 0 T) t := by
  let U (p : TimeExpr) (r : ℝ) := (evalAt S act B v p r).2 x
  have hD (r : ℝ) (hr : r ∈ Ioo a T) : HasDerivAt (U e) (U (temporal e) r) r :=
    (eval_temporal S act hact ha haT hB hv e r hr x).2
  rcases ht.2.eq_or_lt with hEq | hlt
  · have hBslab := hB.1.mono (prod_mono_left
        (show Icc a T ⊆ Ioc (0 : ℝ) T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩))
    have hC (p : TimeExpr) : ContinuousOn (U p) (Icc a T) := by
      obtain ⟨ξ, hξ⟩ := torusProj_surjective x
      have hSlice : MapsTo (fun r : ℝ => (r, ξ)) (Icc a T)
          (Icc a T ×ˢ (univ : Set (Fin 2 → ℝ))) := fun _ hr => ⟨hr, mem_univ _⟩
      simpa only [U, Function.comp_def, id_eq, hξ] using
        (smooth_eval S act haT hBslab hv.1 p).2.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hSlice
    have hT : T ∈ Icc a T := ⟨haT.le, le_rfl⟩
    have hNear : Ioo a T ∈ 𝓝[<] T := Ioo_mem_nhdsLT haT
    have hLimit : Tendsto (fun r => deriv (U e) r) (𝓝[<] T) (𝓝 (U (temporal e) T)) := by
      apply ((hC (temporal e) T hT).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset hNear Ioo_subset_Icc_self))).congr'
      filter_upwards [hNear] with r hr
      exact (hD r hr).deriv.symm
    have hdt := hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
      ((hC e T hT).mono Ioo_subset_Icc_self) hNear hLimit
    subst t
    exact hdt.mono fun _ hr => hr.2
  · exact (hD t ⟨ht.1, hlt⟩).hasDerivWithinAt

private def ofWord : List (Option (Fin 2)) → TimeExpr
  | [] => .word []
  | none :: w => temporal (ofWord w)
  | some i :: w => spatial i (ofWord w)

private theorem homogeneous_ofWord (w : List (Option (Fin 2))) :
    Homogeneous (ofWord w) false (parabolicOrder w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | none =>
      simpa only [parabolicOrder_cons, Option.elim_none, Nat.add_comm, ofWord] using
        homogeneous_temporal (ofWord w) ih
    | some i =>
      simpa only [parabolicOrder_cons, Option.elim_some, Nat.add_comm, ofWord] using
        homogeneous_spatial i (ofWord w) ih

private theorem eval_ofWord
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (ha : 0 < a) (haT : a < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hv : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v)
    (w : List (Option (Fin 2))) (t : ℝ) (ht : t ∈ Ioc a T) :
    spaceTimeDerivativeWord act B T v w t = (evalAt S act B v (ofWord w) t).2 := by
  induction w generalizing t with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | some i =>
      have hBslab := hB.1.mono (prod_mono_left
        (show Icc a T ⊆ Ioc (0 : ℝ) T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩))
      funext x
      change covD act (B t) i (spaceTimeDerivativeWord act B T v w t) x = _
      rw [ih t ht]
      exact (eval_spatial S act hact haT hBslab hv.1 t ⟨ht.1.le, ht.2⟩ i x (ofWord w)).2
    | none =>
      have ht₀ : t ∈ Ioc (0 : ℝ) T := ⟨ha.trans ht.1, ht.2⟩
      funext x
      have heq : (fun r => spaceTimeDerivativeWord act B T v w r x) =ᶠ[𝓝[Ioc 0 T] t]
          (fun r => (evalAt S act B v (ofWord w) r).2 x) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with r hr hr₀
        exact congrFun (ih r ⟨hr, hr₀.2⟩) x
      have hd := eval_temporal_within S act hact ha haT hB hv (ofWord w) t ht x
      exact (hd.congr_of_eventuallyEq_of_mem heq ht₀).derivWithin (uniqueDiffOn_Ioc 0 T t ht₀)

end Evaluation

private noncomputable def normEval (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) (e : TimeExpr) (b : Bool) : ℝ :=
  if b then ‖(eval S act A u e).1 x‖ else ‖(eval S act A u e).2 x‖

private noncomputable def majorant (P W : ℝ) (b : Bool) (d : ℕ) : ℝ :=
  P ^ d * if b then 1 else W

private theorem exists_normEval_le (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (e : TimeExpr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2)
      {P W : ℝ} (m : ℕ),
      (∀ b w, weightOfWord b w ≤ m →
        normEval S act A u x (.word w) b ≤ majorant P W b (weightOfWord b w)) →
      ∀ b d, Homogeneous e b d → d ≤ m → normEval S act A u x e b ≤ C * majorant P W b d := by
  let L := max ‖S.bracket.toContinuousBilinearMap‖ ‖act.toContinuousBilinearMap‖
  have hL : 0 ≤ L := (norm_nonneg S.bracket.toContinuousBilinearMap).trans (le_max_left _ _)
  induction e with
  | zero =>
    refine ⟨0, le_rfl, fun A u x P W m hleaf b d hd hm => ?_⟩
    cases b <;> simp [normEval, eval]
  | word w =>
    refine ⟨1, zero_le_one, fun A u x P W m hleaf b d hd hm => ?_⟩
    change weightOfWord b w = d at hd
    subst d
    simpa only [one_mul] using hleaf b w hm
  | add e f ihe ihf =>
    obtain ⟨C, hC, hE⟩ := ihe
    obtain ⟨D, hD, hF⟩ := ihf
    refine ⟨C + D, add_nonneg hC hD, fun A u x P W m hleaf b d hd hm => ?_⟩
    have hadd : normEval S act A u x (.add e f) b ≤
        normEval S act A u x e b + normEval S act A u x f b := by
      cases b <;> exact norm_add_le _ _
    rw [add_mul]
    exact hadd.trans (add_le_add (hE A u x m hleaf b d hd.1 hm)
      (hF A u x m hleaf b d hd.2 hm))
  | smul c e ih =>
    obtain ⟨C, hC, hE⟩ := ih
    refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, fun A u x P W m hleaf b d hd hm => ?_⟩
    have hsmul : normEval S act A u x (.smul c e) b = |c| * normEval S act A u x e b := by
      cases b <;> simp [normEval, eval, norm_smul, Real.norm_eq_abs]
    rw [hsmul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE A u x m hleaf b d hd hm) (abs_nonneg _)
  | apply e f ihe ihf =>
    obtain ⟨C, hC, hE⟩ := ihe
    obtain ⟨D, hD, hF⟩ := ihf
    refine ⟨L * C * D, mul_nonneg (mul_nonneg hL hC) hD,
      fun A u x P W m hleaf b d hd hm => ?_⟩
    obtain ⟨i, j, rfl, hi, hj⟩ := hd
    have harg₁ := hE A u x m hleaf true i hi (by omega)
    have harg₂ := hF A u x m hleaf b j hj (by omega)
    have hmul : majorant P W true i * majorant P W b j = majorant P W b (i + j) := by
      simp only [majorant, ite_true, mul_one, pow_add, mul_assoc]
    calc
      normEval S act A u x (.apply e f) b ≤
          L * (C * majorant P W true i) * (D * majorant P W b j) := by
        cases b
        · exact act.toContinuousBilinearMap.le_of_opNorm₂_le_of_le (le_max_right _ _) harg₁ harg₂
        · exact S.bracket.toContinuousBilinearMap.le_of_opNorm₂_le_of_le
            (le_max_left _ _) harg₁ harg₂
      _ = L * C * D * (majorant P W true i * majorant P W b j) := by ring
      _ = _ := by rw [hmul]

end TimeExpr

/-- Internal (GB3; bound form of `prelim:lem-space-time-derivatives-covariant-heat`, L3072–3090,
as used at L8704–8706 and L8469–8475). Let `v` solve `(∂_t − Δ_B) v = 0` classically on
`[a, T]`, `B` a Yang–Mills flow on `(0, T]`, and `t ∈ (a, T]`. If at the time `t` the spatial
words of `F₀₁` of length `j ≤ m` are bounded by `K R^{j+2}` and those of `v` by `W R^j`
(`R ∼ t^{−1/2}` in applications), then every space-time word of parabolic order `m` of `v` at `t`
is bounded by `C (1 + K)^m W R^m`, with `C` depending only on `m`, `S` and `act`.
Proof plan (the identity of L3083–3087 by induction on the number of time letters): an
expression language whose leaves are `covariantDerivativeWord act (B t) (v t) u` and
`covariantDerivativeWord S.bracket (B t) (F_{il}(t)) u`, and whose nodes are `act`, `S.bracket`
and `curvatureContraction`; it is closed under `covD` (product rule, `covD_bilin_apply`) and under
`∂_t` (product rule and the exact word equations
`Proofs.hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn` for `v` and, with
`isClassicalSolOn_curvature01`, for `F₀₁`; `covLap = Σ_j ∇_j ∇_j`). Each node carries a parabolic
weight (`∂_t` adds 2, `∇` adds 1, an `F` leaf of length `j` has weight `j + 2`); the bound is by
structural induction (`Proofs.norm_scalarHeatWordForcing_le` pattern). At `t = T` the
`derivWithin (Ioc 0 T)` is the left derivative (continuity of both sides). Suggested split:
GB3a expression language, evaluation and weighted bound (~300 lines); GB3b closure under `covD`
and `∂_t` (~400 lines); GB3c `spaceTimeDerivativeWord = eval` and this bound (~200 lines).
Also needed in this form (with `v` a kernel column) for `lemma:qB-mixed-all-derivatives`
(L8469–8475); the `𝔮_B` variant adds a zeroth-order curvature term (`covLapCurv`).

Proof note: true. Every term of the identity is homogeneous of parabolic weight `m`; an
`F` leaf of length `c` has weight `c + 2 ≤ m` and at most `m / 2` such leaves occur, so
`K^ℓ ≤ (1 + K)^m`. Words at `t ∈ (a, T]` only see `v` on a relative neighbourhood of `t` in
`Ioc 0 T`, so `Icc a T` suffices; non-vacuous (`B = 0`, `v = 0`, or `v` constant with `B = 0`).
Notes: (i) `isClassicalSolOn_curvature01` is now proved in `LocalTheory/CurvaturePointwise.lean`
(import it). (ii) Only `F` words of length
`j ≤ m − 2` occur; the hypothesis could optionally be weakened to `∀ j, j + 2 ≤ m → …` (strictly
stronger lemma, same proof); as stated it is still dischargeable since `Λ_T` contains `𝓕_{T,100}`.
(iii) The one-time-letter cases are on main:
`Proofs.spaceTimeDerivativeWord_cons_none_map_some_of_isClassicalSolOn`
(`Heat/RoughStartTemporalWords.lean:76`, including the `t = T` left-derivative argument) and
`Proofs.spaceTimeDerivativeWord_map_some_append_none_of_isClassicalSolOn`
(`Heat/RoughStartSpatialTimeSmoothing.lean:26`); reuse them. For `act = ρ_*`, `hact` is
`S.ρStar_act` (`Prelim/CovariantCommutators.lean:46`). -/
theorem exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → 0 < a → a < T →
      ∀ {v : ℝ → Torus2 → E}, IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v →
      ∀ {t : ℝ}, t ∈ Ioc a T → ∀ {K W R : ℝ}, 0 ≤ K → 0 ≤ W → 0 < R →
      (∀ j ≤ m, ∀ z : Torus2, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord S.bracket (B t) (fun y => curvature S (B t) y 0 1) u z‖).sum ≤
        K * R ^ (j + 2)) →
      (∀ j ≤ m, ∀ z : Torus2, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord act (B t) (v t) u z‖).sum ≤ W * R ^ j) →
      ∀ x : Torus2, ((spaceTimeWords m).map fun w =>
          ‖spaceTimeDerivativeWord act B T v w t x‖).sum ≤ C * (1 + K) ^ m * W * R ^ m := by
  let C (w : List (Option (Fin 2))) := Classical.choose
    (TimeExpr.exists_normEval_le S act (TimeExpr.ofWord w))
  have hC (w : List (Option (Fin 2))) :=
    Classical.choose_spec (TimeExpr.exists_normEval_le S act (TimeExpr.ofWord w))
  let D := ((spaceTimeWords m).map C).sum
  have hD : 0 ≤ D := List.sum_nonneg fun r hr => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact (hC w).1
  refine ⟨1 + D, by linarith, ?_⟩
  intro a T B hB ha haT v hv t ht K W R hK hW hR hF hV x
  let P := (1 + K) * R
  have hK₁ : 1 ≤ 1 + K := by linarith
  have hP : 0 ≤ P := mul_nonneg (zero_le_one.trans hK₁) hR.le
  have hsingle (f : List (Fin 2) → ℝ) (hf : ∀ q, 0 ≤ f q) (w : List (Fin 2)) :
      f w ≤ ((covariantDerivativeWords w.length).map f).sum := by
    apply List.single_le_sum
    · intro r hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      exact hf q
    · exact List.mem_map_of_mem (Proofs.mem_covariantDerivativeWords_iff.mpr rfl)
  have hleaf (b : Bool) (w : List (Fin 2)) (hw : TimeExpr.weightOfWord b w ≤ m) :
      TimeExpr.normEval S act (B t) (v t) x (.word w) b ≤
        TimeExpr.majorant P W b (TimeExpr.weightOfWord b w) := by
    cases b
    · have hw' : w.length ≤ m := hw
      let f (q : List (Fin 2)) := covariantDerivativeWord act (B t) (v t) q x
      have h := (hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans (hV w.length hw' x)
      have hpow : R ^ w.length ≤ (1 + K) ^ w.length * R ^ w.length :=
        le_mul_of_one_le_left (pow_nonneg hR.le _) (one_le_pow₀ hK₁)
      change ‖f w‖ ≤ P ^ w.length * W
      rw [show P = (1 + K) * R from rfl, mul_pow]
      exact h.trans ((mul_comm W _).le.trans (mul_le_mul_of_nonneg_right hpow hW))
    · have hw' : w.length ≤ m := by
        change w.length + 2 ≤ m at hw
        omega
      let f (q : List (Fin 2)) :=
        covariantDerivativeWord S.bracket (B t) (fun y => curvature S (B t) y 0 1) q x
      have h := (hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans (hF w.length hw' x)
      have hKpow : K ≤ (1 + K) ^ (w.length + 2) :=
        (by linarith : K ≤ 1 + K).trans (le_self_pow₀ hK₁ (by omega))
      change ‖f w‖ ≤ P ^ (w.length + 2) * 1
      rw [mul_one, show P = (1 + K) * R from rfl, mul_pow]
      exact h.trans (mul_le_mul_of_nonneg_right hKpow (pow_nonneg hR.le _))
  have hword (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords m) :
      ‖spaceTimeDerivativeWord act B T v w t x‖ ≤ C w * (P ^ m * W) := by
    have horder := (mem_spaceTimeWords_iff m w).mp hw
    have hhom := TimeExpr.homogeneous_ofWord w
    rw [horder] at hhom
    rw [TimeExpr.eval_ofWord S act hact ha haT hB hv w t ht]
    exact (hC w).2 (B t) (v t) x m hleaf false m hhom le_rfl
  calc
    _ ≤ ((spaceTimeWords m).map fun w => C w * (P ^ m * W)).sum := List.sum_le_sum hword
    _ = D * (P ^ m * W) := List.sum_map_mul_right (spaceTimeWords m) C (P ^ m * W)
    _ ≤ (1 + D) * (P ^ m * W) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hP _) hW)
    _ = (1 + D) * (1 + K) ^ m * W * R ^ m := by
      simp only [P, mul_pow]
      ring

end TimeLetters

end YangMillsGlobal

end
