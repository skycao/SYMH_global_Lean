module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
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

section ScalarTimeLetters

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- B4. Pointwise version of the wave-5 scalar time-letter estimate.
Proof note: PASS. Strict generalisation of `exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled`
(`TimeLetterElimination.lean:496`), whose proof uses `hF`/`hV` only at `x` (`hleaf`); the old
theorem should become a corollary. Consumer qB-mixed is BLOCKED on #101. -/
theorem exists_sum_norm_spaceTimeDerivativeWord_le_of_scaled_at (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y z, act (S.bracket X Y) z = act X (act Y z) - act Y (act X z)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → 0 < a → a < T →
      ∀ {v : ℝ → Torus2 → E}, IsClassicalSolOn (fun r => covLap act (B r)) (Icc a T) v →
      ∀ {t : ℝ}, t ∈ Ioc a T → ∀ (x : Torus2) {K W R : ℝ}, 0 ≤ K → 0 ≤ W → 0 < R →
      (∀ j ≤ m, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord S.bracket (B t) (fun y => curvature S (B t) y 0 1) u x‖).sum ≤
        K * R ^ (j + 2)) →
      (∀ j ≤ m, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord act (B t) (v t) u x‖).sum ≤ W * R ^ j) →
      ((spaceTimeWords m).map fun w =>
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
  intro a T B hB ha haT v hv t ht x K W R hK hW hR hF hV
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
      have h :=
        (hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans (hV w.length hw')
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
      have h :=
        (hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans (hF w.length hw')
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

end ScalarTimeLetters

-- A row of expressions has one scalar expression for each input component. Splitting
-- the row lets us retain the scalar calculus when the potential changes components.
private abbrev CurvTimeRow := Fin 2 → TimeExpr

namespace CurvTimeRow

private def spatial (k : Fin 2) (e : CurvTimeRow) : CurvTimeRow :=
  fun j => TimeExpr.spatial k (e j)

private def potential (i j : Fin 2) : TimeExpr :=
  .smul 2 (.apply (TimeExpr.curvatureWord i j []) (.word []))

-- Each monomial has one section leaf. Replace that leaf by its spatial word on the
-- potential, leaving the curvature factors intact.
private def replaceSection (p : TimeExpr) : TimeExpr → TimeExpr
  | .zero => .zero
  | .word w => w.foldr TimeExpr.spatial p
  | .add e f => .add (replaceSection p e) (replaceSection p f)
  | .smul c e => .smul c (replaceSection p e)
  | .apply e f => .apply e (replaceSection p f)

private def temporal (e : CurvTimeRow) (j : Fin 2) : TimeExpr :=
  .add (TimeExpr.temporal (e j))
    (.add (replaceSection (potential 0 j) (e 0)) (replaceSection (potential 1 j) (e 1)))

private def ofWord : List (Option (Fin 2)) → Fin 2 → CurvTimeRow
  | [], i => fun j => if i = j then .word [] else .zero
  | some k :: w, i => spatial k (ofWord w i)
  | none :: w, i => temporal (ofWord w i)

private theorem homogeneous_replaceSection (p e : TimeExpr) {d : ℕ}
    (hp : p.Homogeneous false 2) (he : e.Homogeneous false d) :
    (replaceSection p e).Homogeneous false (d + 2) := by
  induction e generalizing d with
  | zero => trivial
  | word w =>
    change w.length = d at he
    subst d
    change (w.foldr TimeExpr.spatial p).Homogeneous false (w.length + 2)
    induction w with
    | nil => exact hp
    | cons k w ih =>
      simpa only [List.foldr_cons, List.length_cons, Nat.add_right_comm] using
        TimeExpr.homogeneous_spatial k _ ih
  | add e f ihe ihf => exact ⟨ihe he.1, ihf he.2⟩
  | smul c e ih => exact ih he
  | apply e f _ ihf =>
    obtain ⟨k, l, hkl, hk, hl⟩ := he
    exact ⟨k, l + 2, by omega, hk, ihf hl⟩

private theorem homogeneous_ofWord (w : List (Option (Fin 2))) (i j : Fin 2) :
    (ofWord w i j).Homogeneous false (parabolicOrder w) := by
  have hp (k l : Fin 2) : (potential k l).Homogeneous false 2 :=
    ⟨2, 0, rfl, TimeExpr.homogeneous_curvatureWord _ _ _, rfl⟩
  induction w generalizing j with
  | nil =>
    by_cases h : i = j <;> simp [ofWord, h, parabolicOrder, TimeExpr.Homogeneous,
      TimeExpr.weightOfWord]
  | cons l w ih =>
    cases l with
    | some k =>
      simpa only [parabolicOrder_cons, Option.elim_some, Nat.add_comm, ofWord, spatial] using
        TimeExpr.homogeneous_spatial k _ (ih j)
    | none =>
      rw [parabolicOrder_cons, Option.elim_none, Nat.add_comm]
      exact ⟨TimeExpr.homogeneous_temporal _ (ih j),
        homogeneous_replaceSection _ _ (hp 0 j) (ih 0),
        homogeneous_replaceSection _ _ (hp 1 j) (ih 1)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
  {a T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → OneFormVal E}

private noncomputable abbrev evalTerm (B : ℝ → Torus2 → OneFormVal 𝔤)
    (v : ℝ → Torus2 → OneFormVal E) (j : Fin 2) (e : TimeExpr) (t : ℝ) :=
  TimeExpr.evalAt S act B (fun r x => v r x j) e t

private noncomputable def evalRow (B : ℝ → Torus2 → OneFormVal 𝔤)
    (v : ℝ → Torus2 → OneFormVal E) (e : CurvTimeRow) (t : ℝ) (x : Torus2) : E :=
  (evalTerm S act B v 0 (e 0) t).2 x + (evalTerm S act B v 1 (e 1) t).2 x

omit [FiniteDimensional ℝ E] in
private theorem eval_fst_independent (A : Torus2 → OneFormVal 𝔤) (u u' : Torus2 → E)
    (e : TimeExpr) : (TimeExpr.eval S act A u e).1 = (TimeExpr.eval S act A u' e).1 := by
  induction e with
  | zero => rfl
  | word w => rfl
  | add e f ihe ihf => simp only [TimeExpr.eval, ihe, ihf]
  | smul c e ih => simp only [TimeExpr.eval, ih]
  | apply e f ihe ihf => simp only [TimeExpr.eval, ihe, ihf]

section Evaluation

variable (haT : a < T)
  (hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
    (Icc a T ×ˢ univ))
  (hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2))
    (Icc a T ×ˢ univ))

include haT hBs hv in
private theorem smooth_evalRow (e : CurvTimeRow) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      evalRow S act B v e p.1 (torusProj p.2)) (Icc a T ×ˢ univ) :=
  let hs (j : Fin 2) := TimeExpr.smooth_eval S act haT hBs
    (v := fun r x => v r x j) ((contDiffOn_piLp 2).1 hv j) (e j)
  (hs 0).2.add (hs 1).2

include haT hBs hv in
private theorem eval_spatial
    (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {t : ℝ} (ht : t ∈ Icc a T) (k : Fin 2) (e : CurvTimeRow) :
    covD act (B t) k (evalRow S act B v e t) = evalRow S act B v (spatial k e) t := by
  have hDiff (j : Fin 2) : Differentiable ℝ ((evalTerm S act B v j (e j) t).2 ∘ torusProj) :=
    (contDiff_torusLift_slice (f := fun r => (evalTerm S act B v j (e j) r).2)
      (TimeExpr.smooth_eval S act haT hBs ((contDiffOn_piLp 2).1 hv j) (e j)).2 ht).differentiable
        (by simp)
  have hD (j : Fin 2) (x : Torus2) := (TimeExpr.eval_spatial S act hact haT hBs
    (v := fun r y => v r y j) ((contDiffOn_piLp 2).1 hv j) t ht k x (e j)).2
  funext x
  change covD act (B t) k
    (fun y => (evalTerm S act B v 0 (e 0) t).2 y + (evalTerm S act B v 1 (e 1) t).2 y) x = _
  rw [Proofs.covD_add_of_differentiable act (B t) (hDiff 0) (hDiff 1)]
  exact congrArg₂ (· + ·) (hD 0 x) (hD 1 x)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covD_oneForm_component (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → OneFormVal E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (k i : Fin 2) (x : Torus2) :
    covD (oneFormAct act) A k u x i = covD act A k (fun y => u y i) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
  have h := P.hasFDerivAt.comp ξ (hu ξ).hasFDerivAt
  change HasFDerivAt ((fun y => u y i) ∘ torusProj) _ ξ at h
  change torusPartial k u (torusProj ξ) i + _ = torusPartial k (fun y => u y i) (torusProj ξ) + _
  rw [torusPartial_torusProj (hu ξ), torusPartial_torusProj h.differentiableAt, h.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem eval_potential (i : Fin 2) (t : ℝ) (x : Torus2) :
    evalRow S act B v (potential i) t x = ((2 : ℝ) • curvAct S act (B t) x (v t x)) i := by
  simp only [evalRow, potential, TimeExpr.eval, Pi.smul_apply, TimeExpr.eval_curvatureWord,
    covariantDerivativeWord, curvAct, PiLp.smul_apply, Fin.sum_univ_two, smul_add]

variable (hact : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
  (ha : 0 < a) (hB : IsYMFlowOn S (Ioc 0 T) B)

include haT hBs hact ha hB in
private theorem eval_temporalTerm
    (hsol : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) v)
    (e : TimeExpr) (i : Fin 2) (t : ℝ) (ht : t ∈ Ioo a T) (x : Torus2) :
    HasDerivAt (fun r => (evalTerm S act B v i e r).1 x)
      ((evalTerm S act B v i (TimeExpr.temporal e) t).1 x) t ∧
    HasDerivAt (fun r => (evalTerm S act B v i e r).2 x)
      ((evalTerm S act B v i (TimeExpr.temporal e) t).2 x +
        evalRow S act B v (fun j => replaceSection (potential i j) e) t x) t := by
  have hw (w : List (Fin 2)) :
      covariantDerivativeWord act (B t) (evalRow S act B v (potential i) t) w =
        evalRow S act B v (fun j => w.foldr TimeExpr.spatial (potential i j)) t := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      rw [covariantDerivativeWord, ih]
      exact eval_spatial S act haT hBs hsol.1 hact (Ioo_subset_Icc_self ht) k _
  induction e with
  | zero => simpa [evalRow, TimeExpr.eval, TimeExpr.temporal, replaceSection] using
      And.intro (hasDerivAt_const t (0 : 𝔤)) (hasDerivAt_const t (0 : E))
  | word w =>
    have hF := isClassicalSolOn_curvature01 S ha haT le_rfl hB
    have h₁ := Proofs.hasDerivAt_covariantDerivativeWord_evolution_of_isYMFlowOn
      S S.bracket S.bracket_act ha haT le_rfl hB hF w ht x
    let u (r : ℝ) (y : Torus2) := v r y i
    let G (r : ℝ) := evalRow S act B v (potential i) r
    have hdu (y : Torus2) : HasDerivAt (fun r => u r y) (covLap act (B t) (u t) y + G t y) t := by
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
      have hd := P.hasFDerivAt.comp_hasDerivAt t
        (hsol.2 t (by rwa [interior_Icc]) y)
      change HasDerivAt (fun r => u r y) (P (covLapCurv S act (B t) (v t) y)) t at hd
      rw [show G t y = ((2 : ℝ) • curvAct S act (B t) y (v t y)) i from
        eval_potential S act i t y]
      simpa only [P, PiLp.proj_apply, covLapCurv, PiLp.add_apply,
        covLapOneForm, PiLp.toLp_apply] using hd
    have h₂ := Proofs.hasDerivAt_covariantDerivativeWord_forced_evolution_of_isYMFlowOn
      S act hact ha haT le_rfl hB (u := u) (G := G) ((contDiffOn_piLp 2).1 hsol.1 i)
      (smooth_evalRow S act haT hBs hsol.1 (potential i)) ht hdu w x
    rw [show G t = evalRow S act B v (potential i) t from rfl, hw w] at h₂
    have hf := TimeExpr.eval_forcing S act (B t) (fun y => v t y i) (scalarHeatCommutatorTerms w) x
    constructor
    · simpa only [TimeExpr.evalAt, TimeExpr.temporal, TimeExpr.eval, Pi.add_apply, hf.1, covLap,
        Fin.sum_univ_two, scalarHeatWordForcing, covariantDerivativeWord] using h₁
    · simpa only [TimeExpr.evalAt, TimeExpr.temporal, TimeExpr.eval, Pi.add_apply, hf.2, covLap,
        Fin.sum_univ_two, scalarHeatWordForcing, covariantDerivativeWord, replaceSection, add_assoc]
        using h₂
  | add e f ihe ihf =>
    refine ⟨ihe.1.add ihf.1, (ihe.2.add ihf.2).congr_deriv ?_⟩
    simp only [TimeExpr.temporal, TimeExpr.eval, evalRow, replaceSection, Pi.add_apply]
    abel
  | smul c e ih =>
    refine ⟨ih.1.const_smul c, (ih.2.const_smul c).congr_deriv ?_⟩
    simp only [TimeExpr.temporal, TimeExpr.eval, evalRow, replaceSection, Pi.smul_apply, smul_add]
  | apply e f ihe ihf =>
    constructor
    · simpa only [TimeExpr.temporal, TimeExpr.eval, Pi.add_apply, Function.comp_apply,
        LinearMap.toContinuousBilinearMap_apply] using
        (S.bracket.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt t ihe.1).clm_apply ihf.1
    · have hd :=
        (act.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt t ihe.1).clm_apply ihf.2
      refine hd.congr_deriv ?_
      simp only [TimeExpr.temporal, TimeExpr.eval, Pi.add_apply, evalRow, replaceSection,
        Function.comp_apply, LinearMap.toContinuousBilinearMap_apply, map_add, add_assoc]
      simp only [evalTerm, TimeExpr.evalAt]
      rw [eval_fst_independent S act (B t) (fun y => v t y 0) (fun y => v t y i) e,
        eval_fst_independent S act (B t) (fun y => v t y 1) (fun y => v t y i) e]

include haT hBs hact ha hB in
private theorem eval_ofWord
    (hsol : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) v)
    (w : List (Option (Fin 2))) {t : ℝ} (ht : t ∈ Ioc a T) :
    spaceTimeDerivativeWord (oneFormAct act) B T v w t =
      fun x => WithLp.toLp 2 (fun i => evalRow S act B v (ofWord w i) t x) := by
  let U (e : Fin 2 → CurvTimeRow) (r : ℝ) (x : Torus2) : OneFormVal E :=
    WithLp.toLp 2 (fun i => evalRow S act B v (e i) r x)
  have hU (e : Fin 2 → CurvTimeRow) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => U e p.1 (torusProj p.2)) (Icc a T ×ˢ univ) :=
    contDiffOn_piLp' 2 fun i => smooth_evalRow S act haT hBs hsol.1 (e i)
  have hd (e : Fin 2 → CurvTimeRow) (r : ℝ) (hr : r ∈ Ioo a T) (x : Torus2) :
      HasDerivAt (fun s => U e s x) (U (fun i => temporal (e i)) r x) r := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    refine L.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pi.2 fun i => ?_)
    have h₁ := (eval_temporalTerm S act haT hBs hact ha hB hsol (e i 0) 0 r hr x).2
    have h₂ := (eval_temporalTerm S act haT hBs hact ha hB hsol (e i 1) 1 r hr x).2
    refine (h₁.add h₂).congr_deriv ?_
    simp only [evalRow, temporal, TimeExpr.eval, Pi.add_apply]
    abel
  change _ = U (ofWord w) t
  induction w generalizing t with
  | nil =>
    funext x
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [U, evalRow, ofWord, TimeExpr.eval, covariantDerivativeWord,
      spaceTimeDerivativeWord]
  | cons l w ih =>
    cases l with
    | some k =>
      change covD (oneFormAct act) (B t) k (spaceTimeDerivativeWord (oneFormAct act) B T v w t) = _
      rw [ih ht]
      funext x
      apply PiLp.ext
      intro i
      have hSlice := contDiff_torusLift_slice (f := U (ofWord w)) (hU _) ⟨ht.1.le, ht.2⟩
      have hDiff := hSlice.differentiable (by simp)
      rw [covD_oneForm_component act (B t) hDiff]
      exact congrFun (eval_spatial S act haT hBs hsol.1 hact ⟨ht.1.le, ht.2⟩ k (ofWord w i)) x
    | none =>
      have ht₀ : t ∈ Ioc (0 : ℝ) T := ⟨ha.trans ht.1, ht.2⟩
      funext x
      have heq : (fun r => spaceTimeDerivativeWord (oneFormAct act) B T v w r x)
          =ᶠ[𝓝[Ioc 0 T] t] fun r => U (ofWord w) r x := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht.1), self_mem_nhdsWithin] with r hr hr₀
        exact congrFun (ih ⟨hr, hr₀.2⟩) x
      have hdt : HasDerivWithinAt (fun r => U (ofWord w) r x)
          (U (ofWord (none :: w)) t x) (Ioc 0 T) t := by
        rcases ht.2.eq_or_lt with htT | hlt
        · subst t
          obtain ⟨ξ, rfl⟩ := torusProj_surjective x
          have hC (e : Fin 2 → CurvTimeRow) : ContinuousOn (fun r => U e r (torusProj ξ))
              (Icc a T) :=
            (hU e).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun _ hr => ⟨hr, mem_univ ξ⟩)
          have hNear : Ioo a T ∈ 𝓝[<] T := Ioo_mem_nhdsLT haT
          have hLimit : Tendsto (fun r => deriv (fun s => U (ofWord w) s (torusProj ξ)) r)
              (𝓝[<] T) (𝓝 (U (ofWord (none :: w)) T (torusProj ξ))) := by
            apply ((hC _ T ⟨haT.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
              (mem_of_superset hNear Ioo_subset_Icc_self))).congr'
            filter_upwards [hNear] with r hr
            exact (hd (ofWord w) r hr (torusProj ξ)).deriv.symm
          exact (hasDerivWithinAt_Iic_of_tendsto_deriv
            (fun r hr => (hd (ofWord w) r hr _).differentiableAt.differentiableWithinAt)
            ((hC _ T ⟨haT.le, le_rfl⟩).mono Ioo_subset_Icc_self) hNear hLimit).mono
              (fun _ hr => hr.2)
        · exact (hd (ofWord w) t ⟨ht.1, hlt⟩ x).hasDerivWithinAt
      exact (hdt.congr_of_eventuallyEq_of_mem heq ht₀).derivWithin (uniqueDiffOn_Ioc 0 T t ht₀)

end Evaluation

end CurvTimeRow

section ScalarTimeLettersCurv

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- B10. Pointwise time-letter estimate with the one-form curvature potential.
Proof note: PASS WITH NOTES. True: `covLapCurv = covLapOneForm + 2 curvAct` (frozen), each `∂_t`
becomes `Δ_B + 2F` (weight 2 for an undifferentiated `F`), `F₁₀ = -F₀₁`, `F_ii = 0`; at most
`m/2` curvature leaves so `K^ℓ ≤ (1+K)^m`. Needs a new `TimeExpr` node (curvAct leaf) and the
identity `covLapOneForm act = componentwise covLap` vs `covariantDerivativeWord (oneFormAct act)`;
~200-300 lines, file 573 -> ~900. Same file owner as B4, after B4. Consumer BLOCKED on #101. -/
theorem exists_sum_norm_spaceTimeDerivativeWord_covLapCurv_le_of_scaled_at (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y z, act (S.bracket X Y) z = act X (act Y z) - act Y (act X z)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → 0 < a → a < T →
      ∀ {v : ℝ → Torus2 → OneFormVal E},
        IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a T) v →
      ∀ {t : ℝ}, t ∈ Ioc a T → ∀ (x : Torus2) {K W R : ℝ}, 0 ≤ K → 0 ≤ W → 0 < R →
      (∀ j ≤ m, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord S.bracket (B t) (fun y => curvature S (B t) y 0 1) u x‖).sum ≤
        K * R ^ (j + 2)) →
      (∀ j ≤ m, ((covariantDerivativeWords j).map fun u =>
          ‖covariantDerivativeWord (oneFormAct act) (B t) (v t) u x‖).sum ≤ W * R ^ j) →
      ((spaceTimeWords m).map fun w =>
          ‖spaceTimeDerivativeWord (oneFormAct act) B T v w t x‖).sum ≤
        C * (1 + K) ^ m * W * R ^ m := by
  let c w i j := Classical.choose (TimeExpr.exists_normEval_le S act (CurvTimeRow.ofWord w i j))
  have hc w i j := Classical.choose_spec
    (TimeExpr.exists_normEval_le S act (CurvTimeRow.ofWord w i j))
  let C w := (c w 0 0 + c w 0 1) + (c w 1 0 + c w 1 1)
  let D := ((spaceTimeWords m).map C).sum
  have hD : 0 ≤ D := List.sum_nonneg fun r hr => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
    exact add_nonneg (add_nonneg (hc w 0 0).1 (hc w 0 1).1) (add_nonneg (hc w 1 0).1 (hc w 1 1).1)
  refine ⟨1 + D, by linarith, ?_⟩
  intro a T B hB ha haT v hv t ht x K W R hK hW hR hF hV
  have hBs := hB.1.mono (prod_mono_left
    (show Icc a T ⊆ Ioc (0 : ℝ) T from fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩))
  have hcomponent (w : List (Fin 2)) (j : Fin 2) :
      (fun y => covariantDerivativeWord (oneFormAct act) (B t) (v t) w y j) =
        covariantDerivativeWord act (B t) (fun y => v t y j) w := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      have hSmooth := Proofs.contDiffOn_covariantDerivativeWord (oneFormAct act) haT hBs hv.1 w
      have hSlice := contDiff_torusLift_slice
        (f := fun r => covariantDerivativeWord (oneFormAct act) (B r) (v r) w)
        hSmooth ⟨ht.1.le, ht.2⟩
      have hDiff := hSlice.differentiable (by simp)
      funext y
      rw [covariantDerivativeWord, CurvTimeRow.covD_oneForm_component act (B t) hDiff, ih]
      rfl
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
  have hleaf (j : Fin 2) (b : Bool) (w : List (Fin 2))
      (hw : TimeExpr.weightOfWord b w ≤ m) :
      TimeExpr.normEval S act (B t) (fun y => v t y j) x (.word w) b ≤
        TimeExpr.majorant P W b (TimeExpr.weightOfWord b w) := by
    cases b
    · let f q := covariantDerivativeWord (oneFormAct act) (B t) (v t) q x
      change ‖covariantDerivativeWord act (B t) (fun y => v t y j) w x‖ ≤ P ^ w.length * W
      rw [← congrFun (hcomponent w j) x, show P = (1 + K) * R from rfl, mul_pow]
      calc
        ‖f w j‖ ≤ ‖f w‖ := PiLp.norm_apply_le _ _
        _ ≤ W * R ^ w.length :=
          (hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans (hV w.length hw)
        _ ≤ (1 + K) ^ w.length * R ^ w.length * W := by
          rw [mul_comm W]
          gcongr
          exact le_mul_of_one_le_left (pow_nonneg hR.le _) (one_le_pow₀ hK₁)
    · change w.length + 2 ≤ m at hw
      let f q := covariantDerivativeWord S.bracket (B t) (fun y => curvature S (B t) y 0 1) q x
      change ‖f w‖ ≤ P ^ (w.length + 2) * 1
      rw [mul_one, show P = (1 + K) * R from rfl, mul_pow]
      refine ((hsingle (fun q => ‖f q‖) (fun _ => norm_nonneg _) w).trans
        (hF w.length (by omega))).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR.le _))
      exact (by linarith : K ≤ 1 + K).trans (le_self_pow₀ hK₁ (by omega))
  have hword (w : List (Option (Fin 2))) (hw : w ∈ spaceTimeWords m) :
      ‖spaceTimeDerivativeWord (oneFormAct act) B T v w t x‖ ≤ C w * (P ^ m * W) := by
    have horder := (mem_spaceTimeWords_iff m w).mp hw
    rw [CurvTimeRow.eval_ofWord S act haT hBs hact ha hB hv w ht]
    let U : OneFormVal E := WithLp.toLp 2 (fun i =>
      CurvTimeRow.evalRow S act B v (CurvTimeRow.ofWord w i) t x)
    have hcomp (i : Fin 2) : ‖U i‖ ≤ (c w i 0 + c w i 1) * (P ^ m * W) := by
      have hterm (j : Fin 2) :=
        (hc w i j).2 (B t) (fun y => v t y j) x m (hleaf j) false m
          (horder ▸ CurvTimeRow.homogeneous_ofWord w i j) le_rfl
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))
    have hsum : U = PiLp.single 2 0 (U 0) + PiLp.single 2 1 (U 1) := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    calc
      ‖U‖ ≤ ‖U 0‖ + ‖U 1‖ := by
        simpa only [PiLp.norm_single] using
          (congrArg norm hsum).le.trans (norm_add_le _ _)
      _ ≤ C w * (P ^ m * W) := by
        rw [show C w = _ from rfl, add_mul]
        exact add_le_add (hcomp 0) (hcomp 1)
  calc
    _ ≤ ((spaceTimeWords m).map fun w => C w * (P ^ m * W)).sum := List.sum_le_sum hword
    _ = D * (P ^ m * W) := List.sum_map_mul_right (spaceTimeWords m) C (P ^ m * W)
    _ ≤ (1 + D) * (P ^ m * W) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg hP _) hW)
    _ = (1 + D) * (1 + K) ^ m * W * R ^ m := by
      simp only [P, mul_pow]
      ring

end ScalarTimeLettersCurv

end YangMillsGlobal

end
