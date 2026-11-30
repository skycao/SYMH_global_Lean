/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import YangMillsGlobal.Heat.BackwardCurvatureKernelEquation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureBackwardRegularity
import YangMillsGlobal.Heat.CurvatureKernelRowEnergy
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvaturePotentialWordLeibniz
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.TransportParametrix
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantGradientEnergy

/-! # Backward word energy

The differentiated backward equation retains the divergence contraction and the curvature
potential. The adjoint equation then bounds a source time letter by spatial words and forcing
terms. See TeX L3027–3034, L4802–4854 and L8500–8513.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev BackwardContraction := ℝ × List (Fin 2) × List (Fin 2)

private def splitBackwardContraction (i : Fin 2) (p : BackwardContraction) :
    List BackwardContraction :=
  [(p.1, p.2.1, i :: p.2.2), (p.1, i :: p.2.1, p.2.2)]

/-- Each new outer letter gives a curvature contraction and a divergence contraction, and
splits each earlier contraction by the Leibniz rule. -/
private def backwardContractions : List (Fin 2) → List BackwardContraction
  | [] => []
  | i :: w =>
    let j : Fin 2 := if i = 0 then 1 else 0
    let c : ℝ := if i = 0 then -2 else 2
    (c, [], j :: w) :: (c, [j], w) :: (backwardContractions w).flatMap (splitBackwardContraction i)

private theorem backwardContraction_orders {w : List (Fin 2)} {p : BackwardContraction}
    (hp : p ∈ backwardContractions w) :
    ‖p.1‖ = 2 ∧ p.2.1.length + p.2.2.length = w.length := by
  induction w generalizing p with
  | nil => simp [backwardContractions] at hp
  | cons i w ih =>
    simp only [backwardContractions, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | rfl | ⟨q, hq, hp⟩
    · split <;> simp
    · split <;> simp [Nat.add_comm]
    · obtain ⟨hn, hl⟩ := ih hq
      simp only [splitBackwardContraction, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨hn, by simp only [List.length_cons]; omega⟩

private theorem length_backwardContractions_le (w : List (Fin 2)) :
    (backwardContractions w).length ≤ 4 ^ w.length := by
  have h (i : Fin 2) (L : List BackwardContraction) :
      (L.flatMap (splitBackwardContraction i)).length = 2 * L.length := by
    simp [List.length_flatMap, splitBackwardContraction, List.map_const', Nat.mul_comm]
  induction w with
  | nil => decide
  | cons i w ih =>
    simp only [backwardContractions, List.length_cons, h, pow_succ]
    have : 1 ≤ (4 : ℕ) ^ w.length := Nat.one_le_pow _ _ (by decide)
    omega

private theorem contDiff_backwardWord (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (w : List (Fin 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (covariantDerivativeWord act A u w ∘ torusProj) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact contDiff_covD_comp_torusProj act hA ih i

private noncomputable def evalBackwardContraction (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (p : BackwardContraction) (y : Torus2) : E :=
  p.1 • act (covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) p.2.1 y)
    (covariantDerivativeWord act A u p.2.2 y)

private theorem covD_backwardContractions (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hF : ContDiff ℝ (⊤ : ℕ∞) ((fun z => curvature S A z 0 1) ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (L : List BackwardContraction) :
    let f := evalBackwardContraction S act A u
    let G (y : Torus2) := (L.map (fun p => f p y)).sum
    ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) ∧ ∀ i y,
      covD act A i G y = ((L.flatMap (splitBackwardContraction i)).map (fun p => f p y)).sum := by
  let f := evalBackwardContraction S act A u
  change _ ∧ ∀ i y, covD act A i (fun z => (L.map (fun p => f p z)).sum) y = _
  induction L with
  | nil => exact ⟨contDiff_const, fun _ _ => by simp [covD, torusPartial]⟩
  | cons p L ih =>
    let F := covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) p.2.1
    let W := covariantDerivativeWord act A u p.2.2
    have hF' := contDiff_backwardWord S.bracket hA hF p.2.1
    have hW := contDiff_backwardWord act hA hu p.2.2
    have hP : ContDiff ℝ (⊤ : ℕ∞) ((fun z => act (F z) (W z)) ∘ torusProj) :=
      (act.toContinuousBilinearMap.contDiff.comp hF').clm_apply hW
    have hp : ContDiff ℝ (⊤ : ℕ∞) (f p ∘ torusProj) := hP.const_smul p.1
    refine ⟨hp.add ih.1, fun i y => ?_⟩
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    rw [covD_add_of_differentiable act A (hp.differentiable (by simp))
      (ih.1.differentiable (by simp)), ih.2]
    congr 1
    change covD act A i (fun z => p.1 • act (F z) (W z)) y = _
    rw [covD_smul_of_contDiff act A (f := fun _ => p.1) contDiff_const (hP.of_le (by simp)),
      covD_act_apply S act hLie A (hF'.differentiable (by simp)) (hW.differentiable (by simp))]
    simp [torusPartial, smul_add, splitBackwardContraction, evalBackwardContraction,
      covariantDerivativeWord, F, W, add_comm]

private theorem hasDerivAt_forcedBackwardWord (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (ha : 0 < a) (har : a < r) (hrT : r ≤ T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc a r ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioo a r) {g : Torus2 → E}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj))
    (hdu : ∀ z, HasDerivAt (fun q => u q z) (-covLap act (B s) (u s) z + g z) s)
    (w : List (Fin 2)) (y : Torus2) :
    let U (q : ℝ) := covariantDerivativeWord act (B q) (u q)
    HasDerivAt (fun q => U q w y) (-covLap act (B s) (U s w) y +
      (((backwardContractions w).map (fun p => evalBackwardContraction S act (B s) (u s) p y)).sum
        + covariantDerivativeWord act (B s) g w y)) s := by
  let U (q : ℝ) := covariantDerivativeWord act (B q) (u q)
  let ev := evalBackwardContraction S act (B s) (u s)
  let G (w : List (Fin 2)) (z : Torus2) := ((backwardContractions w).map (fun p => ev p z)).sum
  let Dg := covariantDerivativeWord act (B s) g
  change HasDerivAt (fun q => U q w y) (-covLap act (B s) (U s w) y + (G w y + Dg w y)) s
  have hs' : s ∈ interior (Icc a r) := by rwa [interior_Icc]
  have hsB : s ∈ interior (Ioc (0 : ℝ) T) := by
    rw [interior_Ioc]
    exact ⟨ha.trans hs.1, hs.2.trans_le hrT⟩
  have hBs := hB.1.mono (prod_mono_left (show Icc a r ⊆ Ioc 0 T from
    fun _ h => ⟨ha.trans_le h.1, h.2.trans hrT⟩))
  have hsI := Ioo_subset_Icc_self hs
  have hA := contDiff_torusLift_slice hBs hsI
  have hF := contDiff_torusLift_slice (f := fun q z => curvature S (B q) z 0 1)
    (contDiffOn_curvature_torusLift S har (m := (⊤ : ℕ∞)) (by simpa using hBs) 0 1) hsI
  have hAs (j : Fin 2) : ContDiff ℝ 2 ((fun z => B s z j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp (hA.of_le (by simp))
  revert y
  induction w with
  | nil => intro y; simpa [U, G, Dg, backwardContractions, covariantDerivativeWord] using hdu y
  | cons i w ih =>
    intro y
    have hW := contDiffOn_covariantDerivativeWord act har hBs hu w
    have hWs := contDiff_torusLift_slice (f := fun q => U q w) hW hsI
    have hL := contDiff_covLap_comp_torusProj act (m := 1)
      (hA.of_le (by simp)) (hWs.of_le (by simp))
    have hG := covD_backwardContractions S act hLie hA hF
      (contDiff_torusLift_slice hu hsI) (backwardContractions w)
    have hGd : Differentiable ℝ (G w ∘ torusProj) := hG.1.differentiable (by simp)
    have hDg : Differentiable ℝ (Dg w ∘ torusProj) :=
      (contDiff_backwardWord act hA hg w).differentiable (by simp)
    have h := hasDerivAt_covD_time act hs' (hW.of_le (by simp)) ih i y (hB.2 s hsB y)
    have hcomm := covLap_covD_sub_covD_covLap S act hLie (B s) hAs (U s w)
      (hWs.of_le (by simp)) i y
    apply h.congr_deriv
    have hLn : Differentiable ℝ ((fun z => -covLap act (B s) (U s w) z) ∘ torusProj) :=
      (hL.differentiable (by simp)).neg
    rw [covD_add_of_differentiable act _ (v := fun z => G w z + Dg w z) hLn (hGd.add hDg),
      covD_add_of_differentiable act _ hGd hDg]
    have hneg : covD act (B s) i (fun z => -covLap act (B s) (U s w) z) y =
        -covD act (B s) i (covLap act (B s) (U s w)) y := by
      simp [covD, torusPartial, deriv.fun_neg, neg_add_rev, add_comm]
    rw [hneg, hG.2 i y]
    change _ = -covLap act (B s) (covD act (B s) i (U s w)) y +
      (G (i :: w) y + covD act (B s) i (Dg w) y)
    rw [sub_eq_iff_eq_add] at hcomm
    rw [hcomm]
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
    rcases hi i with rfl | rfl <;>
      simp [G, backwardContractions, ev, evalBackwardContraction, U, covariantDerivativeWord,
        PiLp.neg_apply, covDivCurvature_apply_zero, covDivCurvature_apply_one, Fin.sum_univ_two,
        curvature_self, curvature_swap S (B s) y 0 1, two_smul] <;> abel

private theorem wordValue_le_sum (f : List (Fin 2) → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : List (Fin 2)) :
    f w ≤ ((covariantDerivativeWords w.length).map f).sum :=
  List.single_le_sum (fun z hz => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz; exact hf v)
    _ (List.mem_map_of_mem (mem_covariantDerivativeWords_iff.mpr rfl))

private theorem sqrt_sum_sq_le_sum_of_nonneg {L : List ℝ} (hL : ∀ x ∈ L, 0 ≤ x) :
    Real.sqrt (L.map (· ^ 2)).sum ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := hL x List.mem_cons_self
    have hL' : ∀ z ∈ L, 0 ≤ z := fun z hz => hL z (List.mem_cons_of_mem x hz)
    have hsum := List.sum_nonneg hL'
    have hsq := (Real.sqrt_le_left hsum).mp (ih hL')
    simp only [List.map_cons, List.sum_cons]
    exact (Real.sqrt_le_left (add_nonneg hx hsum)).mpr (by nlinarith [mul_nonneg hx hsum])

private noncomputable def backwardContractionRate
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (m : ℕ) : ℝ :=
  (4 : ℝ) ^ m * (2 * ‖act.toContinuousBilinearMap‖)

private theorem backwardContractionRate_nonneg (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (m : ℕ) :
    0 ≤ backwardContractionRate act m := by
  unfold backwardContractionRate
  positivity

private theorem norm_backwardContractions_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E)
    (v : List (Fin 2)) (y : Torus2) :
    let F := fun j => ((covariantDerivativeWords j).map fun w =>
      ‖covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) w y‖).sum
    let W := fun j => ((covariantDerivativeWords j).map fun w =>
      ‖covariantDerivativeWord act A u w y‖).sum
    ‖((backwardContractions v).map (fun p => evalBackwardContraction S act A u p y)).sum‖ ≤
      backwardContractionRate act v.length *
        ∑ j ∈ Finset.range (v.length + 1), F j * W (v.length - j) := by
  intro F W
  let L := backwardContractions v
  let f (p : BackwardContraction) := evalBackwardContraction S act A u p y
  let K := 2 * ‖act.toContinuousBilinearMap‖
  let M := ∑ j ∈ Finset.range (v.length + 1), F j * W (v.length - j)
  have hnon (j : ℕ) : 0 ≤ F j * W (v.length - j) :=
    mul_nonneg (List.sum_nonneg (by simp)) (List.sum_nonneg (by simp))
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hnon j
  have hterm (p : BackwardContraction) (hp : p ∈ L) : ‖f p‖ ≤ K * M := by
    obtain ⟨hc, hl⟩ := backwardContraction_orders hp
    have hf := wordValue_le_sum
      (fun q => ‖covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) q y‖)
      (fun _ => norm_nonneg _) p.2.1
    have hw := wordValue_le_sum (fun q => ‖covariantDerivativeWord act A u q y‖)
      (fun _ => norm_nonneg _) p.2.2
    have hsingle : F p.2.1.length * W p.2.2.length ≤ M := by
      rw [show p.2.2.length = v.length - p.2.1.length by omega]
      exact Finset.single_le_sum (fun i _ => hnon i) (Finset.mem_range.mpr (by omega))
    simp only [f, evalBackwardContraction, norm_smul, hc]
    refine (mul_le_mul_of_nonneg_left (act.toContinuousBilinearMap.le_opNorm₂ _ _) (by norm_num))
      |>.trans ?_
    have he := mul_le_mul_of_nonneg_left
      ((mul_le_mul hf hw (norm_nonneg _) (List.sum_nonneg (by simp))).trans hsingle)
      (show 0 ≤ K by positivity)
    simpa only [K, mul_assoc, LinearMap.toContinuousBilinearMap_apply] using he
  have hcount : (L.length : ℝ) ≤ 4 ^ v.length := by
    exact_mod_cast length_backwardContractions_le v
  change ‖(L.map f).sum‖ ≤ 4 ^ v.length * K * M
  calc
    _ ≤ (L.map fun p => ‖f p‖).sum := by
      simpa [Function.comp_def] using norm_multiset_sum_le (↑(L.map f) : Multiset E)
    _ ≤ (L.map fun _ => K * M).sum := List.sum_le_sum hterm
    _ = (L.length : ℝ) * (K * M) := by simp [List.map_const', nsmul_eq_mul]
    _ ≤ 4 ^ v.length * (K * M) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem norm_backwardPotentialWord_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → OneFormVal E}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))
    (hu : ContDiff ℝ (⊤ : ℕ∞) (u ∘ torusProj)) (v : List (Fin 2)) (y : Torus2) :
    let F := fun j => ((covariantDerivativeWords j).map fun w =>
      ‖covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) w y‖).sum
    let W := fun j => ((covariantDerivativeWords j).map fun w =>
      ‖covariantDerivativeWord (oneFormAct act) A u w y‖).sum
    ‖covariantDerivativeWord (oneFormAct act) A
        (fun z => -curvatureHeatPotential S act A z (u z)) v y‖ ≤
      (2 : ℝ) ^ v.length * (4 * ‖act.toContinuousBilinearMap‖) *
        ∑ j ∈ Finset.range (v.length + 1), F j * W (v.length - j) := by
  intro F W
  let G (z : Torus2) := curvatureHeatPotential S act A z (u z)
  have hneg (w : List (Fin 2)) : covariantDerivativeWord (oneFormAct act) A (fun z => -G z) w =
      fun z => -covariantDerivativeWord (oneFormAct act) A G w z := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      funext z
      simp [covariantDerivativeWord, ih, covD, torusPartial, deriv.fun_neg, add_comm]
  change ‖covariantDerivativeWord (oneFormAct act) A (fun z => -G z) v y‖ ≤ _
  rw [hneg, norm_neg]
  refine (norm_covariantDerivativeWord_curvatureHeatPotential_le S act hLie hA hu v y).trans ?_
  conv_rhs => rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  unfold scalarWordCurvatureRate
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
    (show 0 ≤ F j from List.sum_nonneg (by simp))) (by positivity)
  · simpa only [covariantWordEnergy, F, List.map_map, Function.comp_def] using
      sqrt_sum_sq_le_sum_of_nonneg (L := (covariantDerivativeWords j).map fun w =>
        ‖covariantDerivativeWord S.bracket A (fun z => curvature S A z 0 1) w y‖) (by simp)
  · simpa only [covariantWordEnergy, W, List.map_map, Function.comp_def] using
      sqrt_sum_sq_le_sum_of_nonneg (L := (covariantDerivativeWords (v.length - j)).map fun w =>
        ‖covariantDerivativeWord (oneFormAct act) A u w y‖) (by simp)

private theorem hasDerivAt_curvedBackwardWord (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (ha : 0 < a) (har : a < r) (hrT : r ≤ T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun q f z => -covLapCurv S act (B q) f z) (Icc a r) u)
    {s : ℝ} (hs : s ∈ Ioo a r) (v : List (Fin 2)) (y : Torus2) :
    let act' := oneFormAct act
    let U (q : ℝ) := covariantDerivativeWord act' (B q) (u q)
    let F := fun j => ((covariantDerivativeWords j).map fun w =>
      ‖covariantDerivativeWord S.bracket (B s) (fun z => curvature S (B s) z 0 1) w y‖).sum
    let W := fun j => ((covariantDerivativeWords j).map fun w => ‖U s w y‖).sum
    ∃ A : OneFormVal E,
      HasDerivAt (fun q => U q v y) (-covLap act' (B s) (U s v) y + A) s ∧
      ‖A‖ ≤ (backwardContractionRate act' v.length +
        (2 : ℝ) ^ v.length * (4 * ‖act.toContinuousBilinearMap‖)) *
        ∑ j ∈ Finset.range (v.length + 1), F j * W (v.length - j) := by
  intro act' U F W
  let G (z : Torus2) := curvatureHeatPotential S act (B s) z (u s z)
  have hBs := hB.1.mono (prod_mono_left (show Icc a r ⊆ Ioc 0 T from
    fun _ h => ⟨ha.trans_le h.1, h.2.trans hrT⟩))
  have hsI := Ioo_subset_Icc_self hs
  have hA := contDiff_torusLift_slice hBs hsI
  have hU := contDiff_torusLift_slice hu.1 hsI
  have hFab (i j : Fin 2) := contDiff_torusLift_slice (f := fun q z => curvature S (B q) z i j)
    (contDiffOn_curvature_torusLift S har (m := (⊤ : ℕ∞)) (by simpa using hBs) i j) hsI
  have hG : ContDiff ℝ (⊤ : ℕ∞) (G ∘ torusProj) := by
    have hFc : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Fin 2 → ℝ => curvature S (B s) (torusProj z)) :=
      contDiff_pi.2 (fun i => contDiff_pi.2 (fun j => hFab i j))
    exact (((curvatureHeatAction act).contDiff.comp hFc).clm_apply hU).const_smul (2 : ℝ)
  have hdu (z : Torus2) :
      HasDerivAt (fun q => u q z) (-covLap act' (B s) (u s) z + -G z) s := by
    have hd : HasDerivAt (fun q => u q z) (-covLapCurv S act (B s) (u s) z) s :=
      hu.2 s (by rwa [interior_Icc]) z
    rw [covLapCurv_eq_covLap_oneFormAct_add_curvatureHeatPotential S act
      (hA.of_le (by simp)) (hU.of_le (by simp)), neg_add] at hd
    exact hd
  let A₁ := ((backwardContractions v).map
    (fun p => evalBackwardContraction S act' (B s) (u s) p y)).sum
  let A₂ := covariantDerivativeWord act' (B s) (fun z => -G z) v y
  refine ⟨A₁ + A₂, hasDerivAt_forcedBackwardWord S act' (oneFormAct_bracket S act hLie)
    ha har hrT hB hu.1 hs (g := fun z => -G z) hG.neg hdu v y, ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_backwardContractions_le S act' (B s) (u s) v y)
    (norm_backwardPotentialWord_le S act hLie hA hU v y))

private theorem hasDerivAt_oneFormDerivativeWord_backward_of_act (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < a → a < r → r ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → OneFormVal E},
        IsClassicalSolOn
          (fun s => fun f => fun y => -(if b then covLapCurv S act (B s) f y
            else covLap (oneFormAct act) (B s) f y)) (Icc a r) u →
        ∀ {s : ℝ}, s ∈ Ioo a r → ∀ (v : List (Fin 2)), v.length = m → ∀ y : Torus2,
          let U := fun (s : ℝ) (v : List (Fin 2)) =>
            covariantDerivativeWord (oneFormAct act) (B s) (u s) v
          let F := fun j => ((covariantDerivativeWords j).map fun w =>
            ‖covariantDerivativeWord S.bracket (B s)
              (fun y => curvature S (B s) y 0 1) w y‖).sum
          let W := fun j => ((covariantDerivativeWords j).map fun w => ‖U s w y‖).sum
          ∃ A : OneFormVal E,
            HasDerivAt (fun s => U s v y)
              (-covLap (oneFormAct act) (B s) (U s v) y + A) s ∧
            ‖A‖ ≤ C * ∑ j ∈ Finset.range (m + 1), F j * W (m - j) := by
  let act' := oneFormAct act
  obtain ⟨C₀, hC₀, hscalar⟩ :=
    hasDerivAt_covariantDerivativeWord_backward S act' (oneFormAct_bracket S act hLie) m
  let C₁ := backwardContractionRate act' m
  let C₂ : ℝ := 2 ^ m * (4 * ‖act.toContinuousBilinearMap‖)
  have hC : 0 ≤ C₁ + C₂ := add_nonneg (backwardContractionRate_nonneg act' m) (by positivity)
  refine ⟨C₀ + (C₁ + C₂), add_pos_of_pos_of_nonneg hC₀ hC, ?_⟩
  intro b a r T B ha har hrT hB u hu s hs v hv y U F W
  let M := ∑ j ∈ Finset.range (m + 1), F j * W (m - j)
  have hF (j : ℕ) : 0 ≤ F j := List.sum_nonneg (by simp)
  have hW (j : ℕ) : 0 ≤ W j := List.sum_nonneg (by simp)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (hF _) (hW _)
  cases b with
  | false =>
    obtain ⟨A, hd, hA⟩ := hscalar ha har hrT hB hu hs v hv y
    exact ⟨A, hd, hA.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hM)⟩
  | true =>
    obtain ⟨A, hd, hA⟩ := hasDerivAt_curvedBackwardWord S act hLie
      ha har hrT hB hu hs v y
    have hbound : ‖A‖ ≤ (C₁ + C₂) * M := by
      simpa only [hv, C₁, C₂, M, F, W, U] using hA
    exact ⟨A, hd, hbound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le) hM)⟩

/-- TeX L3027–3034 and L8500–8512. Induct on the source word, retaining the divergence term
of the backward commutator and adding the potential Leibniz terms for the curvature block. -/
theorem hasDerivAt_oneFormDerivativeWord_backward (S : YMHSetting n 𝔤 V) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) {a r T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < a → a < r → r ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → OneFormVal 𝔤},
        IsClassicalSolOn
          (fun s => fun f => fun y => -(if b then covLapCurv S S.bracket (B s) f y
            else covLap (oneFormAct S.bracket) (B s) f y)) (Icc a r) u →
        ∀ {s : ℝ}, s ∈ Ioo a r → ∀ (v : List (Fin 2)), v.length = m → ∀ y : Torus2,
          let U := fun (s : ℝ) (v : List (Fin 2)) =>
            covariantDerivativeWord (oneFormAct S.bracket) (B s) (u s) v
          let F := fun j => ((covariantDerivativeWords j).map fun w =>
            ‖covariantDerivativeWord S.bracket (B s)
              (fun y => curvature S (B s) y 0 1) w y‖).sum
          let W := fun j => ((covariantDerivativeWords j).map fun w => ‖U s w y‖).sum
          ∃ A : OneFormVal 𝔤,
            HasDerivAt (fun s => U s v y)
              (-covLap (oneFormAct S.bracket) (B s) (U s v) y + A) s ∧
            ‖A‖ ≤ C * ∑ j ∈ Finset.range (m + 1), F j * W (m - j) :=
  hasDerivAt_oneFormDerivativeWord_backward_of_act S S.bracket S.bracket_act m

private theorem norm_mixedKernelRow_oneForm_sourceTime_le_of_act (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
      {K : OperatorKernel (OneFormVal E)},
      IsYMFlowOn S (Ioc 0 T) B →
      (if b then IsCovHeatKernelCurv S act T B K
       else IsCovHeatKernel (oneFormAct act) T B K) →
      0 < s → s < t → t ≤ T → ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
        let A := oneFormAct act
        let F := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖covariantDerivativeWord S.bracket (B s) (fun y => curvature S (B s) y 0 1) w y‖).sum
        let W := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖mixedKernelRow A B K T [] w 0 s y t x‖).sum
        ‖mixedKernelRow A B K T [] v 1 s y t x‖ ≤ C *
          (W (m + 2) + ∑ j ∈ Finset.range (m + 1), F j * W (m - j)) := by
  obtain ⟨C, hC, hword⟩ := hasDerivAt_oneFormDerivativeWord_backward_of_act S act hLie m
  refine ⟨2 + C, by positivity, ?_⟩
  intro b B T s t K hB hK hs hst ht v hv y x act' F W
  let a := s / 2
  let r := (s + t) / 2
  have ha : 0 < a := half_pos hs
  have has : a < s := half_lt_self hs
  have hsr : s < r := by dsimp [r]; linarith
  have hrt : r < t := by dsimp [r]; linarith
  have hrT := hrt.le.trans ht
  have hBs := hB.1.mono (prod_mono_left (show Icc a T ⊆ Ioc 0 T from
    fun _ h => ⟨ha.trans_le h.1, h.2⟩))
  have hskew := oneFormAct_skew act hSkew
  have hSmooth : IsPositiveGapSmooth K T := by
    cases b with
    | false => exact (show IsCovHeatKernel act' T B K from hK).1
    | true => exact (show IsCovHeatKernelCurv S act T B K from hK).1
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  let k (q : ℝ) (z : Torus2) := K q z t x
  let Q (p : ℝ × (Fin 2 → ℝ)) := (p.1, p.2, t, ξ)
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q :=
    contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_const))
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => k p.1 (torusProj p.2))
      (Icc a r ×ˢ univ) := by
    simpa only [Function.comp_def, Q, k, hξ] using
      hSmooth.comp hQ.contDiffOn
        (fun p (hp : p ∈ Icc a r ×ˢ (univ : Set (Fin 2 → ℝ))) =>
          ⟨ha.trans_le hp.1.1, hp.1.2.trans_lt hrt, ht⟩)
  let R (v : List (Fin 2)) := spaceTimeDerivativeWord (kernelSourceAction act') B T k (v.map some)
  let D := mixedKernelRow act' B K T [] v 1 s y t x
  have hD : D = derivWithin (fun q => R v q y) (Ioc 0 T) s := rfl
  let M := ∑ j ∈ Finset.range (m + 1), F j * W (m - j)
  have hF (j : ℕ) : 0 ≤ F j := List.sum_nonneg (by simp)
  have hW (j : ℕ) : 0 ≤ W j := List.sum_nonneg (by simp)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (hF _) (hW _)
  change ‖D‖ ≤ (2 + C) * (W (m + 2) + M)
  rw [← ContinuousLinearMap.adjoint.toLinearIsometry.norm_map D]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    (add_nonneg (hW _) hM)) fun w => ?_
  let P := (ContinuousLinearMap.apply ℝ (OneFormVal E) w).comp
    (ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap)
  let u (q : ℝ) (z : Torus2) := P (k q z)
  let U (q : ℝ) := covariantDerivativeWord act' (B q) (u q)
  have hsub : Icc a r ⊆ Icc a T := Icc_subset_Icc_right hrT
  have hRow := adjoint_sourceWordRow_eq_covariantDerivativeWord (T := T) act' hskew
    (has.trans hsr) (hBs.mono (prod_mono_left hsub)) hk w
  have hu : IsClassicalSolOn (fun q f z => -(if b then covLapCurv S act (B q) f z
      else covLap act' (B q) f z)) (Icc a r) u := by
    refine ⟨P.contDiff.comp_contDiffOn hk, fun q hq z => ?_⟩
    have hq' := interior_subset hq
    have hBq := hBs.mono (prod_mono_left (Icc_subset_Icc_left hq'.1))
    have hq₀ := ha.trans_le hq'.1
    have hqt := hq'.2.trans_lt hrt
    cases b with
    | false => exact hasDerivAt_isCovHeatKernel_adjoint_source act' hskew hBq hK hq₀ hqt ht z x w
    | true =>
      exact hasDerivAt_isCovHeatKernelCurv_adjoint_source S act hSkew hBq hK hq₀ hqt ht z x w
  obtain ⟨A, hd, hA⟩ := hword b ha (has.trans hsr) hrT hB hu ⟨has, hsr⟩ v hv y
  have hnear : Icc a r ∈ 𝓝 s := mem_of_superset (Ioo_mem_nhds has hsr) Ioo_subset_Icc_self
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hSlice : DifferentiableAt ℝ (fun q => R v q (torusProj η)) s :=
    ((hRow v).1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq => ⟨hq, mem_univ η⟩)).differentiableOn (by simp) s ⟨has.le, hsr.le⟩
      |>.differentiableAt hnear
  have hDeriv : HasDerivAt (fun q => R v q (torusProj η)) D s := by
    rw [hD, hSlice.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ioc 0 T s ⟨hs, hst.le.trans ht⟩)]
    exact hSlice.hasDerivAt
  have he : HasDerivAt (fun q => U q v (torusProj η)) (P D) s :=
    (P.hasFDerivAt.comp_hasDerivAt s hDeriv).congr_of_eventuallyEq
      (eventuallyEq_of_mem hnear fun q hq => ((hRow v).2 q hq (torusProj η)).symm)
  have hval := he.unique hd
  have hbnd (p : List (Fin 2)) : ‖U s p (torusProj η)‖ ≤
      ‖mixedKernelRow act' B K T [] p 0 s (torusProj η) t x‖ * ‖w‖ := by
    have hi : (R p s (torusProj η)).adjoint w = U s p (torusProj η) :=
      (hRow p).2 s ⟨has.le, hsr.le⟩ (torusProj η)
    rw [← hi]
    change ‖(R p s (torusProj η)).adjoint w‖ ≤ ‖R p s (torusProj η)‖ * ‖w‖
    exact ((R p s (torusProj η)).adjoint.le_opNorm w).trans_eq (by simp)
  have hwords (j : ℕ) : ((covariantDerivativeWords j).map fun p => ‖U s p (torusProj η)‖).sum
      ≤ W j * ‖w‖ := by
    dsimp only [W]
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun p _ => hbnd p
  have hforce : ‖A‖ ≤ C * M * ‖w‖ := by
    rw [mul_assoc]
    refine hA.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [show M * ‖w‖ = _ from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (hwords _) (hF j)).trans_eq
      (mul_assoc _ _ _).symm
  have hlap (i : Fin 2) : ‖U s (i :: i :: v) (torusProj η)‖ ≤ W (m + 2) * ‖w‖ := by
    have hp := wordValue_le_sum (fun p => ‖mixedKernelRow act' B K T [] p 0 s
      (torusProj η) t x‖) (fun _ => norm_nonneg _) (i :: i :: v)
    have hlen : (i :: i :: v).length = m + 2 := by simp [hv]
    rw [hlen] at hp
    exact (hbnd _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  change ‖P D‖ ≤ _
  rw [hval]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, covLap, Fin.sum_univ_two]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (hlap 0) (hlap 1))) hforce).trans
    (by nlinarith [mul_nonneg (mul_nonneg hC.le (hW (m + 2))) (norm_nonneg w),
      mul_nonneg hM (norm_nonneg w)])

/-- TeX L8500–8513. Insert the backward spatial Laplacian in the first source time derivative
and retain the backward divergence and potential forcing terms. -/
theorem norm_mixedKernelRow_oneForm_sourceTime_le (S : YMHSetting n 𝔤 V) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Bool) {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
      {K : OperatorKernel (OneFormVal 𝔤)},
      IsYMFlowOn S (Ioc 0 T) B →
      (if b then IsCovHeatKernelCurv S S.bracket T B K
       else IsCovHeatKernel (oneFormAct S.bracket) T B K) →
      0 < s → s < t → t ≤ T → ∀ (v : List (Fin 2)), v.length = m → ∀ y x : Torus2,
        let A := oneFormAct S.bracket
        let F := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖covariantDerivativeWord S.bracket (B s) (fun y => curvature S (B s) y 0 1) w y‖).sum
        let W := fun j => ((covariantDerivativeWords j).map fun w =>
          ‖mixedKernelRow A B K T [] w 0 s y t x‖).sum
        ‖mixedKernelRow A B K T [] v 1 s y t x‖ ≤ C *
          (W (m + 2) + ∑ j ∈ Finset.range (m + 1), F j * W (m - j)) :=
  norm_mixedKernelRow_oneForm_sourceTime_le_of_act
    S S.bracket S.bracket_act S.inner_bracket_left m

private theorem exists_reverse_curvatureWord_forcing (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) (m : ℕ) :
    let act' := oneFormAct act
    ∃ C : ℝ, 0 < C ∧ ∀ {a b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      a < b → 0 < σ - b → σ - a ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → OneFormVal E},
        IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u →
        ∀ (v : List (Fin 2)), v.length = m →
          let U := fun r w => covariantDerivativeWord act' (B (σ - r)) (u r) w
          let F := fun j r y => ((covariantDerivativeWords j).map fun w =>
            ‖covariantDerivativeWord S.bracket (B (σ - r))
              (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum
          let W := fun j r y => ((covariantDerivativeWords j).map fun w => ‖U r w y‖).sum
          ∃ G : ℝ → Torus2 → OneFormVal E, Continuous (fun p : Icc a b × Torus2 => G p.1 p.2) ∧
            IsClassicalSolOn (fun r f y => covLap act' (B (σ - r)) f y + G r y)
              (Icc a b) (fun r => U r v) ∧
            ∀ r ∈ Ioo a b, ∀ y, ‖G r y‖ ≤
              C * ∑ j ∈ Finset.range (m + 1), F j r y * W (m - j) r y := by
  intro act'
  obtain ⟨C, hC, hword⟩ := hasDerivAt_oneFormDerivativeWord_backward_of_act S act hLie m
  refine ⟨C, hC, ?_⟩
  intro a b σ T B hab ha hb hB u hu v hv U F W
  let A (r : ℝ) := B (σ - r)
  let flip (p : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) := (σ - p.1, p.2)
  have hflip : ContDiff ℝ (⊤ : ℕ∞) flip :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    hB.1.comp hflip.contDiffOn (fun _ hp =>
      ⟨⟨ha.trans_le (sub_le_sub_left hp.1.2 σ), (sub_le_sub_left hp.1.1 σ).trans hb⟩, hp.2⟩)
  have hab' : σ - b < σ - a := sub_lt_sub_left hab σ
  let u' (q : ℝ) := u (σ - q)
  have hmap : MapsTo flip (Icc (σ - b) (σ - a) ×ˢ (univ : Set (Fin 2 → ℝ)))
      (Icc a b ×ˢ univ) := by
    intro p hp
    exact ⟨⟨by dsimp [flip]; linarith [hp.1.2], by dsimp [flip]; linarith [hp.1.1]⟩, hp.2⟩
  have hu' : IsClassicalSolOn (fun q f y => -covLapCurv S act (B q) f y)
      (Icc (σ - b) (σ - a)) u' := by
    refine ⟨hu.1.comp hflip.contDiffOn hmap, ?_⟩
    intro q hq y
    rw [interior_Icc] at hq
    have hq' : σ - q ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
    simpa only [u', sub_sub_cancel] using (hu.2 _ hq' y).comp_const_sub σ q
  have hUs := contDiffOn_covariantDerivativeWord act' hab hA hu.1 v
  let Δ (r : ℝ) (y : Torus2) := covLap act' (A r) (U r v) y
  let G (r : ℝ) (y : Torus2) := derivWithin (fun q => U q v y) (Icc a b) r - Δ r y
  have hG : Continuous (fun p : Icc a b × Torus2 => G p.1 p.2) := by
    apply continuous_torusLift_slab (f := G)
    let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
    let f (p : ℝ × (Fin 2 → ℝ)) := U p.1 v (torusProj p.2)
    let e : ℝ × (Fin 2 → ℝ) := (1, 0)
    have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    have hf : ContDiffOn ℝ 1 f D := hUs.of_le (by simp)
    have htime : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        derivWithin (fun r => U r v (torusProj p.2)) (Icc a b) p.1) D := by
      have hdf : ContDiffOn ℝ 0 (fderivWithin ℝ f D) D := hf.fderivWithin hD (by simp)
      refine ((ContinuousLinearMap.apply ℝ (OneFormVal E) e).continuous.comp_continuousOn
        hdf.continuousOn).congr ?_
      intro p hp
      have hline : HasDerivAt (fun r : ℝ => (r, p.2)) e p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hmap' : MapsTo (fun r : ℝ => (r, p.2)) (Icc a b) D :=
        fun _ h => ⟨h, mem_univ _⟩
      exact ((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
        p.1 hline.hasDerivWithinAt hmap').derivWithin
        (uniqueDiffOn_Icc hab _ hp.1)
    have hlap (i : Fin 2) : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        U p.1 (i :: i :: v) (torusProj p.2)) (Icc a b ×ˢ univ) :=
      (contDiffOn_covariantDerivativeWord act' hab hA hu.1 (i :: i :: v)).continuousOn
    exact htime.sub (continuousOn_finsetSum _ fun i _ => hlap i)
  have hGspec (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun r => U r v y) (Δ r y + G r y) r ∧
        ‖G r y‖ ≤ C * ∑ j ∈ Finset.range (m + 1), F j r y * W (m - j) r y := by
    let q := σ - r
    have hq : q ∈ Ioo (σ - b) (σ - a) :=
      ⟨sub_lt_sub_left hr.2 σ, sub_lt_sub_left hr.1 σ⟩
    obtain ⟨J, hJ, hbound⟩ := hword true ha hab' hb hB hu' hq v hv y
    have hD : HasDerivAt (fun r => U r v y) (Δ r y - J) r := by
      have h := hJ.comp_const_sub σ r
      rw [neg_add_rev, neg_neg, ← sub_eq_neg_add] at h
      simpa only [q, u', U, Δ, A, sub_sub_cancel] using h
    have hGJ : G r y = -J := by
      dsimp only [G]
      rw [hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self hr))]
      abel
    refine ⟨by simpa only [hGJ, sub_eq_add_neg] using hD, ?_⟩
    rw [hGJ, norm_neg]
    simpa only [q, U, F, W, u', sub_sub_cancel] using hbound
  exact ⟨G, hG, ⟨hUs, fun r hr y => (hGspec r (by simpa only [interior_Icc] using hr) y).1⟩,
    fun r hr y => (hGspec r hr y).2⟩

private theorem exists_curvatureBackwardWord_energy_step (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    let act' := oneFormAct act
    ∃ C : ℝ, 0 < C ∧ ∀ {b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < b → b < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 b) u →
      ∀ {K : ℝ → Torus2 → ℝ},
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ) →
      (∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r) →
      (∀ r ∈ Icc 0 b, ∀ y, 0 ≤ K r y) →
      ∀ {c : ℕ → ℝ → ℝ}, (∀ i, ContinuousOn (c i) (Icc 0 b)) →
      (∀ i r, r ∈ Icc 0 b → 0 ≤ c i r) →
      (∀ i r, r ∈ Icc 0 b → ∀ y, ((covariantDerivativeWords i).map fun w =>
        ‖covariantDerivativeWord S.bracket (B (σ - r))
          (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum ≤ c i r) →
      let A := fun r => B (σ - r)
      let L := backwardWord_weight σ
      let En := backwardWord_energy act' A u K
      let X := fun j r => L r ^ j * En j r
      let D := fun j r => L r ^ j * En (j + 1) r
      let g := fun r => (σ - r) * c 0 r ^ 2
      let f := fun i r => Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r
      ∀ t ∈ Icc 0 b, X (m + 1) t + 2 * (∫ r in 0..t, D (m + 1) r) ≤
        (m + 1 : ℝ) * (∫ r in 0..t, D m r) + 2 * C *
          (∫ r in 0..t, Real.sqrt (X (m + 1) r) *
            (Real.sqrt (g r) * Real.sqrt (D m r) + ∑ i ∈ Finset.range (m + 1),
              f i r * Real.sqrt (X (m + 1 - (i + 1)) r))) := by
  intro act'
  have hskew := oneFormAct_skew act hSkew
  obtain ⟨C, hC, hforce⟩ := exists_reverse_curvatureWord_forcing S act hLie (m + 1)
  let C' := C * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c hc hc₀ hcurv A L En X D g f t ht
  have hA := backwardWord_connection S hB hbσ hσT
  have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
  let j := m + 1
  let W (r : ℝ) := L r ^ j
  let U (w : List (Fin 2)) (r : ℝ) := covariantDerivativeWord act' (A r) (u r) w
  let words := covariantDerivativeWords j
  classical
  choose G hGc hGsol hGnorm using fun w (hw : w ∈ words) =>
    hforce (a := 0) hb (sub_pos.mpr hbσ) (by simpa only [sub_zero] using hσT) hB
      hu w (mem_covariantDerivativeWords_iff.mp hw)
  let F (w : List (Fin 2)) := if hw : w ∈ words then G w hw else fun _ _ => 0
  have hFc (w : List (Fin 2)) (hw : w ∈ words) :
      Continuous (fun p : Icc 0 b × Torus2 => F w p.1 p.2) := by
    simpa [F, hw] using hGc w hw
  have hFsol (w : List (Fin 2)) (hw : w ∈ words) :
      IsClassicalSolOn (fun r f y => covLap act' (A r) f y + F w r y) (Icc 0 b) (U w) := by
    simpa [F, hw] using hGsol w hw
  let Work (r : ℝ) := ∫ y, K r y * (words.map fun w => inner ℝ (U w r y) (F w r y)).sum
  have hU (w : List (Fin 2)) : Continuous (fun p : Icc 0 b × Torus2 => U w p.1 p.2) :=
    continuous_torusLift_slab (f := U w)
      (contDiffOn_covariantDerivativeWord act' hb hA hu.1 w).continuousOn
  have hWork : ContinuousOn Work (Icc 0 b) := backwardWord_continuous_row
    (hKc.mul (backwardWord_continuous_list words fun w hw => (hU w).inner (hFc w hw)))
  have hEn (i : ℕ) : ContinuousOn (En i) (Icc 0 b) :=
    backwardWord_energy_continuous act' hb hA hu.1 hKc i
  have hL : ContDiff ℝ 1 L := (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const σ
  have hW : ContDiff ℝ 1 W := hL.pow j
  have hn (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ En i r :=
    backwardWord_energy_nonneg act' i (hK₀ r hr)
  have hwork (r : ℝ) (hr : r ∈ Ioo 0 b) : Work r ≤ C' *
      ∑ i ∈ Finset.range (j + 1), c i r * (Real.sqrt (En j r) * Real.sqrt (En (j-i) r)) := by
    let incl (y : Torus2) : Icc 0 b × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, y)
    have hIncl : Continuous incl := continuous_const.prodMk continuous_id
    apply backwardWord_work_le act' (A r) (u r) (K r) j (hKc.comp hIncl)
      (hK₀ r (Ioo_subset_Icc_self hr)) (fun w hw => (hFc w hw).comp hIncl)
      (fun w => (hU w).comp hIncl) hC.le (fun i => hc₀ i r (Ioo_subset_Icc_self hr))
    intro w hw y
    have h' := hGnorm w hw r hr y
    simp only at h'
    have hw' : w ∈ words := hw
    have hFw : F w = G w hw := by simp [F, hw']
    rw [hFw]
    refine h'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le)
    exact mul_le_mul_of_nonneg_right (hcurv i r (Ioo_subset_Icc_self hr) y)
      (List.sum_nonneg (by simp))
  have hbal := backwardWord_sum_balance act' hskew (σ := σ) hb j hA hu.1 hFc hFsol hK hKb ht
  change X j t + 2 * (∫ r in 0..t, D j r) = W 0 * En j 0 +
    (∫ r in 0..t, deriv W r * En j r) + 2 * (∫ r in 0..t, W r * Work r) at hbal
  have hW0 : W 0 = 0 := by simp [W, L, backwardWord_weight, j]
  rw [hW0, zero_mul, zero_add] at hbal
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hDc : ContinuousOn (D m) (Icc 0 b) := hL.continuous.continuousOn.pow m |>.mul (hEn j)
  have hXc (i : ℕ) : ContinuousOn (X i) (Icc 0 b) :=
    hL.continuous.continuousOn.pow i |>.mul (hEn i)
  have hgc : ContinuousOn g (Icc 0 b) :=
    (continuous_const.sub continuous_id).continuousOn.mul ((hc 0).pow 2)
  have hfc (i : ℕ) : ContinuousOn (f i) (Icc 0 b) :=
    ((continuous_const.sub continuous_id).pow (i + 1)).continuousOn.sqrt.mul (hc (i + 1))
  have hderiv : (∫ r in 0..t, deriv W r * En j r) ≤
      (m + 1 : ℝ) * (∫ r in 0..t, D m r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1
      ((hW.continuous_deriv_one.continuousOn.mul (hEn j)).mono hsub
        |>.intervalIntegrable_of_Icc ht.1)
      ((hDc.const_mul _).mono hsub |>.intervalIntegrable_of_Icc ht.1)
    intro r hr
    change deriv W r * En j r ≤ (m + 1 : ℝ) * (L r ^ m * En j r)
    simpa only [W, L, j, mul_assoc] using mul_le_mul_of_nonneg_right
      (backwardWord_weight_deriv (hb.trans hbσ) ⟨hr.1, hr.2.trans (ht.2.trans hbσ.le)⟩ m)
      (hn j r (hsub hr))
  let R (r : ℝ) := Real.sqrt (X j r) * (Real.sqrt (g r) * Real.sqrt (D m r) +
    ∑ i ∈ Finset.range (m + 1), f i r * Real.sqrt (X (j - (i + 1)) r))
  have hRc : ContinuousOn R (Icc 0 b) := (hXc j).sqrt.mul ((hgc.sqrt.mul hDc.sqrt).add
    (continuousOn_finsetSum _ fun i _ => (hfc i).mul (hXc (j - (i + 1))).sqrt))
  have hworkInt : (∫ r in 0..t, W r * Work r) ≤ C' * (∫ r in 0..t, R r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      ((hW.continuous.continuousOn.mul hWork).mono hsub |>.intervalIntegrable_of_Icc ht.1)
      ((hRc.const_mul C').mono hsub |>.intervalIntegrable_of_Icc ht.1)
    intro r hr
    have hr' : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hL' := backwardWord_weight_bounds (hb.trans hbσ) hbσ.le (Ioo_subset_Icc_self hr')
    calc
      _ ≤ W r * (C' * ∑ i ∈ Finset.range (j + 1), c i r *
          (Real.sqrt (En j r) * Real.sqrt (En (j - i) r))) :=
        mul_le_mul_of_nonneg_left (hwork r hr') (pow_nonneg hL'.1 _)
      _ ≤ C' * R r := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (backwardWord_weight_work_le hL'.1 hL'.2 m
          (e := fun i => En i r) (fun i => hc₀ i r (Ioo_subset_Icc_self hr'))) hC'.le
  change X j t + 2 * (∫ r in 0..t, D j r) ≤ (m + 1 : ℝ) *
    (∫ r in 0..t, D m r) + 2 * C' * (∫ r in 0..t, R r)
  linarith only [hbal, hderiv, hworkInt]

private theorem continuous_curvatureBackwardWord_potential (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {b : ℝ} (hb : 0 < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ)) :
    Continuous (fun p : Icc 0 b × Torus2 => curvatureHeatPotential S act (A p.1) p.2) := by
  have hF (i j : Fin 2) :
      Continuous (fun p : Icc 0 b × Torus2 => curvature S (A p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (A r) y i j)
      (contDiffOn_curvature_torusLift S hb (m := (⊤ : ℕ∞)) (by simpa using hA) i j).continuousOn
  change Continuous (fun p : Icc 0 b × Torus2 =>
    (2 : ℝ) • curvatureHeatAction act (curvature S (A p.1) p.2))
  exact ((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)

private theorem curvatureBackwardWord_base_energy (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {b : ℝ} (hb : 0 < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → OneFormVal E} {K : ℝ → Torus2 → ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (A r)) (Icc 0 b) u)
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (hK₀ : ∀ r ∈ Icc 0 b, ∀ y, 0 ≤ K r y) :
    let En := backwardWord_energy (oneFormAct act) A u K
    let α (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (A r) z‖
    let P := Real.exp (2 * ∫ r in 0..b, α r) * En 0 0
    (∀ t ∈ Icc 0 b, En 0 t ≤ P) ∧ (∫ r in 0..b, En 1 r) ≤ P := by
  intro En α P
  let R (r : ℝ) (y : Torus2) := curvatureHeatPotential S act (A r) y
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hR := continuous_curvatureBackwardWord_potential S act hb hA
  obtain ⟨hα, hαBound⟩ := continuousOn_sup_norm_and_bound (f := R) hR
  have hα₀ (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ α r :=
    (norm_nonneg (R r 0)).trans (hαBound r hr 0)
  have hE₀ (j : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ En j r :=
    backwardWord_energy_nonneg _ j (hK₀ r hr)
  have hbal (t : ℝ) (ht : t ∈ Icc 0 b) (ht₀ : 0 < t) :
      En 0 t + 2 * (∫ r in 0..t, En 1 r) ≤ Real.exp (2 * ∫ r in 0..t, α r) * En 0 0 := by
    have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hRt : Continuous (fun p : Icc 0 t × Torus2 => R p.1 p.2) :=
      continuous_curvatureBackwardWord_potential S act ht₀ (hA.mono (prod_mono_left hsub))
    have hut : IsClassicalSolOn (fun r f y => covLapOneForm act (A r) f y +
        R r y (f y)) (Icc 0 t) u := by
      refine ⟨hu.1.mono (prod_mono_left hsub), fun r hr y => ?_⟩
      have h : HasDerivAt (fun q => u q y) (covLapCurv S act (A r) (u r) y) r :=
        hu.2 r (interior_mono hsub hr) y
      rw [covLapCurv, ← curvatureHeatPotential_apply] at h
      exact h
    have hAt : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
        (Icc 0 t ×ˢ univ) := (hA.of_le (by simp)).mono (prod_mono_left hsub)
    have he := integral_weighted_oneForm_norm_sq_add_covD_sq_le
      act hSkew ht₀ hAt hRt hut (hK.mono (prod_mono_left hsub))
      (fun r hr => hKb r ⟨hr.1, hr.2.trans_le ht.2⟩) (fun r hr => hK₀ r (hsub hr))
    have he₀ (r : ℝ) : En 0 r = ∫ y, K r y * ‖u r y‖ ^ 2 := by
      simp only [En, backwardWord_energy, covariantWordEnergy, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWord]
    have he₁ (r : ℝ) (hr : r ∈ Icc 0 t) : En 1 r =
        ∫ y, K r y * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖covD act (A r) j (fun z => u r z i) y‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with y
      congr 1
      have hUs : ContDiff ℝ 1 (u r ∘ torusProj) :=
        (contDiff_torusLift_slice hu.1 (hsub hr)).of_le (by simp)
      have hword (j : Fin 2) : ‖covD (oneFormAct act) (A r) j (u r) y‖ ^ 2 =
          ∑ i : Fin 2, ‖covD act (A r) j (fun z => u r z i) y‖ ^ 2 :=
        norm_sq_covD_oneFormDiagonalAction act hUs j y
      rw [Finset.sum_comm]
      simp only [Fin.sum_univ_two, covariantWordEnergy, covariantDerivativeWords,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWord, hword]
    rw [he₀ t, he₀ 0, intervalIntegral.integral_congr
      (fun r hr => he₁ r (by simpa only [uIcc_of_le ht.1] using hr))]
    exact he
  have hP (t : ℝ) (ht : t ∈ Icc 0 b) :
      Real.exp (2 * ∫ r in 0..t, α r) * En 0 0 ≤ P := by
    apply mul_le_mul_of_nonneg_right _ (hE₀ 0 0 ⟨le_rfl, hb.le⟩)
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
        hα₀ r (Ioc_subset_Icc_self hr))) (hα.intervalIntegrable_of_Icc hb.le)) (by norm_num)
  refine ⟨fun t ht => ?_, ?_⟩
  · rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa using hP 0 ht
    have hi := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun r hr => hE₀ 1 r (Icc_subset_Icc_right ht.2 hr))
    linarith only [(hbal t ht h).trans (hP t ht), hi]
  · have hb' : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
    have hi := intervalIntegral.integral_nonneg (μ := volume) hb.le (hE₀ 1)
    linarith only [hbal b hb' hb, hE₀ 0 b hb', hi]

private theorem exists_reverse_curvatureWord_weighted_energy (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    let act' := oneFormAct act
    ∃ C : ℝ, 0 < C ∧ ∀ {b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < b → b < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 b) u →
      ∀ {K : ℝ → Torus2 → ℝ},
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ) →
      (∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r) →
      (∀ r ∈ Icc 0 b, ∀ y, 0 ≤ K r y) →
      ∀ {c : ℕ → ℝ → ℝ}, (∀ i, ContinuousOn (c i) (Icc 0 b)) →
      (∀ i r, r ∈ Icc 0 b → 0 ≤ c i r) →
      (∀ i r, r ∈ Icc 0 b → ∀ y, ((covariantDerivativeWords i).map fun w =>
        ‖covariantDerivativeWord S.bracket (B (σ - r))
          (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum ≤ c i r) →
      ∀ {R : ℝ}, 1 ≤ R → (∫ r in 0..b, (σ - r) * c 0 r ^ 2) ≤ R ^ 2 →
      (∀ i < m, (∫ r in 0..b, Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r) ≤ R) →
      let En := backwardWord_energy act' (fun r => B (σ - r)) u K
      let α (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B (σ - r)) z‖
      let P₀ := Real.exp (2 * ∫ r in 0..b, α r) * En 0 0
      ∀ j ≤ m,
        (∀ t ∈ Icc 0 b, backwardWord_weight σ t ^ j * En j t ≤ C * R ^ (2 * m) * P₀) ∧
        (∫ r in 0..b, backwardWord_weight σ r ^ j * En (j + 1) r) ≤ C * R ^ (2 * m) * P₀ := by
  intro act'
  induction m with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c _hc _hc₀ _hcurv R _hR _hg _hf En α P₀ j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.zero_add] using
      curvatureBackwardWord_base_energy S act hSkew hb (backwardWord_connection S hB hbσ hσT)
        hu hK hKb hK₀
  | succ m ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    obtain ⟨D, hD, hstep⟩ := exists_curvatureBackwardWord_energy_step S act hLie hSkew m
    let J := 2 * ((m + 1 : ℕ) + 1 : ℝ) + (2 * D * ((m + 1 : ℕ) + 1 : ℝ)) ^ 2
    have hJ : 1 ≤ J := by
      dsimp only [J]
      push_cast
      nlinarith only [sq_nonneg (2 * D * ((m : ℝ) + 1 + 1)), Nat.cast_nonneg (α := ℝ) m]
    refine ⟨J * C, mul_pos (zero_lt_one.trans_le hJ) hC, ?_⟩
    intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c hc hc₀ hcurv R hR hg hf En α P₀ j hj
    let X (j : ℕ) (r : ℝ) := backwardWord_weight σ r ^ j * En j r
    let V (j : ℕ) (r : ℝ) := backwardWord_weight σ r ^ j * En (j + 1) r
    let P := C * R ^ (2 * m) * P₀
    have hEn₀ : 0 ≤ En 0 0 := backwardWord_energy_nonneg act' 0 (hK₀ 0 ⟨le_rfl, hb.le⟩)
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hR) _))
      (mul_nonneg (Real.exp_nonneg _) hEn₀)
    have hprev' {i : ℕ} (hi : i ≤ m) :
        (∀ t ∈ Icc 0 b, X i t ≤ P) ∧ (∫ r in 0..b, V i r) ≤ P :=
      hprev hb hbσ hσT hB hu hK hKb hK₀ hc hc₀ hcurv hR hg
        (fun i hi => hf i (Nat.lt_succ_of_lt hi)) i hi
    have hJconv : J * R ^ 2 * P = (J * C) * R ^ (2 * (m + 1)) * P₀ := by
      dsimp only [P]
      rw [Nat.mul_succ, pow_add]
      ring
    change (∀ t ∈ Icc 0 b, X j t ≤ (J * C) * R ^ (2 * (m + 1)) * P₀) ∧
      (∫ r in 0..b, V j r) ≤ (J * C) * R ^ (2 * (m + 1)) * P₀
    rw [← hJconv]
    by_cases hj' : j ≤ m
    · have hJR : 1 ≤ J * R ^ 2 := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hR)
      have hP' : P ≤ J * R ^ 2 * P := le_mul_of_one_le_left hP hJR
      exact ⟨fun t ht => ((hprev' hj').1 t ht).trans hP', (hprev' hj').2.trans hP'⟩
    have hjeq : j = m + 1 := by omega
    subst j
    have hA := backwardWord_connection S hB hbσ hσT
    have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
    have hE (i : ℕ) : ContinuousOn (En i) (Icc 0 b) :=
      backwardWord_energy_continuous act' hb hA hu.1 hKc i
    have hW : Continuous (backwardWord_weight σ) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).div_const σ
    have hX (i : ℕ) : ContinuousOn (X i) (Icc 0 b) := hW.continuousOn.pow i |>.mul (hE i)
    have hV (i : ℕ) : ContinuousOn (V i) (Icc 0 b) := hW.continuousOn.pow i |>.mul (hE (i + 1))
    have hX₀ (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ X i r :=
      mul_nonneg (pow_nonneg (backwardWord_weight_bounds (hb.trans hbσ) hbσ.le hr).1 _)
        (backwardWord_energy_nonneg act' i (hK₀ r hr))
    have hV₀ (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ V i r :=
      mul_nonneg (pow_nonneg (backwardWord_weight_bounds (hb.trans hbσ) hbσ.le hr).1 _)
        (backwardWord_energy_nonneg act' (i + 1) (hK₀ r hr))
    have hgc : ContinuousOn (fun r => (σ - r) * c 0 r ^ 2) (Icc 0 b) :=
      (continuous_const.sub continuous_id).continuousOn.mul ((hc 0).pow 2)
    have hfc (i : ℕ) : ContinuousOn (fun r => Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r)
        (Icc 0 b) := ((continuous_const.sub continuous_id).pow (i + 1)).continuousOn.sqrt.mul
      (hc (i + 1))
    have hg₀ (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ (σ - r) * c 0 r ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hr.2.trans hbσ.le)) (sq_nonneg _)
    refine backwardWord_energy_step hb.le hD.le hR hP (m + 1) (hX (m + 1)) (hV m)
      hgc hfc (fun i => hX (m + 1 - (i + 1))) (hX₀ (m + 1)) (hV₀ m) hg₀
      (fun i r hr => mul_nonneg (Real.sqrt_nonneg _) (hc₀ _ _ hr)) hg
      (fun i hi => hf i (Finset.mem_range.mp hi)) (hprev' le_rfl).2
      (fun i _ => (hprev' (show m + 1 - (i + 1) ≤ m by omega)).1) (hV₀ (m + 1)) ?_
    intro t ht
    have hh := hstep hb hbσ hσT hB hu hK hKb hK₀ hc hc₀ hcurv t ht
    have hcoef : ((m : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef
      (intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun r hr => hV₀ m r (Icc_subset_Icc_right ht.2 hr)))) le_rfl)

private theorem curvatureBackwardWord_integral_potential_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {σ d T b : ℝ} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hd : 0 < d) (hdσ : d < σ) (hσT : σ ≤ T) (hb : b ∈ Icc 0 d) :
    let α (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
    (∫ r in 0..b, α (σ - r)) ≤ ∫ r in (σ - d)..σ, α r := by
  intro α
  let : NormedAddCommGroup (OneFormVal E →L[ℝ] OneFormVal E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let A (r : ℝ) := B (σ - r)
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (A r) z
  have hA := backwardWord_connection S hB hdσ hσT
  have hR := continuous_curvatureBackwardWord_potential S act hd (A := A) hA
  obtain ⟨hα, hαBound⟩ := continuousOn_sup_norm_and_bound (f := R) hR
  refine (intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2 ?_
    (hα.intervalIntegrable_of_Icc hd.le)).trans_eq ?_
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr => (norm_nonneg _).trans
        (hαBound r (Ioc_subset_Icc_self hr) 0))
  · simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := d) α σ

private theorem exists_curvatureBackwardWord_endpoint (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    let act' := oneFormAct act
    ∃ C : ℝ, 0 < C ∧ ∀ {d σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < d → d < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun r => curvature S (B r)) 0 T m ≠ ⊤ →
      ∀ {u : ℝ → Torus2 → OneFormVal E},
      IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 d) u →
      ∀ (w : List (Fin 2)), w.length = m → ∀ y : Torus2,
      let M := (curvNorm S B (fun r => curvature S (B r)) 0 T m).toReal
      let α (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
      Real.sqrt (backwardWord_weight σ d ^ m) *
        ‖covariantDerivativeWord act' (B (σ - d)) (u d) w y‖ ≤ C * (1 + M) ^ m *
          Real.exp (∫ r in (σ - d)..σ, α r) *
            Real.sqrt (∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2) := by
  intro act'
  obtain ⟨A, hA, henergy⟩ := exists_reverse_curvatureWord_weighted_energy S act hLie hSkew m
  let C := Real.sqrt A * ((2 : ℝ) ^ m) ^ m
  refine ⟨C, mul_pos (Real.sqrt_pos_of_pos hA) (by positivity), ?_⟩
  intro d σ T B hd hdσ hσT hB hM u hu w hw y M α
  let R := 1 + (2 : ℝ) ^ m * M
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨c, hc, hc₀, hcurv, hRint⟩ := backwardWord_reflected_control S hB hd hdσ hσT m hM
  let K (r : ℝ) (z : Torus2) := torusHeatKernel (d - r) (y - z)
  let U (r : ℝ) := covariantDerivativeWord act' (B (σ - r)) (u r) w
  let I := ∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg (fun z =>
    mul_nonneg (torusHeatKernel_pos hd _).le (sq_nonneg _))
  have hU := contDiffOn_covariantDerivativeWord act' hd (B := fun r => B (σ - r))
    (backwardWord_connection S hB hdσ hσT) hu.1 w
  have hlim : Tendsto (fun r => backwardWord_weight σ r ^ m * (∫ z, K r z * ‖U r z‖ ^ 2))
      (𝓝[<] d) (𝓝 (backwardWord_weight σ d ^ m * ‖U d y‖ ^ 2)) := by
    have hW : Continuous (fun r => backwardWord_weight σ r ^ m) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).div_const σ).pow m
    exact (hW.continuousAt.continuousWithinAt.tendsto).mul
      (tendsto_flatHeatRow_sqNorm_moving_slice_internal hd
        (continuous_torusLift_slab (f := U) hU.continuousOn) y)
  let J := ∫ r in (σ - d)..σ, α r
  have hsq : backwardWord_weight σ d ^ m * ‖U d y‖ ^ 2 ≤
      A * R ^ (2 * m) * (Real.exp (2 * J) * I) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hd] with b hb
    have hsub : Icc 0 b ⊆ Icc 0 d := Icc_subset_Icc_right hb.2.le
    have hu' : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 b) u :=
      ⟨hu.1.mono (prod_mono_left hsub), fun r hr => hu.2 r (interior_mono hsub hr)⟩
    obtain ⟨hK, hKb, hK₀⟩ := backwardWord_heat_weight hb.2 y
    obtain ⟨hg, hf⟩ := hRint b ⟨hb.1.le, hb.2.le⟩
    have h := (henergy hb.1 (hb.2.trans hdσ) hσT hB hu' hK hKb hK₀
      (fun j => (hc j).mono hsub) (fun j r hr => hc₀ j r (hsub hr))
      (fun j r hr => hcurv j r (hsub hr)) hR hg hf m le_rfl).1 b ⟨hb.1.le, le_rfl⟩
    have hE : (∫ z, K b z * ‖U b z‖ ^ 2) ≤
        backwardWord_energy act' (fun r => B (σ - r)) u K m b := by
      have hk : Continuous (K b) := (continuous_torusHeatKernel (sub_pos.mpr hb.2)).comp
        (continuous_const.sub continuous_id)
      have hslice (v : List (Fin 2)) :
          Continuous (covariantDerivativeWord act' (B (σ - b)) (u b) v) :=
        continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (f := fun r => covariantDerivativeWord act' (B (σ-r)) (u r) v)
            (contDiffOn_covariantDerivativeWord act' hd
            (B := fun r => B (σ - r))
            (backwardWord_connection S hB hdσ hσT) hu.1 v)
            (show b ∈ Icc 0 d from ⟨hb.1.le, hb.2.le⟩)).continuous
      exact integral_mono ((hk.mul ((hslice w).norm.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((hk.mul (backwardWord_continuous_list _
          fun v _ => (hslice v).norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun z => mul_le_mul_of_nonneg_left (hw ▸
          norm_sq_covariantDerivativeWord_le_energy act' (B (σ - b)) (u b) z w)
          (torusHeatKernel_pos (sub_pos.mpr hb.2) _).le)
    refine (mul_le_mul_of_nonneg_left hE (pow_nonneg
      (backwardWord_weight_bounds (hd.trans hdσ) hdσ.le (hsub ⟨hb.1.le, le_rfl⟩)).1 _)).trans ?_
    have hJ : (∫ r in 0..b, α (σ - r)) ≤ J :=
      curvatureBackwardWord_integral_potential_le S act hB hd hdσ hσT ⟨hb.1.le, hb.2.le⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 2 * (∫ r in 0..b, α (σ - r)) ≤ 2 * J by
        linarith only [hJ])) hI) (by positivity))
    simpa only [backwardWord_energy, covariantWordEnergy, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWord, sub_zero]
      using h
  have hroot := Real.sqrt_le_sqrt hsq
  have hJ' : Real.sqrt (Real.exp (2 * J)) = Real.exp J := by
    rw [two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_nonneg _)]
  rw [Real.sqrt_mul (pow_nonneg (backwardWord_weight_bounds (hd.trans hdσ) hdσ.le
    ⟨hd.le, le_rfl⟩).1 _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (mul_nonneg hA.le (pow_nonneg (zero_le_one.trans hR) _)),
    Real.sqrt_mul hA.le, pow_mul, ← pow_mul, show 2 * m = m * 2 by omega, pow_mul,
    Real.sqrt_sq (pow_nonneg (zero_le_one.trans hR) _),
    Real.sqrt_mul (Real.exp_nonneg _), hJ'] at hroot
  have hR' : R ≤ (2 : ℝ) ^ m * (1 + M) := by
    dsimp only [R]
    rw [mul_add, mul_one]
    gcongr
    exact one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.sqrt A * R ^ m * (Real.exp J * Real.sqrt I) := hroot
    _ ≤ Real.sqrt A * ((2 : ℝ) ^ m * (1 + M)) ^ m * (Real.exp J * Real.sqrt I) := by gcongr
    _ = _ := by dsimp only [C, I, J]; rw [mul_pow]; ring

/-- Internal (M3). TeX L4802–4854 and L4882–4928, general skew Lie action (the bracket theorem
`exists_isCovHeatKernelCurv_sourceWord_gaussian` becomes its specialization). -/
theorem exists_isCovHeatKernelCurv_sourceWord_gaussian_of_act (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel (OneFormVal E)}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S act T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
        ‖mixedKernelRow (oneFormAct act) B K T [] w 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t 0 j y x := by
  let c₀ := 2 * ‖act.toContinuousBilinearMap‖
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  filter_upwards [eventually_ge_atTop c₀] with C₀ hC₀
  have hC₀₀ := hc₀.trans hC₀
  refine ⟨hC₀₀, 1 / 32, by norm_num, fun j => ?_⟩
  let act' := oneFormAct act
  have hskew := oneFormAct_skew act hSkew
  obtain ⟨A, hA, hend⟩ := exists_curvatureBackwardWord_endpoint S act hLie hSkew j
  obtain ⟨D, hD, hdat⟩ := exists_backwardWord_midpoint_datum (E := OneFormVal E)
  obtain ⟨H, hH, hheat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let J := (4 : ℝ) ^ ((j : ℝ) / 2)
  let C := max H (A * D * J)
  have hC : 0 < C := hH.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  let τ := t - s
  let p := min s τ
  let N := curvNorm S B (fun r => curvature S (B r)) 0 T j
  let F (r : ℝ) := curvature S (B r)
  let G := gronwallFactor C₀ F s t
  let Q₀ (a b : ℝ) := ∫ r in a..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let P := p ^ (-(j : ℝ) / 2) * τ⁻¹ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ))
  have hτ : 0 < τ := sub_pos.mpr hst
  have hp : 0 < p := lt_min hs hτ
  have hP : 0 < P := by dsimp only [P]; positivity
  have hG : 1 ≤ G := one_le_gronwallFactor hC₀₀ _ _ _
  have hQ₀ {a b : ℝ} (hab : a ≤ b) :
      ENNReal.ofReal (Real.exp (Q₀ a b)) ≤ gronwallFactor C₀ F a b := by
    have hbound := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor
      S act B (c := 1) zero_le_one hab
    exact (by simpa only [one_mul] using hbound :
      ENNReal.ofReal (Real.exp (Q₀ a b)) ≤ gronwallFactor c₀ F a b).trans
        (gronwallFactor_mono_const hC₀ F a b)
  have hkernel {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T) (z z' : Torus2) :
      ‖K a z b z'‖ ≤ Real.exp (Q₀ a b) * torusHeatKernel (b - a) (z' - z) :=
    norm_isCovHeatKernelCurv_le_torusHeatKernel S act hSkew (hB.1.of_le (by simp))
      hK ha hab hb z z'
  simp only [mixedLagGaussianBound, zero_max, Nat.cast_zero, zero_add,
    show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  change ‖mixedKernelRow act' B K T [] w 0 s y t x‖ₑ ≤
    ENNReal.ofReal C * G * (1 + N) ^ j * ENNReal.ofReal P
  rw [← ofReal_norm]
  by_cases hj : j = 0
  · subst hj
    have hw' : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    have hh := hheat hτ hlag (x - y)
    rw [← dist_eq_norm] at hh
    have hdec : Real.exp (-dist x y ^ 2 / (8 * τ)) ≤
        Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      have hden : 0 < 8 * τ := mul_pos (by norm_num) hτ
      apply (div_le_div_iff₀ hτ hden).2
      nlinarith only [mul_nonneg hτ.le (sq_nonneg (dist x y))]
    have hb : torusHeatKernel τ (x - y) ≤ C * P := by
      refine hh.trans ?_
      simp only [P, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
      calc
        _ = H * (τ⁻¹ * Real.exp (-dist x y ^ 2 / (8 * τ))) := by ring
        _ ≤ _ := mul_le_mul (le_max_left H _)
          (mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hτ.le)) (by positivity) hC.le
    simp only [pow_zero, mul_one]
    have hh' : ‖K s y t x‖ ≤ Real.exp (Q₀ s t) * (C * P) :=
      (hkernel hs hst ht y x).trans
        (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _))
    change ENNReal.ofReal ‖K s y t x‖ ≤ _
    refine (ENNReal.ofReal_le_ofReal hh').trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul hC.le,
      ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp (Q₀ s t)))]
    exact mul_le_mul' (mul_le_mul' le_rfl (hQ₀ hst.le)) le_rfl
  by_cases hN : N = ⊤
  · have hC' : ENNReal.ofReal C * G ≠ 0 := mul_ne_zero
      (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) (ne_of_gt (zero_lt_one.trans_le hG))
    rw [hN, add_top, ENNReal.top_pow hj, ENNReal.mul_top hC',
      ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hP))]
    exact le_top
  let σ := (s + t) / 2
  let d := τ / 2
  have hd : 0 < d := half_pos hτ
  have hσd : σ - d = s := by dsimp only [σ, d, τ]; ring
  have hdσ : d < σ := sub_pos.mp (hσd ▸ hs)
  have hσt : σ < t := by dsimp only [σ]; linarith
  have hσT := hσt.le.trans ht
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => B p.1 (torusProj p.2))
      (Icc (σ - d) T ×ˢ univ) := hB.1.mono (prod_mono_left fun r hr =>
        ⟨hs.trans_le (hσd ▸ hr.1), hr.2⟩)
  let I := Q₀ s σ
  let L₀ := I + Q₀ σ t
  have hsσ : s < σ := by dsimp only [σ]; linarith
  have hGr : ENNReal.ofReal (Real.exp L₀) ≤ G := by
    rw [show L₀ = I + Q₀ σ t from rfl, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact (mul_le_mul' (hQ₀ hsσ.le) (hQ₀ hσt.le)).trans_eq
      (gronwallFactor_mul_split C₀ F hsσ.le hσt.le)
  let Q := mixedKernelRow act' B K T [] w 0 s y t x
  have hnorm : ‖Q‖ ≤ C * Real.exp L₀ * (1 + N.toReal) ^ j * P := by
    rw [← ContinuousLinearMap.adjoint.toLinearIsometry.norm_map Q]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    let u (r : ℝ) (z : Torus2) := (K (σ - r) z t x).adjoint v
    have hsol : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 d) u :=
      isClassicalSolOn_isCovHeatKernelCurv_adjoint_reverse S act hSkew hB' hK
        (hσd ▸ hs) (by simpa only [sub_zero] using hσt) ht x v
    have hv0 : Continuous (u 0) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hsol.1 (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl, hd.le⟩)).continuous
    have hdata := hdat hτ hlag x y (show 0 ≤ Real.exp (Q₀ σ t) * ‖v‖ by positivity) hv0 fun z => by
      have hh := ContinuousLinearMap.le_opNorm ((K σ z t x).adjoint) v
      have hn := ContinuousLinearMap.adjoint.toLinearIsometry.norm_map (K σ z t x)
      change ‖(K σ z t x).adjoint‖ = ‖K σ z t x‖ at hn
      rw [hn] at hh
      have htσ : t - σ = d := by dsimp only [σ, d, τ]; ring
      have hbound := hkernel (hs.trans hsσ) hσt ht z x
      rw [htσ] at hbound
      simp only [u, sub_zero]
      exact (hh.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))).trans_eq (by ring)
    have hh := hend hd hdσ hσT hB hN hsol w hw y
    rw [hσd] at hh
    have huEnd : u d = fun z => (K s z t x).adjoint v := by simp only [u, hσd]
    rw [huEnd] at hh
    change ‖(mixedKernelRow act' B K T [] w 0 s y t x).adjoint v‖ ≤ _
    rw [adjoint_mixedKernelRow_sourceWord act' hskew hB.1 hK.1 hs hst ht w y x v]
    let L := backwardWord_weight σ d
    have hL : p / 4 ≤ L := backwardWord_end_weight hs hst
    have hL' : 0 < L := (div_pos hp (by norm_num)).trans_le hL
    have hW : 0 < Real.sqrt (L ^ j) := Real.sqrt_pos_of_pos (pow_pos hL' _)
    have hInv : (Real.sqrt (L ^ j))⁻¹ ≤ J * p ^ (-(j : ℝ) / 2) := by
      rw [backwardWord_sqrt_pow_rpow hL'.le, ← Real.rpow_neg hL'.le, ← neg_div]
      have hf : -(j : ℝ) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hp (by norm_num)) hL hf).trans_eq ?_
      rw [Real.div_rpow hp.le (by norm_num : 0 ≤ (4 : ℝ)), neg_div,
        Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), div_inv_eq_mul, mul_comm]
    let Z := A * (1 + N.toReal) ^ j * Real.exp I *
      (D / τ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) *
        (Real.exp (Q₀ σ t) * ‖v‖))
    have hfirst := hh.trans (mul_le_mul_of_nonneg_left hdata (by positivity))
    change Real.sqrt (L ^ j) * ‖covariantDerivativeWord act' (B s)
      (fun z => (K s z t x).adjoint v) w y‖ ≤ Z at hfirst
    calc
      _ ≤ Z / Real.sqrt (L ^ j) := (le_div_iff₀ hW).2 (by simpa only [mul_comm] using hfirst)
      _ ≤ Z * (J * p ^ (-(j : ℝ) / 2)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hInv (by dsimp only [Z]; positivity)
      _ = (A * D * J) * Real.exp L₀ * (1 + N.toReal) ^ j * P * ‖v‖ := by
        dsimp only [P, Z, L₀]
        rw [Real.exp_add, div_eq_mul_inv]
        ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hN]
  gcongr

/-- TeX L4802–4854 and L4882–4928. Use the double source weights in the reversed word
energy induction and include the curvature potential through the interval Gronwall. -/
theorem exists_isCovHeatKernelCurv_sourceWord_gaussian (S : YMHSetting n 𝔤 V)
    :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel (OneFormVal 𝔤)}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernelCurv S S.bracket T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
        ‖mixedKernelRow (oneFormAct S.bracket) B K T [] w 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t 0 j y x :=
  exists_isCovHeatKernelCurv_sourceWord_gaussian_of_act S S.bracket
    S.bracket_act S.inner_bracket_left

end YangMillsGlobal.Proofs
