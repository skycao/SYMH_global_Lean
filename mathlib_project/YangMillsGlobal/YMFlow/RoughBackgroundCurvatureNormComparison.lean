/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian

import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Curvature2d
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the rough remainder bound with the frozen curvature norms -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev curvatureNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖

private noncomputable abbrev curvatureGradNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖

private noncomputable abbrev curvatureHessNorm01 (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
  ⨆ z : Torus2, ‖covariantHessian S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖

private theorem ofReal_iSup_le_iSup_ofReal {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (⨆ i, f i) ≤ ⨆ i, ENNReal.ofReal (f i) := by
  by_cases ht : (⨆ i, ENNReal.ofReal (f i)) = ⊤
  · rw [ht]; exact le_top
  · have h : (⨆ i, f i) ≤ (⨆ i, ENNReal.ofReal (f i)).toReal :=
      Real.iSup_le (fun i => by
        have := ENNReal.toReal_mono ht (le_iSup (fun i => ENNReal.ofReal (f i)) i)
        rwa [ENNReal.toReal_ofReal (hf i)] at this) ENNReal.toReal_nonneg
    calc _ ≤ ENNReal.ofReal ((⨆ i, ENNReal.ofReal (f i)).toReal) := ENNReal.ofReal_le_ofReal h
      _ = _ := ENNReal.ofReal_toReal ht

/-- Order-zero curvature action is bounded by the frozen `L¹_t L^∞_x` two-form norm. -/
theorem ofReal_curvature01ActionL1_le_twoFormL1LinfNorm
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ENNReal.ofReal (curvature01ActionL1 S S.bracket B 0 T) ≤
      ENNReal.ofReal (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T := by
  obtain ⟨hF₀c, -, -⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB
  have hc : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
  have hN0 (r : ℝ) : 0 ≤ curvatureNorm01 S B r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hint : IntegrableOn (curvatureNorm01 S B) (Icc 0 T) := hF₀c.integrableOn_Icc
  have hI : curvature01ActionL1 S S.bracket B 0 T =
      2 * ‖S.bracket.toContinuousBilinearMap‖ * ∫ r in Icc 0 T, curvatureNorm01 S B r := by
    unfold curvature01ActionL1
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
      integral_const_mul]
  rw [hI, ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hN0)]
  refine mul_le_mul_right ?_ _
  unfold twoFormL1LinfNorm
  refine lintegral_mono fun r => ?_
  have := ofReal_iSup_le_iSup_ofReal (fun z => ‖curvature S (B r) z 0 1‖)
    (fun _ => norm_nonneg _)
  simpa only [twoFormNorm_curvature_eq_norm] using this

/-- The exponential curvature loss of the Hessian bound is below the frozen Grönwall factor
once `C₀ ≥ 108 ‖bracket‖`. -/
theorem ofReal_exp_curvature01ActionL1_le_gronwallFactor
    (S : YMHSetting n 𝔤 V) {T C₀ : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    ENNReal.ofReal (Real.exp (54 * curvature01ActionL1 S S.bracket B 0 T)) ≤
      gronwallFactor C₀ (fun t => curvature S (B t)) 0 T := by
  have h := ofReal_curvature01ActionL1_le_twoFormL1LinfNorm S hT hB
  have hc : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
  unfold gronwallFactor ennrealExpMul
  split_ifs with htop
  · exact le_top
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal'] at h2
    have h3 := (le_max_left (curvature01ActionL1 S S.bracket B 0 T) 0).trans h2
    nlinarith [mul_le_mul_of_nonneg_right hC₀
      (ENNReal.toReal_nonneg (a := twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T))]


omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- The `twoFormNorm` of an antisymmetric two-form with zero diagonal is the norm of its
`01` component (same proof shape as `twoFormNorm_curvature_eq_norm`). -/
private theorem twoFormNorm_eq_norm_of_antisymm {Q : Fin 2 → Fin 2 → 𝔤}
    (h0 : Q 0 0 = 0) (h1 : Q 1 1 = 0) (hs : Q 1 0 = -Q 0 1) :
    twoFormNorm Q = ‖Q 0 1‖ := by
  unfold twoFormNorm
  simp only [Fin.sum_univ_two, h0, h1, hs, norm_zero, norm_neg]
  rw [show (1 / 2 : ℝ) * (0 ^ 2 + ‖Q 0 1‖ ^ 2 + (‖Q 0 1‖ ^ 2 + 0 ^ 2)) = ‖Q 0 1‖ ^ 2 by ring]
  exact Real.sqrt_sq (norm_nonneg _)

private theorem covariantDerivativeWord_neg_bracket (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → 𝔤) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord S.bracket A (fun z => -u z) w x =
      -covariantDerivativeWord S.bracket A u w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have h : covariantDerivativeWord S.bracket A (fun z => -u z) w =
        fun z => -covariantDerivativeWord S.bracket A u w z := funext ih
    change covD S.bracket A i (covariantDerivativeWord S.bracket A (fun z => -u z) w) x =
      -covD S.bracket A i (covariantDerivativeWord S.bracket A u w) x
    rw [h]
    simp [covD, torusPartial, deriv.fun_neg, add_comm]

private theorem covariantDerivativeWord_zero_bracket (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord S.bracket A (fun _ => (0 : 𝔤)) w x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    have h : covariantDerivativeWord S.bracket A (fun _ => (0 : 𝔤)) w = fun _ => 0 :=
      funext ih
    change covD S.bracket A i (covariantDerivativeWord S.bracket A (fun _ => (0 : 𝔤)) w) x = 0
    rw [h]
    simp [covD, torusPartial]

/-- Every covariant word derivative of the curvature two-form is antisymmetric with zero
diagonal, so its `twoFormNorm` is the norm of its `01` component. -/
theorem twoFormNorm_twoFormDerivativeWord_curvature (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : List (Fin 2)) (t : ℝ) (x : Torus2) :
    twoFormNorm (twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x) =
      ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖ := by
  have hd (i : Fin 2) :
      twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x i i = 0 := by
    change covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z i i) w x = 0
    rw [show (fun z => curvature S (B t) z i i) = fun _ => (0 : 𝔤) from
      funext fun z => curvature_self S (B t) z i]
    exact covariantDerivativeWord_zero_bracket S (B t) w x
  have hs : twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x 1 0 =
      -twoFormDerivativeWord S B (fun t => curvature S (B t)) w t x 0 1 := by
    change covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 1 0) w x =
      -covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x
    rw [show (fun z => curvature S (B t) z 1 0) = fun z => -curvature S (B t) z 0 1 from
      funext fun z => curvature_swap S (B t) z 0 1]
    exact covariantDerivativeWord_neg_bracket S (B t) _ w x
  exact (twoFormNorm_eq_norm_of_antisymm (hd 0) (hd 1) hs).trans rfl

private theorem list_sum_map_le_add {ι : Type*} (l : List ι) (X Y : ι → ℝ≥0∞) :
    (l.map Y).sum ≤ (l.map fun w => X w + Y w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add le_add_self ih

private theorem wordL1_le_curvNorm (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (T : ℝ) :
    (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [0] (1 / 2) 0 t) +
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [1] (1 / 2) 0 t) +
    ((∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [0, 0] 1 0 t) +
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [1, 0] 1 0 t) +
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [0, 1] 1 0 t) +
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) [1, 1] 1 0 t)) ≤
    curvNorm S B (fun t => curvature S (B t)) 0 T 2 := by
  have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
  have h2 : covariantDerivativeWords 2 = [[0, 0], [1, 0], [0, 1], [1, 1]] := rfl
  have hsum := Finset.sum_le_sum (s := Finset.range 3)
    (f := fun j : ℕ => ((covariantDerivativeWords j).map fun w =>
      ∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w
        ((j : ℝ) / 2) 0 t).sum)
    (g := fun j : ℕ => ((covariantDerivativeWords j).map fun w =>
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w
        (((j : ℝ) + 1) / 2) 0 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      ∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w
        ((j : ℝ) / 2) 0 t).sum)
    (fun j _ => list_sum_map_le_add _ _ _)
  refine le_trans ?_ hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1, h2]
  norm_num [List.sum_cons, List.sum_nil, add_assoc]

private theorem norm_le_sum_norm_fin2 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : OneFormVal W) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]

private theorem ofReal_curvatureGradNorm01_le_wordSup
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :
    ENNReal.ofReal (curvatureGradNorm01 S B r) ≤
      (([[0], [1]] : List (List (Fin 2))).map fun w => ⨆ x : Torus2,
        ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
          (fun z => curvature S (B r) z 0 1) w x‖).sum := by
  refine (ofReal_iSup_le_iSup_ofReal _ fun _ => norm_nonneg _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine iSup_le fun x => ?_
  refine (ENNReal.ofReal_le_ofReal (norm_le_sum_norm_fin2
    (covariantGradient S.bracket (B r) (fun z => curvature S (B r) z 0 1) x))).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add
    (le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
      (fun z => curvature S (B r) z 0 1) [0] x‖) x)
    (le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
      (fun z => curvature S (B r) z 0 1) [1] x‖) x)

private theorem ofReal_curvatureHessNorm01_le_wordSup
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :
    ENNReal.ofReal (curvatureHessNorm01 S B r) ≤
      (([[0, 0], [1, 0], [0, 1], [1, 1]] : List (List (Fin 2))).map fun w => ⨆ x : Torus2,
        ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
          (fun z => curvature S (B r) z 0 1) w x‖).sum := by
  refine (ofReal_iSup_le_iSup_ofReal _ fun _ => norm_nonneg _).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine iSup_le fun x => ?_
  set H := covariantHessian S.bracket (B r) (fun z => curvature S (B r) z 0 1) x with hH
  have h := (norm_le_sum_norm_fin2 H).trans
    (add_le_add (norm_le_sum_norm_fin2 (H 0)) (norm_le_sum_norm_fin2 (H 1)))
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  simp only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  -- components: `H a b = covD b (covD a F01) x`, i.e. the word `[b, a]`
  have e (a b : Fin 2) : ‖H a b‖ =
      ‖covariantDerivativeWord S.bracket (B r) (fun z => curvature S (B r) z 0 1) [b, a] x‖ :=
    rfl
  simp only [e, add_assoc]
  gcongr <;> first
    | exact le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
        (fun z => curvature S (B r) z 0 1) [0, 0] x‖) x
    | exact le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
        (fun z => curvature S (B r) z 0 1) [1, 0] x‖) x
    | exact le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
        (fun z => curvature S (B r) z 0 1) [0, 1] x‖) x
    | exact le_iSup (fun x => ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
        (fun z => curvature S (B r) z 0 1) [1, 1] x‖) x

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem aemeasurable_weightedWordSup {F : ℝ → Torus2 → 𝔤} {T p : ℝ} (hp : 0 ≤ p)
    (hF : Continuous (fun q : Icc (0 : ℝ) T × Torus2 => F q.1 q.2)) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal ((t - 0) ^ p) *
      ⨆ x : Torus2, ENNReal.ofReal ‖F t x‖) (volume.restrict (Icc 0 T)) := by
  have hc := continuousOn_iSup_norm_of_torusSlab hF
  have hω : ContinuousOn (fun t : ℝ => (t - 0) ^ p) (Icc 0 T) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ => Or.inr hp
  have hmeas : AEMeasurable
      (fun t : ℝ => ENNReal.ofReal ((t - 0) ^ p * ⨆ x : Torus2, ‖F t x‖))
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hω.mul hc).aemeasurable measurableSet_Icc)
  refine hmeas.congr ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => ?_))
  have hcont : Continuous fun x : Torus2 => F t x :=
    hF.comp (continuous_const.prodMk continuous_id :
      Continuous fun x : Torus2 => ((⟨t, ht⟩ : Icc (0 : ℝ) T), x))
  have hbdd : BddAbove (Set.range fun x : Torus2 => ‖F t x‖) :=
    (isCompact_range hcont.norm).bddAbove
  have hsup : ⨆ x : Torus2, ENNReal.ofReal ‖F t x‖ = ENNReal.ofReal (⨆ x, ‖F t x‖) :=
    (Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      (fun _ _ h => ENNReal.ofReal_le_ofReal h) hbdd).symm
  simp only [hsup]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.2 ht.1) _)

private theorem weightedTwoFormSup_word_eq (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : List (Fin 2)) (c t : ℝ) :
    weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t =
      ENNReal.ofReal ((t - 0) ^ c) * ⨆ x : Torus2, ENNReal.ofReal
        ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖ := by
  simp only [weightedTwoFormSup, twoFormNorm_twoFormDerivativeWord_curvature]

private theorem ofReal_weightedIntegral_le_wordL1
    {T c p : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hp : 0 ≤ p) {N : ℝ → ℝ}
    (hN : ContinuousOn N (Icc 0 T)) (hN0 : ∀ r, 0 ≤ N r)
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (ws : List (List (Fin 2)))
    (hm : ∀ w ∈ ws, AEMeasurable (fun t : ℝ =>
      weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t)
      (volume.restrict (Icc 0 T)))
    (hG : ∀ r ∈ Icc 0 T, ENNReal.ofReal (N r) ≤ (ws.map fun w => ⨆ x : Torus2,
      ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
        (fun z => curvature S (B r) z 0 1) w x‖).sum) :
    ENNReal.ofReal (∫ r in (0 : ℝ)..T, (r - 0) ^ p * (c * N r)) ≤
      ENNReal.ofReal c * (ws.map fun w =>
        ∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t).sum := by
  have hω : ContinuousOn (fun t : ℝ => (t - 0) ^ p) (Icc 0 T) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ => Or.inr hp
  have hω0 (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ (r - 0) ^ p :=
    Real.rpow_nonneg (sub_nonneg.2 hr.1) _
  have hf : ContinuousOn (fun r => (r - 0) ^ p * (c * N r)) (Icc 0 T) :=
    hω.mul (hN.const_mul c)
  rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr =>
        mul_nonneg (hω0 r hr) (mul_nonneg hc (hN0 r))))]
  have hlist : ∀ ws' : List (List (Fin 2)),
      (∀ w ∈ ws', AEMeasurable (fun t : ℝ =>
        weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t)
        (volume.restrict (Icc 0 T))) →
      ∫⁻ t in Icc 0 T, ENNReal.ofReal ((t - 0) ^ p) *
        (ws'.map fun w => ⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B t)
          (fun z => curvature S (B t) z 0 1) w x‖).sum ≤
      (ws'.map fun w => ∫⁻ t in Icc 0 T,
        weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t).sum := by
    intro ws'
    induction ws' with
    | nil => intro _; simp
    | cons a l ih =>
      intro hm'
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [lintegral_add_left' (by
        simpa [weightedTwoFormSup_word_eq] using hm' a (List.mem_cons_self))]
      exact add_le_add (by simp [weightedTwoFormSup_word_eq])
        (ih fun w hw => hm' w (List.mem_cons_of_mem _ hw))
  calc ∫⁻ r in Icc 0 T, ENNReal.ofReal ((r - 0) ^ p * (c * N r))
      ≤ ∫⁻ r in Icc 0 T, ENNReal.ofReal c * (ENNReal.ofReal ((r - 0) ^ p) *
          (ws.map fun w => ⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
            (fun z => curvature S (B r) z 0 1) w x‖).sum) := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        rw [ENNReal.ofReal_mul (hω0 r hr), ENNReal.ofReal_mul hc]
        refine (le_of_eq (mul_left_comm _ _ _)).trans ?_
        exact mul_le_mul_right (mul_le_mul_right (hG r hr) _) _
    _ = ENNReal.ofReal c * ∫⁻ r in Icc 0 T, ENNReal.ofReal ((r - 0) ^ p) *
          (ws.map fun w => ⨆ x : Torus2, ENNReal.ofReal ‖covariantDerivativeWord S.bracket (B r)
            (fun z => curvature S (B r) z 0 1) w x‖).sum :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * (ws.map fun w =>
          ∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t).sum :=
        mul_le_mul_right (hlist ws hm) _

private theorem wordSlab_continuous (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) (d e : Fin 2) :
    Continuous (fun q : Icc (0 : ℝ) T × Torus2 =>
      covD S.bracket (B q.1) d (fun z => curvature S (B q.1) z 0 1) q.2) ∧
    Continuous (fun q : Icc (0 : ℝ) T × Torus2 =>
      covD S.bracket (B q.1) e
        (covD S.bracket (B q.1) d (fun z => curvature S (B q.1) z 0 1)) q.2) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => curvature S (B p.1) (torusProj p.2) 0 1)
      (Icc 0 T ×ˢ univ) :=
    contDiffOn_curvature_torusLift S hT (m := (⊤ : ℕ∞)) (by simpa using hB.1) 0 1
  have hD : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        covD S.bracket (B p.1) d (fun z => curvature S (B p.1) z 0 1) (torusProj p.2))
      (Icc 0 T ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hT (m := (⊤ : ℕ∞))
      (u := fun r z => curvature S (B r) z 0 1) hB.1 (by simpa using hF) d
  have hDD : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => covD S.bracket (B p.1) e
        (covD S.bracket (B p.1) d (fun z => curvature S (B p.1) z 0 1)) (torusProj p.2))
      (Icc 0 T ×ˢ univ) :=
    contDiffOn_covD_torusLift S.bracket hT (m := (⊤ : ℕ∞))
      (u := fun r => covD S.bracket (B r) d (fun z => curvature S (B r) z 0 1)) hB.1
      (by simpa using hD) e
  exact ⟨continuous_torusLift_slab
      (f := fun r x => covD S.bracket (B r) d (fun z => curvature S (B r) z 0 1) x)
      hD.continuousOn,
    continuous_torusLift_slab
      (f := fun r x => covD S.bracket (B r) e
        (covD S.bracket (B r) d (fun z => curvature S (B r) z 0 1)) x)
      hDD.continuousOn⟩

private theorem aemeasurable_weightedTwoFormSup_word_one (S : YMHSetting n 𝔤 V) {T p : ℝ}
    (hT : 0 < T) (hp : 0 ≤ p) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (d : Fin 2) :
    AEMeasurable (fun t : ℝ =>
      weightedTwoFormSup S B (fun t => curvature S (B t)) [d] p 0 t)
      (volume.restrict (Icc 0 T)) := by
  simp only [weightedTwoFormSup_word_eq]
  exact aemeasurable_weightedWordSup (F := fun r x =>
    covD S.bracket (B r) d (fun z => curvature S (B r) z 0 1) x) hp
    (wordSlab_continuous S hT hB d 0).1

private theorem aemeasurable_weightedTwoFormSup_word_two (S : YMHSetting n 𝔤 V) {T p : ℝ}
    (hT : 0 < T) (hp : 0 ≤ p) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (e d : Fin 2) :
    AEMeasurable (fun t : ℝ =>
      weightedTwoFormSup S B (fun t => curvature S (B t)) [e, d] p 0 t)
      (volume.restrict (Icc 0 T)) := by
  simp only [weightedTwoFormSup_word_eq]
  exact aemeasurable_weightedWordSup (F := fun r x =>
    covD S.bracket (B r) e (covD S.bracket (B r) d (fun z => curvature S (B r) z 0 1)) x) hp
    (wordSlab_continuous S hT hB d e).2

private theorem hmeas_grad (S : YMHSetting n 𝔤 V) {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∀ w ∈ ([[0], [1]] : List (List (Fin 2))), AEMeasurable (fun t : ℝ =>
      weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t)
      (volume.restrict (Icc 0 T)) := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact aemeasurable_weightedTwoFormSup_word_one S hT hp hB 0
  · exact aemeasurable_weightedTwoFormSup_word_one S hT hp hB 1

private theorem hmeas_hess (S : YMHSetting n 𝔤 V) {T p : ℝ} (hT : 0 < T) (hp : 0 ≤ p)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∀ w ∈ ([[0, 0], [1, 0], [0, 1], [1, 1]] : List (List (Fin 2))), AEMeasurable (fun t : ℝ =>
      weightedTwoFormSup S B (fun t => curvature S (B t)) w p 0 t)
      (volume.restrict (Icc 0 T)) := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact aemeasurable_weightedTwoFormSup_word_two S hT hp hB 0 0
  · exact aemeasurable_weightedTwoFormSup_word_two S hT hp hB 1 0
  · exact aemeasurable_weightedTwoFormSup_word_two S hT hp hB 0 1
  · exact aemeasurable_weightedTwoFormSup_word_two S hT hp hB 1 1

theorem ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) :
    ENNReal.ofReal (weightedCurvatureGradient01L1 S S.bracket B 0 T +
        weightedCurvatureHessian01L1 S S.bracket B 0 T) ≤
      ENNReal.ofReal (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        curvNorm S B (fun t => curvature S (B t)) 0 T 2 := by
  obtain ⟨-, hF₁c, hF₂c⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB
  have hc : 0 ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ := by positivity
  have hg0 : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B 0 T :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hh0 : 0 ≤ weightedCurvatureHessian01L1 S S.bracket B 0 T :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (sub_nonneg.2 hr.1)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hg := ofReal_weightedIntegral_le_wordL1 (p := 1 / 2) hT hc (by norm_num) hF₁c
    (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) S B [[0], [1]]
    (hmeas_grad S hT (by norm_num) hB)
    (fun r _ => ofReal_curvatureGradNorm01_le_wordSup S B r)
  have hh := ofReal_weightedIntegral_le_wordL1 (p := 1) hT hc (by norm_num) hF₂c
    (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) S B [[0, 0], [1, 0], [0, 1], [1, 1]]
    (hmeas_hess S hT (by norm_num) hB)
    (fun r _ => ofReal_curvatureHessNorm01_le_wordSup S B r)
  rw [ENNReal.ofReal_add hg0 hh0]
  refine ((add_le_add ?_ ?_).trans (mul_add _ _ _).symm.le).trans
    (mul_le_mul_right (wordL1_le_curvNorm S B T) _)
  · simpa [weightedCurvatureGradient01L1, Real.sqrt_eq_rpow] using hg
  · simpa [weightedCurvatureHessian01L1, curvatureHessNorm01, Real.rpow_one, add_assoc] using hh


theorem ofReal_roughRemainderHessianFactor_le_gronwallPertLoss
    (S : YMHSetting n 𝔤 V) {T C₀ C₁ C₂ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : 0 < T) (hB : IsYMFlowOn S (Icc 0 T) B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht : 0 < t) (htT : t ≤ T)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    ENNReal.ofReal (roughRemainderHessianFactor S B C₁ C₂ t) ≤
      ENNReal.ofReal ((C₁ + 768 * C₂ + 792) *
          (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2) *
        gronwallPertLoss S C₀ T B 2 := by
  have hfull := roughRemainderHessianFactor_le_fullSlab S hT hB hC₁ hC₂ ht htT le_rfl
  have hpoly := ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm S hT hB
  have hexp := ofReal_exp_curvature01ActionL1_le_gronwallFactor S hT hB hC₀
  unfold gronwallPertLoss
  set c := ‖S.bracket.toContinuousBilinearMap‖ with hcdef
  set M := max 1 (2 * c) with hMdef
  set a := curvature01ActionL1 S S.bracket B 0 T with hadef
  set g := weightedCurvatureGradient01L1 S S.bracket B 0 T with hgdef
  set h := weightedCurvatureHessian01L1 S S.bracket B 0 T with hhdef
  set Cn := curvNorm S B (fun t => curvature S (B t)) 0 T 2 with hCndef
  set Gr := gronwallFactor C₀ (fun t => curvature S (B t)) 0 T with hGrdef
  have hc : 0 ≤ 2 * c := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * c ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hK : 0 ≤ C₁ + 768 * C₂ + 792 := by positivity
  have hg0 : 0 ≤ g :=
    intervalIntegral.integral_nonneg hT.le fun r _ => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hh0 : 0 ≤ h :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (sub_nonneg.2 hr.1)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hbase : ENNReal.ofReal (1 + g + h) ≤ ENNReal.ofReal M * (1 + Cn) := by
    calc ENNReal.ofReal (1 + g + h) = ENNReal.ofReal (1 + (g + h)) := by rw [add_assoc]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (g + h) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal M * 1 + ENNReal.ofReal M * Cn := by
          refine add_le_add ?_ ?_
          · simpa using ENNReal.ofReal_le_ofReal hM1
          · exact hpoly.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM2) _)
      _ = ENNReal.ofReal M * (1 + Cn) := (mul_add _ _ _).symm
  have hsq : ENNReal.ofReal ((1 + g + h) ^ 2) ≤ ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2 := by
    rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow hM0, ← mul_pow]
    exact by gcongr
  calc ENNReal.ofReal (roughRemainderHessianFactor S B C₁ C₂ t)
      ≤ ENNReal.ofReal ((C₁ + 768 * C₂ + 792) * (Real.exp (54 * a) * (1 + g + h) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hfull
    _ = ENNReal.ofReal (C₁ + 768 * C₂ + 792) *
          (ENNReal.ofReal (Real.exp (54 * a)) * ENNReal.ofReal ((1 + g + h) ^ 2)) := by
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ ENNReal.ofReal (C₁ + 768 * C₂ + 792) *
          (Gr * (ENNReal.ofReal (M ^ 2) * (1 + Cn) ^ 2)) :=
        by gcongr
    _ = ENNReal.ofReal ((C₁ + 768 * C₂ + 792) * M ^ 2) * (Gr * (1 + Cn) ^ 2) := by
        rw [ENNReal.ofReal_mul hK]
        ring

private theorem exists_word_bound (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List (Fin 2), w.length ≤ 2 → ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Torus2,
      ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖ ≤ K := by
  obtain ⟨h0c, h1c, h2c⟩ := continuousOn_curvatureJetNorms_of_isYMFlowOn S hT hB
  obtain ⟨hp0, hp1, hp2⟩ := curvatureJet_norm_le_iSup_of_isYMFlowOn S hT hB
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn h0c
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1c
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn h2c
  refine ⟨max 0 (max C0 (max C1 C2)), le_max_left _ _, ?_⟩
  intro w hw t ht x
  match w, hw with
  | [], _ =>
    exact ((hp0 t ht x).trans ((Real.le_norm_self _).trans (hC0 t ht))).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  | [d], _ =>
    exact ((hp1 t ht x 0 1 d).trans ((Real.le_norm_self _).trans (hC1 t ht))).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  | [e, d], _ =>
    exact ((hp2 t ht x 0 1 d e).trans ((Real.le_norm_self _).trans (hC2 t ht))).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

private theorem weightedTwoFormSup_le_const (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : List (Fin 2)) (c : ℝ), w.length ≤ 2 → 0 ≤ c →
      ∀ t ∈ Icc (0 : ℝ) T,
        weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t ≤
          ENNReal.ofReal (T ^ c) * ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := exists_word_bound S hT hB
  refine ⟨K, hK0, fun w c hw hc t ht => ?_⟩
  rw [weightedTwoFormSup_word_eq]
  exact mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.2 ht.1)
      (by linarith [ht.2]) hc))
    (iSup_le fun x => ENNReal.ofReal_le_ofReal (hK w hw t ht x))

private theorem length_eq_of_mem_covariantDerivativeWords :
    ∀ (j : ℕ) (w : List (Fin 2)), w ∈ covariantDerivativeWords j → w.length = j
  | 0, w, hw => by
    simp only [covariantDerivativeWords, List.mem_singleton] at hw
    subst hw
    rfl
  | j + 1, w, hw => by
    simp only [covariantDerivativeWords, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    obtain ⟨u, hu, rfl | rfl⟩ := hw <;>
      simp [length_eq_of_mem_covariantDerivativeWords j u hu]

private theorem list_sum_ne_top {l : List ℝ≥0∞} (h : ∀ a ∈ l, a ≠ ⊤) : l.sum ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact ENNReal.add_ne_top.2 ⟨h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem curvNorm_ne_top_of_isYMFlowOn (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 2 ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := weightedTwoFormSup_le_const S hT hB
  have hvol : volume (Icc (0 : ℝ) T) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hL1 (w : List (Fin 2)) (c : ℝ) (hw : w.length ≤ 2) (hc : 0 ≤ c) :
      ∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t ≠ ⊤ := by
    have hb : ENNReal.ofReal (T ^ c) * ENNReal.ofReal K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hvol) ?_
    calc _ ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal (T ^ c) * ENNReal.ofReal K :=
          setLIntegral_mono' measurableSet_Icc fun t ht => hK w c hw hc t ht
      _ = _ := setLIntegral_const _ _
  have hL2 (w : List (Fin 2)) (c : ℝ) (hw : w.length ≤ 2) (hc : 0 ≤ c) :
      (∫⁻ t in Icc 0 T, weightedTwoFormSup S B (fun t => curvature S (B t)) w c 0 t ^ (2 : ℝ))
        ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_).ne
    have hb : ENNReal.ofReal (T ^ c) * ENNReal.ofReal K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hb₂ : (ENNReal.ofReal (T ^ c) * ENNReal.ofReal K) ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hb₂ hvol) ?_
    calc _ ≤ ∫⁻ t in Icc 0 T,
          (ENNReal.ofReal (T ^ c) * ENNReal.ofReal K) ^ (2 : ℝ) :=
          setLIntegral_mono' measurableSet_Icc fun t ht =>
            ENNReal.rpow_le_rpow (hK w c hw hc t ht) (by norm_num)
      _ = _ := setLIntegral_const _ _
  unfold curvNorm
  refine ENNReal.sum_ne_top.2 fun j hj => list_sum_ne_top fun a ha => ?_
  have hj2 : j ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
  have hlen := (length_eq_of_mem_covariantDerivativeWords j w hw).trans_le hj2
  exact ENNReal.add_ne_top.2 ⟨hL2 w _ hlen (by positivity), hL1 w _ hlen (by positivity)⟩

theorem twoFormL1LinfNorm_curvature_ne_top (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    twoFormL1LinfNorm (fun t => curvature S (B t)) 0 T ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_word_bound S hT hB
  have hvol : volume (Icc (0 : ℝ) T) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  unfold twoFormL1LinfNorm
  have hKfin : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hKfin hvol) ?_
  calc _ ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal K := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => iSup_le fun x => ?_
        rw [twoFormNorm_curvature_eq_norm]
        exact ENNReal.ofReal_le_ofReal (hK [] (by simp) t ht x)
    _ = _ := setLIntegral_const _ _

/-- The frozen `M_T` prefactor is finite on a smooth closed slab. -/
theorem gronwallPertLoss_ne_top_of_isYMFlowOn (S : YMHSetting n 𝔤 V) {T C₀ : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B) :
    gronwallPertLoss S C₀ T B 2 ≠ ⊤ := by
  have hL := twoFormL1LinfNorm_curvature_ne_top S hT hB
  have hG : gronwallFactor C₀ (fun t => curvature S (B t)) 0 T ≠ ⊤ := by
    unfold gronwallFactor ennrealExpMul
    rw [ite_eq_right hL]
    exact ENNReal.ofReal_ne_top
  unfold gronwallPertLoss
  exact ENNReal.mul_ne_top hG
    (ENNReal.pow_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, curvNorm_ne_top_of_isYMFlowOn S hT hB⟩))

/-- Real form of the Hessian factor comparison on a smooth closed slab. -/
theorem roughRemainderHessianFactor_le_gronwallPertLoss_toReal
    (S : YMHSetting n 𝔤 V) {T C₀ C₁ C₂ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : 0 < T) (hB : IsYMFlowOn S (Icc 0 T) B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ht : 0 < t) (htT : t ≤ T)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    roughRemainderHessianFactor S B C₁ C₂ t ≤
      (C₁ + 768 * C₂ + 792) * (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 *
        (gronwallPertLoss S C₀ T B 2).toReal := by
  have hfin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT hB
  have h := ofReal_roughRemainderHessianFactor_le_gronwallPertLoss S hT hB hC₁ hC₂ ht htT hC₀
  have hK : 0 ≤ (C₁ + 768 * C₂ + 792) *
      (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2 := by positivity
  calc roughRemainderHessianFactor S B C₁ C₂ t
      ≤ max (roughRemainderHessianFactor S B C₁ C₂ t) 0 := le_max_left _ _
    _ = (ENNReal.ofReal (roughRemainderHessianFactor S B C₁ C₂ t)).toReal :=
        ENNReal.toReal_ofReal'.symm
    _ ≤ (ENNReal.ofReal ((C₁ + 768 * C₂ + 792) *
          (max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖)) ^ 2) *
          gronwallPertLoss S C₀ T B 2).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]

/-- The value and first-jet remainder estimates use at most the frozen `M_T` loss,
up to a constant that depends only on the bracket. -/
theorem curvatureHeatGradientFactor_le_gronwallPertLoss_toReal
    (S : YMHSetting n 𝔤 V) {T C₀ t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hT : 0 < T) (hB : IsYMFlowOn S (Icc 0 T) B) (ht : 0 < t) (htT : t ≤ T)
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀) :
    curvatureHeatGradientFactor S S.bracket B 0 t ≤
      max 1 (2 * ‖S.bracket.toContinuousBilinearMap‖) *
        (gronwallPertLoss S C₀ T B 2).toReal := by
  have hfin := gronwallPertLoss_ne_top_of_isYMFlowOn (C₀ := C₀) S hT hB
  have hfull := curvatureHeatGradientFactor_le_fullSlab S hT hB ht htT le_rfl
  have hpoly := ofReal_weightedCurvatureGradientHessian01L1_le_curvNorm S hT hB
  have hexp := ofReal_exp_curvature01ActionL1_le_gronwallFactor S hT hB hC₀
  unfold gronwallPertLoss at hfin ⊢
  set c := ‖S.bracket.toContinuousBilinearMap‖
  set M := max 1 (2 * c)
  set a := curvature01ActionL1 S S.bracket B 0 T
  set g := weightedCurvatureGradient01L1 S S.bracket B 0 T
  set h := weightedCurvatureHessian01L1 S S.bracket B 0 T
  set Cn := curvNorm S B (fun t => curvature S (B t)) 0 T 2
  set Gr := gronwallFactor C₀ (fun t => curvature S (B t)) 0 T
  have hc : 0 ≤ 2 * c := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 * c ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have ha0 : 0 ≤ a :=
    intervalIntegral.integral_nonneg hT.le fun r _ =>
      mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _)
  have hh0 : 0 ≤ h :=
    intervalIntegral.integral_nonneg hT.le fun r hr => mul_nonneg (sub_nonneg.2 hr.1)
      (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hbase : ENNReal.ofReal (1 + g) ≤ ENNReal.ofReal M * (1 + Cn) := by
    calc ENNReal.ofReal (1 + g) ≤ ENNReal.ofReal 1 + ENNReal.ofReal g := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal M * 1 + ENNReal.ofReal M * Cn := by
          refine add_le_add ?_ ?_
          · simpa using ENNReal.ofReal_le_ofReal hM1
          · refine (ENNReal.ofReal_le_ofReal (by linarith)).trans
              (hpoly.trans (by gcongr))
      _ = ENNReal.ofReal M * (1 + Cn) := (mul_add _ _ _).symm
  have hCn : 1 + Cn ≤ (1 + Cn) ^ 2 :=
    calc 1 + Cn = (1 + Cn) ^ 1 := (pow_one _).symm
      _ ≤ (1 + Cn) ^ 2 := pow_le_pow_right' le_self_add (by norm_num)
  have hmain : ENNReal.ofReal (curvatureHeatGradientFactor S S.bracket B 0 t) ≤
      ENNReal.ofReal M * (Gr * (1 + Cn) ^ 2) :=
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * a) * (1 + g)) := ENNReal.ofReal_le_ofReal hfull
      _ = ENNReal.ofReal (Real.exp (2 * a)) * ENNReal.ofReal (1 + g) :=
          ENNReal.ofReal_mul (Real.exp_nonneg _)
      _ ≤ Gr * (ENNReal.ofReal M * (1 + Cn)) :=
          mul_le_mul' ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))).trans hexp)
            hbase
      _ = ENNReal.ofReal M * (Gr * (1 + Cn)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hCn)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hmain
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at hreal
  change curvatureHeatGradientFactor S S.bracket B 0 t ≤ M * (Gr * (1 + Cn) ^ 2).toReal
  exact (le_max_left _ _).trans hreal

end YangMillsGlobal

end
