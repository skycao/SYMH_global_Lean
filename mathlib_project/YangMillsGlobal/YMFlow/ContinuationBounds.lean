/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.ContinuationComparison
public import YangMillsGlobal.YMFlow.Curvature2d

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Order.DenselyOrdered
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Continuation estimates for Yang–Mills flow on the two-torus

The curvature equation and the skew-adjointness of the bracket turn the flat
heat operator on squared norms into a scalar subsolution inequality.
-/

public section

open Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def continuationLift {E : Type*} (f : ℝ → Torus2 → E)
    (q : ℝ × (Fin 2 → ℝ)) : E :=
  f q.1 (torusProj q.2)

private theorem continuation_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {I : Set ℝ} {m : ℕ∞ω}
    (hf : ContDiffOn ℝ m (continuationLift f) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ m (f t ∘ torusProj) :=
  hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨ht, mem_univ y⟩)

private theorem continuation_partial_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    (hf : ContDiffOn ℝ (m + 1) (continuationLift f) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (continuationLift (fun t => torusPartial j (f t))) (Icc a b ×ˢ univ) := by
  let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
  let w : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hdf : ContDiffOn ℝ m (fderivWithin ℝ (continuationLift f) D) D :=
    hf.fderivWithin hu le_rfl
  apply ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hdf).congr
  rintro ⟨t, y⟩ hty
  have ht : t ∈ Icc a b := hty.1
  have hs := (continuation_slice hf ht).differentiable (by simp) y
  have hd := (hf.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
  have hspace := hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨ht, mem_univ z⟩))
  change HasFDerivAt (f t ∘ torusProj) _ y at hspace
  change torusPartial j (f t) (torusProj y) = _
  rw [torusPartial_torusProj hs, hspace.fderiv]
  rfl

private theorem continuation_curvature_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ (m + 1) (continuationLift B) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ m (continuationLift (fun t x => curvature S (B t) x 0 1))
      (Icc a b ×ˢ univ) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hcomp (j : Fin 2) : ContDiffOn ℝ (m + 1)
      (continuationLift (fun t x => B t x j)) (Icc a b ×ˢ univ) :=
    (p j).contDiff.comp_contDiffOn hB
  have hleft := S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hcomp 0)
  have hbr : ContDiffOn ℝ (m + 1)
      (continuationLift (fun t x => S.bracket (B t x 0) (B t x 1))) (Icc a b ×ˢ univ) :=
    hleft.clm_apply (hcomp 1)
  exact ((continuation_partial_lift hab (hcomp 1) 0).sub
    (continuation_partial_lift hab (hcomp 0) 1)).add (hbr.of_le (by simp))

private theorem continuation_partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Torus2 → E} {m : ℕ∞ω}
    (hu : ContDiff ℝ (m + 1) (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ m (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  exact (hu.fderiv_right le_rfl).clm_apply contDiff_const

private theorem continuation_covD_smooth (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤} {m : ℕ∞ω}
    (hA : ContDiff ℝ m (A ∘ torusProj)) (hu : ContDiff ℝ (m + 1) (u ∘ torusProj))
    (j : Fin 2) : ContDiff ℝ m (covD S.bracket A j u ∘ torusProj) := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  exact (continuation_partial_smooth hu j).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp (p.contDiff.comp hA)).clm_apply
      (hu.of_le (by simp)))

private theorem continuation_partial_inner (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u v : Torus2 → 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => inner ℝ (u y) (v y)) x =
      inner ℝ (covD S.bracket A j u x) (v x) + inner ℝ (u x) (covD S.bracket A j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have hpair : ContDiff ℝ 1 ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) := hu.inner ℝ hv
  have hp := fderiv_inner_apply ℝ hu' hv' (Pi.single j 1)
  change fderiv ℝ ((fun z => inner ℝ (u z) (v z)) ∘ torusProj) y (Pi.single j 1) = _ at hp
  rw [torusPartial_torusProj (hpair.differentiable (by simp) y), covD, covD,
    torusPartial_torusProj hu', torusPartial_torusProj hv', hp,
    inner_add_left, inner_add_right, S.inner_bracket_left]
  simp only [Function.comp_apply]
  abel

private theorem continuation_partial_norm_sq (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {u : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ‖u y‖ ^ 2) x = 2 * inner ℝ (u x) (covD S.bracket A j u x) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [continuation_partial_inner S A hu hu, real_inner_comm (covD S.bracket A j u x), two_mul]

/-- The pointwise Bochner identity for the adjoint covariant derivative on the flat torus. -/
theorem flatLap_norm_sq_eq_covLap (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {u : Torus2 → 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (x : Torus2) :
    flatLap (fun y => ‖u y‖ ^ 2) x =
      2 * inner ℝ (u x) (covLap S.bracket A u x) +
        2 * ∑ j : Fin 2, ‖covD S.bracket A j u x‖ ^ 2 := by
  have hu₁ := hu.of_le one_le_two
  have hu₂ : ContDiff ℝ (1 + 1) (u ∘ torusProj) := hu.of_le (by norm_num)
  have hgrad (j : Fin 2) := continuation_covD_smooth S hA hu₂ j
  have hsecond (j : Fin 2) :
      torusPartial j (torusPartial j (fun y => ‖u y‖ ^ 2)) x =
        2 * (‖covD S.bracket A j u x‖ ^ 2 +
          inner ℝ (u x) (covD S.bracket A j (covD S.bracket A j u) x)) := by
    rw [show torusPartial j (fun y => ‖u y‖ ^ 2) = _ from
      funext (continuation_partial_norm_sq S A hu₁ j)]
    have hs : torusPartial j (fun y => 2 * inner ℝ (u y) (covD S.bracket A j u y)) x =
        2 * torusPartial j (fun y => inner ℝ (u y) (covD S.bracket A j u y)) x :=
      deriv_const_mul_field 2
    rw [hs, continuation_partial_inner S A hu₁ (hgrad j), real_inner_self_eq_norm_sq]
  simp only [flatLap, covLap, hsecond, Fin.sum_univ_two, inner_add_right]
  ring

private theorem continuation_le_on_Icc {q : ℝ → Torus2 → ℝ} {b M : ℝ} (hb : 0 < b)
    (hc : ContinuousOn (continuationLift q) (Icc 0 b ×ˢ univ))
    (h : ∀ t ∈ Ico 0 b, ∀ x, q t x ≤ M) :
    ∀ t ∈ Icc 0 b, ∀ x, q t x ≤ M := by
  intro t ht x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hs : ContinuousOn (fun s => q s (torusProj y)) (Icc 0 b) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ y⟩)
  rw [← closure_Ico hb.ne] at hs ht
  exact le_on_closure (fun s hs' => h s hs' _) hs continuousOn_const ht

/-- The supremum of the squared curvature component cannot increase on a closed slab. -/
theorem IsYMFlowOn.norm_sq_curvature_le (S : YMHSetting n 𝔤 V) {b M : ℝ} (hb : 0 < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 b) B)
    (h0 : ∀ x, ‖curvature S (B 0) x 0 1‖ ^ 2 ≤ M) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖curvature S (B t) x 0 1‖ ^ 2 ≤ M := by
  let f (s : ℝ) (x : Torus2) := curvature S (B s) x 0 1
  let q (s : ℝ) (x : Torus2) := ‖f s x‖ ^ 2
  let q' (s : ℝ) (x : Torus2) := 2 * inner ℝ (f s x) (covLap S.bracket (B s) (f s) x)
  have hf : ContDiffOn ℝ 2 (continuationLift f) (Icc 0 b ×ˢ univ) :=
    continuation_curvature_lift S hb (hB.1.of_le (by simp))
  have hq : ContDiffOn ℝ 2 (continuationLift q) (Icc 0 b ×ˢ univ) := hf.norm_sq ℝ
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      HasDerivAt (fun s => q s x) (q' t x) t :=
    (hB.hasDerivAt_curvature (by rwa [interior_Icc]) x).norm_sq
  have hineq (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      q' t x - flatLap (q t) x ≤ 0 * q t x + 0 := by
    have ht' := Ioo_subset_Icc_self ht
    have hBt := continuation_slice (m := 1) (hB.1.of_le (by simp)) ht'
    have hft := continuation_slice hf ht'
    have hnorm := flatLap_norm_sq_eq_covLap S hBt hft x
    change flatLap (q t) x = q' t x + _ at hnorm
    rw [hnorm, zero_mul, add_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  apply continuation_le_on_Icc hb hq.continuousOn
  intro t ht x
  simpa only [zero_mul, Real.exp_zero, zero_add, add_zero, one_mul] using
    (heatSubsolution_le_exp_of_contDiffOn (c := 0) (d := 0) (M := M)
      le_rfl le_rfl hq hd hineq h0 t ht x)

private theorem continuation_covD_lift (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → 𝔤} {m : ℕ∞ω}
    (hB : ContDiffOn ℝ m (continuationLift B) (Icc a b ×ˢ univ))
    (hu : ContDiffOn ℝ (m + 1) (continuationLift u) (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ m (continuationLift (fun t => covD S.bracket (B t) j (u t)))
      (Icc a b ×ˢ univ) := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hleft :=
    S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (p.contDiff.comp_contDiffOn hB)
  exact (continuation_partial_lift hab hu j).add (hleft.clm_apply (hu.of_le (by simp)))

private theorem continuation_curvature_smooth (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {m : ℕ∞ω} (hA : ContDiff ℝ (m + 1) (A ∘ torusProj))
    (i j : Fin 2) :
    ContDiff ℝ m ((fun x => curvature S A x i j) ∘ torusProj) := by
  have hcomp (k : Fin 2) : ContDiff ℝ (m + 1) ((fun y => A y k) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA
  have hleft := S.bracket.toContinuousBilinearMap.contDiff.comp (hcomp i)
  exact ((continuation_partial_smooth (hcomp j) i).sub
    (continuation_partial_smooth (hcomp i) j)).add
    ((hleft.clm_apply (hcomp j)).of_le (by simp))

private theorem continuation_partial_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y + v y) x = torusPartial j u x + torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have hd : DifferentiableAt ℝ ((fun z => u z + v z) ∘ torusProj) y := hud.add hvd
  rw [torusPartial_torusProj hd, torusPartial_torusProj hud, torusPartial_torusProj hvd]
  exact DFunLike.congr_fun (fderiv_add hud hvd) _

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuation_partial_sub {u v : Torus2 → 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2)
    (x : Torus2) :
    torusPartial j (fun y => u y - v y) x = torusPartial j u x - torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have hd : DifferentiableAt ℝ ((fun z => u z - v z) ∘ torusProj) y := hud.sub hvd
  rw [torusPartial_torusProj hd, torusPartial_torusProj hud, torusPartial_torusProj hvd]
  exact DFunLike.congr_fun (fderiv_sub hud hvd) _

private theorem continuation_covD_add (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => u y + v y) x =
      covD S.bracket A j u x + covD S.bracket A j v x := by
  simp only [covD, continuation_partial_add hu hv, map_add]
  abel

private theorem continuation_covD_sub (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => u y - v y) x =
      covD S.bracket A j u x - covD S.bracket A j v x := by
  simp only [covD, continuation_partial_sub hu hv, map_sub]
  abel

private theorem continuation_partial_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (i j : Fin 2) (x : Torus2) :
    torusPartial i (torusPartial j u) x = torusPartial j (torusPartial i u) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd : DifferentiableAt ℝ (fderiv ℝ (u ∘ torusProj)) y :=
    (hu.contDiffAt.fderiv_right_succ (n := 1)).differentiableAt (by simp)
  have hlift (k : Fin 2) : HasFDerivAt (torusPartial k u ∘ torusProj)
      ((ContinuousLinearMap.apply ℝ E (Pi.single k 1)).comp
        (fderiv ℝ (fderiv ℝ (u ∘ torusProj)) y)) y := by
    have heq : torusPartial k u ∘ torusProj =
        fun z => fderiv ℝ (u ∘ torusProj) z (Pi.single k 1) :=
      funext fun z => torusPartial_torusProj (hu.differentiable (by simp) z) k
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ E (Pi.single k 1)).hasFDerivAt.comp y hd.hasFDerivAt
  rw [torusPartial_torusProj (hlift j).differentiableAt,
    torusPartial_torusProj (hlift i).differentiableAt, (hlift j).fderiv, (hlift i).fderiv]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private theorem continuation_bracket_leibniz (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    S.bracket X (S.bracket Y Z) = S.bracket (S.bracket X Y) Z + S.bracket Y (S.bracket X Z) := by
  apply S.ι_injective
  simp only [map_add, S.ι_bracket]
  noncomm_ring

private theorem continuation_partial_bracket (S : YMHSetting n 𝔤 V)
    {u v : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => S.bracket (u y) (v y)) x =
      S.bracket (torusPartial j u x) (v x) + S.bracket (u x) (torusPartial j v x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  let br := S.bracket.toContinuousBilinearMap
  have hd := (br.hasFDerivAt.comp y hud.hasFDerivAt).clm_apply hvd.hasFDerivAt
  change HasFDerivAt ((fun z => S.bracket (u z) (v z)) ∘ torusProj) _ y at hd
  rw [torusPartial_torusProj hd.differentiableAt, hd.fderiv,
    torusPartial_torusProj hud, torusPartial_torusProj hvd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact add_comm _ _

private theorem continuation_covD_bracket (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => S.bracket (u y) (v y)) x =
      S.bracket (covD S.bracket A j u x) (v x) + S.bracket (u x) (covD S.bracket A j v x) := by
  simp only [covD, continuation_partial_bracket S hu hv, map_add, LinearMap.add_apply]
  rw [continuation_bracket_leibniz S (A x j) (u x) (v x)]
  abel

private theorem continuation_covD_comm (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (i j : Fin 2) (x : Torus2) :
    covD S.bracket A i (covD S.bracket A j u) x - covD S.bracket A j (covD S.bracket A i u) x =
      S.bracket (curvature S A x i j) (u x) := by
  have hu₁ := hu.of_le one_le_two
  have hu₂ : ContDiff ℝ (1 + 1) (u ∘ torusProj) := hu.of_le (by norm_num)
  have hAcomp (k : Fin 2) : ContDiff ℝ 1 ((fun y => A y k) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k).contDiff.comp hA
  have expand (k l : Fin 2) :
      covD S.bracket A k (covD S.bracket A l u) x =
        torusPartial k (torusPartial l u) x +
          S.bracket (torusPartial k (fun y => A y l) x) (u x) +
          S.bracket (A x l) (torusPartial k u x) +
          S.bracket (A x k) (torusPartial l u x) +
          S.bracket (A x k) (S.bracket (A x l) (u x)) := by
    have hbr : ContDiff ℝ 1 ((fun y => S.bracket (A y l) (u y)) ∘ torusProj) :=
      (S.bracket.toContinuousBilinearMap.contDiff.comp (hAcomp l)).clm_apply hu₁
    simp only [covD]
    change torusPartial k (fun y => torusPartial l u y + S.bracket (A y l) (u y)) x + _ = _
    rw [continuation_partial_add (continuation_partial_smooth hu₂ l) hbr,
      continuation_partial_bracket S (hAcomp l) hu₁, map_add]
    abel
  rw [expand i j, expand j i, continuation_partial_commute hu i j x]
  simp only [curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [continuation_bracket_leibniz S (A x i) (A x j) (u x)]
  abel

private theorem continuation_covLap_smooth (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hu : ContDiff ℝ 3 (u ∘ torusProj)) :
    ContDiff ℝ 1 (covLap S.bracket A u ∘ torusProj) := by
  have hA₁ := hA.of_le one_le_two
  have hd₂ (j : Fin 2) : ContDiff ℝ 2 (covD S.bracket A j u ∘ torusProj) :=
    continuation_covD_smooth S hA (hu.of_le (by norm_num)) j
  have hdd₁ (j : Fin 2) : ContDiff ℝ 1 (covD S.bracket A j (covD S.bracket A j u) ∘ torusProj) :=
    continuation_covD_smooth S hA₁ ((hd₂ j).of_le (by norm_num)) j
  simpa only [Function.comp_def, covLap, Fin.sum_univ_two] using (hdd₁ 0).add (hdd₁ 1)

private theorem continuation_covLap_commutator (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hu : ContDiff ℝ 3 (u ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (covLap S.bracket A u) x - covLap S.bracket A (covD S.bracket A i u) x =
      ∑ j : Fin 2, (S.bracket (covD S.bracket A j (fun y => curvature S A y i j) x) (u x) +
        (2 : ℝ) • S.bracket (curvature S A x i j) (covD S.bracket A j u x)) := by
  let D := covD S.bracket A
  let F (j : Fin 2) (y : Torus2) := curvature S A y i j
  have hA₁ := hA.of_le one_le_two
  have hu₁ : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hu₂ : ContDiff ℝ 2 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hdu₂ (j : Fin 2) : ContDiff ℝ 2 (D j u ∘ torusProj) :=
    continuation_covD_smooth S hA (hu.of_le (by norm_num)) j
  have hddu₁ (j k : Fin 2) : ContDiff ℝ 1 (D j (D k u) ∘ torusProj) :=
    continuation_covD_smooth S hA₁ ((hdu₂ k).of_le (by norm_num)) j
  have hstep (j : Fin 2) :
      D i (D j (D j u)) x - D j (D j (D i u)) x =
        S.bracket (D j (F j) x) (u x) + (2 : ℝ) • S.bracket (F j x) (D j u x) := by
    have hdiff : (fun y => D i (D j u) y - D j (D i u) y) =
        fun y => S.bracket (F j y) (u y) :=
      funext fun y => continuation_covD_comm S hA₁ hu₂ i j y
    have hF : ContDiff ℝ 1 (F j ∘ torusProj) :=
      continuation_curvature_smooth S (hA.of_le (by norm_num)) i j
    have hsplit := continuation_covD_sub S A (hddu₁ i j) (hddu₁ j i) j x
    change D j (fun y => D i (D j u) y - D j (D i u) y) x =
      D j (D i (D j u)) x - D j (D j (D i u)) x at hsplit
    rw [hdiff, show D j (fun y => S.bracket (F j y) (u y)) x =
      S.bracket (D j (F j) x) (u x) + S.bracket (F j x) (D j u x) from
      continuation_covD_bracket S A hF hu₁ j x] at hsplit
    calc
      _ = (D i (D j (D j u)) x - D j (D i (D j u)) x) +
          (D j (D i (D j u)) x - D j (D j (D i u)) x) := by abel
      _ = _ := by
        rw [show D i (D j (D j u)) x - D j (D i (D j u)) x = S.bracket (F j x) (D j u x) from
          continuation_covD_comm S hA₁ (hdu₂ j) i j x, ← hsplit, two_smul]
        abel
  simp only [covLap, Fin.sum_univ_two]
  rw [show covLap S.bracket A u = fun y => D 0 (D 0 u) y + D 1 (D 1 u) y from
    funext fun y => Fin.sum_univ_two (fun j => D j (D j u) y)]
  change D i (fun y => D 0 (D 0 u) y + D 1 (D 1 u) y) x -
    (D 0 (D 0 (D i u)) x + D 1 (D 1 (D i u)) x) = _
  rw [show D i (fun y => D 0 (D 0 u) y + D 1 (D 1 u) y) x =
      D i (D 0 (D 0 u)) x + D i (D 1 (D 1 u)) x from
        continuation_covD_add S A (hddu₁ 0 0) (hddu₁ 1 1) i x]
  rw [show D i (D 0 (D 0 u)) x + D i (D 1 (D 1 u)) x -
      (D 0 (D 0 (D i u)) x + D 1 (D 1 (D i u)) x) =
        (D i (D 0 (D 0 u)) x - D 0 (D 0 (D i u)) x) +
          (D i (D 1 (D 1 u)) x - D 1 (D 1 (D i u)) x) by abel, hstep 0, hstep 1]

private theorem continuation_covD_neg (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (u : Torus2 → 𝔤) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => -u y) x = -covD S.bracket A j u x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

private theorem continuation_covD_evolution_rhs (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u g : Torus2 → 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hu : ContDiff ℝ 3 (u ∘ torusProj))
    (hg : ContDiff ℝ 1 (g ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covD S.bracket A i (fun y => covLap S.bracket A u y + g y) x +
        S.bracket ((-covDivCurvature S A x) i) (u x) =
      covLap S.bracket A (covD S.bracket A i u) x + covD S.bracket A i g x +
        ∑ j : Fin 2, (2 : ℝ) • S.bracket (curvature S A x i j) (covD S.bracket A j u x) := by
  let F (j : Fin 2) (y : Torus2) := curvature S A y i j
  let D := covD S.bracket A
  have hvel : (-covDivCurvature S A x) i = -(D 0 (F 0) x + D 1 (F 1) x) := by
    change - -(∑ j : Fin 2, D j (fun y => curvature S A y j i) x) = _
    rw [neg_neg, Fin.sum_univ_two]
    have hswap (j : Fin 2) : (fun y => curvature S A y j i) = fun y => -(F j y) :=
      funext fun y => curvature_swap S A y i j
    rw [hswap 0, hswap 1]
    change covD S.bracket A 0 (fun y => -F 0 y) x + covD S.bracket A 1 (fun y => -F 1 y) x = _
    rw [continuation_covD_neg, continuation_covD_neg]
    abel
  have hcomm := continuation_covLap_commutator S hA hu i x
  have hsplit := continuation_covD_add S A (continuation_covLap_smooth S hA hu) hg i x
  rw [Fin.sum_univ_two] at hcomm ⊢
  rw [hsplit, hvel]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  have heq := sub_eq_iff_eq_add.mp hcomm
  rw [heq]
  change _ + _ + -(S.bracket (D 0 (F 0) x) (u x) + S.bracket (D 1 (F 1) x) (u x)) = _
  abel

private theorem continuation_time_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

private theorem continuation_space_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have hd := hf.hasFDerivAt.comp y
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  change HasFDerivAt (fun z => f (t, z)) _ y at hd
  rw [hd.fderiv]
  simp

private theorem continuation_mixed_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {u : ℝ → Torus2 → E} {t : ℝ} (ht : t ∈ interior I)
    (hu : ContDiffOn ℝ 2 (continuationLift u) (I ×ˢ univ))
    {d : Torus2 → E} (hd : ∀ x, HasDerivAt (fun s => u s x) (d x) t)
    (x : Torus2) (j : Fin 2) :
    HasDerivAt (fun s => torusPartial j (u s) x) (torusPartial j d x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f := continuationLift u
  let v : Fin 2 → ℝ := Pi.single j 1
  have hf (s : ℝ) (hs : s ∈ interior I) (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (s, z) := by
    apply (hu.mono (prod_mono interior_subset (Subset.rfl))).contDiffAt
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    ((hf t ht y).fderiv_right_succ (n := 1)).differentiableAt (by simp)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  let w : ℝ × (Fin 2 → ℝ) := (0, v)
  have htime : HasDerivAt (fun s => fderiv ℝ f (s, y) w)
      (fderiv ℝ (fderiv ℝ f) (t, y) e w) t :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivAt t
      (continuation_time_derivative hdf)
  have hspace : HasFDerivAt (fun z => fderiv ℝ f (t, z) e)
      (((ContinuousLinearMap.apply ℝ E e).comp (fderiv ℝ (fderiv ℝ f) (t, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) y := by
    have hline := hasFDerivAt_prodMk_right (𝕜 := ℝ) t y
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp y (hdf.hasFDerivAt.comp y hline)
  have heq (z : Fin 2 → ℝ) : (d ∘ torusProj) z = fderiv ℝ f (t, z) e :=
    (hd (torusProj z)).unique
      (continuation_time_derivative ((hf t ht z).differentiableAt (by simp)))
  have hdx : torusPartial j d (torusProj y) = fderiv ℝ (fderiv ℝ f) (t, y) w e := by
    have hdiff : DifferentiableAt ℝ (d ∘ torusProj) y := by
      rw [funext heq]
      exact hspace.differentiableAt
    rw [torusPartial_torusProj hdiff, funext heq, hspace.fderiv]
    rfl
  rw [hdx, (hf t ht y).isSymmSndFDerivAt (by simp) |>.eq w e]
  apply htime.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds ht] with s hs
  have hdiff : DifferentiableAt ℝ f (s, y) := (hf s hs y).differentiableAt (by simp)
  have hslice : DifferentiableAt ℝ (u s ∘ torusProj) y :=
    (hdiff.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).differentiableAt
  exact (torusPartial_torusProj hslice j).trans (continuation_space_derivative hdiff v)

private theorem continuation_hasDerivAt_covD (S : YMHSetting n 𝔤 V) {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → 𝔤} {t : ℝ}
    {g : Torus2 → 𝔤} (ht : t ∈ interior I) (hB : IsYMFlowOn S I B)
    (hu : ContDiffOn ℝ 3 (continuationLift u) (I ×ˢ univ))
    (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (hd : ∀ x, HasDerivAt (fun s => u s x) (covLap S.bracket (B t) (u t) x + g x) t)
    (i : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => covD S.bracket (B s) i (u s) x)
      (covLap S.bracket (B t) (covD S.bracket (B t) i (u t)) x + covD S.bracket (B t) i g x +
        ∑ j : Fin 2, (2 : ℝ) • S.bracket (curvature S (B t) x i j)
          (covD S.bracket (B t) j (u t) x)) t := by
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let d (x : Torus2) := covLap S.bracket (B t) (u t) x + g x
  have hpart := continuation_mixed_partial ht (hu.of_le (by norm_num)) (d := d) hd x i
  have hvel : HasDerivAt (fun s => B s x i) ((-covDivCurvature S (B t) x) i) t :=
    p.hasFDerivAt.comp_hasDerivAt t (hB.2 t ht x)
  let br := S.bracket.toContinuousBilinearMap
  have hleft := br.hasFDerivAt.comp t hvel.hasFDerivAt
  have hproduct : HasDerivAt (fun s => S.bracket (B s x i) (u s x))
      (S.bracket (B t x i) (d x) + S.bracket ((-covDivCurvature S (B t) x) i) (u t x)) t := by
    simpa [br, d, Function.comp_apply] using (hleft.clm_apply (hd x).hasFDerivAt).hasDerivAt
  have hdiff := hpart.add hproduct
  change HasDerivAt (fun s => covD S.bracket (B s) i (u s) x) _ t at hdiff
  have hBₜ : ContDiff ℝ 2 (B t ∘ torusProj) :=
    continuation_slice (hB.1.of_le (by simp)) (interior_subset ht)
  have hcomm := continuation_covD_evolution_rhs S hBₜ
    (continuation_slice hu (interior_subset ht)) hg i x
  change covD S.bracket (B t) i d x + _ = _ at hcomm
  rw [covD, add_assoc] at hcomm
  rwa [hcomm] at hdiff

private theorem continuation_partial_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ι → Torus2 → E}
    (hu : ∀ i, ContDiff ℝ 1 (u i ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => ∑ i, u i y) x = ∑ i, torusPartial j (u i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hs : ContDiff ℝ 1 ((fun z => ∑ i, u i z) ∘ torusProj) :=
    ContDiff.sum (s := Finset.univ) fun i _ => hu i
  have hdiff (i : ι) := (hu i).differentiable (by simp) y
  rw [torusPartial_torusProj (hs.differentiable (by simp) y)]
  have hsum := fderiv_fun_sum (u := (Finset.univ : Finset ι))
    (A := fun i => u i ∘ torusProj) (fun i _ => hdiff i)
  change fderiv ℝ (fun z => ∑ i, (u i ∘ torusProj) z) y (Pi.single j 1) = _
  rw [hsum]
  change (ContinuousLinearMap.apply ℝ E (Pi.single j 1))
    (∑ i, fderiv ℝ (u i ∘ torusProj) y) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (torusPartial_torusProj (hdiff i) j).symm

private theorem continuation_flatLap_sum {ι : Type*} [Fintype ι] {u : ι → Torus2 → ℝ}
    (hu : ∀ i, ContDiff ℝ 2 (u i ∘ torusProj)) (x : Torus2) :
    flatLap (fun y => ∑ i, u i y) x = ∑ i, flatLap (u i) x := by
  unfold flatLap
  calc
    _ = ∑ j : Fin 2, ∑ i : ι, torusPartial j (torusPartial j (u i)) x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show torusPartial j (fun y => ∑ i, u i y) =
        (fun y => ∑ i, torusPartial j (u i) y) from
        funext (continuation_partial_sum (fun i => (hu i).of_le one_le_two) j)]
      exact continuation_partial_sum
        (fun i => continuation_partial_smooth ((hu i).of_le (by norm_num)) j) j x
    _ = _ := Finset.sum_comm

private theorem continuation_evolution_norm_bound (S : YMHSetting n 𝔤 V)
    {ι : Type*} [Fintype ι] {b H c d M : ℝ}
    (hb : 0 < b) (hH : b ≤ H) (hc : 0 ≤ c) (hd : 0 ≤ d) (hM : 0 ≤ M)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (continuationLift B) (Icc 0 b ×ˢ univ))
    {u g : ι → ℝ → Torus2 → 𝔤}
    (hu : ∀ i, ContDiffOn ℝ 2 (continuationLift (u i)) (Icc 0 b ×ˢ univ))
    (hderiv : ∀ t ∈ Ioo 0 b, ∀ i x,
      HasDerivAt (fun s => u i s x) (covLap S.bracket (B t) (u i t) x + g i t x) t)
    (hforce : ∀ t ∈ Ioo 0 b, ∀ x,
      (∑ i, 2 * inner ℝ (u i t x) (g i t x)) ≤ c * (∑ i, ‖u i t x‖ ^ 2) + d)
    (h0 : ∀ x, ∑ i, ‖u i 0 x‖ ^ 2 ≤ M) :
    ∀ t ∈ Icc 0 b, ∀ x, ∑ i, ‖u i t x‖ ^ 2 ≤ Real.exp (c * H) * (M + d * H) := by
  let q (t : ℝ) (x : Torus2) := ∑ i, ‖u i t x‖ ^ 2
  let q' (t : ℝ) (x : Torus2) :=
    ∑ i, 2 * inner ℝ (u i t x) (covLap S.bracket (B t) (u i t) x + g i t x)
  have hq : ContDiffOn ℝ 2 (continuationLift q) (Icc 0 b ×ˢ univ) :=
    ContDiffOn.sum (s := Finset.univ) fun i _ => (hu i).norm_sq ℝ
  have hq' (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) : HasDerivAt (fun s => q s x) (q' t x) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hderiv t ht i x).norm_sq
  have hin (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) : q' t x - flatLap (q t) x ≤ c * q t x + d := by
    have hBt := continuation_slice hB (Ioo_subset_Icc_self ht)
    have hut (i : ι) := continuation_slice (hu i) (Ioo_subset_Icc_self ht)
    have hs := continuation_flatLap_sum (u := fun i y => ‖u i t y‖ ^ 2)
      (fun i => (hut i).norm_sq ℝ) x
    change flatLap (q t) x = _ at hs
    rw [hs]
    dsimp only [q']
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.sum_le_sum fun i _ => ?_) (hforce t ht x)
    rw [flatLap_norm_sq_eq_covLap S hBt (hut i), inner_add_right]
    have hgrad : 0 ≤ ∑ j : Fin 2, ‖covD S.bracket (B t) j (u i t) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hgrad]
  apply continuation_le_on_Icc hb hq.continuousOn
  intro t ht x
  exact (heatSubsolution_le_exp_of_contDiffOn hc hd hq hq' hin h0 t ht x).trans
    (heatComparisonBound_mono hc hd hM ht.1 (ht.2.le.trans hH))

private theorem continuation_bound_of_continuous
    {f : Torus2 → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f x ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x => (hM ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)⟩

private theorem continuation_norm_le_one_add_sq {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith only [sq_nonneg (‖x‖ - 1)]

private theorem continuation_curvature_component_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (i j : Fin 2) (x : Torus2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _
  · rfl
  · change ‖curvature S A x 1 0‖ ≤ _
    rw [curvature_swap S A x 0 1, norm_neg]
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _

private theorem continuation_inner_bracket_le (S : YMHSetting n 𝔤 V) (X Y Z : 𝔤) :
    inner ℝ X (S.bracket Y Z) ≤ ‖X‖ * (‖S.bracket.toContinuousBilinearMap‖ * ‖Y‖ * ‖Z‖) :=
  (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ Y Z) (norm_nonneg _))

private theorem continuation_norm_sq_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (u : ι → E) (i : ι) : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 := by
  classical
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)

private theorem continuation_norm_mul_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (u : ι → E) (i j : ι) : ‖u i‖ * ‖u j‖ ≤ ∑ k, ‖u k‖ ^ 2 := by
  nlinarith only [continuation_norm_sq_le_sum u i, continuation_norm_sq_le_sum u j,
    sq_nonneg (‖u i‖ - ‖u j‖)]

private theorem continuation_first_force_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (e : Fin 2 → 𝔤) (x : Torus2) {M : ℝ}
    (hF : ‖curvature S A x 0 1‖ ≤ M) :
    ∑ i : Fin 2, 2 * inner ℝ (e i) (∑ j : Fin 2, (2 : ℝ) • S.bracket (curvature S A x i j) (e j)) ≤
      (16 * ‖S.bracket.toContinuousBilinearMap‖ * M) * (∑ i : Fin 2, ‖e i‖ ^ 2) := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let Q := ∑ i : Fin 2, ‖e i‖ ^ 2
  have hM : 0 ≤ M := (norm_nonneg _).trans hF
  have hterm (i j : Fin 2) :
      inner ℝ (e i) (S.bracket (curvature S A x i j) (e j)) ≤ β * M * Q := by
    calc
      _ ≤ ‖e i‖ * (β * ‖curvature S A x i j‖ * ‖e j‖) := continuation_inner_bracket_le S _ _ _
      _ ≤ ‖e i‖ * (β * M * ‖e j‖) := by
        gcongr
        exact (continuation_curvature_component_bound S A i j x).trans hF
      _ = β * M * (‖e i‖ * ‖e j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (continuation_norm_mul_le_sum e i j)
        (mul_nonneg (norm_nonneg _) hM)
  simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right]
  simp only [Q, Fin.sum_univ_two] at hterm
  linarith only [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]

private noncomputable def continuationCurvature (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) : 𝔤 :=
  curvature S A x 0 1

private noncomputable def continuationCurvatureGrad (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) : 𝔤 :=
  covD S.bracket A i (continuationCurvature S A) x

private theorem continuation_curvature_grad_eq (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
    continuationCurvatureGrad S A i x = covD S.bracket A i (fun y => curvature S A y 0 1) x := by
  unfold continuationCurvatureGrad continuationCurvature
  rfl

private noncomputable def continuationCurvatureGradForce (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) : 𝔤 :=
  ∑ j : Fin 2, (2 : ℝ) • S.bracket (curvature S A x i j) (continuationCurvatureGrad S A j x)

private theorem continuation_hasDerivAt_curvature_grad (S : YMHSetting n 𝔤 V)
    {b : ℝ} (hb : 0 < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 b) B) {t : ℝ} (ht : t ∈ Ioo 0 b) (i : Fin 2) (x : Torus2) :
    HasDerivAt (fun s => continuationCurvatureGrad S (B s) i x)
      (covLap S.bracket (B t) (continuationCurvatureGrad S (B t) i) x +
        continuationCurvatureGradForce S (B t) i x) t := by
  have hf : ContDiffOn ℝ 3 (continuationLift (fun s => continuationCurvature S (B s)))
      (Icc 0 b ×ˢ univ) :=
    continuation_curvature_lift S hb (hB.1.of_le (by simp))
  have ht' : t ∈ interior (Icc 0 b) := by rwa [interior_Icc]
  have hd (y : Torus2) : HasDerivAt (fun s => continuationCurvature S (B s) y)
      (covLap S.bracket (B t) (continuationCurvature S (B t)) y + 0) t := by
    rw [add_zero]
    exact hB.hasDerivAt_curvature ht' y
  have h := continuation_hasDerivAt_covD S ht' hB hf
    (g := fun _ => 0) contDiff_const hd i x
  have hz : covD S.bracket (B t) i (fun _ => 0) x = 0 := by
    simp [covD, torusPartial]
  rw [hz, add_zero] at h
  exact h

/-- The squared covariant gradient of curvature admits a uniform bound chosen from the datum
and the time horizon, before the choice of smooth Yang–Mills flow. -/
theorem smoothFlow_sqCovD_curvature_bound (S : YMHSetting n 𝔤 V) (H : ℝ)
    (A : Torus2 → OneFormVal 𝔤)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
      ∀ t ∈ Icc 0 b, ∀ x, (∑ i : Fin 2, ‖covD S.bracket (B t) i
        (fun y => curvature S (B t) y 0 1) x‖ ^ 2) ≤ K := by
  have hfA : ContDiff ℝ (1 + 1) (continuationCurvature S A ∘ torusProj) :=
    continuation_curvature_smooth S (hA.of_le (by simp)) 0 1
  have hcA := continuous_of_continuous_comp_torusProj hfA.continuous
  obtain ⟨K₀, hK₀, hcurvA⟩ := continuation_bound_of_continuous (hcA.norm.pow 2)
  have hgradA (i : Fin 2) : Continuous (continuationCurvatureGrad S A i) :=
    continuous_of_continuous_comp_torusProj
      (continuation_covD_smooth S (hA.of_le (by simp)) hfA i).continuous
  have hqA : Continuous (fun x : Torus2 => ∑ i : Fin 2, ‖continuationCurvatureGrad S A i x‖ ^ 2) :=
    continuous_finsetSum _ (fun i _ => (hgradA i).norm.pow 2)
  obtain ⟨K₁, hK₁, hboundA⟩ := continuation_bound_of_continuous hqA
  let c := 16 * ‖S.bracket.toContinuousBilinearMap‖ * (1 + K₀)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨Real.exp (c * H) * K₁, mul_nonneg (Real.exp_pos _).le hK₁, ?_⟩
  intro b B hb hbH hB hBA
  have hf : ContDiffOn ℝ (2 + 1) (continuationLift (fun t => continuationCurvature S (B t)))
      (Icc 0 b ×ˢ univ) :=
    continuation_curvature_lift S hb (hB.1.of_le (by simp))
  have he (i : Fin 2) : ContDiffOn ℝ 2
      (continuationLift (fun t => continuationCurvatureGrad S (B t) i)) (Icc 0 b ×ˢ univ) :=
    continuation_covD_lift S hb (hB.1.of_le (by simp)) hf i
  have h0 : ∀ x, ‖curvature S (B 0) x 0 1‖ ^ 2 ≤ K₀ := by
    rw [hBA]
    exact hcurvA
  have hF := hB.norm_sq_curvature_le S hb h0
  have hforcing (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      (∑ i : Fin 2, 2 * inner ℝ (continuationCurvatureGrad S (B t) i x)
        (continuationCurvatureGradForce S (B t) i x)) ≤
          c * (∑ i : Fin 2, ‖continuationCurvatureGrad S (B t) i x‖ ^ 2) + 0 := by
    have hnorm : ‖curvature S (B t) x 0 1‖ ≤ 1 + K₀ :=
      (continuation_norm_le_one_add_sq _).trans
        (add_le_add_right (hF t (Ioo_subset_Icc_self ht) x) 1)
    simpa only [continuationCurvatureGradForce, c, add_zero] using
      continuation_first_force_bound S (B t)
        (fun i => continuationCurvatureGrad S (B t) i x) x hnorm
  have hInit (x : Torus2) : (∑ i : Fin 2, ‖continuationCurvatureGrad S (B 0) i x‖ ^ 2) ≤ K₁ := by
    rw [hBA]
    exact hboundA x
  have hbound := continuation_evolution_norm_bound S hb hbH hc (d := 0) le_rfl hK₁
    (hB.1.of_le (by simp)) he
    (fun t ht i x => continuation_hasDerivAt_curvature_grad S hb hB ht i x) hforcing hInit
  simpa only [continuation_curvature_grad_eq, zero_mul, add_zero] using hbound

private theorem continuation_covD_sum (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {ι : Type*} [Fintype ι] {u : ι → Torus2 → 𝔤}
    (hu : ∀ i, ContDiff ℝ 1 (u i ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => ∑ i, u i y) x = ∑ i, covD S.bracket A j (u i) x := by
  simp only [covD, continuation_partial_sum hu, map_sum, Finset.sum_add_distrib]

private theorem continuation_covD_smul (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {u : Torus2 → 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (c : ℝ) (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun y => c • u y) x = c • covD S.bracket A j u x := by
  have hpart : torusPartial j (fun y => c • u y) x = c • torusPartial j u x := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hud := hu.differentiable (by simp) y
    have hs : HasFDerivAt ((fun z => c • u z) ∘ torusProj) (c • fderiv ℝ (u ∘ torusProj) y) y :=
      hud.hasFDerivAt.const_smul c
    rw [torusPartial_torusProj hs.differentiableAt, hs.fderiv, torusPartial_torusProj hud]
    rfl
  rw [covD, covD, hpart, map_smul, smul_add]

private theorem continuation_grad_smooth (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {m : ℕ∞ω} (hA : ContDiff ℝ (m + 1 + 1) (A ∘ torusProj)) (i : Fin 2) :
    ContDiff ℝ m (continuationCurvatureGrad S A i ∘ torusProj) :=
  continuation_covD_smooth S (hA.of_le (le_trans le_self_add le_self_add))
    (continuation_curvature_smooth S hA 0 1) i

private theorem continuation_bracket_smooth (S : YMHSetting n 𝔤 V)
    {u v : Torus2 → 𝔤} {m : ℕ∞ω} (hu : ContDiff ℝ m (u ∘ torusProj))
    (hv : ContDiff ℝ m (v ∘ torusProj)) :
    ContDiff ℝ m ((fun x => S.bracket (u x) (v x)) ∘ torusProj) :=
  (S.bracket.toContinuousBilinearMap.contDiff.comp hu).clm_apply hv

private noncomputable def continuationCurvatureHess (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (p : Fin 2 × Fin 2) (x : Torus2) : 𝔤 :=
  covD S.bracket A p.1 (continuationCurvatureGrad S A p.2) x

private noncomputable def continuationCurvatureHessForce (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (p : Fin 2 × Fin 2) (x : Torus2) : 𝔤 :=
  ∑ j : Fin 2, (2 : ℝ) •
    (S.bracket (covD S.bracket A p.1 (fun y => curvature S A y p.2 j) x)
        (continuationCurvatureGrad S A j x) +
      S.bracket (curvature S A x p.2 j) (continuationCurvatureHess S A (p.1, j) x) +
      S.bracket (curvature S A x p.1 j) (continuationCurvatureHess S A (j, p.2) x))

private theorem continuation_hess_evolution_rhs (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ (1 + 1 + 1) (A ∘ torusProj))
    (p : Fin 2 × Fin 2) (x : Torus2) :
    covD S.bracket A p.1 (continuationCurvatureGradForce S A p.2) x +
        ∑ j : Fin 2, (2 : ℝ) • S.bracket (curvature S A x p.1 j)
          (continuationCurvatureHess S A (j, p.2) x) =
      continuationCurvatureHessForce S A p x := by
  let F (j : Fin 2) (y : Torus2) := curvature S A y p.2 j
  let G (j : Fin 2) (y : Torus2) := S.bracket (F j y) (continuationCurvatureGrad S A j y)
  have hF (j : Fin 2) : ContDiff ℝ 1 (F j ∘ torusProj) :=
    continuation_curvature_smooth S (hA.of_le (by norm_num)) p.2 j
  have he (j : Fin 2) := continuation_grad_smooth S (m := 1) hA j
  have hG (j : Fin 2) := continuation_bracket_smooth S (hF j) (he j)
  have h2G (j : Fin 2) : ContDiff ℝ 1 ((fun y => (2 : ℝ) • G j y) ∘ torusProj) :=
    contDiff_const.smul (hG j)
  rw [show continuationCurvatureGradForce S A p.2 = (fun y => ∑ j, (2 : ℝ) • G j y) from rfl,
    continuation_covD_sum S A h2G]
  have hsplit (j : Fin 2) :
      covD S.bracket A p.1 (fun y => (2 : ℝ) • G j y) x =
        (2 : ℝ) • (S.bracket (covD S.bracket A p.1 (F j) x)
          (continuationCurvatureGrad S A j x) +
        S.bracket (F j x) (continuationCurvatureHess S A (p.1, j) x)) := by
    rw [continuation_covD_smul S A (hG j)]
    rw [show covD S.bracket A p.1 (G j) x = _ from
      continuation_covD_bracket S A (hF j) (he j) p.1 x]
    rfl
  simp_rw [hsplit]
  unfold continuationCurvatureHessForce
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_add, F]

private theorem continuation_hasDerivAt_curvature_hess (S : YMHSetting n 𝔤 V)
    {b : ℝ} (hb : 0 < b) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 b) B) {t : ℝ} (ht : t ∈ Ioo 0 b)
    (p : Fin 2 × Fin 2) (x : Torus2) :
    HasDerivAt (fun s => continuationCurvatureHess S (B s) p x)
      (covLap S.bracket (B t) (continuationCurvatureHess S (B t) p) x +
        continuationCurvatureHessForce S (B t) p x) t := by
  have ht' : t ∈ interior (Icc 0 b) := by rwa [interior_Icc]
  have hf : ContDiffOn ℝ (3 + 1) (continuationLift (fun s => continuationCurvature S (B s)))
      (Icc 0 b ×ˢ univ) :=
    continuation_curvature_lift S hb (hB.1.of_le (by simp))
  have hu : ContDiffOn ℝ 3 (continuationLift (fun s => continuationCurvatureGrad S (B s) p.2))
      (Icc 0 b ×ˢ univ) :=
    continuation_covD_lift S hb (hB.1.of_le (by simp)) hf p.2
  have hA : ContDiff ℝ (1 + 1 + 1) (B t ∘ torusProj) :=
    continuation_slice (hB.1.of_le (by simp)) (Ioo_subset_Icc_self ht)
  have hg : ContDiff ℝ 1 (continuationCurvatureGradForce S (B t) p.2 ∘ torusProj) := by
    change ContDiff ℝ 1 (fun y : Fin 2 → ℝ => ∑ j : Fin 2, (2 : ℝ) •
      S.bracket (curvature S (B t) (torusProj y) p.2 j)
        (continuationCurvatureGrad S (B t) j (torusProj y)))
    apply ContDiff.sum (s := Finset.univ)
    intro j _
    exact contDiff_const.smul (continuation_bracket_smooth S
      (continuation_curvature_smooth S (hA.of_le (by norm_num)) p.2 j)
      (continuation_grad_smooth S hA j))
  have hd := continuation_hasDerivAt_covD S ht' hB hu hg
    (continuation_hasDerivAt_curvature_grad S hb hB ht p.2) p.1 x
  have heq := continuation_hess_evolution_rhs S hA p x
  rw [← heq]
  delta continuationCurvatureHess
  simpa only [← add_assoc] using hd

private theorem continuation_curvature_derivative_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (i j k : Fin 2) (x : Torus2) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ l, ‖continuationCurvatureGrad S A l x‖ ≤ M) :
    ‖covD S.bracket A i (fun y => curvature S A y j k) x‖ ≤ M := by
  have hz : covD S.bracket A i (fun _ => 0) x = 0 := by
    simp [covD, torusPartial]
  fin_cases j <;> fin_cases k
  · simp_rw [curvature_self, hz, norm_zero]
    exact hM
  · exact h i
  · change ‖covD S.bracket A i (fun y => curvature S A y 1 0) x‖ ≤ M
    have heq : (fun y => curvature S A y 1 0) = fun y => -(continuationCurvature S A y) :=
      funext fun y => curvature_swap S A y 0 1
    rw [heq, continuation_covD_neg, norm_neg]
    exact h i
  · simp_rw [curvature_self, hz, norm_zero]
    exact hM

private theorem continuation_second_force_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {M₀ M₁ : ℝ} (hm₁ : 0 ≤ M₁)
    (hF : ‖curvature S A x 0 1‖ ≤ M₀) (he : ∀ i, ‖continuationCurvatureGrad S A i x‖ ≤ M₁) :
    (∑ p : Fin 2 × Fin 2, 2 * inner ℝ (continuationCurvatureHess S A p x)
      (continuationCurvatureHessForce S A p x)) ≤
      (32 * ‖S.bracket.toContinuousBilinearMap‖ * (M₁ * M₁ + 2 * M₀)) *
        (∑ p : Fin 2 × Fin 2, ‖continuationCurvatureHess S A p x‖ ^ 2) +
      32 * ‖S.bracket.toContinuousBilinearMap‖ * M₁ * M₁ := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let h (p : Fin 2 × Fin 2) := continuationCurvatureHess S A p x
  let e (i : Fin 2) := continuationCurvatureGrad S A i x
  let Q := ∑ p : Fin 2 × Fin 2, ‖h p‖ ^ 2
  let T := β * M₁ * M₁ * (1 + Q) + 2 * β * M₀ * Q
  have hm₀ : 0 ≤ M₀ := (norm_nonneg _).trans hF
  have hβ : 0 ≤ β := norm_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad (p q : Fin 2 × Fin 2) (i j : Fin 2) :
      inner ℝ (h p) (S.bracket (curvature S A x i j) (h q)) ≤ β * M₀ * Q := by
    calc
      _ ≤ ‖h p‖ * (β * ‖curvature S A x i j‖ * ‖h q‖) := continuation_inner_bracket_le S _ _ _
      _ ≤ ‖h p‖ * (β * M₀ * ‖h q‖) := by
        gcongr
        exact (continuation_curvature_component_bound S A i j x).trans hF
      _ = β * M₀ * (‖h p‖ * ‖h q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (continuation_norm_mul_le_sum h p q) (mul_nonneg hβ hm₀)
  have hmixed (p : Fin 2 × Fin 2) (j : Fin 2) :
      inner ℝ (h p)
        (S.bracket (covD S.bracket A p.1 (fun y => curvature S A y p.2 j) x) (e j)) ≤
          β * M₁ * M₁ * (1 + Q) := by
    have hh : ‖h p‖ ≤ 1 + Q := (continuation_norm_le_one_add_sq _).trans
      (add_le_add_right (continuation_norm_sq_le_sum h p) 1)
    calc
      _ ≤ ‖h p‖ * (β * ‖covD S.bracket A p.1 (fun y => curvature S A y p.2 j) x‖ * ‖e j‖) :=
        continuation_inner_bracket_le S _ _ _
      _ ≤ (1 + Q) * (β * M₁ * M₁) := by
        gcongr
        · exact continuation_curvature_derivative_bound S A p.1 p.2 j x hm₁ he
        · exact he j
      _ = _ := by ring
  have hterm (p : Fin 2 × Fin 2) (j : Fin 2) :
      inner ℝ (h p)
        (S.bracket (covD S.bracket A p.1 (fun y => curvature S A y p.2 j) x) (e j) +
          S.bracket (curvature S A x p.2 j) (h (p.1, j)) +
          S.bracket (curvature S A x p.1 j) (h (j, p.2))) ≤ T := by
    rw [inner_add_right, inner_add_right]
    dsimp only [T]
    linarith only [hmixed p j, hquad p (p.1, j) p.2 j, hquad p (j, p.2) p.1 j]
  have hp (p : Fin 2 × Fin 2) :
      2 * inner ℝ (h p) (continuationCurvatureHessForce S A p x) ≤ 8 * T := by
    simp only [continuationCurvatureHessForce, Fin.sum_univ_two, inner_add_right,
      real_inner_smul_right]
    simp only [inner_add_right, h, e] at hterm
    linarith only [hterm p 0, hterm p 1]
  apply le_trans (Finset.sum_le_sum (fun p _ => hp p))
  have heq : (∑ _ : Fin 2 × Fin 2, 8 * T) =
      32 * β * (M₁ * M₁ + 2 * M₀) * Q + 32 * β * M₁ * M₁ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    dsimp only [T]
    ring
  exact heq.le

private theorem continuation_smoothFlow_sqHess_bound (S : YMHSetting n 𝔤 V) (H : ℝ)
    (A : Torus2 → OneFormVal 𝔤) (hH : 0 < H)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Icc 0 b) B → B 0 = A →
      ∀ t ∈ Icc 0 b, ∀ x,
        (∑ p : Fin 2 × Fin 2, ‖continuationCurvatureHess S (B t) p x‖ ^ 2) ≤ K := by
  have hfA : ContDiff ℝ 1 (continuationCurvature S A ∘ torusProj) :=
    continuation_curvature_smooth S (hA.of_le (by simp)) 0 1
  have hcA := continuous_of_continuous_comp_torusProj hfA.continuous
  obtain ⟨K₀, hK₀, hcurvA⟩ := continuation_bound_of_continuous (hcA.norm.pow 2)
  obtain ⟨K₁, hK₁, hgrad⟩ := smoothFlow_sqCovD_curvature_bound S H A hA
  have hA₄ : ContDiff ℝ (1 + 1 + 1 + 1) (A ∘ torusProj) := hA.of_le (by simp)
  have hessA (p : Fin 2 × Fin 2) : Continuous (continuationCurvatureHess S A p) :=
    continuous_of_continuous_comp_torusProj
      (continuation_covD_smooth S (hA.of_le (by simp))
        (continuation_grad_smooth S (m := 1 + 1) hA₄ p.2) p.1).continuous
  obtain ⟨K₂, hK₂, hessA₀⟩ :=
    continuation_bound_of_continuous (continuous_finsetSum _ (fun p _ => (hessA p).norm.pow 2))
  let M₀ := 1 + K₀
  let M₁ := 1 + K₁
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let c := 32 * β * (M₁ * M₁ + 2 * M₀)
  let d := 32 * β * M₁ * M₁
  have hm₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hm₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hc : 0 ≤ c := by dsimp [c, β]; positivity
  have hd : 0 ≤ d := by dsimp [d, β]; positivity
  refine ⟨Real.exp (c * H) * (K₂ + d * H), by positivity, ?_⟩
  intro b B hb hbH hB hBA
  have hf : ContDiffOn ℝ ((2 + 1) + 1) (continuationLift (fun s => continuationCurvature S (B s)))
      (Icc 0 b ×ˢ univ) :=
    continuation_curvature_lift S hb (hB.1.of_le (by simp))
  have he (i : Fin 2) : ContDiffOn ℝ (2 + 1)
      (continuationLift (fun s => continuationCurvatureGrad S (B s) i)) (Icc 0 b ×ˢ univ) :=
    continuation_covD_lift S hb (hB.1.of_le (by simp)) hf i
  have hh (p : Fin 2 × Fin 2) : ContDiffOn ℝ 2
      (continuationLift (fun s => continuationCurvatureHess S (B s) p)) (Icc 0 b ×ˢ univ) :=
    continuation_covD_lift S hb (hB.1.of_le (by simp)) (he p.2) p.1
  have h0 : ∀ x, ‖curvature S (B 0) x 0 1‖ ^ 2 ≤ K₀ := by
    rw [hBA]
    exact hcurvA
  have hF := hB.norm_sq_curvature_le S hb h0
  have hE := hgrad b B hb hbH hB hBA
  have hforcing (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      (∑ p : Fin 2 × Fin 2, 2 * inner ℝ (continuationCurvatureHess S (B t) p x)
        (continuationCurvatureHessForce S (B t) p x)) ≤
      c * (∑ p : Fin 2 × Fin 2, ‖continuationCurvatureHess S (B t) p x‖ ^ 2) + d := by
    have hnF : ‖curvature S (B t) x 0 1‖ ≤ M₀ := (continuation_norm_le_one_add_sq _).trans
      (add_le_add_right (hF t (Ioo_subset_Icc_self ht) x) 1)
    have hnE (i : Fin 2) : ‖continuationCurvatureGrad S (B t) i x‖ ≤ M₁ := by
      apply (continuation_norm_le_one_add_sq _).trans
      apply add_le_add_right
      exact (continuation_norm_sq_le_sum (fun j => continuationCurvatureGrad S (B t) j x) i).trans
        (hE t (Ioo_subset_Icc_self ht) x)
    exact continuation_second_force_bound S (B t) x hm₁ hnF hnE
  have hInit : ∀ x, (∑ p : Fin 2 × Fin 2, ‖continuationCurvatureHess S (B 0) p x‖ ^ 2) ≤ K₂ := by
    rw [hBA]
    exact hessA₀
  exact continuation_evolution_norm_bound S hb hbH hc hd hK₂ (hB.1.of_le (by simp)) hh
    (fun t ht p x => continuation_hasDerivAt_curvature_hess S hb hB ht p x) hforcing hInit

private theorem continuation_time_continuous {E : Type*} [TopologicalSpace E]
    {u : ℝ → Torus2 → E} {I : Set ℝ}
    (hu : ContinuousOn (continuationLift u) (I ×ˢ univ)) (x : Torus2) :
    ContinuousOn (fun s => u s x) I := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  exact hu.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun s hs => ⟨hs, mem_univ y⟩)

private theorem continuation_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : ℝ → E} {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Ioo 0 t, ‖f' s‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * t := by
  rcases ht.eq_or_lt with h | htpos
  · subst t
    simp
  let v := f t - f 0
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg hC ht
  let φ (s : ℝ) := inner ℝ (f s - f 0) v
  have hφ : ContinuousOn φ (Icc 0 t) :=
    (hcont.sub continuousOn_const).inner continuousOn_const
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt φ (inner ℝ (f' s) v) s := by
    simpa only [inner_zero_right, zero_add, add_zero] using
      ((hderiv s hs).sub_const (f 0)).inner ℝ (hasDerivAt_const s v)
  obtain ⟨r, hr, heq⟩ := exists_hasDerivAt_eq_slope φ (fun s => inner ℝ (f' s) v) htpos hφ hd
  have hEq : inner ℝ (f' r) v * t = ‖v‖ ^ 2 := by
    have hφ₀ : φ 0 = 0 := by simp [φ]
    have hφₜ : φ t = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq _
    simp only [hφ₀, hφₜ, sub_zero] at heq
    exact (eq_div_iff htpos.ne').mp heq
  have hle : inner ℝ (f' r) v ≤ C * ‖v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbound r hr) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  calc
    ‖v‖ * ‖v‖ = inner ℝ (f' r) v * t := by rw [hEq, pow_two]
    _ ≤ (C * ‖v‖) * t := mul_le_mul_of_nonneg_right hle ht
    _ = C * t * ‖v‖ := by ring

omit [FiniteDimensional ℝ 𝔤] in
private theorem continuation_partial_proj {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (i j : Fin 2) (x : Torus2) :
    (torusPartial j A x) i = torusPartial j (fun y => A y i) x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h := hA.differentiable (by simp) y
  have hp := p.hasFDerivAt.comp y h.hasFDerivAt
  change HasFDerivAt ((fun z => A z i) ∘ torusProj) _ y at hp
  rw [torusPartial_torusProj h, torusPartial_torusProj hp.differentiableAt, hp.fderiv]
  rfl

private theorem continuation_velocity_zero (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    (-covDivCurvature S A x) 0 = -(continuationCurvatureGrad S A 1 x) := by
  change -(covDivCurvature S A x 0) = _
  rw [covDivCurvature_apply_zero, continuation_curvature_grad_eq]

private theorem continuation_velocity_one (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    (-covDivCurvature S A x) 1 = continuationCurvatureGrad S A 0 x := by
  change -(covDivCurvature S A x 1) = _
  rw [covDivCurvature_apply_one, neg_neg, continuation_curvature_grad_eq]

private theorem continuation_velocity_sq_norm (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖-covDivCurvature S A x‖ ^ 2 = ∑ i : Fin 2, ‖continuationCurvatureGrad S A i x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
    continuation_velocity_zero S A x, continuation_velocity_one S A x, norm_neg, add_comm]

private theorem continuation_partial_grad_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {M₀ M₁ M₂ : ℝ} (hA : ‖A x‖ ≤ M₀)
    (h₁ : ∀ i, ‖continuationCurvatureGrad S A i x‖ ≤ M₁)
    (h₂ : ∀ p, ‖continuationCurvatureHess S A p x‖ ≤ M₂) (i j : Fin 2) :
    ‖torusPartial j (continuationCurvatureGrad S A i) x‖ ≤
      M₂ + ‖S.bracket.toContinuousBilinearMap‖ * M₀ * M₁ := by
  have heq : torusPartial j (continuationCurvatureGrad S A i) x =
      continuationCurvatureHess S A (j, i) x -
        S.bracket (A x j) (continuationCurvatureGrad S A i x) := by
    unfold continuationCurvatureHess covD
    abel
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans hA
  have hbr : ‖S.bracket (A x j) (continuationCurvatureGrad S A i x)‖ ≤
      ‖S.bracket.toContinuousBilinearMap‖ * M₀ * M₁ := by
    refine (S.bracket.toContinuousBilinearMap.le_opNorm₂ (A x j) _).trans ?_
    gcongr
    · exact (PiLp.norm_apply_le (A x) j).trans hA
    · exact h₁ i
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ (j, i)) hbr)

private theorem continuation_partial_velocity_bound (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {C : ℝ}
    (h : ∀ i j, ‖torusPartial j (continuationCurvatureGrad S A i) x‖ ≤ C) (i j : Fin 2) :
    ‖torusPartial j (fun y => (-covDivCurvature S A y) i) x‖ ≤ C := by
  fin_cases i
  · change ‖torusPartial j (fun y => (-covDivCurvature S A y) 0) x‖ ≤ C
    rw [funext (continuation_velocity_zero S A)]
    simpa only [torusPartial, deriv.fun_neg, norm_neg] using h 1 j
  · change ‖torusPartial j (fun y => (-covDivCurvature S A y) 1) x‖ ≤ C
    rw [funext (continuation_velocity_one S A)]
    exact h 0 j

/-- Uniform spatial C¹ bounds for smooth Yang–Mills flow on every closed slab of length at most
the prescribed horizon. The constant is chosen from the setting, initial datum, and horizon. -/
theorem smoothFlowC1Bound (S : YMHSetting n 𝔤 V) (H : ℝ) (A : Torus2 → OneFormVal 𝔤)
    (hH : 0 < H) (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Torus2 → OneFormVal 𝔤),
      0 < b → b ≤ H → IsYMFlowOn S (Set.Icc 0 b) B → B 0 = A →
      ∀ t ∈ Set.Icc 0 b, (∀ x, ‖B t x‖ ≤ M) ∧
        ∀ x (j : Fin 2), ‖torusPartial j (B t) x‖ ≤ M := by
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by simp)
  have hcA := continuous_of_continuous_comp_torusProj hA₁.continuous
  obtain ⟨a₀, ha₀, hA₀⟩ := continuation_bound_of_continuous hcA.norm
  have hsum : Continuous (fun x : Torus2 => ∑ j : Fin 2, ‖torusPartial j A x‖) :=
    continuous_finsetSum _ (fun j _ => (continuous_torusPartial hA₁ j).norm)
  obtain ⟨a₁, ha₁, hAgrad⟩ := continuation_bound_of_continuous hsum
  have hAgrad' (x : Torus2) (j : Fin 2) : ‖torusPartial j A x‖ ≤ a₁ :=
    (Finset.single_le_sum (fun k _ => norm_nonneg (torusPartial k A x))
      (Finset.mem_univ j)).trans (hAgrad x)
  obtain ⟨K₁, hK₁, hgrad⟩ := smoothFlow_sqCovD_curvature_bound S H A hA
  obtain ⟨K₂, hK₂, hhess⟩ := continuation_smoothFlow_sqHess_bound S H A hH hA
  let m₁ := 1 + K₁
  let m₂ := 1 + K₂
  let R₀ := a₀ + m₁ * H
  let L := m₂ + ‖S.bracket.toContinuousBilinearMap‖ * R₀ * m₁
  let R₁ := a₁ + L * H
  let M := max R₀ (1 + 2 * R₁ ^ 2)
  have hm₁ : 0 ≤ m₁ := by dsimp only [m₁]; positivity
  have hm₂ : 0 ≤ m₂ := by dsimp only [m₂]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp only [R₀]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hR₁ : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  refine ⟨M, hR₀.trans (le_max_left _ _), ?_⟩
  intro b B hb hbH hB hBA
  have hG := hgrad b B hb hbH hB hBA
  have hG' (t : ℝ) (ht : t ∈ Icc 0 b) (x : Torus2) :
      (∑ i : Fin 2, ‖continuationCurvatureGrad S (B t) i x‖ ^ 2) ≤ K₁ := by
    simp only [continuation_curvature_grad_eq]
    exact hG t ht x
  have hK := hhess b B hb hbH hB hBA
  have hnormV (t : ℝ) (ht : t ∈ Icc 0 b) (x : Torus2) : ‖-covDivCurvature S (B t) x‖ ≤ m₁ := by
    refine (continuation_norm_le_one_add_sq _).trans ?_
    rw [continuation_velocity_sq_norm S (B t) x]
    exact add_le_add_right (hG' t ht x) 1
  have hVel (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Torus2) :
      HasDerivAt (fun s => B s x) (-covDivCurvature S (B t) x) t :=
    hB.2 t (by rwa [interior_Icc]) x
  have hboundB (t : ℝ) (ht : t ∈ Icc 0 b) (x : Torus2) : ‖B t x‖ ≤ R₀ := by
    have hh (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hct := (continuation_time_continuous hB.1.continuousOn x).mono (Icc_subset_Icc_right ht.2)
    have he := continuation_norm_sub_le ht.1 hm₁ hct (fun s hs => hVel s (hh s hs) x)
      (fun s hs => hnormV s (Ioo_subset_Icc_self (hh s hs)) x)
    have hstart : ‖B 0 x‖ ≤ a₀ := by rw [hBA]; exact hA₀ x
    calc
      _ = ‖B t x - B 0 x + B 0 x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ m₁ * t + a₀ := add_le_add he hstart
      _ ≤ R₀ := by dsimp only [R₀]; linarith only [mul_le_mul_of_nonneg_left (ht.2.trans hbH) hm₁]
  have hVgrad (t : ℝ) (ht : t ∈ Icc 0 b) (x : Torus2) (i j : Fin 2) :
      ‖torusPartial j (fun y => (-covDivCurvature S (B t) y) i) x‖ ≤ L := by
    apply continuation_partial_velocity_bound S (B t) x
    intro k l
    refine continuation_partial_grad_bound S (B t) x (hboundB t ht x) ?_ ?_ k l
    · intro k
      apply (continuation_norm_le_one_add_sq _).trans
      exact add_le_add_right ((continuation_norm_sq_le_sum
        (fun k => continuationCurvatureGrad S (B t) k x) k).trans (hG' t ht x)) 1
    · intro p
      apply (continuation_norm_le_one_add_sq _).trans
      exact add_le_add_right ((continuation_norm_sq_le_sum
        (fun p => continuationCurvatureHess S (B t) p x) p).trans (hK t ht x)) 1
  have hBcomponent (i : Fin 2) : ContDiffOn ℝ 2
      (continuationLift (fun s y => B s y i)) (Icc 0 b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn
      (hB.1.of_le (by simp))
  have hcomponent (t : ℝ) (ht : t ∈ Icc 0 b) (x : Torus2) (i j : Fin 2) :
      ‖torusPartial j (fun y => B t y i) x‖ ≤ R₁ := by
    let f (s : ℝ) := torusPartial j (fun y => B s y i) x
    let f' (s : ℝ) := torusPartial j (fun y => (-covDivCurvature S (B s) y) i) x
    have hS (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hpart := continuation_partial_lift (m := 0) hb
      ((hBcomponent i).of_le (by norm_num)) j
    have hcont := continuation_time_continuous hpart.continuousOn x
    have hfd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f (f' s) s := by
      have hi : s ∈ interior (Icc 0 b) := by rw [interior_Icc]; exact hS s hs
      let hp : OneFormVal 𝔤 →L[ℝ] 𝔤 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
      have hd (y : Torus2) : HasDerivAt (fun r => B r y i) ((-covDivCurvature S (B s) y) i) s := by
        simpa only [hp, Function.comp_def, PiLp.proj_apply] using
          hp.hasFDerivAt.comp_hasDerivAt s (hVel s (hS s hs) y)
      exact continuation_mixed_partial hi (hBcomponent i) hd x j
    have hdelta := continuation_norm_sub_le ht.1 hL
      (hcont.mono (Icc_subset_Icc_right ht.2)) hfd
      (fun s hs => hVgrad s (Ioo_subset_Icc_self (hS s hs)) x i j)
    have hstart : ‖f 0‖ ≤ a₁ := by
      dsimp only [f]
      rw [hBA, ← continuation_partial_proj hA₁]
      exact (PiLp.norm_apply_le (torusPartial j A x) i).trans (hAgrad' x j)
    change ‖f t‖ ≤ R₁
    calc
      _ = ‖f t - f 0 + f 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ L * t + a₁ := add_le_add hdelta hstart
      _ ≤ R₁ := by dsimp only [R₁]; linarith only [mul_le_mul_of_nonneg_left (ht.2.trans hbH) hL]
  intro t ht
  refine ⟨fun x => (hboundB t ht x).trans (le_max_left _ _), fun x j => ?_⟩
  have hbₜ : ContDiff ℝ 1 (B t ∘ torusProj) :=
    continuation_slice (hB.1.of_le (by simp)) ht
  have hp (i : Fin 2) : ‖(torusPartial j (B t) x) i‖ ≤ R₁ := by
    rw [continuation_partial_proj hbₜ]
    exact hcomponent t ht x i j
  have hbnd : ‖torusPartial j (B t) x‖ ^ 2 ≤ 2 * R₁ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hp 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hp 1) 2]
  exact (continuation_norm_le_one_add_sq _).trans
    ((add_le_add_right hbnd 1).trans (le_max_right _ _))

end YangMillsGlobal

end
