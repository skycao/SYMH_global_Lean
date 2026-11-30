/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Curvature identities for the two-dimensional Yang–Mills flow
-/

public section

open Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem curvature_self (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (j : Fin 2) : curvature S A x j j = 0 := by
  simp [curvature, S.bracket_self]

theorem curvature_swap (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    (j k : Fin 2) : curvature S A x k j = -curvature S A x j k := by
  unfold curvature
  rw [S.bracket_swap (A x j) (A x k)]
  abel

private theorem curv2d_covD_zero (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) : covD S.bracket A j (fun _ => 0) x = 0 := by
  simp [covD, torusPartial]

private theorem curv2d_covD_neg (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (f : Torus2 → 𝔤) (x : Torus2) :
    covD S.bracket A j (fun y => -f y) x = -covD S.bracket A j f x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

theorem covDivCurvature_apply_zero (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    covDivCurvature S A x 0 = covD S.bracket A 1 (fun y => curvature S A y 0 1) x := by
  change -(∑ j : Fin 2, covD S.bracket A j (fun y => curvature S A y j 0) x) = _
  rw [Fin.sum_univ_two]
  simp_rw [curvature_self, curv2d_covD_zero, zero_add, curvature_swap S A _ 0 1,
    curv2d_covD_neg, neg_neg]

theorem covDivCurvature_apply_one (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) :
    covDivCurvature S A x 1 = -covD S.bracket A 0 (fun y => curvature S A y 0 1) x := by
  change -(∑ j : Fin 2, covD S.bracket A j (fun y => curvature S A y j 1) x) = _
  rw [Fin.sum_univ_two]
  simp_rw [curvature_self, curv2d_covD_zero, add_zero]

private theorem curv2d_fderiv_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) (v : Fin 2 → ℝ) :
    fderiv ℝ (fun z => f (t, z)) y v = fderiv ℝ f (t, y) (0, v) := by
  have hd := hf.hasFDerivAt.comp y
    ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  change HasFDerivAt (fun z => f (t, z)) _ y at hd
  rw [hd.fderiv]
  simp

private theorem curv2d_hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} {t : ℝ} {y : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t := by
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

omit [FiniteDimensional ℝ 𝔤] in
private theorem curv2d_mixed_partial {I : Set ℝ} {b : ℝ → Torus2 → 𝔤} {t : ℝ}
    (ht : t ∈ interior I)
    (hb : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => b q.1 (torusProj q.2)) (I ×ˢ univ))
    {d : Torus2 → 𝔤} (hd : ∀ x, HasDerivAt (fun s => b s x) (d x) t)
    (x : Torus2) (j : Fin 2) :
    HasDerivAt (fun s => torusPartial j (b s) x) (torusPartial j d x) t := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let f : ℝ × (Fin 2 → ℝ) → 𝔤 := fun q => b q.1 (torusProj q.2)
  let v : Fin 2 → ℝ := Pi.single j 1
  have hf (s : ℝ) (hs : s ∈ interior I) (z : Fin 2 → ℝ) : ContDiffAt ℝ 2 f (s, z) := by
    apply (hb.mono (prod_mono interior_subset (Subset.rfl))).contDiffAt
    exact (isOpen_interior.prod isOpen_univ).mem_nhds ⟨hs, mem_univ z⟩
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (t, y) :=
    ((hf t ht y).fderiv_right_succ (n := 1)).differentiableAt (by simp)
  let e : ℝ × (Fin 2 → ℝ) := (1, 0)
  let w : ℝ × (Fin 2 → ℝ) := (0, v)
  have htime : HasDerivAt (fun s => fderiv ℝ f (s, y) w)
      (fderiv ℝ (fderiv ℝ f) (t, y) e w) t :=
    (ContinuousLinearMap.apply ℝ 𝔤 w).hasFDerivAt.comp_hasDerivAt t
      (curv2d_hasDerivAt_time hdf)
  have hspace : HasFDerivAt (fun z => fderiv ℝ f (t, z) e)
      (((ContinuousLinearMap.apply ℝ 𝔤 e).comp (fderiv ℝ (fderiv ℝ f) (t, y))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) y := by
    have hline := hasFDerivAt_prodMk_right (𝕜 := ℝ) t y
    exact (ContinuousLinearMap.apply ℝ 𝔤 e).hasFDerivAt.comp y (hdf.hasFDerivAt.comp y hline)
  have heq (z : Fin 2 → ℝ) : (d ∘ torusProj) z = fderiv ℝ f (t, z) e :=
    (hd (torusProj z)).unique
      (curv2d_hasDerivAt_time ((hf t ht z).differentiableAt (by simp)))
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
  have hslice : DifferentiableAt ℝ (b s ∘ torusProj) y :=
    (hdiff.hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).differentiableAt
  exact (torusPartial_torusProj hslice j).trans (curv2d_fderiv_space hdiff v)

theorem IsYMFlowOn.hasDerivAt_curvature {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S I B) {t : ℝ} (ht : t ∈ interior I)
    (x : Torus2) :
    HasDerivAt (fun s => curvature S (B s) x 0 1)
      (covLap S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) t := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  let d (j : Fin 2) (y : Torus2) := (-covDivCurvature S (B t) y) j
  have hvel (j : Fin 2) (y : Torus2) : HasDerivAt (fun s => B s y j) (d j y) t :=
    (p j).hasFDerivAt.comp_hasDerivAt t (hB.2 t ht y)
  have hsmooth (j : Fin 2) :
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) j) (I ×ˢ univ) :=
    (p j).contDiff.comp_contDiffOn (hB.1.of_le (by simp))
  have hpart (j k : Fin 2) : HasDerivAt (fun s => torusPartial j (fun y => B s y k) x)
      (torusPartial j (d k) x) t :=
    curv2d_mixed_partial ht (hsmooth k) (hvel k) x j
  have hbr : HasDerivAt (fun s => S.bracket (B s x 0) (B s x 1))
      (S.bracket (B t x 0) (d 1 x) + S.bracket (d 0 x) (B t x 1)) t := by
    let br := S.bracket.toContinuousBilinearMap
    have hleft := br.hasFDerivAt.comp t (hvel 0 x).hasFDerivAt
    have h := (hleft.clm_apply (hvel 1 x).hasFDerivAt).hasDerivAt
    simpa [br, Function.comp_apply] using h
  have hcurv := ((hpart 0 1).sub (hpart 1 0)).add hbr
  change HasDerivAt (fun s => curvature S (B s) x 0 1) _ t at hcurv
  have heq : covD S.bracket (B t) 0 (d 1) x - covD S.bracket (B t) 1 (d 0) x =
      covLap S.bracket (B t) (fun y => curvature S (B t) y 0 1) x := by
    have h0 : d 0 = fun y => -covD S.bracket (B t) 1 (fun z => curvature S (B t) z 0 1) y := by
      funext y
      change -(covDivCurvature S (B t) y 0) = _
      rw [covDivCurvature_apply_zero]
    have h1 : d 1 = fun y => covD S.bracket (B t) 0 (fun z => curvature S (B t) z 0 1) y := by
      funext y
      change -(covDivCurvature S (B t) y 1) = _
      rw [covDivCurvature_apply_one, neg_neg]
    rw [h0, h1, curv2d_covD_neg, sub_neg_eq_add, covLap, Fin.sum_univ_two]
  rw [← heq]
  convert hcurv using 1
  rw [covD, covD, S.bracket_swap (B t x 1) (d 0 x)]
  abel

end YangMillsGlobal

end
