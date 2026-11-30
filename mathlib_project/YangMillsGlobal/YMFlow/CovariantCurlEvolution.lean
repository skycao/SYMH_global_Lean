/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.CovLapCurv
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.RoughComparison
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Covariant curl evolution on a smooth Yang–Mills slab

The two-dimensional forced curl equation used in the refined stochastic
estimates of `Yang-Mills_Global.tex`, §10.2.
-/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem covD_const_zero_curl (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) :
    covD S.bracket A j (fun _ => 0) x = 0 := by
  simp [covD, torusPartial]

private theorem covD_neg_curl (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (f : Torus2 → 𝔤) (x : Torus2) :
    covD S.bracket A j (fun y => -f y) x = -covD S.bracket A j f x := by
  simp [covD, torusPartial, deriv.fun_neg, add_comm]

/-- The forced two-dimensional covariant curl equation on a Yang–Mills slab. -/
theorem IsYMFlowOn.hasDerivAt_covariantCurl_forced
    {S : YMHSetting n 𝔤 V} {I : Set ℝ} {B Ψ : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S I B) {t : ℝ} (ht : t ∈ interior I)
    (hΨ : ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => Ψ p.1 (torusProj p.2))
      (I ×ˢ univ))
    {g : Torus2 → OneFormVal 𝔤} (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (hdΨ : ∀ y, HasDerivAt (fun r => Ψ r y)
      (covLapOneForm S.bracket (B t) (Ψ t) y +
        (2 : ℝ) • curvAct S S.bracket (B t) y (Ψ t y) + g y) t) (x : Torus2) :
    HasDerivAt (fun r => covariantCurl S (B r) (Ψ r) x)
      (covLap S.bracket (B t) (covariantCurl S (B t) (Ψ t)) x +
        covariantCurl S (B t) g x -
        (2 : ℝ) • S.bracket
          (covD S.bracket (B t) 1 (fun y => curvature S (B t) y 0 1) x) (Ψ t x 1) -
        (2 : ℝ) • S.bracket
          (covD S.bracket (B t) 0 (fun y => curvature S (B t) y 0 1) x) (Ψ t x 0)) t := by
  let u (i : Fin 2) (r : ℝ) (y : Torus2) := Ψ r y i
  let F (i l : Fin 2) (y : Torus2) := curvature S (B t) y i l
  let Q (i : Fin 2) (y : Torus2) :=
    curvatureContraction S.bracket (fun l => F i l y) (fun l => u l t y)
  let P (i : Fin 2) (y : Torus2) := g y i
  let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have htI : t ∈ I := interior_subset ht
  have hBs : ContDiff ℝ 2 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) htI
  have hBi (i : Fin 2) : ContDiff ℝ 2 ((fun y => B t y i) ∘ torusProj) :=
    (proj i).contDiff.comp hBs
  have hui (i : Fin 2) :
      ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => u i p.1 (torusProj p.2))
        (I ×ˢ univ) := (proj i).contDiff.comp_contDiffOn hΨ
  have hus (i : Fin 2) : ContDiff ℝ 3 (u i t ∘ torusProj) :=
    contDiff_torusLift_slice (hui i) htI
  have hu' (i : Fin 2) : ContDiff ℝ 1 (u i t ∘ torusProj) :=
    (hus i).of_le (by simp)
  have hF (i l : Fin 2) : ContDiff ℝ 1 (F i l ∘ torusProj) :=
    contDiff_curvature S (m := 1) (by simpa only [one_add_one_eq_two] using hBs) i l
  have hQ (i : Fin 2) : ContDiff ℝ 1 (Q i ∘ torusProj) :=
    Proofs.contDiff_curvatureContraction S.bracket (hF i) hu'
  have hP (i : Fin 2) : ContDiff ℝ 1 (P i ∘ torusProj) := (proj i).contDiff.comp hg
  have hdu (i : Fin 2) (y : Torus2) : HasDerivAt (fun r => u i r y)
      (covLap S.bracket (B t) (u i t) y + (Q i y + P i y)) t := by
    simpa only [u, Q, P, F, proj, covLapOneForm, curvAct, curvatureContraction,
      PiLp.proj_apply, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, Function.comp_def,
        add_assoc]
      using (proj i).hasFDerivAt.comp_hasDerivAt t (hdΨ y)
  have hCom (i j : Fin 2) :
      HasDerivAt (fun r => covD S.bracket (B r) j (u i r) x)
        (covLap S.bracket (B t) (covD S.bracket (B t) j (u i t)) x +
          (covD S.bracket (B t) j (Q i) x + covD S.bracket (B t) j (P i) x) +
          curvatureContraction S.bracket (fun l => F j l x)
            (fun l => covD S.bracket (B t) l (u i t) x)) t := by
    have hLap : ContDiff ℝ 1 (covLap S.bracket (B t) (u i t) ∘ torusProj) :=
      contDiff_covLap_comp_torusProj S.bracket (m := 1) hBs (hus i)
    have hQP : Differentiable ℝ ((fun y => Q i y + P i y) ∘ torusProj) :=
      ((hQ i).add (hP i)).differentiable (by simp)
    have h := hasDerivAt_covD_heat_commutator S S.bracket S.bracket_act ht
      ((hui i).of_le (by norm_num)) (hdu i) hBi (hus i) j x (hB.2 t ht x)
    rw [Proofs.covD_add_of_differentiable S.bracket (B t)
        (hLap.differentiable (by simp)) hQP,
      add_sub_cancel_left,
      Proofs.covD_add_of_differentiable S.bracket (B t)
        ((hQ i).differentiable (by simp)) ((hP i).differentiable (by simp))] at h
    simpa only [F, curvatureContraction, PiLp.neg_apply, map_neg, LinearMap.neg_apply,
      add_assoc, neg_add_cancel, add_zero] using h
  have hExpand (i j : Fin 2) :
      covD S.bracket (B t) j (Q i) x =
        curvatureContraction S.bracket (fun l => F i l x)
          (fun l => covD S.bracket (B t) j (u l t) x) +
        curvatureContraction S.bracket (fun l => covD S.bracket (B t) j (F i l) x)
          (fun l => u l t x) :=
    Proofs.covD_curvatureContraction S S.bracket S.bracket_act (B t)
      (fun l => (hF i l).differentiable (by simp)) (fun l => (hu' l).differentiable (by simp)) j x
  have hD (i j : Fin 2) : ContDiff ℝ 2 (covD S.bracket (B t) j (u i t) ∘ torusProj) :=
    contDiff_covD_comp_torusProj S.bracket hBs (hus i) j
  have hL := congrFun (covLap_sub_of_contDiff S.bracket (hBs.of_le (by simp))
    (hD 1 0) (hD 0 1)) x
  have hSelf (i : Fin 2) : F i i = fun _ => 0 :=
    funext fun y => curvature_self S (B t) y i
  have hSwap : F 1 0 = fun y => -F 0 1 y :=
    funext fun y => curvature_swap S (B t) y 0 1
  have hc := (hCom 1 0).sub (hCom 0 1)
  rw [hExpand 1 0, hExpand 0 1] at hc
  refine hc.congr_deriv ?_
  change _ = covLap S.bracket (B t)
    (covD S.bracket (B t) 0 (u 1 t) - covD S.bracket (B t) 1 (u 0 t)) x +
      (covD S.bracket (B t) 0 (P 1) x - covD S.bracket (B t) 1 (P 0) x) -
      (2 : ℝ) • S.bracket (covD S.bracket (B t) 1 (F 0 1) x) (u 1 t x) -
      (2 : ℝ) • S.bracket (covD S.bracket (B t) 0 (F 0 1) x) (u 0 t x)
  rw [hL]
  simp only [curvatureContraction, Fin.sum_univ_two, Pi.sub_apply]
  simp only [hSelf, hSwap, covD_const_zero_curl, covD_neg_curl, map_zero, map_neg,
    LinearMap.zero_apply, LinearMap.neg_apply, add_zero, zero_add, smul_neg]
  abel

/-- On a smooth forward Yang–Mills slab, the covariant curl of the forced
one-form solution solves the forced scalar covariant heat equation. -/
theorem IsYMFlowOn.isClassicalSolOn_covariantCurl_forced
    {S : YMHSetting n 𝔤 V} {a b : ℝ} (hab : a < b)
    {B Ψ g : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B)
    (hΨ : IsClassicalSolOn (fun t u x => covLapCurv S S.bracket (B t) u x + g t x)
      (Icc a b) Ψ)
    (hg : ∀ t ∈ Icc a b, ContDiff ℝ 1 (g t ∘ torusProj)) :
    IsClassicalSolOn (fun t v x => covLap S.bracket (B t) v x +
        covariantCurl S (B t) (g t) x -
        (2 : ℝ) • S.bracket
          (covD S.bracket (B t) 1 (fun y => curvature S (B t) y 0 1) x) (Ψ t x 1) -
        (2 : ℝ) • S.bracket
          (covD S.bracket (B t) 0 (fun y => curvature S (B t) y 0 1) x) (Ψ t x 0))
      (Icc a b) (fun t => covariantCurl S (B t) (Ψ t)) := by
  refine ⟨?_, fun t ht x => ?_⟩
  · have hPart (i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) =>
          covD S.bracket (B p.1) j (fun y => Ψ p.1 y i) (torusProj p.2)) (Icc a b ×ˢ univ) := by
      refine Proofs.contDiffOn_covD_torusLift S.bracket hab (m := (⊤ : ℕ∞))
        (u := fun t y => Ψ t y i) hB.1 ?_ j
      simpa [Function.comp_def, PiLp.proj_apply] using
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hΨ.1
    exact (hPart 1 0).sub (hPart 0 1)
  · exact hB.hasDerivAt_covariantCurl_forced ht (hΨ.1.of_le (by simp)) (hg t (interior_subset ht))
      (hΨ.2 t ht) x

end YangMillsGlobal

end
