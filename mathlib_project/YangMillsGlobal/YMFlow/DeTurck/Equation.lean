/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.Defs

import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Expansion of the flat DeTurck equation
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem contDiff_torusPartial_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Torus2 → E} (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have heq : torusPartial j u ∘ torusProj =
      fun y => fderiv ℝ (u ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j
  rw [heq]
  exact (hu.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk (contDiff_const (c := Pi.single j 1)))

private theorem torusPartial_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private theorem hasDerivAt_torusPartial_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Torus2 → E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    HasDerivAt (fun t : ℝ => u (x + Pi.single j (↑t))) (torusPartial j u x) 0 := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have htranslate (t : ℝ) : torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [torusProj]
    · simp [torusProj, hij]
  rw [torusPartial_torusProj (hu.differentiable (by simp) y)]
  simp_rw [← htranslate]
  have hcurve : HasDerivAt (fun t : ℝ => y + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 :=
    by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
  have hf : HasFDerivAt (u ∘ torusProj) (fderiv ℝ (u ∘ torusProj) y)
      (y + (0 : ℝ) • Pi.single j 1) := by
    simpa using (hu.differentiable (by simp) y).hasFDerivAt
  exact hf.comp_hasDerivAt 0 hcurve


/-- A twice differentiable connection satisfies the flat polynomial form of the DeTurck equation. -/
theorem deturckRhs_eq_flatLap_add_nonlinear (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj)) (x : Torus2) :
    deturckRhs S A x = flatLap A x + deturckNonlinear S A x := by
  let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  let a (i : Fin 2) (z : Torus2) := A z i
  have ha (i : Fin 2) : ContDiff ℝ 2 (a i ∘ torusProj) :=
    (proj i).contDiff.comp hA
  let curve (i : Fin 2) (s : ℝ) := x + Pi.single i (s : AddCircle (2 * Real.pi))
  have hda (i j : Fin 2) : HasDerivAt (fun s => a j (curve i s)) (torusPartial i (a j) x) 0 :=
    hasDerivAt_torusPartial_curve ((ha j).of_le (by norm_num)) i x
  have hdda (i j k : Fin 2) : HasDerivAt (fun s => torusPartial j (a k) (curve i s))
      (torusPartial i (torusPartial j (a k)) x) 0 :=
    hasDerivAt_torusPartial_curve (contDiff_torusPartial_lift (ha k) j) i x
  have hproj (u : Torus2 → OneFormVal 𝔤) (hu : ContDiff ℝ 1 (u ∘ torusProj))
      (i j : Fin 2) (z : Torus2) :
      torusPartial i (fun y => u y j) z = torusPartial i u z j := by
    exact ((proj j).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_torusPartial_curve hu i z)).deriv
  have hlap (i : Fin 2) :
      flatLap A x i = ∑ j : Fin 2, torusPartial j (torusPartial j (a i)) x := by
    simp only [flatLap, Fin.sum_univ_two, PiLp.add_apply]
    rw [← hproj (torusPartial 0 A) (contDiff_torusPartial_lift hA 0),
      ← hproj (torusPartial 1 A) (contDiff_torusPartial_lift hA 1)]
    congr 2
    · funext z
      exact (hproj A (hA.of_le (by norm_num)) 0 i z).symm
    · funext z
      exact (hproj A (hA.of_le (by norm_num)) 1 i z).symm
  have hdiv (i : Fin 2) : torusPartial i (divFlat A) x =
      ∑ j : Fin 2, torusPartial i (torusPartial j (a j)) x := by
    apply HasDerivAt.deriv
    exact HasDerivAt.fun_sum (fun j _ => hdda i j j)
  have hcurv (j i : Fin 2) :
      torusPartial j (fun z => curvature S A z j i) x =
        torusPartial j (torusPartial j (a i)) x - torusPartial j (torusPartial i (a j)) x +
          (S.bracket (a j x) (torusPartial j (a i) x) +
            S.bracket (torusPartial j (a j) x) (a i x)) := by
    let br := S.bracket.toContinuousBilinearMap
    have hleft := br.hasFDerivAt.comp 0 (hda j j).hasFDerivAt
    have hbr := (hleft.clm_apply (hda j i).hasFDerivAt).hasDerivAt
    have hbr' : HasDerivAt (fun s => S.bracket (a j (curve j s)) (a i (curve j s)))
        (S.bracket (a j x) (torusPartial j (a i) x) +
          S.bracket (torusPartial j (a j) x) (a i x)) 0 := by
      simpa [br, curve, Function.comp_apply] using hbr
    exact (((hdda j j i).sub (hdda j i j)).add hbr').deriv
  apply PiLp.ext
  intro i
  change -( -(∑ j : Fin 2, covD S.bracket A j (fun z => curvature S A z j i) x)) +
      covD S.bracket A i (divFlat A) x = flatLap A x i + deturckNonlinear S A x i
  rw [neg_neg, hlap]
  simp only [covD, hcurv, hdiv, deturckNonlinear, WithLp.ofLp_toLp]
  have hcomm (j : Fin 2) :
      torusPartial j (torusPartial i (fun z => A z j)) x =
        torusPartial i (torusPartial j (fun z => A z j)) x :=
    torusPartial_commute (ha j) j i x
  simp only [a, curvature, divFlat, map_sum, map_add, map_sub, hcomm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [S.bracket_swap (A x i) (torusPartial j (fun z => A z j) x), two_smul]
  abel

end YangMillsGlobal

end
