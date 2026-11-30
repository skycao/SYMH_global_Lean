/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsHiggs
public import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsConn
public import YangMillsGlobal.YMFlow.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.YMFlow.DeTurck.Equation
import YangMillsGlobal.YMFlow.Bracket

/-!
# Flat normal forms for the SYMH-ε equations
-/

public section

open scoped TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem torusPartial_sub_of_contDiff_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => u y - v y) x = torusPartial j u x - torusPartial j v x := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hud := hu.differentiable (by simp) y
  have hvd := hv.differentiable (by simp) y
  have h := hud.hasFDerivAt.sub hvd.hasFDerivAt
  change HasFDerivAt ((fun z => u z - v z) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hud,
    torusPartial_torusProj hvd, h.fderiv]
  rfl

/-- Flat normal form of the frozen Higgs right-hand side: the derivative of `A`
cancels between `covLap` and `covCodiff`; only `divFlat B` survives. -/
theorem symhEpsRhsHiggs_eq_flat (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    {A B : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V} (ζ : Torus2 → V)
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 2 (Φ ∘ torusProj)) (x : Torus2) :
    symhEpsRhsHiggs S CΦ A B Φ ζ x =
      flatLap Φ x + (∑ j : Fin 2, (2 : ℝ) • S.ρStar (A x j) (torusPartial j Φ x))
        + (∑ j : Fin 2, S.ρStar (A x j) (S.ρStar (A x j) (Φ x)))
        + S.ρStar (divFlat B x - ∑ j : Fin 2, S.bracket (A x j) (A x j - B x j)) (Φ x)
        - ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x) + ζ x := by
  let act : 𝔤 →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap S.ρStar
  have hAct : act.toLinearMap = S.ρStar := rfl
  have hL := covLap_eq_sum_torusPartial_add act hA hΦ x
  rw [hAct] at hL
  have hAj (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hBj (j : Fin 2) : ContDiff ℝ 1 ((fun y => B y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hB
  have hD (j : Fin 2) : torusPartial j (fun y => A y j - B y j) x =
      torusPartial j (fun y => A y j) x - torusPartial j (fun y => B y j) x :=
    torusPartial_sub_of_contDiff_aux (hAj j) (hBj j) j x
  simp only [symhEpsRhsHiggs, covCodiff, covD, hL, PiLp.sub_apply, hD, covLapFirstOrder,
    covLapZerothOrder, flatLap, divFlat, act, LinearMap.coe_toContinuousLinearMap',
    add_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply, map_neg, map_sub,
    map_add, map_sum, neg_apply, sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiff_divFlat_of_contDiff_two {B : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 2 (B ∘ torusProj)) : ContDiff ℝ 1 (divFlat B ∘ torusProj) := by
  have hPart (j : Fin 2) :
      ContDiff ℝ 1 (torusPartial j (fun y => B y j) ∘ torusProj) := by
    have hBj : ContDiff ℝ 2 ((fun y => B y j) ∘ torusProj) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hB
    have hDer : ContDiff ℝ 1 (fderiv ℝ ((fun y => B y j) ∘ torusProj)) :=
      hBj.fderiv_right (by norm_num)
    have hExact : torusPartial j (fun y => B y j) ∘ torusProj =
        fun z => fderiv ℝ ((fun y => B y j) ∘ torusProj) z (Pi.single j 1) :=
      funext fun z => torusPartial_torusProj (hBj.differentiable (by norm_num) z) j
    rw [hExact]
    exact hDer.clm_apply contDiff_const
  simpa only [divFlat, Function.comp_def, Fin.sum_univ_two] using (hPart 0).add (hPart 1)

private theorem contDiff_conn_backgroundBracket {A B : Torus2 → OneFormVal 𝔤}
    (S : YMHSetting n 𝔤 V) (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) :
    ContDiff ℝ 1 ((fun y => ∑ j : Fin 2, S.bracket (A y j) (B y j)) ∘ torusProj) := by
  have hPart (j : Fin 2) :
      ContDiff ℝ 1 ((fun y => S.bracket (A y j) (B y j)) ∘ torusProj) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact (S.bracket.toContinuousBilinearMap.contDiff.comp (P.contDiff.comp hA)).clm_apply
      (P.contDiff.comp hB)
  simpa only [Function.comp_def, Fin.sum_univ_two] using (hPart 0).add (hPart 1)

private theorem covCodiff_conn_sub_eq (S : YMHSetting n 𝔤 V) {A B : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj)) :
    covCodiff S.bracket A (fun y => A y - B y) =
      fun y => -divFlat A y + (divFlat B y + ∑ j : Fin 2, S.bracket (A y j) (B y j)) := by
  funext x
  have hD (j : Fin 2) : torusPartial j (fun y => A y j - B y j) x =
      torusPartial j (fun y => A y j) x - torusPartial j (fun y => B y j) x := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
    exact torusPartial_sub_of_contDiff_aux (P.contDiff.comp hA) (P.contDiff.comp hB) j x
  simp only [covCodiff, covD, divFlat, PiLp.sub_apply, hD, map_sub,
    S.bracket_self, zero_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
  abel

/-- Flat Laplacian and the exact background contribution in the connection equation.
The same second-order background term cancels when two right-hand sides are subtracted. -/
theorem symhEpsRhsConn_eq_flatLap_sub_covD_background (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) {A B : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 2 (A ∘ torusProj)) (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (Φ : Torus2 → V) (ξ : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    symhEpsRhsConn S CA A B Φ ξ x =
      flatLap A x + deturckNonlinear S A x -
        WithLp.toLp 2 (fun k => covD S.bracket A k
          (fun y => divFlat B y + ∑ j : Fin 2, S.bracket (A y j) (B y j)) x)
      + WithLp.toLp 2 (fun k =>
        bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k Φ x))
      + WithLp.toLp 2 (fun k => CA ((A x - B x) k)) + ξ x := by
  let K := covCodiff S.bracket A (fun y => A y - B y)
  let G (y : Torus2) := divFlat B y + ∑ j : Fin 2, S.bracket (A y j) (B y j)
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hB₁ : ContDiff ℝ 1 (B ∘ torusProj) := hB.of_le (by norm_num)
  have hK : K = fun y => -divFlat A y + G y := covCodiff_conn_sub_eq S hA₁ hB₁
  have hD := contDiff_divFlat_of_contDiff_two hA
  have hG : ContDiff ℝ 1 (G ∘ torusProj) :=
    (contDiff_divFlat_of_contDiff_two hB).add (contDiff_conn_backgroundBracket S hA₁ hB₁)
  have hK₁ : ContDiff ℝ 1 (K ∘ torusProj) := by
    rw [hK]
    exact hD.neg.add hG
  have hSum : (fun y => divFlat A y + K y) = G := by
    funext y
    rw [hK]
    simp only [add_neg_cancel_left]
  have hAdd :
      WithLp.toLp 2 (fun k => covD S.bracket A k (divFlat A) x) +
          WithLp.toLp 2 (fun k => covD S.bracket A k K x) =
        WithLp.toLp 2 (fun k => covD S.bracket A k G x) := by
    ext k
    simp only [PiLp.add_apply]
    rw [← Proofs.covD_add_of_differentiable S.bracket A (hD.differentiable (by simp))
      (hK₁.differentiable (by simp)), hSum]
  have hFlow : -covDivCurvature S A x = flatLap A x + deturckNonlinear S A x -
      WithLp.toLp 2 (fun k => covD S.bracket A k (divFlat A) x) :=
    eq_sub_of_add_eq (by simpa only [deturckRhs] using deturckRhs_eq_flatLap_add_nonlinear S hA x)
  unfold symhEpsRhsConn
  change -covDivCurvature S A x - WithLp.toLp 2 (fun k => covD S.bracket A k K x) + _ + _ + _ = _
  rw [hFlow, sub_sub, hAdd]

/-- In the connection difference, differentiation of the background correction is the
derivative of a flux. The zeroth-order terms depend on the background and its flat divergence. -/
theorem symhEps_backgroundCovD_sub_eq (S : YMHSetting n 𝔤 V)
    {A A' B : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hA' : ContDiff ℝ 1 (A' ∘ torusProj))
    (hB : ContDiff ℝ 2 (B ∘ torusProj)) (k : Fin 2) (x : Torus2) :
    let G (D : Torus2 → OneFormVal 𝔤) (y : Torus2) :=
      divFlat B y + ∑ j : Fin 2, S.bracket (D y j) (B y j)
    let Q (y : Torus2) := ∑ j : Fin 2, S.bracket ((A y - A' y) j) (B y j)
    covD S.bracket A k (G A) x - covD S.bracket A' k (G A') x =
      torusPartial k Q x + S.bracket ((A x - A' x) k) (G A x) +
        S.bracket (A' x k) (Q x) := by
  let G (D : Torus2 → OneFormVal 𝔤) (y : Torus2) :=
    divFlat B y + ∑ j : Fin 2, S.bracket (D y j) (B y j)
  let Q (y : Torus2) := ∑ j : Fin 2, S.bracket ((A y - A' y) j) (B y j)
  change covD S.bracket A k (G A) x - covD S.bracket A' k (G A') x =
    torusPartial k Q x + S.bracket ((A x - A' x) k) (G A x) + S.bracket (A' x k) (Q x)
  have hB₁ : ContDiff ℝ 1 (B ∘ torusProj) := hB.of_le (by norm_num)
  have hSmooth {D : Torus2 → OneFormVal 𝔤} (hD : ContDiff ℝ 1 (D ∘ torusProj)) :
      ContDiff ℝ 1 (G D ∘ torusProj) :=
    (contDiff_divFlat_of_contDiff_two hB).add (contDiff_conn_backgroundBracket S hD hB₁)
  have hGap : (fun y => G A y - G A' y) = Q := by
    funext y
    simp only [G, Q, PiLp.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
    abel
  have hDerivative := torusPartial_sub_of_contDiff_aux (hSmooth hA) (hSmooth hA') k x
  rw [hGap] at hDerivative
  have hBracket :
      S.bracket (A x k) (G A x) - S.bracket (A' x k) (G A' x) =
        S.bracket ((A x - A' x) k) (G A x) + S.bracket (A' x k) (Q x) := by
    have hQ : Q x = G A x - G A' x := (congrFun hGap x).symm
    rw [hQ]
    simp only [PiLp.sub_apply, map_sub, LinearMap.sub_apply]
    abel
  unfold covD
  calc
    _ = (torusPartial k (G A) x - torusPartial k (G A') x) +
        (S.bracket (A x k) (G A x) - S.bracket (A' x k) (G A' x)) := by abel
    _ = _ := by rw [← hDerivative, hBracket]; abel

end YangMillsGlobal
