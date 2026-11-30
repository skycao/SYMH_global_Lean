/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.InverseRayTransportDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Displacement trace of the actual ray curvature integral -/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem actualRayCurvatureIntegrand_eq_time_add_curvature
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ))
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (j : Fin 2) (δ : Fin 2 → ℝ)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap hSkew hB.continuousOn
        y lag j δ r =
      r • (P r).adjoint.comp ((act.toContinuousBilinearMap
        (lag • deriv (fun r' => B r' x) t j + ∑ i, δ i • curvature S (B t) x i j)).comp (P r)) := by
  dsimp only
  simp only [actualRayCurvatureIntegrand, connectionAlongRay,
    LinearMap.toContinuousBilinearMap_apply]
  rw [actualRayCoefficient_eq_time_add_curvature S hB y hlag δ j hr]

private theorem contDiff_rayCurvatureCoefficient_of_isYMFlowOn
    {S : YMHSetting n 𝔤 V} {I : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S I B) {t : ℝ} (ht : t ∈ interior I)
    (lag : ℝ) (δ : Fin 2 → ℝ) (k : Fin 2) :
    ContDiff ℝ 1 ((fun z => lag • (deriv (fun r => B r z) t) k +
      ∑ i : Fin 2, δ i • curvature S (B t) z i k) ∘ torusProj) := by
  let A := B t
  let C := covDivCurvature S A
  have hd (z : Torus2) : deriv (fun r => B r z) t = -C z := (hB.2 t ht z).deriv
  have hA : ContDiff ℝ 3 (A ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) (interior_subset ht)
  have hA₁ : ContDiff ℝ 1 (A ∘ torusProj) := hA.of_le (by norm_num)
  have hF₂ (i j : Fin 2) : ContDiff ℝ 2 ((fun z => curvature S A z i j) ∘ torusProj) :=
    contDiff_curvature S (m := 2) (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num]
      using hA) i j
  have hC (j : Fin 2) : ContDiff ℝ 1 ((fun z => C z j) ∘ torusProj) := by
    fin_cases j
    · change ContDiff ℝ 1 ((fun z => C z 0) ∘ torusProj)
      rw [show (fun z => C z 0) = covD S.bracket A 1 (fun z => curvature S A z 0 1) from
        funext (covDivCurvature_apply_zero S A)]
      exact contDiff_covD_comp_torusProj S.bracket hA₁ (hF₂ 0 1) 1
    · change ContDiff ℝ 1 ((fun z => C z 1) ∘ torusProj)
      rw [show (fun z => C z 1) = fun z => -covD S.bracket A 0 (fun z => curvature S A z 0 1) z
        from funext (covDivCurvature_apply_one S A)]
      exact (contDiff_covD_comp_torusProj S.bracket hA₁ (hF₂ 0 1) 0).neg
  have hF₁ (j : Fin 2) := (hF₂ j k).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  simp only [hd, PiLp.neg_apply, Fin.sum_univ_two, smul_neg]
  exact ((hC k).const_smul lag).neg.add
    (((hF₁ 0).const_smul (δ 0)).add ((hF₁ 1).const_smul (δ 1)))

/-- Diagonal displacement derivative on a Yang–Mills flow. The endpoint connection
terms form the covariant derivative of the curvature coefficient. -/
theorem fderiv_actualRayCurvatureIntegrand_diag_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (δ : Fin 2 → ℝ) (k : Fin 2)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    let g : Torus2 → 𝔤 := fun z => lag • (deriv (fun r' => B r' z) t) k +
      ∑ i : Fin 2, δ i • curvature S (B t) z i k
    let Q := transportAlongRay act hSkew hYM.1.continuousOn y lag δ r
    let M := Q.adjoint.comp ((act.toContinuousBilinearMap (g x)).comp Q)
    let K := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap hSkew
      hYM.1.continuousOn y (r * lag) k (r • δ)
    fderiv ℝ (fun q => actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap hSkew
        hYM.1.continuousOn y lag k q r) δ (Pi.single k 1) =
      (r ^ 2) • (M.comp K - K.comp M +
        Q.adjoint.comp ((act.toContinuousBilinearMap (covD S.bracket (B t) k g x)).comp Q)) := by
  intro _ t x g Q M K
  have hB := hYM.1
  have hsT : s < T := sub_pos.mp (hlag.1.trans hlag.2)
  have hlagI : lag ∈ Icc 0 (T - s) := Ioo_subset_Icc_self hlag
  have hrI : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hr
  have ht : t ∈ interior (Icc s T) := by
    rw [interior_Icc]
    dsimp only [t]
    exact ⟨by linarith [mul_pos hr.1 hlag.1],
      by linarith [mul_le_of_le_one_left hlag.1.le hr.2, hlag.2]⟩
  let e : Fin 2 → ℝ := Pi.single k 1
  let ℓ (τ : ℝ) : Fin 2 → ℝ := δ + τ • e
  let m (τ : ℝ) : Fin 2 → ℝ := y + r • δ + (r * τ) • e
  have hℓ : HasDerivAt ℓ e 0 := by
    simpa only [id, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add δ
  have hℓ₀ : δ = ℓ 0 := by simp [ℓ]
  have hm : HasDerivAt m (r • e) 0 := by
    simpa only [id, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul r).smul_const e).const_add (y + r • δ)
  let Γ (τ : ℝ) : 𝔤 := lag • deriv (fun r' => B r' (torusProj (y + r • ℓ τ))) t k +
    ∑ i, ℓ τ i • curvature S (B t) (torusProj (y + r • ℓ τ)) i k
  have hΓ (τ : ℝ) : Γ τ = (g ∘ torusProj) (m τ) := by
    have hpoint : y + r • ℓ τ = m τ := by simp only [ℓ, m, smul_add, smul_smul, add_assoc]
    simp only [Γ, g, Function.comp_apply, hpoint]
    congr 1
    fin_cases k <;> simp [ℓ, e, Fin.sum_univ_two, Pi.single_apply, add_smul, curvature_self]
  have hg : DifferentiableAt ℝ (g ∘ torusProj) (y + r • δ) :=
    (contDiff_rayCurvatureCoefficient_of_isYMFlowOn hYM ht lag δ k).differentiable (by simp) _
  have hΓd : HasDerivAt Γ (r • torusPartial k g x) 0 := by
    have hm₀ : y + r • δ = m 0 := by simp [m]
    have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hm hm₀
    rw [map_smul, ← torusPartial_torusProj hg k] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall hΓ)
  let P (τ : ℝ) := transportAlongRay act hSkew hB.continuousOn y lag (ℓ τ) r
  obtain ⟨hPdiff, hPval⟩ := fderiv_transportAlongRay_partialRay act
    S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT hlagI hrI δ k
  let A := act.toContinuousBilinearMap (B t x k)
  have hPd : HasDerivAt P (r • (Q.comp K - A.comp Q)) 0 := by
    have h := hPdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ₀
    rw [hPval] at h
    exact h
  have hQ := transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ hlagI hrI
  have hP₀ : P 0 = Q := by
    simp only [P, ℓ, zero_smul, add_zero]
    rfl
  have hΓ₀ : Γ 0 = g x := by rw [hΓ 0]; simp [m, x]
  have hAd := hasDerivAt_adjoint_of_eventually_adjoint_comp_self hPd
    (Eventually.of_forall fun τ =>
      (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y (ℓ τ) hlagI hrI).1)
    (by rw [hP₀]; exact hQ.2)
  have hΓa := act.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt 0 hΓd
  have hprod := (hAd.clm_comp (hΓa.clm_comp hPd)).const_smul r
  let f (q : Fin 2 → ℝ) := actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap
    hSkew hB.continuousOn y lag k q r
  have hfd : DifferentiableAt ℝ f δ :=
    differentiableAt_actualRayCurvatureIntegrand act S.bracket.toContinuousBilinearMap
      hSkew hB y hlag k δ hrI
  have hfℓ := hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ₀
  have hval := hfℓ.unique (hprod.congr_of_eventuallyEq (Eventually.of_forall fun τ =>
    actualRayCurvatureIntegrand_eq_time_add_curvature S act hSkew hB y hlag k (ℓ τ) hr))
  change fderiv ℝ f δ e = _
  simp only [hval, Function.comp_apply, hΓ₀, hP₀]
  have hLeft (L : E →L[ℝ] E) : Q.adjoint.comp (Q.comp L) = L := by
    rw [← ContinuousLinearMap.comp_assoc, hQ.1, ContinuousLinearMap.id_comp]
  have hRight (L : E →L[ℝ] E) : Q.comp (Q.adjoint.comp L) = L := by
    rw [← ContinuousLinearMap.comp_assoc, hQ.2, ContinuousLinearMap.id_comp]
  have hBr := hBracket (B t x k) (g x)
  simp only [LinearMap.toContinuousBilinearMap_apply] at hBr
  simp only [covD, map_add, map_smul, hBr, M, A,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.neg_comp, hLeft, hRight,
    smul_add, smul_sub, smul_neg, smul_smul, pow_two]
  abel

/-- Displacement trace of the actual ray curvature integral on a Yang–Mills
background. The summed covariant derivative reduces to the time derivative
contracted with the unscaled displacement (TeX L5050–5054). -/
theorem sum_fderiv_actualRayCurvatureIntegral_diag_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (δ : Fin 2 → ℝ) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    (∑ k : Fin 2, fderiv ℝ (actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
      hSkew hYM.1.continuousOn y lag k) δ (Pi.single k 1)) =
      ∫ r in (0 : ℝ)..1,
        let t := s + r * lag
        let x := torusProj (y + r • δ)
        let Q := transportAlongRay act hSkew hYM.1.continuousOn y lag δ r
        let M (k : Fin 2) := Q.adjoint.comp ((act.toContinuousBilinearMap
          (lag • deriv (fun r' => B r' x) t k + ∑ i, δ i • curvature S (B t) x i k)).comp Q)
        let K (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
          hSkew hYM.1.continuousOn y (r * lag) k (r • δ)
        (r ^ 2) • ((∑ k : Fin 2, ((M k).comp (K k) - (K k).comp (M k))) -
          Q.adjoint.comp ((act.toContinuousBilinearMap
            (∑ i : Fin 2, δ i • deriv (fun r' => B r' x) t i)).comp Q)) := by
  intro _
  rw [sum_fderiv_actualRayCurvatureIntegral_apply_single act S.bracket.toContinuousBilinearMap
    hSkew hYM.1 y hlag δ]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  let t := s + r * lag
  let x := torusProj (y + r • δ)
  let Q := transportAlongRay act hSkew hYM.1.continuousOn y lag δ r
  let g (k : Fin 2) (z : Torus2) := lag • (deriv (fun r' => B r' z) t) k +
    ∑ i : Fin 2, δ i • curvature S (B t) z i k
  let C (Z : 𝔤) := Q.adjoint.comp ((act.toContinuousBilinearMap Z).comp Q)
  let D := ∑ i : Fin 2, δ i • (deriv (fun r' => B r' x) t) i
  have ht : t ∈ interior (Icc s T) := by
    rw [interior_Icc]
    dsimp only [t]
    exact ⟨by linarith [mul_pos hr.1 hlag.1],
      by linarith [mul_le_of_le_one_left hlag.1.le hr.2, hlag.2]⟩
  have hsum : (∑ k : Fin 2, covD S.bracket (B t) k (g k) x) = -D :=
    sum_covD_rayCurvatureCoefficient_of_isYMFlowOn hYM ht lag δ x
  have hC : (∑ k : Fin 2, C (covD S.bracket (B t) k (g k) x)) = -C D := by
    rw [Fin.sum_univ_two] at hsum ⊢
    calc
      _ = C (covD S.bracket (B t) 0 (g 0) x + covD S.bracket (B t) 1 (g 1) x) := by
        simp only [C, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      _ = _ := by
        rw [hsum]
        simp only [C, map_neg, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]
  have hdiag (k : Fin 2) := fderiv_actualRayCurvatureIntegrand_diag_of_isYMFlowOn S act
    hSkew hBracket hYM y hlag δ k hr
  simp_rw [hdiag]
  rw [← Finset.smul_sum, Finset.sum_add_distrib]
  change _ • (_ + ∑ k : Fin 2, C (covD S.bracket (B t) k (g k) x)) = _
  rw [hC, ← sub_eq_add_neg]

end YangMillsGlobal
