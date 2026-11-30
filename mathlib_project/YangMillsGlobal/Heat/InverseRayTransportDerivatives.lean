/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualRayCurvatureVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! # Terminal derivatives of inverse ray transport

The two-sided adjoint inverse gives the time and spatial product rules used in the
transport-conjugated curvature equation (L5579–5586).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-- Terminal derivative of the inverse (= adjoint) of a family of isometries:
∂(P⁻¹) = −P⁻¹ (∂P) P⁻¹ (cf. L5583, eq:covd-pt-inverse L3223–3224). -/
theorem hasDerivAt_adjoint_of_eventually_adjoint_comp_self
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {P : ℝ → F →L[ℝ] F} {r : ℝ} {P' : F →L[ℝ] F}
    (hP : HasDerivAt P P' r)
    (hIso : (fun t => (P t).adjoint.comp (P t)) =ᶠ[𝓝 r]
      fun _ => ContinuousLinearMap.id ℝ F)
    (hRight : (P r).comp (P r).adjoint = ContinuousLinearMap.id ℝ F) :
    HasDerivAt (fun t => (P t).adjoint)
      (-((P r).adjoint.comp (P'.comp (P r).adjoint))) r := by
  let adj : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hA : HasDerivAt (fun t => (P t).adjoint) P'.adjoint r := by
    have h := adj.hasFDerivAt.comp_hasDerivAt r hP
    exact h
  have hconst : HasDerivAt (fun t => (P t).adjoint.comp (P t)) 0 r :=
    (hasDerivAt_const r (ContinuousLinearMap.id ℝ F)).congr_of_eventuallyEq hIso
  have h0 := (hA.clm_comp hP).unique hconst
  have h1 := congrArg (fun X : F →L[ℝ] F => X.comp (P r).adjoint) h0
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc, hRight,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp] at h1
  exact hA.congr_deriv (eq_neg_of_add_eq_zero_left h1)

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- (L5583) Terminal time derivative of inverse actual ray transport at a fixed
terminal displacement and interior positive lag. -/
theorem hasDerivAt_adjoint_transportAlongRay_time
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1
    HasDerivAt (fun t => (P (t - s, δ)).adjoint)
      (-((P (lag, δ)).adjoint.comp
        ((fderiv ℝ P (lag, δ) (1, 0)).comp (P (lag, δ)).adjoint))) (s + lag) := by
  intro _ P
  have hPd : DifferentiableAt ℝ P (lag, δ) :=
    ((contDiffOn_transportAlongRay act hSkew hB y).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hlag, mem_univ _⟩)).differentiableAt (by simp)
  have hLine : HasDerivAt (fun t : ℝ => ((t - s, δ) : ℝ × (Fin 2 → ℝ)))
      ((1 : ℝ), (0 : Fin 2 → ℝ)) (s + lag) :=
    ((hasDerivAt_id (s + lag)).sub_const s).prodMk (hasDerivAt_const (s + lag) δ)
  have hAt : HasFDerivAt P (fderiv ℝ P (lag, δ)) (s + lag - s, δ) := by
    rw [add_sub_cancel_left]; exact hPd.hasFDerivAt
  have hTime : HasDerivAt (fun t : ℝ => P (t - s, δ)) (fderiv ℝ P (lag, δ) (1, 0)) (s + lag) :=
    by
      have h := hAt.comp_hasDerivAt (s + lag) hLine
      simpa only [Function.comp_def] using h
  have hIso : (fun t => (P (t - s, δ)).adjoint.comp (P (t - s, δ))) =ᶠ[𝓝 (s + lag)]
      fun _ => ContinuousLinearMap.id ℝ E := by
    have hmem : Ioo s T ∈ 𝓝 (s + lag) :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hlag.1], by linarith [hlag.2]⟩
    filter_upwards [hmem] with t ht
    exact (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ
      (lag := t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨zero_le_one, le_rfl⟩).1
  have hRight : (P (s + lag - s, δ)).comp (P (s + lag - s, δ)).adjoint =
      ContinuousLinearMap.id ℝ E := by
    rw [add_sub_cancel_left]
    exact (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ
      (Ioo_subset_Icc_self hlag) ⟨zero_le_one, le_rfl⟩).2
  refine (hasDerivAt_adjoint_of_eventually_adjoint_comp_self hTime hIso hRight).congr_deriv ?_
  simp only [add_sub_cancel_left]

/-- Time part of the product rule at L5579, with L5583 inserted: for any kernel column
`K` differentiable in terminal time,
∂ₜ(pt⁻¹ K) = −pt⁻¹(∂ₜ pt)pt⁻¹ K + pt⁻¹ ∂ₜK. -/
theorem hasDerivAt_adjoint_transportAlongRay_apply_time
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    {K : ℝ → E} {K' : E} (hK : HasDerivAt K K' (s + lag)) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (q : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1
    HasDerivAt (fun t => (P (t - s, δ)).adjoint (K t))
      (-(P (lag, δ)).adjoint (fderiv ℝ P (lag, δ) (1, 0) ((P (lag, δ)).adjoint (K (s + lag))))
        + (P (lag, δ)).adjoint K') (s + lag) := by
  intro _ P
  have h := (hasDerivAt_adjoint_transportAlongRay_time act hSkew hB y δ hlag).clm_apply hK
  refine h.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, add_sub_cancel_left, P]

/-- The terminal spatial derivative of inverse ray transport, including its connection term
and the curvature integral (L3216–3224, L5584). -/
theorem covD_transportAlongRay_adjoint_eq_neg_curvatureIntegral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (δ : Fin 2 → ℝ) (j : Fin 2) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j
    let Aj := act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j)
    let DP := fderiv ℝ P δ (Pi.single j 1)
    HasDerivAt (fun t : ℝ => (P (δ + t • Pi.single j 1)).adjoint)
        (-((P δ).adjoint.comp (DP.comp (P δ).adjoint))) 0 ∧
      DP + Aj.comp (P δ) = (P δ).comp (I δ) ∧
      -((P δ).adjoint.comp (DP.comp (P δ).adjoint)) - (P δ).adjoint.comp Aj =
        -((P δ).adjoint.comp ((DP + Aj.comp (P δ)).comp (P δ).adjoint)) ∧
      -((P δ).adjoint.comp (DP.comp (P δ).adjoint)) - (P δ).adjoint.comp Aj =
        -((I δ).comp (P δ).adjoint) := by
  intro _ P I Aj DP
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinv (w : Fin 2 → ℝ) :=
    transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y w hlag h1
  have hL (w) : (P w).adjoint.comp (P w) = ContinuousLinearMap.id ℝ E := (hinv w).1
  have hR (w) : (P w).comp (P w).adjoint = ContinuousLinearMap.id ℝ E := (hinv w).2
  obtain ⟨hdiff, hfd⟩ := fderiv_transportAlongRay_partialRay act bracket hSkew hBracket hB
    y hsT hlag h1 δ j
  simp only [one_smul, one_mul] at hfd
  have hcov : DP + Aj.comp (P δ) = (P δ).comp (I δ) := by
    change fderiv ℝ (fun w => transportAlongRay act hSkew hB.continuousOn y lag w 1) δ
      (Pi.single j 1) + Aj.comp (P δ) = _
    rw [hfd, sub_add_cancel]
  have hline : HasDerivAt (fun t : ℝ => δ + t • (Pi.single j (1 : ℝ) : Fin 2 → ℝ))
      (Pi.single j 1) 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin 2 → ℝ)).const_add δ
  have hPd : HasFDerivAt P (fderiv ℝ P δ) (δ + (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin 2 → ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have hPt : HasDerivAt (fun t : ℝ => P (δ + t • Pi.single j 1)) DP 0 :=
    by
      have h := hPd.comp_hasDerivAt 0 hline
      simpa only [Function.comp_def, DP] using h
  have hadj := hasDerivAt_adjoint_of_eventually_adjoint_comp_self hPt
    (Eventually.of_forall fun _ => hL _) (hR _)
  simp only [zero_smul, add_zero] at hadj
  have hmid : -((P δ).adjoint.comp (DP.comp (P δ).adjoint)) - (P δ).adjoint.comp Aj =
      -((P δ).adjoint.comp ((DP + Aj.comp (P δ)).comp (P δ).adjoint)) := by
    have hA : (P δ).adjoint.comp Aj =
        (P δ).adjoint.comp ((Aj.comp (P δ)).comp (P δ).adjoint) := by
      rw [ContinuousLinearMap.comp_assoc Aj, hR, ContinuousLinearMap.comp_id]
    rw [hA, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, neg_add, sub_eq_add_neg]
  refine ⟨hadj, hcov, hmid, ?_⟩
  rw [hmid, hcov, ContinuousLinearMap.comp_assoc (P δ) (I δ),
    ← ContinuousLinearMap.comp_assoc (P δ).adjoint (P δ), hL, ContinuousLinearMap.id_comp]

/-- The spatial product rule for an inverse transport applied to a column.
The line derivative of the column combines with its connection term to give
the covariant derivative in the transported frame (L5579, L5584, L5586). -/
theorem hasDerivAt_adjoint_transportAlongRay_apply_space
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (δ : Fin 2 → ℝ) (j : Fin 2)
    {K : ℝ → E} {K' : E} (hK : HasDerivAt K K' 0) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (w : Fin 2 → ℝ) := transportAlongRay act hSkew hB.continuousOn y lag w 1
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag j
    let A := act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j)
    HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint (K u))
      ((P δ).adjoint (K' + A (K 0)) - I δ ((P δ).adjoint (K 0))) 0 := by
  intro _ P I A
  obtain ⟨hDerivative, _, _, hCov⟩ :=
    covD_transportAlongRay_adjoint_eq_neg_curvatureIntegral act bracket hSkew hBracket
      hB y hsT hlag δ j
  have he := congrArg (fun L : E →L[ℝ] E => L (K 0)) hCov
  simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply] at he
  refine (hDerivative.clm_apply hK).congr_deriv ?_
  simp only [zero_smul, add_zero, neg_apply, ContinuousLinearMap.comp_apply, map_add, A, P, I]
  rw [sub_eq_iff_eq_add.mp he]
  abel

end YangMillsGlobal

end
