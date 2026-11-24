module

public import YangMillsGlobal.Heat.ActualRayCurvatureTrace
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
import Mathlib.Tactic.Linarith

/-! # Cartesian Hessian of the transport in the Mehler comparison

On the cutoff plateau, the covariant Laplacian of a transported vector is
the Cartesian trace of the second covariant derivative. Conjugating this
trace and substituting the Yang–Mills curvature identity gives the exact
Laplacian term in TeX L5806 and L5950.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Conjugation by the actual transport turns the Laplacian on the cutoff
plateau into the sum of the squares and the displacement trace of the
curvature integrals. This Cartesian identity also holds at zero displacement. -/
theorem adjoint_apply_covLap_localizedRayTransportField_eq_sum
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (e : E) {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay act hSkew hB.continuousOn y lag δ 1
    let U := localizedRayTransportField act hSkew hB.continuousOn ψ y lag e
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag
    P.adjoint (covLap act (B (s + lag)) U (torusProj (y + δ))) =
      (∑ k : Fin 2, (I k δ).comp (I k δ)) e +
        (∑ k : Fin 2, fderiv ℝ (I k) δ (Pi.single k 1)) e := by
  intro _ P U I
  have hDiag (k : Fin 2) :
      covD act (B (s + lag)) k (covD act (B (s + lag)) k U) (torusProj (y + δ)) =
        P (I k δ (I k δ e) + fderiv ℝ (I k) δ (Pi.single k 1) e) :=
    covD_covD_localizedRayTransportField act bracket hSkew hBracket hB y hlag k k e hδ hψ
  have hInv : P.adjoint.comp P = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ
      (Ioo_subset_Icc_self hlag) (r := 1) ⟨zero_le_one, le_rfl⟩).1
  have hCancel (v : E) : P.adjoint (P v) = v := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : E →L[ℝ] E => L v) hInv
  simp only [covLap, map_sum, hDiag, hCancel, Finset.sum_add_distrib,
    sum_apply, ContinuousLinearMap.comp_apply]

/-- The conjugated covariant Laplacian for a Yang–Mills flow, with the
Cartesian derivative trace written as its actual ray integral. The term
contracting the displacement with the time derivative has a minus sign. -/
theorem adjoint_apply_covLap_localizedRayTransportField_eq_sum_integrals_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let ρ := act.toContinuousBilinearMap
    let P := transportAlongRay act hSkew hYM.1.continuousOn y lag δ
    let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
    let I (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
      hSkew hYM.1.continuousOn y lag k δ
    (P 1).adjoint (covLap act (B (s + lag)) U (torusProj (y + δ))) =
      (∑ k : Fin 2, (I k).comp (I k)) e +
        (∫ r in (0 : ℝ)..1,
          let t := s + r * lag
          let x := torusProj (y + r • δ)
          let Q := P r
          let M (k : Fin 2) := Q.adjoint.comp ((ρ
            (lag • deriv (fun r' => B r' x) t k + ∑ i, δ i • curvature S (B t) x i k)).comp Q)
          let K (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
            hSkew hYM.1.continuousOn y (r * lag) k (r • δ)
          (r ^ 2) • ((∑ k : Fin 2, ((M k).comp (K k) - (K k).comp (M k))) -
            Q.adjoint.comp ((ρ (∑ i : Fin 2, δ i • deriv (fun r' => B r' x) t i)).comp Q))) e := by
  intro complete ρ P U I
  have hSum := adjoint_apply_covLap_localizedRayTransportField_eq_sum act
    S.bracket.toContinuousBilinearMap hSkew hBracket hYM.1 y hlag e hδ hψ
  have hTrace := sum_fderiv_actualRayCurvatureIntegral_diag_of_isYMFlowOn
    S act hSkew hBracket hYM y hlag δ
  dsimp only at hSum hTrace
  rw [hTrace] at hSum
  dsimp only [complete, ρ, P, U, I]
  exact hSum

/-- The same Cartesian trace as an identity on the operator with a covariant
terminal index, as used in the conjugated heat equation. -/
theorem adjoint_comp_covLap_localizedRayTransportOperator_eq_sum
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (bracket : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    {ψ : (Fin 2 → ℝ) → ℝ} (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : R < Real.pi) (hψR : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ R})
    {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let Q := localizedRayTransportOperator act hSkew hB.continuousOn ψ y lag
    let I := actualRayCurvatureIntegral act bracket hSkew hB.continuousOn y lag
    (Q (torusProj (y + δ))).adjoint.comp
        (covLap (leftOperatorAct act) (B (s + lag)) Q (torusProj (y + δ))) =
      (∑ k : Fin 2, (I k δ).comp (I k δ)) +
        ∑ k : Fin 2, fderiv ℝ (I k) δ (Pi.single k 1) := by
  intro _ Q I
  have hApply (e : E) (z : Torus2) :
      Q z e = localizedRayTransportField act hSkew hB.continuousOn ψ y lag e z := by
    simp only [Q, localizedRayTransportOperator, localizedRayTransportField, smul_apply]
  have hAt : Q (torusProj (y + δ)) = transportAlongRay act hSkew hB.continuousOn y lag δ 1 := by
    apply ContinuousLinearMap.ext
    intro e
    rw [hApply]
    have h := (localizedRayTransportField_eventuallyEq act hSkew hB.continuousOn
      y lag e hδ hψ).self_of_nhds
    simpa only [add_sub_cancel_left] using h
  have htime : s + lag ∈ Icc s T := ⟨le_add_of_nonneg_right hlag.1.le, by linarith [hlag.2]⟩
  have hBs : ContDiff ℝ 1 (B (s + lag) ∘ torusProj) :=
    (hB.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨htime, mem_univ _⟩)).of_le (by simp)
  have hQs : ContDiff ℝ 2 (Q ∘ torusProj) :=
    ((contDiffOn_localizedRayTransportOperator act hSkew hB y hψs hR hψR).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hlag, mem_univ _⟩)).of_le (by simp)
  apply ContinuousLinearMap.ext
  intro e
  have hPart (j : Fin 2) : torusPartial j (fun _ : Torus2 => e) = 0 := by
    funext x
    simp only [torusPartial, deriv_const, Pi.zero_apply]
  have hLap : flatLap (fun _ : Torus2 => e) (torusProj (y + δ)) = 0 := by
    simp only [flatLap, torusPartial, deriv_const, Finset.sum_const_zero]
  have hEval : covLap (leftOperatorAct act) (B (s + lag)) Q (torusProj (y + δ)) e =
      covLap act (B (s + lag))
        (localizedRayTransportField act hSkew hB.continuousOn ψ y lag e) (torusProj (y + δ)) := by
    symm
    have h := covLap_operator_apply act hBs hQs (v := fun _ : Torus2 => e)
      (by simpa only [Function.comp_def] using (contDiff_const :
        ContDiff ℝ 2 (fun _ : Fin 2 → ℝ => e))) (torusProj (y + δ))
    simp only [hPart, Pi.zero_apply, map_zero, Finset.sum_const_zero, smul_zero, add_zero,
      hLap] at h
    simpa only [hApply] using h
  rw [hAt]
  simp only [ContinuousLinearMap.comp_apply, add_apply]
  rw [hEval]
  exact adjoint_apply_covLap_localizedRayTransportField_eq_sum
    act bracket hSkew hBracket hB y hlag e hδ hψ

end YangMillsGlobal
