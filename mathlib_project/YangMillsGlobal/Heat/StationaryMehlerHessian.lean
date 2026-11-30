/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ActualRayCurvatureTrace
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.StationaryMehlerTransportCoefficients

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

omit [FiniteDimensional ℝ E] in
private theorem norm_comp_square_sub_le {F G : E →L[ℝ] E} {D M : ℝ}
    (hDiff : ‖F - G‖ ≤ D) (hModel : ‖G‖ ≤ M) :
    ‖F.comp F - G.comp G‖ ≤ D * (2 * M + D) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hDiff
  have hM : 0 ≤ M := (norm_nonneg _).trans hModel
  have hF : ‖F‖ ≤ D + M := by
    rw [← sub_add_cancel F G]
    exact (norm_add_le (F - G) G).trans (add_le_add hDiff hModel)
  have hExpand : F.comp F - G.comp G = (F - G).comp F + G.comp (F - G) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [hExpand]
  calc
    _ ≤ ‖(F - G).comp F‖ + ‖G.comp (F - G)‖ := norm_add_le _ _
    _ ≤ ‖F - G‖ * ‖F‖ + ‖G‖ * ‖F - G‖ :=
      add_le_add ((F - G).opNorm_comp_le F) (G.opNorm_comp_le (F - G))
    _ ≤ D * (D + M) + M * D :=
      add_le_add (mul_le_mul hDiff hF (norm_nonneg _) hD)
        (mul_le_mul hModel hDiff (norm_nonneg _) hM)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private theorem norm_stationaryCurvatureContraction_le
    (S : YMHSetting n 𝔤 V) (ρ : 𝔤 →L[ℝ] E →L[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) (δ : Fin 2 → ℝ) (k : Fin 2) :
    ‖ρ (∑ i : Fin 2, δ i • curvature S B x i k)‖ ≤
      (∑ i : Fin 2, |δ i|) * ‖ρ (curvature S B x 0 1)‖ := by
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  fin_cases i <;> fin_cases k <;>
    simp [curvature_self, curvature_swap S B x 0 1]

omit [FiniteDimensional ℝ E] in
private theorem sum_stationaryHalfCurvature_comp
    (S : YMHSetting n 𝔤 V) (ρ : 𝔤 →L[ℝ] E →L[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) (x : Torus2) (δ : Fin 2 → ℝ) :
    let X := ρ (curvature S B x 0 1)
    let I₀ (k : Fin 2) := (1 / 2 : ℝ) • ρ (∑ i : Fin 2, δ i • curvature S B x i k)
    (∑ k : Fin 2, (I₀ k).comp (I₀ k)) =
      ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X.comp X := by
  intro X I₀
  have h0 : I₀ 0 = ((-δ 1) / 2) • X := by
    simp only [I₀, Fin.sum_univ_two, curvature_self, curvature_swap S B x 0 1,
      smul_zero, zero_add, smul_neg, ← neg_smul, map_smul, smul_smul]
    congr 1
    ring
  have h1 : I₀ 1 = (δ 0 / 2) • X := by
    simp only [I₀, Fin.sum_univ_two, curvature_self, smul_zero, add_zero, map_smul, smul_smul]
    congr 1
    ring
  rw [Fin.sum_univ_two, h0, h1]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- Internal component-majorant estimate for the stationary-square term of
the Cartesian transport Hessian (TeX L5885–5903). The model is the squared
base curvature multiplied by the Euclidean displacement squared over four. -/
theorem norm_sum_actualRayCurvatureIntegral_comp_sub_stationarySquare_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s))
    (δ : Fin 2 → ℝ) {a b c : ℝ}
    (hBt : ∀ t ∈ Ioc s (s + lag), ∀ x k, ‖deriv (fun u => B u x) t k‖ ≤ a)
    (hFt : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun u => curvature S (B u) x 0 1) t‖ ≤ b)
    (hFx : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let ρ := act.toContinuousBilinearMap
    let d := ∑ i : Fin 2, |δ i|
    let X := ρ (curvature S (B s) (torusProj y) 0 1)
    let I (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
      hSkew hB.continuousOn y lag k δ
    let D := ‖ρ‖ * (lag * a / 2 + (lag * d * b + d ^ 2 * c) / 3)
    ‖(∑ k : Fin 2, (I k).comp (I k)) -
        ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X.comp X‖ ≤
      2 * D * (d * ‖X‖ + D) := by
  intro ρ d X I D
  let I₀ (k : Fin 2) :=
    (1 / 2 : ℝ) • ρ (∑ i : Fin 2, δ i • curvature S (B s) (torusProj y) i k)
  have hModel : (∑ k : Fin 2, (I₀ k).comp (I₀ k)) =
      ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X.comp X :=
    sum_stationaryHalfCurvature_comp S ρ (B s) (torusProj y) δ
  have hDiffuse (k : Fin 2) : ‖I k - I₀ k‖ ≤ D :=
    norm_actualRayCurvatureIntegral_sub_halfCurvature_le S act hSkew hBracket hB y hlag δ k
      (fun t ht x => hBt t ht x k) hFt hFx
  have hI₀ (k : Fin 2) : ‖I₀ k‖ ≤ d * ‖X‖ / 2 := by
    dsimp only [I₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    calc
      _ ≤ (1 / 2 : ℝ) * (d * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_stationaryCurvatureContraction_le S ρ
          (B s) (torusProj y) δ k) (by norm_num)
      _ = _ := by ring
  rw [← hModel, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin 2, ‖(I k).comp (I k) - (I₀ k).comp (I₀ k)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, D * (2 * (d * ‖X‖ / 2) + D) :=
      Finset.sum_le_sum fun k _ => norm_comp_square_sub_le (hDiffuse k) (hI₀ k)
    _ = _ := by rw [Fin.sum_univ_two]; ring

omit [FiniteDimensional ℝ E] in
private theorem norm_comp_commutator_le (F G : E →L[ℝ] E) :
    ‖F.comp G - G.comp F‖ ≤ 2 * ‖F‖ * ‖G‖ := by
  calc
    _ ≤ ‖F.comp G‖ + ‖G.comp F‖ := norm_sub_le _ _
    _ ≤ ‖F‖ * ‖G‖ + ‖G‖ * ‖F‖ := add_le_add (F.opNorm_comp_le G) (G.opNorm_comp_le F)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
private theorem norm_comp_commutator_subtract_stationaryModel_le
    {F H G : E →L[ℝ] E} {A D m r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hF : ‖F - G‖ ≤ A) (hH : ‖H - (r / 2) • G‖ ≤ D) (hG : ‖G‖ ≤ m) :
    ‖F.comp H - H.comp F‖ ≤ 2 * A * (D + m / 2) + 2 * m * D := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hF
  have hm : 0 ≤ m := (norm_nonneg _).trans hG
  have hr0 : 0 ≤ r / 2 := div_nonneg hr.1 (by norm_num)
  have hr1 : r / 2 ≤ 1 / 2 := div_le_div_of_nonneg_right hr.2 (by norm_num)
  have hModel : ‖(r / 2) • G‖ ≤ m / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (mul_le_mul hr1 hG (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hHnorm : ‖H‖ ≤ D + m / 2 := by
    rw [← sub_add_cancel H ((r / 2) • G)]
    exact (norm_add_le _ _).trans (add_le_add hH hModel)
  have hExpand : F.comp H - H.comp F =
      ((F - G).comp H - H.comp (F - G)) +
        (G.comp (H - (r / 2) • G) - (H - (r / 2) • G).comp G) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    abel
  rw [hExpand]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_comp_commutator_le (F - G) H).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hF (by norm_num)) hHnorm
        (norm_nonneg _) (mul_nonneg (by norm_num) hA))
  · exact (norm_comp_commutator_le G (H - (r / 2) • G)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) hH
        (norm_nonneg _) (mul_nonneg (by norm_num) hm))

/-- Internal component-majorant estimate for the actual conjugated transport
Laplacian minus the stationary-square coefficient (TeX L5806, L5885–5929).
The derivative trace is estimated on the actual Yang–Mills ray. -/
theorem norm_adjoint_apply_covLap_localizedRayTransportField_sub_stationarySquare_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a b c : ℝ}
    (hBt : ∀ t ∈ Ioc s (s + lag), ∀ x k, ‖deriv (fun u => B u x) t k‖ ≤ a)
    (hFt : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun u => curvature S (B u) x 0 1) t‖ ≤ b)
    (hFx : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let ρ := act.toContinuousBilinearMap
    let d := ∑ i : Fin 2, |δ i|
    let X := ρ (curvature S (B s) (torusProj y) 0 1)
    let Z := lag * d * b + d ^ 2 * c
    let A := ‖ρ‖ * (lag * a + Z)
    let D := ‖ρ‖ * (lag * a / 2 + Z / 3)
    let m := d * ‖X‖
    let P := transportAlongRay act hSkew hYM.1.continuousOn y lag δ
    let U := localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e
    ‖(P 1).adjoint (covLap act (B (s + lag)) U (torusProj (y + δ))) -
        ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X (X e)‖ ≤
      (2 * D * (m + D) + (4 * A * (D + m / 2) + 4 * m * D + ‖ρ‖ * d * a) / 3) * ‖e‖ := by
  intro complete ρ d X Z A D m P U
  let I (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
    hSkew hYM.1.continuousOn y lag k δ
  let F₀ (i k : Fin 2) := curvature S (B s) (torusProj y) i k
  let G (k : Fin 2) := ρ (∑ i : Fin 2, δ i • F₀ i k)
  let Mt (r : ℝ) (k : Fin 2) :=
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    (P r).adjoint.comp ((ρ (lag • deriv (fun u => B u x) t k +
      ∑ i, δ i • curvature S (B t) x i k)).comp (P r))
  let K (r : ℝ) (k : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
    hSkew hYM.1.continuousOn y (r * lag) k (r • δ)
  let L (r : ℝ) :=
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    (P r).adjoint.comp ((ρ (∑ i : Fin 2, δ i • deriv (fun u => B u x) t i)).comp (P r))
  let H (r : ℝ) := (∑ k : Fin 2, ((Mt r k).comp (K r k) - (K r k).comp (Mt r k))) - L r
  let tr := ∫ r in (0 : ℝ)..1, (r ^ 2) • H r
  let C := 4 * A * (D + m / 2) + 4 * m * D + ‖ρ‖ * d * a
  have hLast : s + lag ∈ Ioc s (s + lag) := ⟨lt_add_of_pos_right _ hlag.1, le_rfl⟩
  have ha : 0 ≤ a := (norm_nonneg _).trans (hBt _ hLast (torusProj y) 0)
  have hb : 0 ≤ b := (norm_nonneg _).trans (hFt _ hLast (torusProj y))
  have hc : 0 ≤ c := (norm_nonneg _).trans (hFx _ hLast (torusProj y) 0)
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg (δ i)
  have hZ : 0 ≤ Z := add_nonneg (mul_nonneg (mul_nonneg hlag.1.le hd) hb)
    (mul_nonneg (sq_nonneg d) hc)
  have hG (k : Fin 2) : ‖G k‖ ≤ m :=
    norm_stationaryCurvatureContraction_le S ρ (B s) (torusProj y) δ k
  have hMt (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (k : Fin 2) : ‖Mt r k - G k‖ ≤ A := by
    refine (norm_actualRayConjCoefficient_sub_curvature_le S act hSkew hBracket
      hYM.1 y hlag δ k hr (fun t ht x => hBt t ht x k) hFt hFx).trans ?_
    change ‖ρ‖ * (lag * a + r * Z) ≤ ‖ρ‖ * (lag * a + Z)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_of_le_one_left hZ hr.2))
      (norm_nonneg ρ)
  have hK (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (k : Fin 2) : ‖K r k - (r / 2) • G k‖ ≤ D := by
    have hrLag := mul_le_of_le_one_left hlag.1.le hr.2
    have hLag : r * lag ∈ Ioo 0 (T - s) := ⟨mul_pos hr.1 hlag.1, hrLag.trans_lt hlag.2⟩
    have hSub : Ioc s (s + r * lag) ⊆ Ioc s (s + lag) :=
      Ioc_subset_Ioc_right (add_le_add_right hrLag s)
    have h := norm_actualRayCurvatureIntegral_sub_halfCurvature_le S act hSkew hBracket hYM.1
      y hLag (r • δ) k (fun t ht x => hBt t (hSub ht) x k)
      (fun t ht => hFt t (hSub ht)) (fun t ht => hFx t (hSub ht))
    dsimp only at h
    have hScale : (∑ i : Fin 2, (r • δ) i • F₀ i k) = r • ∑ i : Fin 2, δ i • F₀ i k := by
      simp only [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]
    have hModelScale :
        (1 / 2 : ℝ) • ρ (∑ i : Fin 2, (r • δ) i • F₀ i k) = (r / 2) • G k := by
      rw [hScale, map_smul, smul_smul]
      congr 1
      ring
    have hDist : (∑ i : Fin 2, |(r • δ) i|) = r * d := by
      simp only [d, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr.1.le, Finset.mul_sum]
    change ‖K r k - (1 / 2 : ℝ) • ρ (∑ i : Fin 2, (r • δ) i • F₀ i k)‖ ≤
      ‖ρ‖ * ((r * lag) * a / 2 +
        (r * lag * (∑ i : Fin 2, |(r • δ) i|) * b + (∑ i : Fin 2, |(r • δ) i|) ^ 2 * c) / 3) at h
    rw [hModelScale, hDist] at h
    refine h.trans ?_
    have hQuadratic : r * lag * (r * d) * b + (r * d) ^ 2 * c = r ^ 2 * Z := by
      dsimp only [Z]
      ring
    rw [hQuadratic, mul_assoc r lag a]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (mul_nonneg hlag.1.le ha) hr.2) (by norm_num))
        (div_le_div_of_nonneg_right
          (mul_le_of_le_one_left hZ (pow_le_one₀ hr.1.le hr.2)) (by norm_num)))
      (norm_nonneg ρ)
  have hL (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : ‖L r‖ ≤ ‖ρ‖ * d * a := by
    let t := s + r * lag
    let x := torusProj (y + r • δ)
    let W := ∑ i : Fin 2, δ i • deriv (fun u => B u x) t i
    have ht : t ∈ Ioc s (s + lag) := ⟨lt_add_of_pos_right _ (mul_pos hr.1 hlag.1),
      add_le_add_right (mul_le_of_le_one_left hlag.1.le hr.2) _⟩
    have hW : ‖W‖ ≤ d * a := by
      dsimp only [W, d]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBt t ht x i) (abs_nonneg _)
    have hP : ‖P r‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul, norm_transportAlongRay_apply act hSkew hYM.1.continuousOn y δ
          (Ioo_subset_Icc_self hlag) (Ioc_subset_Icc_self hr) v]
    have hAdj : ‖(P r).adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact hP
    change ‖(P r).adjoint.comp ((ρ W).comp (P r))‖ ≤ _
    calc
      _ ≤ ‖(P r).adjoint‖ * (‖ρ W‖ * ‖P r‖) :=
        ((P r).adjoint.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left ((ρ W).opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 1 * (‖ρ W‖ * 1) :=
        mul_le_mul hAdj (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
          (by positivity) zero_le_one
      _ = ‖ρ W‖ := by rw [mul_one, one_mul]
      _ ≤ ‖ρ‖ * (d * a) :=
        (ρ.le_opNorm W).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg ρ))
      _ = _ := by ring
  have hTraceBound : ‖tr‖ ≤ C / 3 := by
    have hInt : IntervalIntegrable (fun r : ℝ => C * r ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
    calc
      _ ≤ ∫ r in (0 : ℝ)..1, C * r ^ 2 := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall ?_)
          hInt
        intro r hr
        have hComm (k : Fin 2) :
            ‖(Mt r k).comp (K r k) - (K r k).comp (Mt r k)‖ ≤
              2 * A * (D + m / 2) + 2 * m * D :=
          norm_comp_commutator_subtract_stationaryModel_le (Ioc_subset_Icc_self hr)
            (hMt r hr k) (hK r hr k) (hG k)
        have hSum : ‖∑ k : Fin 2, ((Mt r k).comp (K r k) - (K r k).comp (Mt r k))‖ ≤
            4 * A * (D + m / 2) + 4 * m * D := by
          rw [Fin.sum_univ_two]
          exact ((norm_add_le _ _).trans (add_le_add (hComm 0) (hComm 1))).trans_eq (by ring)
        have hH : ‖H r‖ ≤ C := (norm_sub_le _ _).trans (add_le_add hSum (hL r hr))
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), mul_comm C]
        exact mul_le_mul_of_nonneg_left hH (sq_nonneg r)
      _ = _ := by
        have hSq : (∫ r in (0 : ℝ)..1, r ^ (2 : ℕ)) = 1 / 3 := by
          rw [integral_pow]
          norm_num
        rw [intervalIntegral.integral_const_mul, hSq]
        ring
  let A₀ := (∑ k : Fin 2, (I k).comp (I k)) - ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X.comp X
  have hSquare : ‖A₀‖ ≤ 2 * D * (m + D) :=
    norm_sum_actualRayCurvatureIntegral_comp_sub_stationarySquare_le S act hSkew hBracket hYM.1
      y hlag δ hBt hFt hFx
  have hExact := adjoint_apply_covLap_localizedRayTransportField_eq_sum_integrals_of_isYMFlowOn
    S act hSkew hBracket hYM y hlag e hδ hψ
  change (P 1).adjoint (covLap act (B (s + lag)) U (torusProj (y + δ))) =
    (∑ k : Fin 2, (I k).comp (I k)) e + tr e at hExact
  rw [hExact]
  have hDifference : (∑ k : Fin 2, (I k).comp (I k)) e + tr e -
      ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X (X e) = A₀ e + tr e := by
    simp only [A₀, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [hDifference]
  calc
    _ ≤ ‖A₀ e‖ + ‖tr e‖ := norm_add_le _ _
    _ ≤ ‖A₀‖ * ‖e‖ + ‖tr‖ * ‖e‖ := add_le_add (A₀.le_opNorm e) (tr.le_opNorm e)
    _ ≤ (2 * D * (m + D)) * ‖e‖ + (C / 3) * ‖e‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hSquare (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hTraceBound (norm_nonneg _))
    _ = _ := by rw [add_mul]

end YangMillsGlobal
