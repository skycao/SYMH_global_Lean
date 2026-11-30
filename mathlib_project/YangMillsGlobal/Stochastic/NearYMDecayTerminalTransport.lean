/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerCurvatureRotation

import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # Quantitative curvature transport at the terminal wall -/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace YangMillsGlobal

/-- The inverse-ray curvature discrepancy at the full terminal lag is bounded
by the time and covariant spatial derivatives (TeX L5795–5798 and L12717–12721). -/
theorem norm_actualRay_terminal_curvature_sub_le
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hT : 0 < T)
    (y δ : Fin 2 → ℝ) (hδ : ∀ i, |δ i| < Real.pi) {b c : ℝ}
    (hTime : ∀ t ∈ Ioo 0 T, ∀ x, ‖deriv (fun r => curvature S (B r) x 0 1) t‖ ≤ b)
    (hSpace : ∀ t ∈ Ioo 0 T, ∀ x i,
      ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) x‖ ≤ c)
    (v : OneFormVal 𝔤) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P := transportAlongRay (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1.continuousOn y T δ 1
    let X := curvature S (B 0) (torusProj y) 0 1
    ‖P.adjoint (curvAct S S.bracket (B T) (torusProj (y + δ)) v) -
      rotBlock (S.bracket X) (P.adjoint v)‖ ≤
      ‖S.bracket.toContinuousBilinearMap‖ * (T * b + (∑ i : Fin 2, |δ i|) * c) * ‖v‖ := by
  intro _
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  let P (t : ℝ) := transportAlongRay D hSkew hB.1.continuousOn y t δ 1
  let x := torusProj (y + δ)
  let X := curvature S (B 0) (torusProj y) 0 1
  let F (t : ℝ) := curvAct S S.bracket (B t) x v
  let ρ := ‖S.bracket.toContinuousBilinearMap‖
  let f (t : ℝ) := ‖(P t).adjoint (F t) - rotBlock (S.bracket X) ((P t).adjoint v)‖
  let g (t : ℝ) := ρ * (t * b + (∑ i : Fin 2, |δ i|) * c) * ‖v‖
  change f T ≤ g T
  have hCell : centredCellLift y x - y = δ := by
    change centredCellLift y (torusProj (y + δ)) - y = δ
    rw [(eventually_centredCellLift_torusProj hδ).self_of_nhds, add_sub_cancel_left]
  have hInterior (t : ℝ) (ht : t ∈ Ioo 0 T) : f t ≤ g t := by
    have h₀ := norm_localizedMehler_curvature_sub_rotation_le S hB ht y δ hδ
      (ψ := fun _ => 1) (by rfl)
      (fun r hr => hTime r ⟨hr.1, hr.2.trans_lt ht.2⟩)
      (fun r hr => hSpace r ⟨hr.1, hr.2.trans_lt ht.2⟩) v
    have hOp : localizedRayTransportOperator D hSkew hB.1.continuousOn
        (fun _ => 1) y t x = P t := by
      simp only [localizedRayTransportOperator, hCell, one_smul, P]
    have hIso : ‖(P t).adjoint v‖ = ‖v‖ :=
      norm_adjoint_transportAlongRay_apply D hSkew hB.1.continuousOn y δ
        (by simpa only [sub_zero] using Ioo_subset_Icc_self ht) v
    dsimp only at h₀
    rw [hOp, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      hIso] at h₀
    change 2 * f t ≤ 2 * ρ * (t * b + (∑ i : Fin 2, |δ i|) * c) * ‖v‖ at h₀
    calc
      f t ≤ (2 * ρ * (t * b + (∑ i : Fin 2, |δ i|) * c) * ‖v‖) / 2 :=
        (le_div_iff₀ (by norm_num)).2 (by simpa only [mul_comm (f t) 2] using h₀)
      _ = g t := by dsimp only [g]; ring
  have hJoint : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay D hSkew hB.1.continuousOn y p.1 p.2 1)
      (Icc 0 (T - 0) ×ˢ univ) := fun p hp =>
    (differentiableWithinAt_transportAlongRay_lagWalls D hSkew hB.1 y hT
      (p := p) hp.1 (r := 1) ⟨zero_le_one, le_rfl⟩).continuousWithinAt
  have hP : ContinuousOn P (Icc 0 T) := by
    exact hJoint.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨by simpa only [sub_zero, id_eq] using ht, mem_univ δ⟩)
  have hC : ContinuousOn (fun t : ℝ => curvature S (B t) x) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_curvature_on_torus_slab S hT (hB.1.of_le (by simp))).comp
      (continuous_id.prodMk continuous_const)
  let A := Proofs.curvatureHeatAction S.bracket
  have hF : ContinuousOn F (Icc 0 T) :=
    (A.continuous.comp_continuousOn hC).clm_apply continuousOn_const
  have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hP
  have hRot : Continuous (rotBlock (S.bracket X) : OneFormVal 𝔤 → OneFormVal 𝔤) := by
    have he (z : OneFormVal 𝔤) :
        rotBlock (S.bracket X) z = Proofs.curvatureHeatAction S.bracket
          (curvature S (B 0) (torusProj y)) z :=
      (curvAct_eq_rotBlock S S.bracket (B 0) (torusProj y) z).symm
    exact (Proofs.curvatureHeatAction S.bracket (curvature S (B 0) (torusProj y))).continuous.congr
      (fun z => (he z).symm)
  have hf : ContinuousOn f (Icc 0 T) :=
    ((hAdj.clm_apply hF).sub (hRot.comp_continuousOn (hAdj.clm_apply continuousOn_const))).norm
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hNe : NeBot (𝓝[Ioo 0 T] T) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hT.ne]
    exact ⟨hT.le, le_rfl⟩)
  exact le_of_tendsto_of_tendsto ((hf T ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self).tendsto
    (hg.continuousWithinAt (s := Ioo 0 T)).tendsto
    (eventually_mem_nhdsWithin.mono fun t ht => hInterior t ht)

/-- Inverse ray transport changes the localized quadratic curvature trace
by the curvature discrepancy times the squared norm of its column operator. -/
theorem abs_terminalCurvatureTrace_sub_inverseRay_le
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hT : 0 < T)
    (y δ : Fin 2 → ℝ) (hδ : ∀ i, |δ i| < Real.pi) {b c : ℝ}
    (hTime : ∀ t ∈ Ioo 0 T, ∀ x, ‖deriv (fun r => curvature S (B r) x 0 1) t‖ ≤ b)
    (hSpace : ∀ t ∈ Ioo 0 T, ∀ x i,
      ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) x‖ ≤ c)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤))
    (Q : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let P := transportAlongRay (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1.continuousOn y T δ 1
    let A := P.adjoint.comp Q
    let F := curvAct S S.bracket (B T) (torusProj (y + δ))
    let X := curvature S (B 0) (torusProj y) 0 1
    |(∑ j, inner ℝ (Q (e j)) (F (Q (e j)))) -
      (∑ j, inner ℝ (A (e j)) (rotBlock (S.bracket X) (A (e j))))| ≤
      (Fintype.card ι : ℝ) *
        (‖S.bracket.toContinuousBilinearMap‖ * (T * b + (∑ i : Fin 2, |δ i|) * c) * ‖Q‖ ^ 2) := by
  intro _ P A F X
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  have hLag : T ∈ Icc (0 : ℝ) (T - 0) := by simp [hT.le]
  have hInv : P.comp P.adjoint = ContinuousLinearMap.id ℝ (OneFormVal 𝔤) :=
    (transportAlongRay_adjoint_inverse D hSkew hB.1.continuousOn y δ hLag
      (r := 1) ⟨zero_le_one, le_rfl⟩).2
  have hIso (v : OneFormVal 𝔤) : ‖P.adjoint v‖ = ‖v‖ :=
    norm_adjoint_transportAlongRay_apply D hSkew hB.1.continuousOn y δ hLag v
  have hInner (v w : OneFormVal 𝔤) : inner ℝ (P.adjoint v) (P.adjoint w) = inner ℝ v w := by
    rw [P.adjoint_inner_right]
    change inner ℝ ((P.comp P.adjoint) v) w = _
    rw [hInv, ContinuousLinearMap.id_apply]
  let C := ‖S.bracket.toContinuousBilinearMap‖ * (T * b + (∑ i : Fin 2, |δ i|) * c)
  have hHalf : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hb : 0 ≤ b := (norm_nonneg _).trans (hTime _ hHalf (torusProj y))
  have hc : 0 ≤ c := (norm_nonneg _).trans (hSpace _ hHalf (torusProj y) 0)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hEach (j : ι) :
      ‖inner ℝ (Q (e j)) (F (Q (e j))) -
        inner ℝ (A (e j)) (rotBlock (S.bracket X) (A (e j)))‖ ≤ C * ‖Q‖ ^ 2 := by
    let w := Q (e j)
    have hBound : ‖P.adjoint (F w) - rotBlock (S.bracket X) (P.adjoint w)‖ ≤ C * ‖w‖ :=
      norm_actualRay_terminal_curvature_sub_le S hB hT y δ hδ hTime hSpace w
    have hQw : ‖w‖ ≤ ‖Q‖ := by
      simpa only [w, e.orthonormal.norm_eq_one, mul_one] using Q.le_opNorm (e j)
    change ‖inner ℝ w (F w) - inner ℝ (P.adjoint w) (rotBlock (S.bracket X) (P.adjoint w))‖ ≤ _
    rw [← hInner w (F w), ← inner_sub_right]
    calc
      _ ≤ ‖P.adjoint w‖ * ‖P.adjoint (F w) - rotBlock (S.bracket X) (P.adjoint w)‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (C * ‖w‖) := by
        rw [hIso]
        exact mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
      _ = C * ‖w‖ ^ 2 := by ring
      _ ≤ C * ‖Q‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQw 2) hC
  rw [← Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hEach j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end YangMillsGlobal
