/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ParametrixDuhamelGradient
public import YangMillsGlobal.Heat.ActualRayCurvatureNorm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.ActualParametrixCutoff
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.Monotonicity
import YangMillsGlobal.Heat.ParametrixGaussianConvolution
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
import YangMillsGlobal.YMFlow.FlatHeat.TorusTranslation
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Leading spatial gradient of the scalar covariant parametrix -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial differentiability of the localized transport slice at any lag in the
closed slab, terminal wall `lag = T - s` included. -/
private theorem differentiableAt_localizedRayTransportField_torusProj_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (hsT : s < T)
    {lag : ℝ} (hlag : lag ∈ Icc 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} {δ : Fin 2 → ℝ}
    (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1) :
    DifferentiableAt ℝ (fun x : Fin 2 → ℝ =>
      localizedRayTransportField act hSkew hB.continuousOn ψ y lag e (torusProj x)) (y + δ) := by
  set S : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 (T - s) ×ˢ univ
  have hd := differentiableWithinAt_transportAlongRay_lagWalls act hSkew hB y hsT
    (p := (lag, δ)) (r := 1) hlag ⟨zero_le_one, le_rfl⟩
  have hF : HasFDerivWithinAt
      (fun q : ℝ × (Fin 2 → ℝ) => transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1 e)
      ((ContinuousLinearMap.apply ℝ E e).comp (fderivWithin ℝ (fun q : ℝ × (Fin 2 → ℝ) =>
        transportAlongRay act hSkew hB.continuousOn y q.1 q.2 1) S (lag, δ))) S (lag, δ) :=
    (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hg : HasFDerivAt (fun w : Fin 2 → ℝ => ((lag, w) : ℝ × (Fin 2 → ℝ))) L δ :=
    (hasFDerivAt_const lag δ).prodMk (hasFDerivAt_id δ)
  have hSlice := hF.comp_hasFDerivAt δ hg (Filter.Eventually.of_forall fun w =>
    (show ((lag, w) : ℝ × (Fin 2 → ℝ)) ∈ S from ⟨hlag, mem_univ _⟩))
  have hShift : DifferentiableAt ℝ (fun w : Fin 2 → ℝ =>
      transportAlongRay act hSkew hB.continuousOn y lag w 1 e) (y + δ - y) := by
    rw [add_sub_cancel_left]; exact hSlice.differentiableAt
  have hdiff := hShift.comp (y + δ) ((hasFDerivAt_id (y + δ)).sub_const y).differentiableAt
  change DifferentiableAt ℝ (fun w : Fin 2 → ℝ =>
    transportAlongRay act hSkew hB.continuousOn y lag (w - y) 1 e) (y + δ) at hdiff
  exact hdiff.congr_of_eventuallyEq
    (localizedRayTransportField_eventuallyEq act hSkew hB.continuousOn y lag e hδ hψ)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Pointwise covariant scalar product rule on the torus (only differentiability at one lift). -/
private theorem covD_smul_of_differentiableAt (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {f : Torus2 → ℝ} {u : Torus2 → E} {ξ : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ torusProj) ξ) (hu : DifferentiableAt ℝ (u ∘ torusProj) ξ)
    (j : Fin 2) :
    covD act A j (fun z => f z • u z) (torusProj ξ) =
      torusPartial j f (torusProj ξ) • u (torusProj ξ) +
        f (torusProj ξ) • covD act A j u (torusProj ξ) := by
  have hDeriv := hf.hasFDerivAt.smul hu.hasFDerivAt
  change HasFDerivAt ((fun z => f z • u z) ∘ torusProj) _ ξ at hDeriv
  rw [covD, covD, torusPartial_torusProj hDeriv.differentiableAt, hDeriv.fderiv,
    torusPartial_torusProj hf, torusPartial_torusProj hu]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, map_smul, smul_add]
  abel

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
private theorem covD_sub_of_differentiableAt (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    {u v : Torus2 → E} {ξ : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ (u ∘ torusProj) ξ) (hv : DifferentiableAt ℝ (v ∘ torusProj) ξ)
    (j : Fin 2) :
    covD act A j (fun z => u z - v z) (torusProj ξ) =
      covD act A j u (torusProj ξ) - covD act A j v (torusProj ξ) := by
  have hDeriv := hu.hasFDerivAt.sub hv.hasFDerivAt
  change HasFDerivAt ((fun z => u z - v z) ∘ torusProj) _ ξ at hDeriv
  rw [covD, covD, covD, torusPartial_torusProj hDeriv.differentiableAt, hDeriv.fderiv,
    torusPartial_torusProj hu, torusPartial_torusProj hv]
  simp only [sub_apply, map_sub]
  abel

private theorem torusPartial_mul_of_differentiableAt {f g : Torus2 → ℝ} {ξ : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ torusProj) ξ) (hg : DifferentiableAt ℝ (g ∘ torusProj) ξ)
    (j : Fin 2) :
    torusPartial j (fun z => f z * g z) (torusProj ξ) =
      torusPartial j f (torusProj ξ) * g (torusProj ξ) +
        f (torusProj ξ) * torusPartial j g (torusProj ξ) := by
  have hDeriv := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt ((fun z => f z * g z) ∘ torusProj) _ ξ at hDeriv
  rw [torusPartial_torusProj hDeriv.differentiableAt, hDeriv.fderiv,
    torusPartial_torusProj hf, torusPartial_torusProj hg]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- Off the cutoff support the actual torus cutoff vanishes near the point, seams included. -/
private theorem centredCellLiftCutoff_eventuallyEq_zero (y : Fin 2 → ℝ) {χ : (Fin 2 → ℝ) → ℝ}
    (hSupp : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) {x : Torus2}
    (hx : centredCellLift y x - y ∉ tsupport χ) :
    (fun z : Torus2 => χ (centredCellLift y z - y)) =ᶠ[𝓝 x] fun _ => 0 := by
  have hdist : Continuous fun z : Torus2 => ‖z - torusProj y‖ :=
    (continuous_id.sub continuous_const).norm
  by_cases hfar : 1 / 10 < ‖x - torusProj y‖
  · filter_upwards [(hdist.tendsto x).eventually (lt_mem_nhds hfar)] with z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := mem_closedBall_zero_iff.mp (hSupp hmem)
    rw [norm_centredCellLift_sub] at hle
    exact (not_lt_of_ge hle) hz
  · set δ := centredCellLift y x - y
    have hClose : ‖δ‖ ≤ 1 / 10 := (norm_centredCellLift_sub y x).trans_le (not_lt.mp hfar)
    have hCell (i : Fin 2) : |δ i| < Real.pi := calc
      _ = ‖δ i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖δ‖ := norm_le_pi_norm δ i
      _ ≤ 1 / 10 := hClose
      _ < Real.pi := by linarith [Real.pi_gt_three]
    have hProj : torusProj (y + δ) = x := by
      dsimp only [δ]; rw [add_sub_cancel, torusProj_centredCellLift]
    have hz := notMem_tsupport_iff_eventuallyEq.1 hx
    have hsub : Tendsto (fun z : Fin 2 → ℝ => z - y) (𝓝 (y + δ)) (𝓝 δ) := by
      simpa only [add_sub_cancel_left] using (continuous_sub_right y).tendsto (y + δ)
    have hmap : Filter.map torusProj (𝓝 (y + δ)) = 𝓝 x := by
      rw [← hProj]
      exact torusProj_isOpenQuotientMap.isOpenMap.map_nhds_eq
        torusProj_isOpenQuotientMap.continuous.continuousAt
    rw [← hmap]
    apply Filter.eventually_map.2
    filter_upwards [eventually_centredCellLift_torusProj hCell, hsub.eventually hz] with z hz' hz₀
    simpa only [hz', Pi.zero_apply] using hz₀

/-- Leibniz identity for the actual localized parametrix at every point and every
`s < t ≤ T`, the terminal time included. -/
private theorem covD_localizedRayParametrix_eq_lagWalls
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (hst : s < t) (ht : t ≤ T) (y : Fin 2 → ℝ) (e : E)
    {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2) :
    let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
    let H : Torus2 → ℝ := fun z => torusHeatKernel (t - s) (z - torusProj y)
    let K : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
    let V := localizedRayTransportField act hSkew hB.continuousOn ψ y (t - s) e
    DifferentiableAt ℝ (fun ξ => U t (torusProj ξ)) (centredCellLift y x) ∧
    covD act (B t) j (U t) x =
      (torusPartial j H x * K x + H x * torusPartial j K x) • V x +
        (H x * K x) • covD act (B t) j V x := by
  intro U H K V
  have hτ : 0 < t - s := sub_pos.2 hst
  have hsT : s < T := hst.trans_le ht
  have hlag : t - s ∈ Icc 0 (T - s) := ⟨hτ.le, by linarith⟩
  set ξ := centredCellLift y x
  have hx : torusProj ξ = x := torusProj_centredCellLift y x
  have hProj (z : Fin 2 → ℝ) : torusProj (z - y) = torusProj z - torusProj y := by
    funext i; simp [torusProj]
  have hH : ContDiff ℝ (⊤ : ℕ∞) (H ∘ torusProj) := by
    have hShift : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ => (t - s, z - y)) :=
      contDiff_const.prodMk (contDiff_id.sub contDiff_const)
    have h := contDiffOn_torusHeatKernel_lift.comp hShift.contDiffOn
      (s := univ) (fun _ _ => ⟨hτ, mem_univ _⟩)
    convert contDiffOn_univ.mp h using 1
    funext z
    simp only [Function.comp_apply, H, hProj]
  have hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj) :=
    contDiff_centredCellLiftCutoff_torusProj y hχs hχ
  have hHK : ContDiff ℝ (⊤ : ℕ∞) ((fun z => H z * K z) ∘ torusProj) := hH.mul hK
  have hU : U t = fun z => (H z * K z) • V z := rfl
  by_cases hδ : ξ - y ∈ tsupport χ
  · have hCell : ∀ i, |(ξ - y) i| < Real.pi := fun i => by
      have h1 : ‖ξ - y‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp (hχ hδ)
      calc |(ξ - y) i| = ‖(ξ - y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ξ - y‖ := norm_le_pi_norm _ i
        _ ≤ 1 / 10 := h1
        _ < Real.pi := by linarith [Real.pi_gt_three]
    have hV : DifferentiableAt ℝ (V ∘ torusProj) ξ := by
      have h := differentiableAt_localizedRayTransportField_torusProj_lagWalls act hSkew hB y
        hsT hlag e hCell (hψχ.filter_mono (nhds_le_nhdsSet hδ))
      rwa [add_sub_cancel] at h
    refine ⟨by rw [hU]; exact (hHK.differentiable (by simp) ξ).smul hV, ?_⟩
    rw [hU, ← hx, covD_smul_of_differentiableAt act (B t) (hHK.differentiable (by simp) ξ) hV j,
      torusPartial_mul_of_differentiableAt (hH.differentiable (by simp) ξ)
        (hK.differentiable (by simp) ξ) j]
  · have hK0 : K =ᶠ[𝓝 x] fun _ => 0 := centredCellLiftCutoff_eventuallyEq_zero y hχ hδ
    have hU0 : U t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hK0] with z hz
      rw [hU]; simp only [hz, mul_zero, zero_smul]
    have hU0ξ : U t =ᶠ[𝓝 (torusProj ξ)] fun _ => 0 := by rw [hx]; exact hU0
    refine ⟨(differentiableAt_const (0 : E)).congr_of_eventuallyEq
      ((torusProj_isOpenQuotientMap.continuous.tendsto ξ).eventually hU0ξ), ?_⟩
    have hdK0 : torusPartial j K x = 0 := by
      rw [torusPartial_congr_of_eventuallyEq hK0 j]; simp [torusPartial]
    have hcov : covD act (B t) j (U t) x = 0 := by
      rw [covD, torusPartial_congr_of_eventuallyEq hU0 j, hU0.self_of_nhds, map_zero, add_zero]
      simp [torusPartial]
    rw [hcov, hK0.self_of_nhds, hdK0]; simp

variable {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The cutoff and the terminal covariant derivative of the transport account
for the difference between the localized scalar gradient and its leading term. -/
private theorem exists_norm_covD_localizedRayParametrix_sub_leading_le_of_isYMFlowOn
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ}
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
      let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
      let hB := hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)
      let U := localizedRayParametrix act hSkew hB ψ χ y e
      let τ := t - s
      let H : Torus2 → ℝ := fun z => torusHeatKernel τ (z - torusProj y)
      let K : Torus2 → ℝ := fun z => χ (centredCellLift y z - y)
      let Vf := localizedRayTransportField act hSkew hB ψ y τ e
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      ‖covD act (B t) j (U t) x - (torusPartial j H x * K x) • Vf x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          ((A + F + τ ^ 10) / τ) := by
  obtain ⟨Ccut, hCcut, hCut⟩ := exists_abs_parametrix_cutoffDerivative_coefficients_le 9 hc
  obtain ⟨D, hD, hDer⟩ := exists_centredCellLiftCutoff_derivatives_le hχs hχ
  obtain ⟨Cweight, hCweight, hWeight⟩ := exists_torusHeatKernel_mul_displacement_weight_le
  obtain ⟨Cgauss, hCgauss, hGauss⟩ := exists_torusHeatKernel_eight_mul_le_gaussian
  let C := Ccut * D + 2 * Cweight * Cgauss
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM y e ψ hψχ j x hsub hB U τ H K Vf A F
  have hτ : 0 < τ := sub_pos.2 hst
  have hRoot : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hLagT : τ ∈ Ioc 0 (T - s) := ⟨hτ, sub_le_sub_right ht s⟩
  have hYMs : IsYMFlowOn S (Icc s T) B :=
    ⟨hYM.1.mono (prod_mono hsub Subset.rfl), fun r hr => hYM.2 r (interior_mono hsub hr)⟩
  have hB₂ : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hYMs.1.mono (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)).of_le (by simp)
  obtain ⟨ha, haBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => covDivCurvature S (B r) z)
    (Proofs.continuous_backward_divergence S hst hB₂)
  obtain ⟨hf, hfBound⟩ := Proofs.continuousOn_sup_norm_and_bound
    (f := fun r z => curvature S (B r) z 0 1)
    (continuous_torusLift_slab (f := fun r z => curvature S (B r) z 0 1)
      (Proofs.backward_curvature_contDiff_one S hst hB₂ 0 1).continuousOn)
  let a (r : ℝ) := ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
  let f (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  have ha₀ (r : ℝ) : 0 ≤ a r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hf₀ (r : ℝ) : 0 ≤ f r := Real.iSup_nonneg fun _ => norm_nonneg _
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le ha₀
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hTime (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) :
      ‖deriv (fun u => B u z) r j‖ ≤ a r := by
    have hr' : r ∈ interior (Icc s T) := by
      rw [interior_Icc]
      exact ⟨hr.1, hr.2.trans_le ht⟩
    rw [(hYMs.2 r hr' z).deriv]
    exact (PiLp.norm_apply_le (-covDivCurvature S (B r) z) j).trans
      (by simpa only [norm_neg] using haBound r (Ioo_subset_Icc_self hr) z)
  have hCurv (r : ℝ) (hr : r ∈ Ioo s t) (z : Torus2) (i : Fin 2) :
      ‖curvature S (B r) z i j‖ ≤ f r := by
    fin_cases i <;> fin_cases j
    · rw [curvature_self, norm_zero]; exact hf₀ r
    · exact hfBound r (Ioo_subset_Icc_self hr) z
    · change ‖curvature S (B r) z 1 0‖ ≤ f r
      rw [curvature_swap S (B r) z 0 1, norm_neg]
      exact hfBound r (Ioo_subset_Icc_self hr) z
    · rw [curvature_self, norm_zero]; exact hf₀ r
  let δ := centredCellLift y x - y
  let d := ‖x - torusProj y‖
  let g := Real.exp (-d ^ 2 / (64 * τ))
  let q := 1 + d / Real.sqrt τ
  let κ := ‖act.toContinuousBilinearMap‖
  have hg : 0 < g := Real.exp_pos _
  have hd : 0 ≤ d := norm_nonneg _
  have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hd hRoot.le)
  have hκ : 0 ≤ κ := norm_nonneg _
  have hHeat : 0 ≤ H x := (torusHeatKernel_pos hτ _).le
  have hWeighted : H x * q ≤ Cweight * Cgauss * g / τ := by
    calc
      _ ≤ H x * q ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hHeat
        nlinarith only [hq, mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq)]
      _ ≤ Cweight * torusHeatKernel (8 * τ) (x - torusProj y) := hWeight hτ hlag _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hGauss hτ hlag _) hCweight.le).trans_eq (by ring)
  have hCutTerm :
      ‖(H x * torusPartial j K x) • Vf x‖ ≤ Ccut * D * ‖e‖ * g * τ ^ 9 := by
    by_cases hj : torusPartial j K x = 0
    · rw [hj, mul_zero, zero_smul, norm_zero]
      positivity
    have hSupp := centredCellLift_sub_mem_tsupport_of_ne_zero_cutoffDerivatives y hχ x
    have hδ := (hSupp (Or.inl ⟨j, hj⟩)).1
    have hψ := (hψχ.filter_mono (nhds_le_nhdsSet hδ)).self_of_nhds
    have hV : ‖Vf x‖ = ‖e‖ := by
      change ‖ψ δ • transportAlongRay act hSkew hB y τ δ 1 e‖ = ‖e‖
      rw [hψ, one_smul]
      exact norm_transportAlongRay_apply act hSkew hB y δ
        ⟨hτ.le, hLagT.2⟩ ⟨zero_le_one, le_rfl⟩ e
    have hDj : |torusPartial j K x| ≤ D := calc
      _ ≤ ∑ i, |torusPartial i K x| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (torusPartial i K x)) (Finset.mem_univ j)
      _ ≤ _ := (le_add_of_nonneg_right (abs_nonneg (flatLap K x))).trans (hDer y x)
    have hExp : Real.exp (-d ^ 2 / (16 * τ)) ≤ g := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_nonneg (sq_nonneg d) hτ.le]
    rw [norm_smul, Real.norm_eq_abs, hV]
    calc
      _ ≤ (Ccut * τ ^ 9 * Real.exp (-d ^ 2 / (16 * τ))) *
          |torusPartial j K x| * ‖e‖ :=
        mul_le_mul_of_nonneg_right ((hCut hτ hlag y hNear hχ x).2.1 j) (norm_nonneg _)
      _ ≤ _ := by
        calc
          _ ≤ (Ccut * τ ^ 9 * g) * D * ‖e‖ := by gcongr
          _ = _ := by ring
  have hTransport :
      ‖(H x * K x) • covD act (B t) j Vf x‖ ≤
        2 * Cweight * Cgauss * κ * ‖e‖ * g * ((A + F) / τ) := by
    by_cases hK : K x = 0
    · rw [hK, mul_zero, zero_smul, norm_zero]
      positivity
    have hδ : δ ∈ tsupport χ := by
      by_contra h
      have hzero : χ δ = 0 := image_eq_zero_of_notMem_tsupport h
      exact hK hzero
    have hδnorm : ‖δ‖ = d := norm_centredCellLift_sub y x
    have hCoord (i : Fin 2) : |δ i| ≤ d := by
      rw [← Real.norm_eq_abs, ← hδnorm]
      exact norm_le_pi_norm δ i
    have hCell (i : Fin 2) : |δ i| < Real.pi := by
      have hSmall : ‖δ‖ ≤ 1 / 10 := mem_closedBall_zero_iff.mp (hχ hδ)
      have := (hCoord i).trans (hδnorm.symm.trans_le hSmall)
      linarith [Real.pi_gt_three]
    have hx : torusProj (y + δ) = x := by
      dsimp [δ]; rw [add_sub_cancel, torusProj_centredCellLift]
    have hsτ : s + τ = t := by dsimp [τ]; ring
    have hCov := norm_covD_localizedRayTransportField_le_time_curvature_majorants_lagWalls
      S act hSkew hBracket hYMs.1 y hLagT j e hCell
      (hψχ.filter_mono (nhds_le_nhdsSet hδ)) (a := a) (f := f)
      (fun r _ => ha₀ r) (fun r _ => hf₀ r)
      (by rw [hsτ]; exact ha.intervalIntegrable_of_Icc hst.le)
      (by rw [hsτ]; exact hf.intervalIntegrable_of_Icc hst.le)
      (by rw [hsτ]; exact (hf.pow 2).intervalIntegrable_of_Icc hst.le)
      (by rw [hsτ]; exact hTime) (by rw [hsτ]; exact hCurv)
    rw [hx, hsτ] at hCov
    have hSum : (∑ i : Fin 2, |δ i|) ≤ 2 * d := by
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add (hCoord 0) (hCoord 1)
    have hRatio : (∑ i : Fin 2, |δ i|) / Real.sqrt (3 * τ) ≤ 2 * (d / Real.sqrt τ) := by
      rw [← mul_div_assoc]
      apply div_le_div₀ (by positivity) hSum hRoot
      exact Real.sqrt_le_sqrt (by linarith)
    have hCurr : ‖covD act (B t) j Vf x‖ ≤ 2 * κ * ‖e‖ * q * (A + F) := by
      refine hCov.trans ?_
      change κ * (A + ((∑ i : Fin 2, |δ i|) / Real.sqrt (3 * τ)) * F) * ‖e‖ ≤ _
      calc
        _ ≤ κ * (A + (2 * (d / Real.sqrt τ)) * F) * ‖e‖ := by gcongr
        _ ≤ _ := by
          dsimp only [q]
          nlinarith only [hA, hF, hκ, hd, hRoot,
            mul_nonneg (mul_nonneg hκ (norm_nonneg e)) hA,
            mul_nonneg (mul_nonneg hκ (norm_nonneg e)) hF,
            mul_nonneg (mul_nonneg (mul_nonneg hκ (norm_nonneg e)) (div_nonneg hd hRoot.le)) hA]
    have hHK : |H x * K x| ≤ H x := by
      rw [abs_mul, abs_of_nonneg hHeat]
      exact mul_le_of_le_one_right hHeat (hχ₁ _)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ H x * (2 * κ * ‖e‖ * q * (A + F)) :=
        mul_le_mul hHK hCurr (norm_nonneg _) hHeat
      _ = 2 * κ * ‖e‖ * (H x * q) * (A + F) := by ring
      _ ≤ 2 * κ * ‖e‖ * (Cweight * Cgauss * g / τ) * (A + F) := by gcongr
      _ = _ := by ring
  have hLeibniz := (covD_localizedRayParametrix_eq_lagWalls act hSkew hYMs.1 hst ht
    y e hχs hχ hψχ j x).2
  have hSplit : covD act (B t) j (U t) x - (torusPartial j H x * K x) • Vf x =
      (H x * torusPartial j K x) • Vf x + (H x * K x) • covD act (B t) j Vf x := by
    change covD act (B t) j (U t) x =
      (torusPartial j H x * K x + H x * torusPartial j K x) • Vf x +
        (H x * K x) • covD act (B t) j Vf x at hLeibniz
    rw [hLeibniz, add_smul]
    abel
  have hPow : τ ^ 9 = τ ^ 10 / τ := (eq_div_iff hτ.ne').2 (pow_succ τ 9).symm
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hOne : 1 ≤ 1 + κ := le_add_of_nonneg_right hκ
  have hCoeffCut : Ccut * D ≤ C * (1 + κ) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * Cweight * Cgauss)).trans
      (le_mul_of_one_le_right hC hOne)
  have hCoeffTransport : 2 * Cweight * Cgauss * κ ≤ C * (1 + κ) :=
    mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ Ccut * D))
      (le_add_of_nonneg_left zero_le_one) hκ hC
  rw [hSplit]
  refine ((norm_add_le _ _).trans (add_le_add hCutTerm hTransport)).trans ?_
  calc
    _ ≤ C * (1 + κ) * ‖e‖ * g * τ ^ 9 + C * (1 + κ) * ‖e‖ * g * ((A + F) / τ) :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCoeffCut (norm_nonneg e)) hg.le) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCoeffTransport (norm_nonneg e)) hg.le) (by positivity))
    _ = _ := by
      change _ = C * (1 + κ) * ‖e‖ * g * ((A + F + τ ^ 10) / τ)
      rw [hPow, add_div (A + F)]
      ring

/-- The gradient of the scalar covariant heat kernel differs from the periodized flat
gradient times the cutoff and ray transport by a Gaussian error controlled by
the actual time and curvature integrals. The estimate includes `t = T`
(TeX L5173 and L5303–5312, before the stronger curvature-norm substitution). -/
theorem exists_norm_covD_isCovHeatKernel_sub_leading_le_of_isYMFlowOn
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hlag : t - s ≤ 1)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
      let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
      let hB := hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)
      let τ := t - s
      let Vf := localizedRayTransportField act hSkew hB ψ y τ e
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let N := (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * (A + F) + τ ^ 10 * (1 + F)
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      ‖covD act (B t) j (fun z => p s (torusProj y) t z e) x -
        (torusPartial j (torusHeatKernel τ) (x - torusProj y) *
          χ (centredCellLift y x - y)) • Vf x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / (τ * Real.sqrt τ)) := by
  obtain ⟨C₁, hC₁, hFirst⟩ :=
    exists_norm_covD_localizedRayParametrix_sub_leading_le_of_isYMFlowOn
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  obtain ⟨C₂, hC₂, hSecond⟩ :=
    exists_norm_covD_localizedRayParametrix_sub_isCovHeatKernel_le_of_isYMFlowOn
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro S act hSkew hBracket s t T hs hst ht hlag B hYM p hp y e ψ hψ ρ hρ hψρ hψχ j x
    hsub hB τ Vf A F N M
  let U := localizedRayParametrix act hSkew hB ψ χ y e
  let P : Torus2 → E := fun z => p s (torusProj y) t z e
  let L := (torusPartial j (torusHeatKernel τ) (x - torusProj y) *
    χ (centredCellLift y x - y)) • Vf x
  have hBdiff := hYM.1.mono (prod_mono hsub (Subset.rfl (s := (univ : Set (Fin 2 → ℝ)))))
  have hU : DifferentiableAt ℝ ((U t) ∘ torusProj) (centredCellLift y x) :=
    (covD_localizedRayParametrix_eq_lagWalls act hSkew hBdiff hst ht y e hχs hχ hψχ j x).1
  have hP : DifferentiableAt ℝ (P ∘ torusProj) (centredCellLift y x) := by
    have hLift : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ => (s, y, t, ξ)) :=
      contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hKernel : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ =>
        p s (torusProj y) t (torusProj ξ)) :=
      contDiffOn_univ.1 (hp.1.comp hLift.contDiffOn (fun _ _ => ⟨hs, hst, ht⟩))
    exact (hKernel.clm_apply contDiff_const).differentiable (by simp) _
  have hDiff := covD_sub_of_differentiableAt act (B t) hU hP j
  rw [torusProj_centredCellLift] at hDiff
  have hSplit : covD act (B t) j P x - L =
      (covD act (B t) j (U t) x - L) - covD act (B t) j (fun z => U t z - P z) x := by
    rw [hDiff]
    abel
  have hShift : torusPartial j (fun z => torusHeatKernel τ (z - torusProj y)) x =
      torusPartial j (torusHeatKernel τ) (x - torusProj y) := by
    simp only [sub_eq_add_neg]
    exact torusPartial_translate (torusHeatKernel τ) (-torusProj y) x j
  let κ := ‖act.toContinuousBilinearMap‖
  let g := Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ))
  let W := (1 + κ) ^ 3 * (1 + M)
  let D := τ * Real.sqrt τ
  have hκ : 0 ≤ κ := norm_nonneg _
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hτ : 0 < τ := sub_pos.2 hst
  have hRoot : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hD : 0 < D := mul_pos hτ hRoot
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
    (fun r => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hW : 1 + κ ≤ W := by
    have hOne : 1 ≤ 1 + κ := le_add_of_nonneg_right hκ
    calc
      _ = (1 + κ) * 1 := (mul_one _).symm
      _ ≤ (1 + κ) * (1 + κ) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hOne) (by positivity)
      _ = (1 + κ) ^ 3 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hM)
  have hN₁ : (A + F + τ ^ 10) / τ ≤ N / D := by
    have hRoot₁ : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.2 hlag
    have hCut : Real.sqrt τ * τ ^ 10 ≤ τ ^ 10 * (1 + F) := by
      calc
        _ ≤ 1 * τ ^ 10 :=
          mul_le_mul_of_nonneg_right hRoot₁ (by positivity)
        _ = τ ^ 10 := one_mul _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hF)
    calc
      _ = Real.sqrt τ * (A + F + τ ^ 10) / D := by
        dsimp only [D]
        field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hD.le
        rw [mul_add]
        dsimp only [N]
        linarith only [hCut, sq_nonneg (Real.sqrt τ * (A + F))]
  have hN₂ : (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F) ≤ N := by
    have hTime := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF : A ≤ A + F) hRoot.le
    dsimp only [N]
    linarith only [hTime]
  have hErr₁ := hFirst S act hSkew hBracket hs hst ht hlag hYM y e hψχ j x
  dsimp only at hErr₁
  rw [hShift] at hErr₁
  have hBound₁ : ‖covD act (B t) j (U t) x - L‖ ≤ C₁ * W * ‖e‖ * g * (N / D) :=
    hErr₁.trans (by gcongr)
  have hErr₂ := hSecond S act hSkew hBracket hs hst ht hlag hYM hp y e hψ hρ hψρ hψχ j x
  have hBound₂ : ‖covD act (B t) j (fun z => U t z - P z) x‖ ≤
      C₂ * W * ‖e‖ * g * (N / D) := by
    refine hErr₂.trans ?_
    change C₂ * (1 + κ) ^ 3 * (1 + M) * ‖e‖ * g * (_ / D) ≤ _
    rw [mul_assoc C₂ ((1 + κ) ^ 3) (1 + M)]
    gcongr
  change ‖covD act (B t) j P x - L‖ ≤ _
  rw [hSplit]
  refine ((norm_sub_le _ _).trans (add_le_add hBound₁ hBound₂)).trans_eq ?_
  change _ = (C₁ + C₂) * (1 + κ) ^ 3 * (1 + M) * ‖e‖ * g * (N / D)
  dsimp only [W]
  ring

/-- Scalar arithmetic of TeX L5297–5312: under the stronger-norm consequences
`A ≤ Cₐ s^{-α/2} m`, `F ≤ s^{-α/2} m` and `(T^{(1-α)/2} m)² ≤ L`, the raw parametrix
numerator is at most a constant times the printed `𝒩(B, L, s, t)`. Internal. -/
theorem parametrixNumerator_le_stronger_internal {s τ T α L A F m Cₐ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hT : 0 < T) (hT1 : T ≤ 1)
    (hα : α ∈ Icc (0 : ℝ) 1) (hL : 1 ≤ L) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hAm : A ≤ Cₐ * s ^ (-α / 2) * m) (hFm : F ≤ s ^ (-α / 2) * m)
    (hLm : (T ^ ((1 - α) / 2) * m) ^ 2 ≤ L) :
    (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * (A + F) + τ ^ 10 * (1 + F) ≤
      ((Cₐ + 1) ^ 2 + 2) *
        (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + F) * Real.sqrt τ) := by
  have hσ0 : 0 ≤ s ^ (-α / 2) := Real.rpow_nonneg hs.le _
  have hσσ : s ^ (-α / 2) * s ^ (-α / 2) = s ^ (-α) := by
    rw [← Real.rpow_add hs, add_halves]
  have hQ0 : 0 ≤ (T⁻¹ * τ) ^ (1 - α) * τ ^ α :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hT.le) hτ.le) _)
      (Real.rpow_nonneg hτ.le _)
  have hId : (T ^ ((1 - α) / 2)) ^ 2 * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α) = τ := by
    rw [sq, ← Real.rpow_add hT, add_halves, ← mul_assoc,
      ← Real.mul_rpow hT.le (mul_nonneg (inv_nonneg.2 hT.le) hτ.le),
      mul_inv_cancel_left₀ hT.ne', ← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one]
  -- Leading term: the square equals `C L τ T^{-(1-α)} s^{-α}`.
  have hAF : A + F ≤ (Cₐ + 1) * s ^ (-α / 2) * m := by
    calc A + F ≤ Cₐ * s ^ (-α / 2) * m + s ^ (-α / 2) * m := add_le_add hAm hFm
      _ = _ := by ring
  have hSq : (Real.sqrt τ * (A + F)) ^ 2 ≤
      (Cₐ + 1) ^ 2 * (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α) := by
    calc (Real.sqrt τ * (A + F)) ^ 2 = τ * (A + F) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hτ.le]
      _ ≤ τ * ((Cₐ + 1) * s ^ (-α / 2) * m) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hA hF) hAF 2) hτ.le
      _ = (Cₐ + 1) ^ 2 * (s ^ (-α / 2) * s ^ (-α / 2)) *
            (m ^ 2 * ((T ^ ((1 - α) / 2)) ^ 2 * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α))) := by
          rw [hId]; ring
      _ = (Cₐ + 1) ^ 2 * (s ^ (-α / 2) * s ^ (-α / 2)) *
            ((T ^ ((1 - α) / 2) * m) ^ 2 * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α)) := by ring
      _ ≤ (Cₐ + 1) ^ 2 * (s ^ (-α / 2) * s ^ (-α / 2)) *
            (L * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLm hQ0)
            (mul_nonneg (sq_nonneg _) (mul_nonneg hσ0 hσ0))
      _ = _ := by rw [hσσ]; ring
  -- Small terms: `τ^10 ≤ τ ≤` the leading term, and `τ^10 F ≤ √τ F`.
  have hRoot : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hRoot1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.2 hτ1
  have hτ10 : τ ^ 10 ≤ τ := pow_le_of_le_one hτ.le hτ1 (by norm_num)
  have hw0 : 0 ≤ T ^ ((1 - α) / 2) := Real.rpow_nonneg hT.le _
  have hw1 : T ^ ((1 - α) / 2) ≤ 1 := Real.rpow_le_one hT.le hT1 (by linarith [hα.2])
  have hww : (T ^ ((1 - α) / 2)) ^ 2 ≤ 1 := by
    rw [sq]; exact (mul_le_mul hw1 hw1 hw0 zero_le_one).trans_eq (one_mul 1)
  have hτQ : τ ≤ (T⁻¹ * τ) ^ (1 - α) * τ ^ α := by
    calc τ = (T ^ ((1 - α) / 2)) ^ 2 * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α) := hId.symm
      _ ≤ 1 * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α) := mul_le_mul_of_nonneg_right hww hQ0
      _ = _ := one_mul _
  have hLs : 1 ≤ L * s ^ (-α) :=
    one_le_mul_of_one_le_of_one_le hL
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith [hα.1]))
  have hP : (T⁻¹ * τ) ^ (1 - α) * τ ^ α ≤ L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α := by
    calc _ ≤ (L * s ^ (-α)) * ((T⁻¹ * τ) ^ (1 - α) * τ ^ α) := le_mul_of_one_le_left hQ0 hLs
      _ = _ := by ring
  have hP0 : 0 ≤ L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α := hQ0.trans hP
  have hSmall : τ ^ 10 * (1 + F) ≤
      L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + F) * Real.sqrt τ := by
    have h1 : τ ^ 10 ≤ L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α :=
      hτ10.trans (hτQ.trans hP)
    have hτr : τ ≤ Real.sqrt τ := by
      calc τ = Real.sqrt τ * Real.sqrt τ := (Real.mul_self_sqrt hτ.le).symm
        _ ≤ Real.sqrt τ * 1 := mul_le_mul_of_nonneg_left hRoot1 hRoot
        _ = Real.sqrt τ := mul_one _
    have h2 : τ ^ 10 * F ≤ (A + F) * Real.sqrt τ := by
      calc τ ^ 10 * F ≤ Real.sqrt τ * F := mul_le_mul_of_nonneg_right (hτ10.trans hτr) hF
        _ ≤ Real.sqrt τ * (A + F) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hRoot
        _ = _ := mul_comm _ _
    calc τ ^ 10 * (1 + F) = τ ^ 10 + τ ^ 10 * F := by ring
      _ ≤ _ := add_le_add h1 h2
  have hR0 : 0 ≤ (A + F) * Real.sqrt τ := mul_nonneg (add_nonneg hA hF) hRoot
  have hcR : 0 ≤ (Cₐ + 1) ^ 2 * ((A + F) * Real.sqrt τ) := mul_nonneg (sq_nonneg _) hR0
  have hlin : Real.sqrt τ * (A + F) = (A + F) * Real.sqrt τ := mul_comm _ _
  calc (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * (A + F) + τ ^ 10 * (1 + F)
      ≤ (Cₐ + 1) ^ 2 * (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α) +
          (A + F) * Real.sqrt τ +
          (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + F) * Real.sqrt τ) :=
        add_le_add (add_le_add hSq hlin.le) hSmall
    _ ≤ (Cₐ + 1) ^ 2 * (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α) +
          (Cₐ + 1) ^ 2 * ((A + F) * Real.sqrt τ) +
          2 * (L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α) +
          2 * ((A + F) * Real.sqrt τ) := by nlinarith only [hcR, hP0]
    _ = _ := by ring

/-- TeX L5160–5174 (`cor:pB-qB-parametrix`, gradient estimate
`eq:covd-pB-parametrix-t-s-power` for the scalar `p_B` in one coordinate), proof L5297–5312:
under the stronger curvature-norm assumption `(T^{(1-α)/2} 𝓕_{T,1}(u^{-(1-α)/2} F))² ≤ L`
(L5163), with `0 < s < t ≤ T ≤ 1`, `α ∈ [0, 1]`, `1 ≤ L`, the covariant gradient of the scalar
heat kernel differs from the periodized flat gradient times the cutoff and ray transport by
`𝒩(B, L, s, t) (t - s)^{-3/2}` times a Gaussian, with the action factors of the raw estimate.
The constant depends on the setting `S` (through the time-connection estimate, L4307–4310). -/
theorem exists_norm_covD_isCovHeatKernel_sub_leading_le_strongerCurvNorm
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
      {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
      (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
        curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j) 0 T 1) ^ 2 ≤
          ENNReal.ofReal L)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) (e : E) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (j : Fin 2) (x : Torus2),
      let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
      let hB := hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)
      let τ := t - s
      let Vf := localizedRayTransportField act hSkew hB ψ y τ e
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let NL := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + F) * Real.sqrt τ
      let M := (curvNorm S B (fun r => curvature S (B r)) s t 0).toReal
      ‖covD act (B t) j (fun z => p s (torusProj y) t z e) x -
        (torusPartial j (torusHeatKernel τ) (x - torusProj y) *
          χ (centredCellLift y x - y)) • Vf x‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (NL / (τ * Real.sqrt τ)) := by
  obtain ⟨C₀, hC₀, hRaw⟩ :=
    exists_norm_covD_isCovHeatKernel_sub_leading_le_of_isYMFlowOn
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  obtain ⟨Cₐ, hCₐ, hTime⟩ := Proofs.exists_timeConnection_L1_le_strongerCurvNorm_internal S
  refine ⟨C₀ * ((Cₐ + 1) ^ 2 + 2), mul_pos hC₀ (by positivity), ?_⟩
  intro act hSkew hBracket s t T hs hst ht hT1 α L hα hL B hYM hNorm p hp y e ψ hψ ρ hρ hψρ
    hψχ j x hsub hB τ Vf A F NL M
  have hlag : t - s ≤ 1 := by linarith
  have hτ : 0 < τ := sub_pos.2 hst
  have hτ1 : τ ≤ 1 := hlag
  have hs1 : s ≤ 1 := by linarith
  have hT : 0 < T := hs.trans (hst.trans_le ht)
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
    (fun r => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hσ0 : 0 ≤ s ^ (-α / 2) := Real.rpow_nonneg hs.le _
  have hwpos : 0 < T ^ ((1 - α) / 2) := Real.rpow_pos_of_pos hT _
  -- The stronger norm as a finite real number `m = Mst.toReal`.
  obtain ⟨Mst, hMst_def⟩ : ∃ X, X = curvNorm S B
      (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j) 0 T 1 := ⟨_, rfl⟩
  rw [← hMst_def] at hNorm
  have hX : ENNReal.ofReal (T ^ ((1 - α) / 2)) * Mst ≠ ⊤ := by
    intro hTop
    rw [sq, hTop, ENNReal.mul_top ENNReal.top_ne_zero] at hNorm
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hNorm)
  have hMst : Mst ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hwpos).ne'] at hX
    exact hX rfl
  have hLm : (T ^ ((1 - α) / 2) * Mst.toReal) ^ 2 ≤ L := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hwpos.le,
      ENNReal.toReal_ofReal (zero_le_one.trans hL)] at h
  -- L4307–4310: the time-connection integral.
  have hAm : A ≤ Cₐ * s ^ (-α / 2) * Mst.toReal := by
    have h1 : ENNReal.ofReal A ≤
        ∫⁻ r in Icc s t, ⨆ z : Torus2, ENNReal.ofReal ‖covDivCurvature S (B r) z‖ :=
      (ofReal_intervalIntegral_le_lintegral
        (φ := fun r => ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖) hst.le
        fun r _ => Real.iSup_nonneg fun _ => norm_nonneg _).trans
        (lintegral_mono fun r => ofReal_iSup_le_iSup_ofReal _)
    have h2 := hTime hs hst.le ht hα hYM
    rw [← hMst_def] at h2
    have hK : 0 ≤ Cₐ * s ^ (-α / 2) := mul_nonneg hCₐ.le hσ0
    have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal (Cₐ * s ^ (-α / 2) * Mst.toReal) := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hMst]
      exact h1.trans h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).1 h3
  -- L4311–4312: the curvature `L²` integral.
  have hFm : F ≤ s ^ (-α / 2) * Mst.toReal := by
    have hI0 : 0 ≤ ∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _
    have hFeq : ENNReal.ofReal F = ENNReal.ofReal
        (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) ^ (1 / 2 : ℝ) := by
      change ENNReal.ofReal (Real.sqrt _) = _
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num)]
    have h2 : ENNReal.ofReal (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) ≤
        ∫⁻ r in Icc s t,
          (⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z))) ^ (2 : ℝ) := by
      refine (ofReal_intervalIntegral_le_lintegral
        (φ := fun r => (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) hst.le
        fun r _ => sq_nonneg _).trans (lintegral_mono fun r => ?_)
      rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun _ => norm_nonneg _), ENNReal.rpow_two]
      exact pow_le_pow_left' (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B r)) 2
    have h3 := Proofs.curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα B
    rw [← hMst_def] at h3
    have h4 : ENNReal.ofReal F ≤ ENNReal.ofReal (s ^ (-α / 2) * Mst.toReal) := by
      rw [ENNReal.ofReal_mul hσ0, ENNReal.ofReal_toReal hMst, hFeq]
      exact (ENNReal.rpow_le_rpow h2 (by norm_num)).trans h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hσ0 ENNReal.toReal_nonneg)).1 h4
  have hN := parametrixNumerator_le_stronger_internal hs hs1 hτ hτ1 hT hT1 hα hL hA0 hF0
    hAm hFm hLm
  have hErr : ‖covD act (B t) j (fun z => p s (torusProj y) t z e) x -
      (torusPartial j (torusHeatKernel τ) (x - torusProj y) *
        χ (centredCellLift y x - y)) • Vf x‖ ≤
      C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
        Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
        (((Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * (A + F) + τ ^ 10 * (1 + F)) /
          (τ * Real.sqrt τ)) :=
    hRaw S act hSkew hBracket hs hst ht hlag hYM hp y e hψ hρ hψρ hψχ j x
  have hD : 0 < τ * Real.sqrt τ := mul_pos hτ (Real.sqrt_pos.2 hτ)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hpre : 0 ≤ C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
      Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) 3)) (add_nonneg zero_le_one hM))
      (norm_nonneg e)) (Real.exp_pos _).le
  refine hErr.trans ?_
  calc _ ≤ C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 3 * (1 + M) * ‖e‖ *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) *
          (((Cₐ + 1) ^ 2 + 2) * NL / (τ * Real.sqrt τ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN hD.le) hpre
    _ = _ := by ring

end YangMillsGlobal
