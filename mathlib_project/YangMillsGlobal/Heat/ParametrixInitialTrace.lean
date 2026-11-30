/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.ParametrixResidualRegularity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.TransportInverse

/-! # The source endpoint of the localized heat parametrix -/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The isometric transport and the cutoff bound control the parametrix by the
positive mass-one kernel times the norm of the initial vector. -/
theorem norm_localizedRayParametrix_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (y : Fin 2 → ℝ) (e : E) {r : ℝ} (hr : r ∈ Ioc s T) (x : Torus2) :
    ‖localizedRayParametrix act hSkew hB ψ χ y e r x‖ ≤
      torusHeatKernel (r - s) (x - torusProj y) * ‖e‖ := by
  let δ := centredCellLift y x - y
  let K := torusHeatKernel (r - s) (x - torusProj y)
  have hK : 0 ≤ K := (torusHeatKernel_pos (sub_pos.2 hr.1) _).le
  change ‖(K * χ δ) • localizedRayTransportField act hSkew hB ψ y (r - s) e x‖ ≤ K * ‖e‖
  by_cases hχ : χ δ = 0
  · simpa only [hχ, mul_zero, zero_smul, norm_zero] using mul_nonneg hK (norm_nonneg e)
  have hψ := (hψχ.filter_mono (nhds_le_nhdsSet (subset_tsupport χ hχ))).self_of_nhds
  have hLag : r - s ∈ Icc 0 (T - s) :=
    ⟨sub_nonneg.2 hr.1.le, sub_le_sub_right hr.2 _⟩
  have hIso : ‖localizedRayTransportField act hSkew hB ψ y (r - s) e x‖ = ‖e‖ := by
    change ‖ψ δ • transportAlongRay act hSkew hB y (r - s) δ 1 e‖ = ‖e‖
    rw [hψ, one_smul]
    exact norm_transportAlongRay_apply act hSkew hB y δ hLag ⟨zero_le_one, le_rfl⟩ e
  rw [norm_smul, hIso, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hχ₁ δ) hK).trans_eq (mul_one _))
    (norm_nonneg e)

/-- The mass bound is uniform up to the source time. -/
theorem integral_norm_localizedRayParametrix_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (y : Fin 2 → ℝ) (e : E) {r : ℝ} (hr : r ∈ Ioc s T) :
    (∫ x, ‖localizedRayParametrix act hSkew hB ψ χ y e r x‖) ≤ ‖e‖ := by
  let K (x : Torus2) := torusHeatKernel (r - s) (x - torusProj y)
  have hLag : 0 < r - s := sub_pos.2 hr.1
  have hCont : Continuous K := (continuous_torusHeatKernel hLag).comp
    (continuous_id.sub continuous_const)
  have hInt : Integrable (fun x => K x * ‖e‖) volume :=
    (hCont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x, K x * ‖e‖ := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hInt
      (Eventually.of_forall (norm_localizedRayParametrix_le act hSkew hB hψχ hχ₁ y e hr))
    _ = ‖e‖ := by
      rw [integral_mul_const]
      change (∫ x, torusHeatKernel (r - s) (x - torusProj y)) * ‖e‖ = ‖e‖
      rw [integral_sub_right_eq_self (torusHeatKernel (r - s)) (torusProj y),
        integral_torusHeatKernel hLag, one_mul]

/-- On the closed background slab, the change in an actual transported vector
is bounded by the ray displacement times its initial norm. The bound is uniform
in the lag, up to and including the source time. -/
theorem exists_norm_transportAlongRay_apply_sub_self_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y δ : Fin 2 → ℝ) {lag : ℝ}, lag ∈ Icc 0 (T - s) → ∀ e : E,
      ‖transportAlongRay act hSkew hB y lag δ 1 e - e‖ ≤ M * (∑ j : Fin 2, |δ j|) * ‖e‖ := by
  obtain ⟨K, hK, hBound⟩ := exists_bound_torusLift_slab (f := B) hB
  refine ⟨‖act.toContinuousBilinearMap‖ * K, mul_nonneg (norm_nonneg _) hK, ?_⟩
  intro y δ lag hlag e
  let P := transportAlongRay act hSkew hB y lag δ
  let v (r : ℝ) := P r e
  let X (r : ℝ) := connectionAlongRay B s y lag δ r
  let dv (r : ℝ) := (-act.toContinuousBilinearMap (X r)) (v r)
  have hP := transportAlongRay_spec act hSkew hB y δ hlag
  have hP₀ : P 0 = ContinuousLinearMap.id ℝ E := hP.1
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt v (dv r) (Icc 0 1) r := by
    exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasDerivWithinAt r (hP.2.1 r hr)
  have hConnection (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖X r‖ ≤ (∑ j : Fin 2, |δ j|) * K := by
    have htime : s + r * lag ∈ Icc s T := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg hr.1 hlag.1), ?_⟩
      calc
        s + r * lag ≤ s + lag := add_le_add le_rfl (mul_le_of_le_one_left hlag.1 hr.2)
        _ ≤ T := by linarith [hlag.2]
    let A := B (s + r * lag) (torusProj (y + r • δ))
    have hA : ‖A‖ ≤ K := hBound _ htime _
    change ‖∑ j : Fin 2, δ j • A j‖ ≤ _
    calc
      _ ≤ ∑ j : Fin 2, ‖δ j • A j‖ := norm_sum_le _ _
      _ = ∑ j : Fin 2, |δ j| * ‖A j‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin 2, |δ j| * K := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le A j).trans hA) (abs_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hDerivBound (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖dv r‖ ≤ (‖act.toContinuousBilinearMap‖ * K) * (∑ j : Fin 2, |δ j|) * ‖e‖ := by
    have hspec := norm_transportAlongRay_apply act hSkew hB y δ hlag (Ico_subset_Icc_self hr) e
    change ‖v r‖ = ‖e‖ at hspec
    calc
      ‖dv r‖ ≤ ‖act.toContinuousBilinearMap (X r)‖ * ‖v r‖ := by
        simpa only [dv, norm_neg] using
          (ContinuousLinearMap.le_opNorm (-act.toContinuousBilinearMap (X r)) (v r))
      _ ≤ (‖act.toContinuousBilinearMap‖ * ‖X r‖) * ‖e‖ := by
        rw [hspec]
        exact mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm act.toContinuousBilinearMap (X r)) (norm_nonneg _)
      _ ≤ (‖act.toContinuousBilinearMap‖ * ((∑ j : Fin 2, |δ j|) * K)) * ‖e‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hConnection r (Ico_subset_Icc_self hr)) (norm_nonneg _))
          (norm_nonneg _)
      _ = _ := by ring
  simpa only [v, hP₀, ContinuousLinearMap.id_apply] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hd hDerivBound

/-- The cutoff transport amplitude approaches the identity to first order
in the intrinsic torus displacement, uniformly in the closed lag interval. -/
theorem exists_norm_cutoff_localizedRayTransportField_sub_self_le
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) {c : ℝ} (hc : 0 < c) {ψ χ : (Fin 2 → ℝ) → ℝ}
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ : ∀ δ, |χ δ| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Fin 2 → ℝ) {lag : ℝ}, lag ∈ Icc 0 (T - s) →
      ∀ (e : E) (x : Torus2),
      ‖χ (centredCellLift y x - y) • localizedRayTransportField act hSkew hB ψ y lag e x - e‖ ≤
        C * ‖x - torusProj y‖ * ‖e‖ := by
  obtain ⟨M, hM, hTransport⟩ := exists_norm_transportAlongRay_apply_sub_self_le act hSkew hB
  refine ⟨2 * M + 2 / c, add_nonneg (by positivity) (div_nonneg (by norm_num) hc.le), ?_⟩
  intro y lag hlag e x
  let δ := centredCellLift y x - y
  let U := localizedRayTransportField act hSkew hB ψ y lag e x
  let P := transportAlongRay act hSkew hB y lag δ 1 e
  have hAmp : χ δ • U = χ δ • P := by
    by_cases h : χ δ = 0
    · simp [h]
    have hψ := (hψχ.filter_mono (nhds_le_nhdsSet (subset_tsupport χ h))).self_of_nhds
    change χ δ • (ψ δ • P) = χ δ • P
    rw [hψ, one_smul]
  have hDiff : |χ δ - 1| ≤ (2 / c) * ‖δ‖ := by
    by_cases h : ‖δ‖ < c
    · simpa only [hNear δ h, sub_self, abs_zero] using
        mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le) (norm_nonneg δ)
    calc
      _ ≤ |χ δ| + |(1 : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (χ δ) (-(1 : ℝ))
      _ ≤ 2 := by have hBound := hχ δ; rw [abs_one]; linarith
      _ = (2 / c) * c := by rw [div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) (div_nonneg (by norm_num) hc.le)
  have hSum : (∑ j : Fin 2, |δ j|) ≤ 2 * ‖δ‖ := by
    have hpart (j : Fin 2) : |δ j| ≤ ‖δ‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm δ j
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hpart 0) (hpart 1)
  have hP : ‖P - e‖ ≤ (2 * M) * ‖δ‖ * ‖e‖ := by
    calc
      _ ≤ M * (∑ j : Fin 2, |δ j|) * ‖e‖ := hTransport y δ hlag e
      _ ≤ M * (2 * ‖δ‖) * ‖e‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSum hM) (norm_nonneg _)
      _ = _ := by ring
  have hSplit : χ δ • P - e = χ δ • (P - e) + (χ δ - 1) • e := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hTorus : ‖δ‖ = ‖x - torusProj y‖ := norm_centredCellLift_sub y x
  change ‖χ δ • U - e‖ ≤ _
  rw [hAmp, hSplit]
  calc
    _ ≤ ‖χ δ • (P - e)‖ + ‖(χ δ - 1) • e‖ := norm_add_le _ _
    _ ≤ (2 * M) * ‖δ‖ * ‖e‖ + (2 / c) * ‖δ‖ * ‖e‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      refine add_le_add ((mul_le_mul_of_nonneg_right (hχ δ) (norm_nonneg _)).trans ?_)
        (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _))
      simpa only [one_mul] using hP
    _ = _ := by rw [← hTorus]; ring

/-- The actual localized parametrix has the weak Dirac trace at its source,
with the initial vector as the mass (TeX L5214–5233). -/
theorem tendsto_integral_inner_localizedRayParametrix_source
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hsT : s < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    (f : C(Torus2, E)) :
    Tendsto (fun lag : ℝ => ∫ x, inner ℝ (f x)
      (localizedRayParametrix act hSkew hB.continuousOn ψ χ y e (s + lag) x))
      (𝓝[>] 0) (𝓝 (inner ℝ (f (torusProj y)) e)) := by
  let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
  let g : C(Torus2, ℝ) := ⟨fun x => inner ℝ (f x) e, f.continuous.inner continuous_const⟩
  let F (lag : ℝ) := ∫ x, inner ℝ (f x) (U (s + lag) x)
  let G (lag : ℝ) := flatHeatEvolution lag.toNNReal g (torusProj y)
  have hLag : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
    have h : Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0)) := by
      simpa only [Real.toNNReal_zero] using continuous_real_toNNReal.tendsto (0 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (g (torusProj y))) := by
    let ev := ContinuousMap.evalCLM (R := ℝ) (M := ℝ) (torusProj y)
    have h := ev.continuous.continuousAt.comp (continuousAt_flatHeatEvolution_zero g)
    simpa only [G, Function.comp_def, ev, ContinuousMap.evalCLM_apply,
      flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using h.tendsto.comp hLag
  obtain ⟨C, hC, hAmplitude⟩ := exists_norm_cutoff_localizedRayTransportField_sub_self_le
    act hSkew hB.continuousOn hc hψχ hNear hχ₁
  have hSmooth := contDiffOn_localizedRayParametrix_torusProj act hSkew hB y e hψ hρ hψρ hχs hχ
  have hDiff (lag : ℝ) (hlag : lag ∈ Ioo 0 (T - s)) :
      ‖F lag - G lag‖ ≤ (C * ‖f‖ * ‖e‖) * flatHeatDistanceMoment lag.toNNReal := by
    let H (x : Torus2) := torusHeatKernel lag (x - torusProj y)
    let A (x : Torus2) := χ (centredCellLift y x - y) •
      localizedRayTransportField act hSkew hB.continuousOn ψ y lag e x
    let M := C * ‖f‖ * ‖e‖
    have hU (x : Torus2) : U (s + lag) x = H x • A x := by
      simp only [U, localizedRayParametrix, add_sub_cancel_left, H, A, mul_smul]
    have hTime : s + lag ∈ Ioo s T := ⟨by linarith [hlag.1], by linarith [hlag.2]⟩
    have hU₀ : Continuous (U (s + lag)) :=
      continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice (f := U) hSmooth hTime).continuous
    have hH : Continuous H := (continuous_torusHeatKernel hlag.1).comp
      (continuous_id.sub continuous_const)
    have hLagPos : (0 : ℝ) < (lag.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ hlag.1.le]
      exact hlag.1
    have hG₀ : G lag = ∫ x, H x * g x := by
      dsimp only [G]
      rw [flatHeatEvolution_apply_pos_kernel_sub hLagPos]
      apply integral_congr_ae
      filter_upwards with x
      rw [Real.coe_toNNReal _ hlag.1.le, ← neg_sub, torusHeatKernel_neg hlag.1]
      exact smul_eq_mul _ _
    have hEq : F lag - G lag = ∫ x, H x * inner ℝ (f x) (A x - e) := by
      rw [hG₀]
      change (∫ x, inner ℝ (f x) (U (s + lag) x)) - _ = _
      have hInner : Continuous (fun x => inner ℝ (f x) (U (s + lag) x)) := f.continuous.inner hU₀
      have h₁ : Integrable (fun x => inner ℝ (f x) (U (s + lag) x)) volume :=
        hInner.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h₂ : Integrable (fun x => H x * g x) volume :=
        (hH.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub h₁ h₂]
      apply integral_congr_ae
      filter_upwards with x
      simp only [hU, inner_smul_right, inner_sub_right]
      change H x * inner ℝ (f x) (A x) - H x * inner ℝ (f x) e = _
      ring
    have hMajorCont : Continuous (fun x => M * (H x * ‖x - torusProj y‖)) :=
      continuous_const.mul (hH.mul (continuous_id.sub continuous_const).norm)
    have hMajor : Integrable (fun x => M * (H x * ‖x - torusProj y‖)) volume :=
      hMajorCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hEq]
    calc
      _ ≤ ∫ x, M * (H x * ‖x - torusProj y‖) := by
        apply norm_integral_le_of_norm_le hMajor
        filter_upwards with x
        have hH₀ : 0 ≤ H x := (torusHeatKernel_pos hlag.1 _).le
        have hA := hAmplitude y (Ioo_subset_Icc_self hlag) e x
        calc
          ‖H x * inner ℝ (f x) (A x - e)‖ ≤ H x * (‖f x‖ * ‖A x - e‖) := by
            rw [norm_mul, Real.norm_of_nonneg hH₀]
            exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hH₀
          _ ≤ H x * (‖f‖ * (C * ‖x - torusProj y‖ * ‖e‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (ContinuousMap.norm_coe_le_norm f x) hA (norm_nonneg _)
                (norm_nonneg _)) hH₀
          _ = _ := by dsimp only [M]; ring
      _ = M * flatHeatDistanceMoment lag.toNNReal := by
        rw [integral_const_mul, flatHeatDistanceMoment_eq_integral hLagPos,
          Real.coe_toNNReal _ hlag.1.le]
        congr 1
        simp only [dist_eq_norm, sub_zero]
        change (∫ x, (fun z : Torus2 => torusHeatKernel lag z * ‖z‖) (x - torusProj y)) = _
        exact integral_sub_right_eq_self (μ := (volume : Measure Torus2))
          (fun z : Torus2 => torusHeatKernel lag z * ‖z‖) (torusProj y)
  have hError : Tendsto (fun lag => F lag - G lag) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hsT)] with lag hlag using hDiff lag hlag
    · have hConst : Tendsto (fun _ : ℝ => C * ‖f‖ * ‖e‖) (𝓝[>] 0) (𝓝 (C * ‖f‖ * ‖e‖)) :=
        tendsto_const_nhds
      simpa only [mul_zero, Function.comp_apply] using
        hConst.mul (tendsto_flatHeatDistanceMoment_zero.comp hLag)
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, F, g, ContinuousMap.coe_mk] using
    hError.add hG

/-- The weak source trace remains valid for a test field continuous in the
uniform norm as the lag goes to zero. -/
theorem tendsto_integral_inner_localizedRayParametrix_source_of_continuous_test
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (X : 𝔤) (u v : E), inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hsT : s < T)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s T ×ˢ univ)) (y : Fin 2 → ℝ) (e : E) {c ρ : ℝ} (hc : 0 < c)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1)
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1)
    {f : ℝ → C(Torus2, E)} (hf : ContinuousAt f 0) :
    Tendsto (fun lag : ℝ => ∫ x, inner ℝ (f lag x)
      (localizedRayParametrix act hSkew hB.continuousOn ψ χ y e (s + lag) x))
      (𝓝[>] 0) (𝓝 (inner ℝ (f 0 (torusProj y)) e)) := by
  let U := localizedRayParametrix act hSkew hB.continuousOn ψ χ y e
  let F (lag : ℝ) := ∫ x, inner ℝ (f lag x) (U (s + lag) x)
  let G (lag : ℝ) := ∫ x, inner ℝ (f 0 x) (U (s + lag) x)
  have hFixed : Tendsto G (𝓝[>] 0) (𝓝 (inner ℝ (f 0 (torusProj y)) e)) :=
    tendsto_integral_inner_localizedRayParametrix_source act hSkew hsT hB y e hc hψ hρ hψρ
      hχs hχ hψχ hNear hχ₁ (f 0)
  have hSmooth := contDiffOn_localizedRayParametrix_torusProj act hSkew hB y e hψ hρ hψρ hχs hχ
  have hDiff (lag : ℝ) (hlag : lag ∈ Ioo 0 (T - s)) :
      ‖F lag - G lag‖ ≤ ‖f lag - f 0‖ * ‖e‖ := by
    have hTime : s + lag ∈ Ioo s T := ⟨by linarith [hlag.1], by linarith [hlag.2]⟩
    have hU : Continuous (U (s + lag)) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice (f := U) hSmooth hTime).continuous
    have hPair (g : C(Torus2, E)) :
        Integrable (fun x => inner ℝ (g x) (U (s + lag) x)) volume :=
      (g.continuous.inner hU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq : F lag - G lag = ∫ x, inner ℝ ((f lag - f 0) x) (U (s + lag) x) := by
      dsimp only [F, G]
      rw [← integral_sub (hPair (f lag)) (hPair (f 0))]
      congr 1
      ext x
      exact (inner_sub_left (f lag x) (f 0 x) (U (s + lag) x)).symm
    have hInt : Integrable (fun x => ‖f lag - f 0‖ * ‖U (s + lag) x‖) volume :=
      (continuous_const.mul hU.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hEq]
    calc
      _ ≤ ∫ x, ‖f lag - f 0‖ * ‖U (s + lag) x‖ := norm_integral_le_of_norm_le hInt
        (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (f lag - f 0) x)
            (norm_nonneg _)))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_norm_localizedRayParametrix_le act hSkew hB.continuousOn hψχ hχ₁ y e
            (Ioo_subset_Ioc_self hTime)) (norm_nonneg _)
  have hNorm : Tendsto (fun lag => ‖f lag - f 0‖) (𝓝[>] 0) (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => f 0) (𝓝 0) (𝓝 (f 0)) := tendsto_const_nhds
    have h := (hf.tendsto.sub hConst).norm
    simpa only [sub_self, norm_zero] using h.mono_left nhdsWithin_le_nhds
  have hMoving : Tendsto (fun lag => F lag - G lag) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hsT)] with lag hlag using hDiff lag hlag
    · simpa only [zero_mul] using hNorm.mul_const ‖e‖
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, F] using hMoving.add hFixed

end YangMillsGlobal

end
