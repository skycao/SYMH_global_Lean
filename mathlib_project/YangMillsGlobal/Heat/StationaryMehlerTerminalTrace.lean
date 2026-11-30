/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerPhased
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Upper endpoint of the phased Mehler pairing -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
  (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

/-- Reflecting the spatial source across the terminal point preserves both the
lag-displacement and the angle in the exact phased Mehler formula. -/
theorem stationaryMehlerFTheta_reflect_terminal (s t : ℝ) (z x : Fin 2 → ℝ) :
    stationaryMehlerFTheta T hT s z t x =
      stationaryMehlerFTheta T hT 0 x (t - s) (x + x - z) := by
  have hd : x + x - z - x = x - z := by abel
  have hangle : (x + x - z) 0 * x 1 - (x + x - z) 1 * x 0 =
      x 0 * z 1 - x 1 * z 0 := by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp only [stationaryMehlerFTheta, sub_zero, hd, hangle]

private theorem continuous_stationaryMehlerFTheta_source_apply (s t : ℝ) (x : Fin 2 → ℝ)
    {φ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ) :
    Continuous (fun z => stationaryMehlerFTheta T hT s z t x (φ z)) := by
  simp only [stationaryMehlerFTheta_apply, mehlerKernel]
  exact continuous_finsetSum _ fun i _ => by
    let b := rotEigBasis T hT i
    let angle (z : Fin 2 → ℝ) := rotEigVal T hT i / 2 * (x 0 * z 1 - x 1 * z 0)
    have hd : Continuous (fun z : Fin 2 → ℝ => planeSq (x - z)) :=
      continuous_planeSq.comp (continuous_const.sub continuous_id)
    have hangle : Continuous angle := by unfold angle; fun_prop
    have hscale : Continuous (fun z : Fin 2 → ℝ =>
        Real.exp (2 * rotEigVal T hT i * (t - s)) *
          (mehlerAmp (rotEigVal T hT i) (t - s) *
            Real.exp (-(mehlerRate (rotEigVal T hT i) (t - s) * planeSq (x - z))))) :=
      continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul hd).neg))
    have hInner : Continuous (fun z => inner ℝ b (φ z)) :=
      (continuous_const : Continuous (fun _ : Fin 2 → ℝ => b)).inner hφ
    have hcos : Continuous (fun z => Real.cos (angle z) • b) :=
      (Real.continuous_cos.comp hangle).smul continuous_const
    have hsin : Continuous (fun z => Real.sin (angle z) • blockJ b) :=
      (Real.continuous_sin.comp hangle).smul continuous_const
    exact hscale.smul (hInner.smul (hcos.sub hsin))

private theorem integrable_stationaryMehlerFTheta_source_apply (s t : ℝ) (x : Fin 2 → ℝ)
    {φ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => stationaryMehlerFTheta T hT s z t x (φ z)) :=
  (continuous_stationaryMehlerFTheta_source_apply hT s t x hφ).integrable_of_hasCompactSupport
    (hφc.mono fun z hz hzero => hz (by
      change stationaryMehlerFTheta T hT s z t x (φ z) = 0
      rw [hzero, map_zero]))

/-- Weak terminal trace of the actual phased kernel paired against a fixed
compactly supported continuous vector field. -/
theorem tendsto_integral_inner_stationaryMehlerFTheta_adjoint_fixed
    {φ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (t : ℝ) (x : Fin 2 → ℝ) (e : OneFormVal E) :
    Tendsto (fun s => ∫ z, inner ℝ (φ z) ((stationaryMehlerFTheta T hT s z t x).adjoint e))
      (𝓝[<] t) (𝓝 (inner ℝ (φ x) e)) := by
  let R (z : Fin 2 → ℝ) := x + x - z
  have hRx : R x = x := by dsimp [R]; abel
  have hRR (z : Fin 2 → ℝ) : R (R z) = z := by dsimp [R]; abel
  have hRc : Continuous R := continuous_const.sub continuous_id
  have hφRc : HasCompactSupport (φ ∘ R) := by
    have hC := hφc.image hRc
    refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
    intro z hz
    exact ⟨R z, subset_closure hz, hRR z⟩
  have hLag : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
      simpa only [sub_self] using (h.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact sub_pos.mpr hs
  have hTrace := (tendsto_integral_stationaryMehlerFTheta hT (hφ.comp hRc) hφRc 0 x).comp hLag
  have hVec : Tendsto (fun s => ∫ z, stationaryMehlerFTheta T hT s z t x (φ z))
      (𝓝[<] t) (𝓝 (φ x)) := by
    change Tendsto (fun s => ∫ z, stationaryMehlerFTheta T hT 0 x (t - s) z (φ (R z)))
      (𝓝[<] t) (𝓝 (φ (R x))) at hTrace
    rw [hRx] at hTrace
    refine hTrace.congr' (Eventually.of_forall fun s => ?_)
    let f (z : Fin 2 → ℝ) := stationaryMehlerFTheta T hT s z t x (φ z)
    calc
      _ = ∫ z, f ((-z) + (x + x)) := integral_congr_ae (ae_of_all _ fun z => by
        have hR : (-z) + (x + x) = R z := by dsimp only [R]; abel
        change _ = f ((-z) + (x + x))
        rw [hR]
        change _ = stationaryMehlerFTheta T hT s (R z) t x (φ (R z))
        rw [stationaryMehlerFTheta_reflect_terminal hT s t (R z) x,
          show x + x - R z = z from hRR z])
      _ = ∫ z, f (z + (x + x)) := by
        have h := Measure.integral_comp_smul volume (fun z => f (z + (x + x))) (-1 : ℝ)
        rw [Module.finrank_fin_fun] at h
        norm_num [neg_smul] at h
        exact h
      _ = ∫ z, f z := integral_add_right_eq_self f (x + x)
  refine ((continuous_id.inner continuous_const : Continuous (fun v => inner ℝ v e)).tendsto
    (φ x)).comp hVec |>.congr' (Eventually.of_forall fun s => ?_)
  have hi := integrable_stationaryMehlerFTheta_source_apply hT s t x hφ hφc
  simp only [Function.comp_apply, id_eq, ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm, ← integral_inner hi e]
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_comm _ _)

private theorem norm_integral_inner_stationaryMehlerFTheta_sub_le
    {s t : ℝ} (hst : s < t) (x : Fin 2 → ℝ) (e : OneFormVal E)
    {φ ψ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    {η : ℝ} (hη : ∀ z, ‖φ z - ψ z‖ ≤ η) :
    ‖(∫ z, inner ℝ (φ z) ((stationaryMehlerFTheta T hT s z t x).adjoint e)) -
      (∫ z, inner ℝ (ψ z) ((stationaryMehlerFTheta T hT s z t x).adjoint e))‖ ≤
        η * (Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s)) * ‖e‖) := by
  let A := Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s))
  let g (z : Fin 2 → ℝ) := mehlerKernel 0 (t - s) (x - z)
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hGauss : Integrable (mehlerKernel 0 (t - s)) := by
    simpa only [smul_eq_mul, mul_one] using
      (integrable_mehlerKernel_smul 0 hτ
        (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (1 : ℝ)))
        (M := 1) (fun _ => by simp))
  have hg : Integrable g :=
    (hGauss.comp_sub_right x).congr (ae_of_all _ fun z => mehlerKernel_sub_comm 0 (t - s) x z)
  have hIntg : ∫ z, g z = 1 := by
    have hShift := integral_add_right_eq_self (μ := volume) (mehlerKernel 0 (t - s)) (-x)
    calc
      _ = ∫ z, mehlerKernel 0 (t - s) (z - x) :=
        integral_congr_ae (ae_of_all _ fun z => mehlerKernel_sub_comm 0 (t - s) z x)
      _ = ∫ z, mehlerKernel 0 (t - s) z := by simpa only [sub_eq_add_neg] using hShift
      _ = 1 := by
        simp_rw [mehlerKernel_zero]
        rw [integral_const_mul, integral_exp_neg_mul_planeSq (by positivity :
          0 < 1 / (4 * (t - s)))]
        field_simp [Real.pi_ne_zero, ne_of_gt hτ]
  simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [← integral_sub
    ((integrable_stationaryMehlerFTheta_source_apply hT s t x hφ hφc).inner_const e)
    ((integrable_stationaryMehlerFTheta_source_apply hT s t x hψ hψc).inner_const e)]
  calc
    _ ≤ ∫ z, (η * (A * ‖e‖)) * g z := by
      refine norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun z => ?_)
      simp only [← inner_sub_left, ← map_sub, Real.norm_eq_abs]
      have hpos : 0 ≤ A * g z :=
        mul_nonneg (Real.exp_pos _).le (mehlerKernel_pos 0 hτ _).le
      calc
        _ ≤ ‖stationaryMehlerFTheta T hT s z t x (φ z - ψ z)‖ * ‖e‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (A * g z * η) * ‖e‖ := by
          refine mul_le_mul_of_nonneg_right
            ((norm_stationaryMehlerFTheta_apply_le hT hst z x (φ z - ψ z)
              (norm_nonneg (LinearMap.toContinuousLinearMap T))
              (LinearMap.toContinuousLinearMap T).le_opNorm).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (hη z) hpos
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, hIntg, mul_one]

/-- The phased backward column has a uniform pairing bound for a bounded
compactly supported test field. -/
theorem norm_integral_inner_stationaryMehlerFTheta_adjoint_le
    {s t : ℝ} (hst : s < t) (x : Fin 2 → ℝ) (e : OneFormVal E)
    {φ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {η : ℝ} (hη : ∀ z, ‖φ z‖ ≤ η) :
    ‖∫ z, inner ℝ (φ z) ((stationaryMehlerFTheta T hT s z t x).adjoint e)‖ ≤
      η * (Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s)) * ‖e‖) := by
  let ψ : (Fin 2 → ℝ) → OneFormVal E := 0
  have hψ : Continuous ψ := continuous_const
  have hψc : HasCompactSupport ψ := HasCompactSupport.zero
  have hDiff (z : Fin 2 → ℝ) : ‖φ z - ψ z‖ ≤ η := by
    simpa only [ψ, Pi.zero_apply, sub_zero] using hη z
  have h := norm_integral_inner_stationaryMehlerFTheta_sub_le hT hst x e hφ hψ hφc hψc hDiff
  simpa only [ψ, Pi.zero_apply, inner_zero_left, integral_zero, sub_zero] using h

/-- Weak terminal trace of the actual phased kernel against jointly continuous
time slices with common compact spatial support on a closed slab. -/
theorem tendsto_integral_inner_stationaryMehlerFTheta_adjoint
    {a t : ℝ} (hat : a < t) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    {φ : ℝ → (Fin 2 → ℝ) → OneFormVal E}
    (hφ : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => φ p.1 p.2) (Icc a t ×ˢ univ))
    (hSupp : ∀ s ∈ Icc a t, tsupport (φ s) ⊆ K)
    (x : Fin 2 → ℝ) (e : OneFormVal E) :
    Tendsto (fun s => ∫ z, inner ℝ (φ s z) ((stationaryMehlerFTheta T hT s z t x).adjoint e))
      (𝓝[<] t) (𝓝 (inner ℝ (φ t x) e)) := by
  have ht : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have hC (s : ℝ) (hs : s ∈ Icc a t) : Continuous (φ s) :=
    hφ.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨hs, mem_univ z⟩)
  have hComp (s : ℝ) (hs : s ∈ Icc a t) : HasCompactSupport (φ s) :=
    hK.of_isClosed_subset isClosed_closure (hSupp s hs)
  let F (s : ℝ) := ∫ z, inner ℝ (φ s z) ((stationaryMehlerFTheta T hT s z t x).adjoint e)
  let F₀ (s : ℝ) := ∫ z, inner ℝ (φ t z) ((stationaryMehlerFTheta T hT s z t x).adjoint e)
  have hFixed : Tendsto F₀ (𝓝[<] t) (𝓝 (inner ℝ (φ t x) e)) :=
    tendsto_integral_inner_stationaryMehlerFTheta_adjoint_fixed hT (hC t ht) (hComp t ht) t x e
  have hUniform := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hφ.mono
      (prod_mono_right (subset_univ K))))
  have hErr : Tendsto (fun s => F s - F₀ s) (𝓝[<] t) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let C := Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - a)) * ‖e‖
    let η := ε / (C + 1)
    have hC0 : 0 ≤ C := by dsimp only [C]; positivity
    have hC1 : 0 < C + 1 := by positivity
    have hη : 0 < η := div_pos hε hC1
    obtain ⟨δ, hδ, hU⟩ := hUniform η hη
    have hLeft : ∀ᶠ s in 𝓝[<] t, a < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hat)
    have hDist : ∀ᶠ s in 𝓝[<] t, dist s t < δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)
    filter_upwards [self_mem_nhdsWithin, hLeft, hDist] with s (hst : s < t) hs hstδ
    have hsI : s ∈ Icc a t := ⟨hs.le, hst.le⟩
    have hClose (z : Fin 2 → ℝ) : ‖φ s z - φ t z‖ ≤ η := by
      by_cases hz : z ∈ K
      · exact (by
          simpa only [dist_eq_norm] using
            hU (s, z) ⟨hsI, hz⟩ (t, z) ⟨ht, hz⟩
              (by simpa only [dist_prod_same_right] using hstδ) : ‖φ s z - φ t z‖ < η).le
      · have hZero (u : ℝ) (hu : u ∈ Icc a t) : φ u z = 0 := by
          by_contra hn
          exact hz (hSupp u hu (subset_closure hn))
        rw [hZero s hsI, hZero t ht, sub_zero, norm_zero]
        exact hη.le
    have hExp :
        Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s)) * ‖e‖ ≤ C := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.le t)
        (mul_nonneg zero_le_two (norm_nonneg _)))
    rw [dist_zero_right]
    calc
      _ ≤ η * (Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s)) * ‖e‖) :=
        norm_integral_inner_stationaryMehlerFTheta_sub_le hT hst x e (hC s hsI) (hC t ht)
          (hComp s hsI) (hComp t ht) hClose
      _ ≤ η * C := mul_le_mul_of_nonneg_left hExp hη.le
      _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hη
      _ = ε := div_mul_cancel₀ _ hC1.ne'
  simpa only [zero_add, sub_add_cancel] using hErr.add hFixed

end YangMillsGlobal

end
