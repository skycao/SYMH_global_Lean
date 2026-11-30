/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PhasedMehler
public import YangMillsGlobal.Heat.StationaryMehlerInitialTrace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Module
import YangMillsGlobal.Heat.StationaryComparison

/-! # Phased stationary Mehler kernel -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

section PhasedStationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- J(u, v) = (v, −u) on E², so that Rot(X) = J ∘ diag(X) = diag(X) ∘ J. -/
@[expose] noncomputable def blockJ (w : OneFormVal E) : OneFormVal E :=
  rotBlock LinearMap.id w

theorem rotBlock_blockJ (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlock T (blockJ w) = blockJ (rotBlock T w) := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [blockJ]

/-- diag(X) = −ν J on a ν-eigenvector of Rot(X) (needed for the equation, not for the trace). -/
theorem diagBlock_eq_neg_smul_blockJ {T : E →ₗ[ℝ] E} {ν : ℝ} {w : OneFormVal E}
    (h : rotBlock T w = ν • w) : diagBlock T w = -(ν • blockJ w) := by
  have h0 := congrArg (fun z : OneFormVal E => z 0) h
  have h1 := congrArg (fun z : OneFormVal E => z 1) h
  simp only [rotBlock_apply_zero, rotBlock_apply_one, PiLp.smul_apply] at h0 h1
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [blockJ, ← h1]
  · simp [blockJ, h0]

/-- Re/Im of the PR's scalar phased kernel. -/
theorem mehlerPhase_re (lam s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    (mehlerPhase lam s y t x).re =
      mehlerKernel lam (t - s) (x - y) * Real.cos (lam / 2 * (x 0 * y 1 - x 1 * y 0)) := by
  rw [mehlerPhase, mul_comm Complex.I, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem mehlerPhase_im (lam s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    (mehlerPhase lam s y t x).im =
      mehlerKernel lam (t - s) (x - y) * Real.sin (lam / 2 * (x 0 * y 1 - x 1 * y 0)) := by
  rw [mehlerPhase, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Translated scalar trace: ∫ 𝔪_λ(t − s, x − y) g(x) dx → g(y) as t ↓ s. -/
theorem tendsto_integral_mehlerKernel_sub_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (lam s : ℝ) (y : Fin 2 → ℝ)
    {g : (Fin 2 → ℝ) → F} (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun t => ∫ x, mehlerKernel lam (t - s) (x - y) • g x) (𝓝[>] s) (𝓝 (g y)) := by
  have hg' : Continuous fun z : Fin 2 → ℝ => g (z + y) :=
    hg.comp (continuous_id.add continuous_const)
  have hshift : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => t - s) := continuous_id.sub continuous_const
      simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show s < t from ht)
  have h : Tendsto (fun t => ∫ z, mehlerKernel lam (t - s) z • g (z + y)) (𝓝[>] s)
      (𝓝 (g y)) := by
    simpa only [Function.comp_def, zero_add] using
      (tendsto_integral_mehlerKernel_smul lam hg' fun z => hM (z + y)).comp hshift
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change (∫ z, mehlerKernel lam (t - s) z • g (z + y)) =
    ∫ x, mehlerKernel lam (t - s) (x - y) • g x
  have hsh := integral_add_right_eq_self (μ := volume)
    (fun x => mehlerKernel lam (t - s) (x - y) • g x) y
  simp only [add_sub_cancel_right] at hsh
  exact hsh

variable [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
  (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

/-- Real form of 𝔰_X^{F,θ}(s, y; t, x) (Def `s_B_eq` L5420–5421, formula L5462):
Σᵢ e^{2νᵢ(t−s)} 𝔪_{νᵢ}(t−s, x−y) ⟨bᵢ, ·⟩ (cos(νᵢφ) bᵢ − sin(νᵢφ) J bᵢ),
φ = (x₁y₂ − x₂y₁)/2; i.e. exp(2(t−s)Rot X) ∘ exp(φ diag X) ∘ 𝔰_X(t−s, x−y). -/
@[expose] noncomputable def stationaryMehlerFTheta (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) : OneFormVal E →L[ℝ] OneFormVal E :=
  ∑ i, (Real.exp (2 * rotEigVal T hT i * (t - s)) *
      mehlerKernel (rotEigVal T hT i) (t - s) (x - y)) •
    (innerSL ℝ (rotEigBasis T hT i)).smulRight
      (Real.cos (rotEigVal T hT i / 2 * (x 0 * y 1 - x 1 * y 0)) • rotEigBasis T hT i -
        Real.sin (rotEigVal T hT i / 2 * (x 0 * y 1 - x 1 * y 0)) •
          blockJ (rotEigBasis T hT i))

theorem stationaryMehlerFTheta_apply (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    stationaryMehlerFTheta T hT s y t x w =
      ∑ i, (Real.exp (2 * rotEigVal T hT i * (t - s)) *
          mehlerKernel (rotEigVal T hT i) (t - s) (x - y)) •
        (inner ℝ (rotEigBasis T hT i) w •
          (Real.cos (rotEigVal T hT i / 2 * (x 0 * y 1 - x 1 * y 0)) • rotEigBasis T hT i -
            Real.sin (rotEigVal T hT i / 2 * (x 0 * y 1 - x 1 * y 0)) •
              blockJ (rotEigBasis T hT i))) := by
  simp only [stationaryMehlerFTheta, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- (L5374 analogue) at the pole (0, 0) the phased kernel is 𝔰_X^F. -/
theorem stationaryMehlerFTheta_zero_pole (t : ℝ) (x : Fin 2 → ℝ) :
    stationaryMehlerFTheta T hT 0 0 t x = stationaryMehlerF T hT t x := by
  simp [stationaryMehlerFTheta, stationaryMehlerF]

/-- Conjugate pairing / real-codomain identity: the real column on bᵢ is
e^{2νᵢτ} Re(𝔪^θ_{νᵢ} · (bᵢ + i J bᵢ)). -/
theorem stationaryMehlerFTheta_rotEigBasis (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) (i : Fin (Module.finrank ℝ (OneFormVal E))) :
    stationaryMehlerFTheta T hT s y t x (rotEigBasis T hT i) =
      Real.exp (2 * rotEigVal T hT i * (t - s)) •
        ((mehlerPhase (rotEigVal T hT i) s y t x).re • rotEigBasis T hT i -
          (mehlerPhase (rotEigVal T hT i) s y t x).im • blockJ (rotEigBasis T hT i)) := by
  have hon := orthonormal_iff_ite.mp (rotEigBasis T hT).orthonormal
  rw [stationaryMehlerFTheta_apply, Finset.sum_eq_single i]
  · rw [hon, ite_eq_left rfl, one_smul, mehlerPhase_re, mehlerPhase_im]
    module
  · intro j _ hji
    rw [hon, ite_eq_right hji, zero_smul, smul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- Weak initial trace at an arbitrary pole: 𝔰_X^{F,θ}(s, y; s, ·) = δ_y Id (L5421). -/
theorem tendsto_integral_stationaryMehlerFTheta {φ : (Fin 2 → ℝ) → OneFormVal E}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (s : ℝ) (y : Fin 2 → ℝ) :
    Tendsto (fun t => ∫ x, stationaryMehlerFTheta T hT s y t x (φ x)) (𝓝[>] s)
      (𝓝 (φ y)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set b := rotEigBasis T hT
  set ν := rotEigVal T hT
  let h (i : Fin (Module.finrank ℝ (OneFormVal E))) (x : Fin 2 → ℝ) : OneFormVal E :=
    inner ℝ (b i) (φ x) • (Real.cos (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • b i -
      Real.sin (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • blockJ (b i))
  have hh (i : Fin (Module.finrank ℝ (OneFormVal E))) : Continuous (h i) := by
    have hang : Continuous fun x : Fin 2 → ℝ => ν i / 2 * (x 0 * y 1 - x 1 * y 0) := by
      fun_prop
    have hc : Continuous fun x : Fin 2 → ℝ =>
        Real.cos (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • b i :=
      (Real.continuous_cos.comp hang).smul continuous_const
    have hs : Continuous fun x : Fin 2 → ℝ =>
        Real.sin (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • blockJ (b i) :=
      (Real.continuous_sin.comp hang).smul continuous_const
    have hin : Continuous fun x => inner ℝ (b i) (φ x) :=
      (continuous_const : Continuous fun _ : Fin 2 → ℝ => b i).inner hφ
    exact hin.smul (hc.sub hs)
  have hhM (i : Fin (Module.finrank ℝ (OneFormVal E))) (x : Fin 2 → ℝ) :
      ‖h i x‖ ≤ C * (1 + ‖blockJ (b i)‖) := by
    have hb1 : ‖b i‖ = 1 := (rotEigBasis T hT).orthonormal.1 i
    have hin : ‖inner ℝ (b i) (φ x)‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hb1, one_mul]; exact hC x)
    have hrot : ‖Real.cos (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • b i -
        Real.sin (ν i / 2 * (x 0 * y 1 - x 1 * y 0)) • blockJ (b i)‖ ≤
        1 + ‖blockJ (b i)‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, hb1, mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    rw [norm_smul]
    exact mul_le_mul hin hrot (norm_nonneg _) hC0
  have hexp (i : Fin (Module.finrank ℝ (OneFormVal E))) :
      Tendsto (fun t : ℝ => Real.exp (2 * ν i * (t - s))) (𝓝[>] s) (𝓝 1) := by
    have hc : Continuous fun t : ℝ => Real.exp (2 * ν i * (t - s)) := by fun_prop
    simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
  have hsum := tendsto_finsetSum Finset.univ fun i _ =>
    (hexp i).smul (tendsto_integral_mehlerKernel_sub_smul (ν i) s y (hh i) (hhM i))
  have hy (i : Fin (Module.finrank ℝ (OneFormVal E))) : h i y = inner ℝ (b i) (φ y) • b i := by
    have : y 0 * y 1 - y 1 * y 0 = 0 := by ring
    simp only [h, this, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero]
  have hlim : (∑ i, (1 : ℝ) • h i y) = φ y := by
    simpa only [one_smul, hy] using (rotEigBasis T hT).sum_repr' (φ y)
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
  have hτ : 0 < t - s := sub_pos.2 ht
  have hint (i : Fin (Module.finrank ℝ (OneFormVal E))) :
      Integrable fun x => mehlerKernel (ν i) (t - s) (x - y) • h i x := by
    have hg : Continuous fun z : Fin 2 → ℝ => h i (z + y) :=
      (hh i).comp (continuous_id.add continuous_const)
    have hI := (integrable_mehlerKernel_smul (ν i) hτ hg fun z => hhM i (z + y)).comp_sub_right y
    refine hI.congr (ae_of_all _ fun x => ?_)
    simp only [sub_add_cancel]
  have hRHS : (∫ x, stationaryMehlerFTheta T hT s y t x (φ x)) =
      ∫ x, ∑ i, Real.exp (2 * ν i * (t - s)) •
        (mehlerKernel (ν i) (t - s) (x - y) • h i x) :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [stationaryMehlerFTheta_apply, mul_smul]
      rfl)
  rw [hRHS, integral_finsetSum Finset.univ
    (f := fun i x => Real.exp (2 * ν i * (t - s)) •
      (mehlerKernel (ν i) (t - s) (x - y) • h i x))
    (fun i _ => (hint i).smul (Real.exp (2 * ν i * (t - s))))]
  simp only [integral_smul]

/-! ## Isometry and norm bounds for the stationary phase -/

omit [FiniteDimensional ℝ E] in
theorem blockJ_smul [FiniteDimensional ℝ E] (c : ℝ) (w : OneFormVal E) :
    blockJ (c • w) = c • blockJ w :=
  rotBlock_smul _ c w

omit [FiniteDimensional ℝ E] in
theorem blockJ_sum [FiniteDimensional ℝ E] {ι : Type*} (S : Finset ι) (f : ι → OneFormVal E) :
    blockJ (∑ i ∈ S, f i) = ∑ i ∈ S, blockJ (f i) := rotBlock_sum _ S f

omit [FiniteDimensional ℝ E] in
theorem blockJ_blockJ [FiniteDimensional ℝ E] (w : OneFormVal E) : blockJ (blockJ w) = -w := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [blockJ]

omit [FiniteDimensional ℝ E] in
theorem inner_blockJ_left [FiniteDimensional ℝ E] (w z : OneFormVal E) :
    inner ℝ (blockJ w) z = -inner ℝ w (blockJ z) := by
  simp only [blockJ, PiLp.inner_apply, Fin.sum_univ_two, rotBlock_apply_zero,
    rotBlock_apply_one, LinearMap.id_apply, inner_neg_left, inner_neg_right]
  ring

theorem norm_blockJ (w : OneFormVal E) : ‖blockJ w‖ = ‖w‖ := by
  have h : ‖blockJ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_blockJ_left,
      blockJ_blockJ, inner_neg_right, neg_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Spectral multiplier f(Rot X) in the eigenbasis of Rot X. -/
@[expose] noncomputable def rotSpec (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (f : ℝ → ℝ) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  ∑ i, f (rotEigVal T hT i) • (innerSL ℝ (rotEigBasis T hT i)).smulRight (rotEigBasis T hT i)

/-- The real phase rotation exp(a·diag X) in the eigenbasis (same terms as in
`stationaryMehlerFTheta`, with angle νᵢ·a). -/
@[expose] noncomputable def phaseRot (T : E →ₗ[ℝ] E)
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (a : ℝ) :
    OneFormVal E →L[ℝ] OneFormVal E :=
  ∑ i, (innerSL ℝ (rotEigBasis T hT i)).smulRight
    (Real.cos (rotEigVal T hT i * a) • rotEigBasis T hT i -
      Real.sin (rotEigVal T hT i * a) • blockJ (rotEigBasis T hT i))

theorem rotSpec_apply (f : ℝ → ℝ) (w : OneFormVal E) :
    rotSpec T hT f w =
      ∑ i, f (rotEigVal T hT i) • (inner ℝ (rotEigBasis T hT i) w • rotEigBasis T hT i) := by
  simp only [rotSpec, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem phaseRot_apply (a : ℝ) (w : OneFormVal E) :
    phaseRot T hT a w =
      ∑ i, inner ℝ (rotEigBasis T hT i) w •
        (Real.cos (rotEigVal T hT i * a) • rotEigBasis T hT i -
          Real.sin (rotEigVal T hT i * a) • blockJ (rotEigBasis T hT i)) := by
  simp only [phaseRot, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

theorem phaseRot_rotEigBasis (a : ℝ) (i : Fin (Module.finrank ℝ (OneFormVal E))) :
    phaseRot T hT a (rotEigBasis T hT i) =
      Real.cos (rotEigVal T hT i * a) • rotEigBasis T hT i -
        Real.sin (rotEigVal T hT i * a) • blockJ (rotEigBasis T hT i) := by
  have hon := orthonormal_iff_ite.mp (rotEigBasis T hT).orthonormal
  rw [phaseRot_apply, Finset.sum_eq_single i]
  · rw [hon, ite_eq_left rfl, one_smul]
  · intro j _ hji
    rw [hon, ite_eq_right hji, zero_smul]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- Factorization: 𝔰^{F,θ}(s,y;t,x) = exp(φ diag X) ∘ 𝔰^F(t−s, x−y), φ = (x₀y₁−x₁y₀)/2. -/
theorem stationaryMehlerFTheta_eq_comp (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    stationaryMehlerFTheta T hT s y t x =
      (phaseRot T hT ((x 0 * y 1 - x 1 * y 0) / 2)).comp
        (stationaryMehlerF T hT (t - s) (x - y)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, stationaryMehlerF_apply, stationaryMehlerFTheta_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, phaseRot_rotEigBasis,
    show rotEigVal T hT i / 2 * (x 0 * y 1 - x 1 * y 0) =
      rotEigVal T hT i * ((x 0 * y 1 - x 1 * y 0) / 2) by ring]

/-! ### Spectral multipliers commute with J -/

theorem inner_rotEigBasis_rotSpec (f : ℝ → ℝ) (i : Fin (Module.finrank ℝ (OneFormVal E)))
    (w : OneFormVal E) :
    inner ℝ (rotEigBasis T hT i) (rotSpec T hT f w) =
      f (rotEigVal T hT i) * inner ℝ (rotEigBasis T hT i) w := by
  have hon := orthonormal_iff_ite.mp (rotEigBasis T hT).orthonormal
  rw [rotSpec_apply, inner_sum, Finset.sum_eq_single i]
  · simp [inner_smul_right]
  · intro j _ hji
    simp [inner_smul_right, hon, hji.symm]
  · exact fun hi => absurd (Finset.mem_univ i) hi

theorem rotSpec_comp (f g : ℝ → ℝ) (w : OneFormVal E) :
    rotSpec T hT f (rotSpec T hT g w) = rotSpec T hT (fun ν => f ν * g ν) w := by
  rw [rotSpec_apply hT f (rotSpec T hT g w), rotSpec_apply hT (fun ν => f ν * g ν) w]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_rotEigBasis_rotSpec hT, smul_smul, mul_assoc]

theorem inner_rotSpec_symm (f : ℝ → ℝ) (w z : OneFormVal E) :
    inner ℝ (rotSpec T hT f w) z = inner ℝ w (rotSpec T hT f z) := by
  have key (u v : OneFormVal E) : inner ℝ (rotSpec T hT f u) v =
      ∑ i, f (rotEigVal T hT i) *
        (inner ℝ (rotEigBasis T hT i) u * inner ℝ (rotEigBasis T hT i) v) := by
    rw [rotSpec_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
  rw [key, real_inner_comm, key]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- J b_j is again a ν_j-eigenvector: ⟨b_i, J b_j⟩ = 0 unless ν_i = ν_j (L5463 phase). -/
theorem inner_rotEigBasis_blockJ_eq_zero {i j : Fin (Module.finrank ℝ (OneFormVal E))}
    (hne : rotEigVal T hT i ≠ rotEigVal T hT j) :
    inner ℝ (rotEigBasis T hT i) (blockJ (rotEigBasis T hT j)) = 0 := by
  have h := inner_rotBlock_of_skew hT (rotEigBasis T hT i) (blockJ (rotEigBasis T hT j))
  rw [rotBlock_rotEigBasis hT i, rotBlock_blockJ, rotBlock_rotEigBasis hT j, blockJ_smul,
    real_inner_smul_left, real_inner_smul_right] at h
  have h2 : (rotEigVal T hT i - rotEigVal T hT j) *
      inner ℝ (rotEigBasis T hT i) (blockJ (rotEigBasis T hT j)) = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

theorem rotSpec_blockJ_rotEigBasis (f : ℝ → ℝ) (j : Fin (Module.finrank ℝ (OneFormVal E))) :
    rotSpec T hT f (blockJ (rotEigBasis T hT j)) =
      f (rotEigVal T hT j) • blockJ (rotEigBasis T hT j) := by
  rw [rotSpec_apply]
  have h (i : Fin (Module.finrank ℝ (OneFormVal E))) :
      f (rotEigVal T hT i) •
          (inner ℝ (rotEigBasis T hT i) (blockJ (rotEigBasis T hT j)) • rotEigBasis T hT i) =
        f (rotEigVal T hT j) •
          (inner ℝ (rotEigBasis T hT i) (blockJ (rotEigBasis T hT j)) • rotEigBasis T hT i) := by
    by_cases hij : rotEigVal T hT i = rotEigVal T hT j
    · rw [hij]
    · rw [inner_rotEigBasis_blockJ_eq_zero hT hij]
      simp
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum,
    (rotEigBasis T hT).sum_repr']

theorem blockJ_rotSpec (f : ℝ → ℝ) (w : OneFormVal E) :
    blockJ (rotSpec T hT f w) = rotSpec T hT f (blockJ w) := by
  refine InnerProductSpace.ext_inner_left_basis (rotEigBasis T hT).toBasis fun j => ?_
  simp only [OrthonormalBasis.coe_toBasis]
  have e1 := inner_blockJ_left (rotEigBasis T hT j) (rotSpec T hT f w)
  have e2 := inner_blockJ_left (rotEigBasis T hT j) w
  have e3 := inner_rotSpec_symm hT f (blockJ (rotEigBasis T hT j)) w
  rw [rotSpec_blockJ_rotEigBasis hT, real_inner_smul_left, e2] at e3
  rw [inner_rotEigBasis_rotSpec]
  linarith

theorem inner_rotSpec_blockJ_self (h : ℝ → ℝ) (w : OneFormVal E) :
    inner ℝ (rotSpec T hT h w) (blockJ w) = 0 := by
  have e1 := inner_rotSpec_symm hT h w (blockJ w)
  have e2 := inner_blockJ_left w (rotSpec T hT h w)
  have e3 := real_inner_comm (blockJ w) (rotSpec T hT h w)
  rw [← blockJ_rotSpec hT] at e1
  linarith

theorem inner_rotSpec_blockJ_rotSpec (f g : ℝ → ℝ) (w : OneFormVal E) :
    inner ℝ (rotSpec T hT f w) (blockJ (rotSpec T hT g w)) = 0 := by
  rw [blockJ_rotSpec hT, ← inner_rotSpec_symm hT g, rotSpec_comp hT]
  exact inner_rotSpec_blockJ_self hT _ w

theorem norm_sq_rotSpec (f : ℝ → ℝ) (w : OneFormVal E) :
    ‖rotSpec T hT f w‖ ^ 2 =
      ∑ i, (f (rotEigVal T hT i) * inner ℝ (rotEigBasis T hT i) w) ^ 2 := by
  rw [rotSpec_apply]
  simp only [smul_smul]
  exact norm_sq_orthonormalBasis_sum _ _

theorem phaseRot_eq (a : ℝ) (w : OneFormVal E) :
    phaseRot T hT a w =
      rotSpec T hT (fun ν => Real.cos (ν * a)) w -
        blockJ (rotSpec T hT (fun ν => Real.sin (ν * a)) w) := by
  rw [phaseRot_apply, rotSpec_apply, rotSpec_apply, blockJ_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blockJ_smul, blockJ_smul]
  module

/-- The phase rotation exp(a·diag X) is a real isometry (the phase has modulus one). -/
theorem norm_phaseRot_apply (a : ℝ) (w : OneFormVal E) : ‖phaseRot T hT a w‖ = ‖w‖ := by
  have hw : ‖w‖ ^ 2 = ∑ i, inner ℝ (rotEigBasis T hT i) w ^ 2 := by
    conv_lhs => rw [← (rotEigBasis T hT).sum_repr' w]
    exact norm_sq_orthonormalBasis_sum _ _
  have h : ‖phaseRot T hT a w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [phaseRot_eq, norm_sub_sq_real, inner_rotSpec_blockJ_rotSpec hT, norm_blockJ,
      norm_sq_rotSpec, norm_sq_rotSpec, hw, mul_zero, sub_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Real form of the L5463 estimate: ‖𝔰_X^{F,θ}(s,y;t,x) w‖ ≤ e^{2K(t−s)} p(t−s, x−y) ‖w‖. -/
theorem norm_stationaryMehlerFTheta_apply_le {s t : ℝ} (hst : s < t) (y x : Fin 2 → ℝ)
    (w : OneFormVal E) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u : E, ‖T u‖ ≤ K * ‖u‖) :
    ‖stationaryMehlerFTheta T hT s y t x w‖ ≤
      Real.exp (2 * K * (t - s)) * mehlerKernel 0 (t - s) (x - y) * ‖w‖ := by
  rw [stationaryMehlerFTheta_eq_comp, ContinuousLinearMap.comp_apply, norm_phaseRot_apply]
  exact norm_stationaryMehlerF_apply_le hT (sub_pos.2 hst) (x - y) w hK0 hK

/-- Operator-norm form, with K = ‖X‖_op. -/
theorem norm_stationaryMehlerFTheta_le {s t : ℝ} (hst : s < t) (y x : Fin 2 → ℝ) :
    ‖stationaryMehlerFTheta T hT s y t x‖ ≤
      Real.exp (2 * ‖LinearMap.toContinuousLinearMap T‖ * (t - s)) *
        mehlerKernel 0 (t - s) (x - y) :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_pos (Real.exp_pos _) (mehlerKernel_pos 0 (sub_pos.2 hst) _)).le
    fun w => norm_stationaryMehlerFTheta_apply_le hT hst y x w (norm_nonneg _)
      fun u => (LinearMap.toContinuousLinearMap T).le_opNorm u

/-! ### Adjoint of the phased kernel under spatial exchange -/

theorem phaseRot_neg_apply (a : ℝ) (w : OneFormVal E) :
    phaseRot T hT (-a) w =
      rotSpec T hT (fun ν => Real.cos (ν * a)) w +
        blockJ (rotSpec T hT (fun ν => Real.sin (ν * a)) w) := by
  have hc : rotSpec T hT (fun ν => Real.cos (ν * -a)) w =
      rotSpec T hT (fun ν => Real.cos (ν * a)) w := by
    simp only [mul_neg, Real.cos_neg]
  have hs : rotSpec T hT (fun ν => Real.sin (ν * -a)) w =
      -rotSpec T hT (fun ν => Real.sin (ν * a)) w := by
    rw [rotSpec_apply, rotSpec_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_neg, Real.sin_neg, neg_smul]
  have hJ : blockJ (-rotSpec T hT (fun ν => Real.sin (ν * a)) w) =
      -blockJ (rotSpec T hT (fun ν => Real.sin (ν * a)) w) := by
    simpa using blockJ_smul (-1) (rotSpec T hT (fun ν => Real.sin (ν * a)) w)
  rw [phaseRot_eq, hc, hs, hJ, sub_neg_eq_add]

/-- The phase rotation `exp(a·diag X)` has adjoint `exp(−a·diag X)`. -/
theorem inner_phaseRot_left (a : ℝ) (w z : OneFormVal E) :
    inner ℝ (phaseRot T hT a w) z = inner ℝ w (phaseRot T hT (-a) z) := by
  rw [phaseRot_eq, phaseRot_neg_apply, inner_sub_left, inner_add_right,
    inner_rotSpec_symm hT, inner_blockJ_left, inner_rotSpec_symm hT, blockJ_rotSpec hT]
  ring

theorem rotSpec_phaseRot (f : ℝ → ℝ) (a : ℝ) (w : OneFormVal E) :
    rotSpec T hT f (phaseRot T hT a w) = phaseRot T hT a (rotSpec T hT f w) := by
  rw [phaseRot_eq, phaseRot_eq, map_sub, ← blockJ_rotSpec hT]
  simp only [rotSpec_comp, mul_comm]

theorem stationaryMehlerF_eq_rotSpec (t : ℝ) (x : Fin 2 → ℝ) :
    stationaryMehlerF T hT t x =
      rotSpec T hT (fun ν => Real.exp (2 * ν * t) * mehlerKernel ν t x) := rfl

theorem mehlerKernel_sub_comm (lam τ : ℝ) (x y : Fin 2 → ℝ) :
    mehlerKernel lam τ (y - x) = mehlerKernel lam τ (x - y) := by
  have hsq : planeSq (y - x) = planeSq (x - y) := by
    simp only [planeSq, Pi.sub_apply]; ring
  unfold mehlerKernel
  rw [hsq]

/-- Real inner-product form of the spatial-exchange adjoint identity:
`⟨𝔰^{F,θ}(s,y;t,x) w, z⟩ = ⟨w, 𝔰^{F,θ}(s,x;t,y) z⟩` (same time lag, phase reversed). -/
theorem inner_stationaryMehlerFTheta_swap (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ)
    (w z : OneFormVal E) :
    inner ℝ (stationaryMehlerFTheta T hT s y t x w) z =
      inner ℝ w (stationaryMehlerFTheta T hT s x t y z) := by
  have hphase : (y 0 * x 1 - y 1 * x 0) / 2 = -((x 0 * y 1 - x 1 * y 0) / 2) := by ring
  rw [stationaryMehlerFTheta_eq_comp, stationaryMehlerFTheta_eq_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_phaseRot_left hT,
    stationaryMehlerF_eq_rotSpec, stationaryMehlerF_eq_rotSpec, inner_rotSpec_symm hT,
    rotSpec_phaseRot hT, hphase]
  simp only [mehlerKernel_sub_comm]

theorem adjoint_stationaryMehlerFTheta (s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    ContinuousLinearMap.adjoint (stationaryMehlerFTheta T hT s y t x) =
      stationaryMehlerFTheta T hT s x t y :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2
    (fun w z => inner_stationaryMehlerFTheta_swap hT s x t y w z)).symm

end PhasedStationary

end YangMillsGlobal

end
