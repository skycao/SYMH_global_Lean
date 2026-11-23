module

public import YangMillsGlobal.Heat.PhasedMehler
public import YangMillsGlobal.Heat.StationaryMehlerInitialTrace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Module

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
  show (∫ z, mehlerKernel lam (t - s) z • g (z + y)) =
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
  simp only [stationaryMehlerFTheta, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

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

end PhasedStationary

end YangMillsGlobal

end
