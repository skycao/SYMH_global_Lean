/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerPhasedEquation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-! # The localized stationary model: phased equation and cutoff residual
The zero-pole equation (L5472–5477) gives the model half of the cutoff residual
(L5713–5720). The localized weak trace follows from the arbitrary-pole trace. -/

public section

open Filter
open scoped Topology

namespace YangMillsGlobal

/-! ## Plane calculus for a scalar cutoff times a vector field -/
section PlaneProduct
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem single_eq_smul_one (j : Fin 2) (r : ℝ) :
    (Pi.single j r : Fin 2 → ℝ) = r • Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private theorem hasDerivAt_single_line (x : Fin 2 → ℝ) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => x + Pi.single j s) (Pi.single j (1 : ℝ)) 0 := by
  have h : (fun s : ℝ => x + Pi.single j s) = fun s : ℝ => x + s • Pi.single j (1 : ℝ) :=
    funext fun s => by rw [single_eq_smul_one]
  rw [h]
  simpa only [id, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x

theorem planePartialV_eq_fderiv {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    planePartialV j f x = fderiv ℝ f x (Pi.single j 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_single_line x j)
    (by rw [Pi.single_zero, add_zero])).deriv

theorem contDiff_planePartialV {f : (Fin 2 → ℝ) → F} (hf : ContDiff ℝ 2 f) (j : Fin 2) :
    ContDiff ℝ 1 (planePartialV j f) := by
  have hd := hf.differentiable (by simp)
  rw [show planePartialV j f = fun z => fderiv ℝ f z (Pi.single j 1) from
    funext fun z => planePartialV_eq_fderiv (hd z) j]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem planePartialV_add {f g : (Fin 2 → ℝ) → F} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (j : Fin 2) (x : Fin 2 → ℝ) :
    planePartialV j (fun z => f z + g z) x = planePartialV j f x + planePartialV j g x := by
  have hl := (hasDerivAt_single_line x j).differentiableAt
  have h := ((hf _).comp (0 : ℝ) hl).hasDerivAt.add ((hg _).comp (0 : ℝ) hl).hasDerivAt
  simp only [Function.comp_def] at h
  exact h.deriv

theorem planePartialV_smul {χ : (Fin 2 → ℝ) → ℝ} {f : (Fin 2 → ℝ) → F}
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) (j : Fin 2) (x : Fin 2 → ℝ) :
    planePartialV j (fun z => χ z • f z) x =
      planePartial j χ x • f x + χ x • planePartialV j f x := by
  have hl := (hasDerivAt_single_line x j).differentiableAt
  have h := ((hχ _).comp (0 : ℝ) hl).hasDerivAt.smul ((hf _).comp (0 : ℝ) hl).hasDerivAt
  simp only [Function.comp_def, Pi.single_zero, add_zero] at h
  exact h.deriv.trans (add_comm _ _)

theorem planeAngularV_smul {χ : (Fin 2 → ℝ) → ℝ} {f : (Fin 2 → ℝ) → F}
    (hχ : Differentiable ℝ χ) (hf : Differentiable ℝ f) (x : Fin 2 → ℝ) :
    planeAngularV (fun z => χ z • f z) x =
      planeAngularV χ x • f x + χ x • planeAngularV f x := by
  have hl : DifferentiableAt ℝ (fun r : ℝ => x + r • planeRot x) 0 :=
    (differentiableAt_id.smul_const _).const_add x
  have h := ((hχ _).comp (0 : ℝ) hl).hasDerivAt.smul ((hf _).comp (0 : ℝ) hl).hasDerivAt
  simp only [Function.comp_def, zero_smul, add_zero] at h
  exact h.deriv.trans (add_comm _ _)

/-- Δ(χ f) = (Δχ) f + χ Δf + Σⱼ 2 ∂ⱼχ ∂ⱼf on ℝ². -/
theorem planeLapV_smul {χ : (Fin 2 → ℝ) → ℝ} {f : (Fin 2 → ℝ) → F}
    (hχ : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (x : Fin 2 → ℝ) :
    planeLapV (fun z => χ z • f z) x =
      planeLap χ x • f x + χ x • planeLapV f x +
        ∑ j : Fin 2, (2 * planePartial j χ x) • planePartialV j f x := by
  have hχ1 : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hDχ (j : Fin 2) : Differentiable ℝ (planePartial j χ) :=
    (contDiff_planePartialV hχ j).differentiable (by simp)
  have hDf (j : Fin 2) : Differentiable ℝ (planePartialV j f) :=
    (contDiff_planePartialV hf j).differentiable (by simp)
  have hTerm (j : Fin 2) :
      planePartialV j (planePartialV j (fun z => χ z • f z)) x =
        planePartial j (planePartial j χ) x • f x +
          χ x • planePartialV j (planePartialV j f) x +
            (2 * planePartial j χ x) • planePartialV j f x := by
    have hProd : planePartialV j (fun z => χ z • f z) =
        fun z => planePartial j χ z • f z + χ z • planePartialV j f z :=
      funext fun z => planePartialV_smul hχ1 hf1 j z
    rw [hProd, planePartialV_add (f := fun z => planePartial j χ z • f z)
      (g := fun z => χ z • planePartialV j f z) ((hDχ j).smul hf1) (hχ1.smul (hDf j)),
      planePartialV_smul (hDχ j) hf1, planePartialV_smul hχ1 (hDf j)]
    module
  simp only [planeLapV, planeLap, Fin.sum_univ_two, hTerm]
  module

end PlaneProduct

/-! ## Regularity of the model column -/

theorem contDiff_mehlerKernel_space (lam t : ℝ) : ContDiff ℝ 2 (mehlerKernel lam t) := by
  have hsq : ContDiff ℝ 2 (fun x : Fin 2 → ℝ => planeSq x) := by
    simp only [planeSq]
    have h (i : Fin 2) : ContDiff ℝ 2 (fun x : Fin 2 → ℝ => x i) :=
      contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i
    exact ((h 0).pow 2).add ((h 1).pow 2)
  exact contDiff_const.mul ((contDiff_const.mul hsq).neg.exp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))

theorem contDiff_stationaryMehlerF_column (t : ℝ) (w : OneFormVal E) :
    ContDiff ℝ 2 (fun z => stationaryMehlerF T hT t z w) := by
  simp only [stationaryMehlerF_apply]
  exact ContDiff.sum fun i _ =>
    (contDiff_const.mul (contDiff_mehlerKernel_space _ t)).smul contDiff_const

/-- (L5472–5477) (∂_t − 𝓛_X^{F,θ}) 𝔰_X^F = 0 for t > 0. -/
theorem stationaryMehlerF_hasDerivAt_phased {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ)
    (w : OneFormVal E) :
    HasDerivAt (fun τ => stationaryMehlerF T hT τ x w)
      (planeLapV (fun z => stationaryMehlerF T hT t z w) x
        + (2 : ℝ) • rotBlock T (stationaryMehlerF T hT t x w)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (stationaryMehlerF T hT t x w)
        + diagBlock T (planeAngularV (fun z => stationaryMehlerF T hT t z w) x)) t := by
  have h := stationaryMehlerFTheta_hasDerivAt_time hT ht (0 : Fin 2 → ℝ) x w
  simpa only [stationaryMehlerFTheta_zero_pole] using h

/-! ## Localized model residual (model half of L5713–5720) -/

/-- For a C² cutoff χ and t > 0:
(∂_t − 𝓛_X^{F,θ})(χ 𝔰_X^F) = −Σⱼ 2∂ⱼχ ∂ⱼ𝔰 − (Δχ) 𝔰 − (∂_θχ) X 𝔰 (cf. L5719–5720). -/
theorem stationaryMehlerF_cutoff_hasDerivAt_residual {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 χ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) (w : OneFormVal E) :
    HasDerivAt (fun τ => χ x • stationaryMehlerF T hT τ x w)
      (planeLapV (fun z => χ z • stationaryMehlerF T hT t z w) x
        + (2 : ℝ) • rotBlock T (χ x • stationaryMehlerF T hT t x w)
        + (planeSq x / 4) • diagBlock (T ∘ₗ T) (χ x • stationaryMehlerF T hT t x w)
        + diagBlock T (planeAngularV (fun z => χ z • stationaryMehlerF T hT t z w) x)
        - ∑ j : Fin 2, (2 * planePartial j χ x) •
            planePartialV j (fun z => stationaryMehlerF T hT t z w) x
        - planeLap χ x • stationaryMehlerF T hT t x w
        - planeAngularV χ x • diagBlock T (stationaryMehlerF T hT t x w)) t := by
  have hS := contDiff_stationaryMehlerF_column hT t w
  have hLap := planeLapV_smul hχ hS x
  have hAng := planeAngularV_smul (hχ.differentiable (by simp)) (hS.differentiable (by simp)) x
  refine ((stationaryMehlerF_hasDerivAt_phased hT ht x w).const_smul (χ x)).congr_deriv ?_
  rw [hLap, hAng]
  simp only [← diagBlockLin_apply, ← rotBlockLin_apply, map_add, map_smul]
  module

/-- Model initial data after localization: ∫ χ 𝔰_X^F(t)φ → φ(0) as t ↓ 0 when χ(0) = 1
(model side of the trace in `prop:qB-perturb-near-YM#zero-remainder-trace`). -/
theorem tendsto_integral_cutoff_stationaryMehlerF {χ : (Fin 2 → ℝ) → ℝ} (hχ : Continuous χ)
    (hχ0 : χ 0 = 1) {φ : (Fin 2 → ℝ) → OneFormVal E} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ x, χ x • stationaryMehlerF T hT t x (φ x)) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have h := tendsto_integral_stationaryMehlerFTheta hT (hχ.smul hφ) hφc.smul_left 0 0
  change Tendsto (fun t => ∫ x, stationaryMehlerFTheta T hT 0 0 t x (χ x • φ x))
    (𝓝[>] (0 : ℝ)) (𝓝 (χ 0 • φ 0)) at h
  simpa only [stationaryMehlerFTheta_zero_pole, map_smul, hχ0, one_smul] using h

/-- The real zero-pole kernel matrix 𝔰_X^F(t, x) is symmetric on `E²` (each spectral term
`c ⟨bᵢ, ·⟩ bᵢ` is symmetric); this is for the unphased kernel only (cf. L5705–5723). -/
theorem inner_stationaryMehlerF_comm (t : ℝ) (x : Fin 2 → ℝ) (u w : OneFormVal E) :
    inner ℝ u (stationaryMehlerF T hT t x w) = inner ℝ (stationaryMehlerF T hT t x u) w := by
  rw [stationaryMehlerF_apply, stationaryMehlerF_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := real_inner_comm (rotEigBasis T hT i) u
  simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  rw [h]
  ring

end YangMillsGlobal

end
