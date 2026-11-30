/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerIntegrationByParts
public import YangMillsGlobal.Heat.StationaryMehlerPhasedEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Green identity for the stationary phased Mehler operator

Input to the Duhamel pairing for the stationary Mehler kernel in
`Yang-Mills_Global.tex` L5946 and L5969–5975.

For a real skew-adjoint `T` on `E`, the full spatial stationary phased operator acting on
`E²`-valued fields on `ℝ²`,
`L f = Δ f + 2 Rot(T) f + (|x|²/4) diag(T²) f + diag(T) ∂_θ f`
(the operator in `stationaryMehlerFTheta_hasDerivAt_time`), is formally symmetric:
`∫ ⟪L u, v⟫ = ∫ ⟪u, L v⟫` for `u` of class `C²` with compact support and `v` of class `C²`.

The angular term is handled by `∫ ⟪∂_θ u, w⟫ = -∫ ⟪u, ∂_θ w⟫`, which follows from
`∂_θ = -x₁ ∂₀ + x₀ ∂₁`, plane integration by parts, and the fact that the coefficient of
`∂₀` does not depend on `x₀` and that of `∂₁` does not depend on `x₁` (`div e_θ = 0`).
Combined with the skewness of `diag(T)` this makes `diag(T) ∂_θ` symmetric; `Rot(T)` and
`diag(T²)` are pointwise symmetric.
-/

public section

open MeasureTheory

namespace YangMillsGlobal

section AngularIBP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `e_θ(x) = -x₁ e₀ + x₀ e₁`. -/
theorem planeRot_eq_smul_single (x : Fin 2 → ℝ) :
    planeRot x = (-x 1) • (Pi.single 0 1 : Fin 2 → ℝ) + x 0 • (Pi.single 1 1 : Fin 2 → ℝ) := by
  ext i
  fin_cases i <;> simp [planeRot]

/-- For a field differentiable at `x`, `∂_θ f(x) = Df(x) e_θ(x)`. -/
theorem planeAngularV_eq_fderiv {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) : planeAngularV f x = fderiv ℝ f x (planeRot x) := by
  have hl : HasDerivAt (fun r : ℝ => x + r • planeRot x) (planeRot x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (planeRot x)).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

/-- `∂_θ f = -x₁ ∂₀ f + x₀ ∂₁ f` at points of differentiability. -/
theorem planeAngularV_eq_partials {f : (Fin 2 → ℝ) → F} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    planeAngularV f x = (-x 1) • planePartialV 0 f x + x 0 • planePartialV 1 f x := by
  rw [planeAngularV_eq_fderiv hf, planePartialV_eq_fderiv hf, planePartialV_eq_fderiv hf,
    planeRot_eq_smul_single, map_add, map_smul, map_smul]

/-- `∂_θ f` is continuous for a `C¹` field. -/
theorem continuous_planeAngularV {f : (Fin 2 → ℝ) → F} (hf : ContDiff ℝ 1 f) :
    Continuous (planeAngularV f) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  rw [show planeAngularV f = fun x => (-x 1) • planePartialV 0 f x + x 0 • planePartialV 1 f x
    from funext fun x => planeAngularV_eq_partials (hd x)]
  have hc (i : Fin 2) : Continuous fun x : Fin 2 → ℝ => x i := continuous_apply i
  exact ((hc 1).neg.smul (continuous_planePartialV hf 0)).add
    ((hc 0).smul (continuous_planePartialV hf 1))

/-- Compact support passes to `∂_θ f` for a `C¹` field. -/
theorem hasCompactSupport_planeAngularV {f : (Fin 2 → ℝ) → F} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : HasCompactSupport (planeAngularV f) := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  rw [show planeAngularV f =
      (fun x : Fin 2 → ℝ => -x 1) • planePartialV 0 f + (fun x : Fin 2 → ℝ => x 0) •
        planePartialV 1 f
    from funext fun x => planeAngularV_eq_partials (hd x)]
  exact ((hasCompactSupport_planePartialV hf hs 0).smul_left).add
    ((hasCompactSupport_planePartialV hf hs 1).smul_left)

/-- `∂₀ (-x₁ w) = -x₁ ∂₀ w`: the coefficient does not depend on `x₀`. -/
theorem planePartialV_zero_coordSmul (w : (Fin 2 → ℝ) → F) (x : Fin 2 → ℝ) :
    planePartialV 0 (fun z => (-z 1) • w z) x = (-x 1) • planePartialV 0 w x := by
  have h : (fun s : ℝ => (-(x + (Pi.single 0 s : Fin 2 → ℝ)) 1) •
        w (x + (Pi.single 0 s : Fin 2 → ℝ))) =
      fun s : ℝ => (-x 1) • w (x + (Pi.single 0 s : Fin 2 → ℝ)) := by
    funext s
    have h1 : (Pi.single 0 s : Fin 2 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [Pi.add_apply, h1, add_zero]
  simp only [planePartialV]
  rw [h, deriv_fun_const_smul_field]

/-- `∂₁ (x₀ w) = x₀ ∂₁ w`: the coefficient does not depend on `x₁`. -/
theorem planePartialV_one_coordSmul (w : (Fin 2 → ℝ) → F) (x : Fin 2 → ℝ) :
    planePartialV 1 (fun z => z 0 • w z) x = x 0 • planePartialV 1 w x := by
  have h : (fun s : ℝ => (x + (Pi.single 1 s : Fin 2 → ℝ)) 0 •
        w (x + (Pi.single 1 s : Fin 2 → ℝ))) =
      fun s : ℝ => x 0 • w (x + (Pi.single 1 s : Fin 2 → ℝ)) := by
    funext s
    have h1 : (Pi.single 1 s : Fin 2 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) _
    rw [Pi.add_apply, h1, add_zero]
  simp only [planePartialV]
  rw [h, deriv_fun_const_smul_field]

end AngularIBP

section Green

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Angular integration by parts**: `∂_θ` is skew,
`∫ ⟪∂_θ u, w⟫ = -∫ ⟪u, ∂_θ w⟫` for `u ∈ C¹_c(ℝ², E)` and `w ∈ C¹(ℝ², E)`. -/
theorem integral_inner_planeAngularV_eq_neg {u w : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (hw : ContDiff ℝ 1 w) :
    ∫ x, inner ℝ (planeAngularV u x) (w x) = -∫ x, inner ℝ (u x) (planeAngularV w x) := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  set φ₀ : (Fin 2 → ℝ) → E := fun z => (-z 1) • w z with hφ₀
  set φ₁ : (Fin 2 → ℝ) → E := fun z => z 0 • w z with hφ₁
  have hc (i : Fin 2) : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z i) :=
    contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i
  have hφ₀c : ContDiff ℝ 1 φ₀ := by
    rw [hφ₀]
    exact (hc 1).neg.smul hw
  have hφ₁c : ContDiff ℝ 1 φ₁ := by
    rw [hφ₁]
    exact (hc 0).smul hw
  have hL : (fun x => inner ℝ (planeAngularV u x) (w x)) = fun x =>
      inner ℝ (planePartialV 0 u x) (φ₀ x) + inner ℝ (planePartialV 1 u x) (φ₁ x) := by
    funext x
    rw [planeAngularV_eq_partials (hud x)]
    simp only [hφ₀, hφ₁, inner_add_left, real_inner_smul_left, real_inner_smul_right]
  have hR : (fun x => inner ℝ (u x) (planeAngularV w x)) = fun x =>
      inner ℝ (u x) (planePartialV 0 φ₀ x) + inner ℝ (u x) (planePartialV 1 φ₁ x) := by
    funext x
    rw [planeAngularV_eq_partials (hwd x), hφ₀, hφ₁, planePartialV_zero_coordSmul,
      planePartialV_one_coordSmul, inner_add_right]
  have hI₀ := integrable_inner_of_hasCompactSupport_left (continuous_planePartialV hu 0)
    (hasCompactSupport_planePartialV hu hs 0) hφ₀c.continuous
  have hI₁ := integrable_inner_of_hasCompactSupport_left (continuous_planePartialV hu 1)
    (hasCompactSupport_planePartialV hu hs 1) hφ₁c.continuous
  have hJ₀ := integrable_inner_of_hasCompactSupport_left hud.continuous hs
    (continuous_planePartialV hφ₀c 0)
  have hJ₁ := integrable_inner_of_hasCompactSupport_left hud.continuous hs
    (continuous_planePartialV hφ₁c 1)
  rw [hL, hR, integral_add hI₀ hI₁, integral_add hJ₀ hJ₁,
    integral_inner_planePartialV_eq_neg hu hs hφ₀c 0,
    integral_inner_planePartialV_eq_neg hu hs hφ₁c 1, neg_add]

/-- Internal: `diag(T)` is skew when `T` is skew. -/
theorem inner_diagBlock_of_skew {T : E →ₗ[ℝ] E}
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (w z : OneFormVal E) :
    inner ℝ (diagBlock T w) z = -inner ℝ w (diagBlock T z) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, diagBlock_apply, hT]
  ring

/-- Internal: `diag(T²)` is symmetric when `T` is skew. -/
theorem inner_diagBlock_comp_self_of_skew {T : E →ₗ[ℝ] E}
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (w z : OneFormVal E) :
    inner ℝ (diagBlock (T ∘ₗ T) w) z = inner ℝ w (diagBlock (T ∘ₗ T) z) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, diagBlock_apply, LinearMap.comp_apply, hT,
    neg_neg]

variable [FiniteDimensional ℝ E]

/-- `diag(T)` as a continuous linear map (finite dimension). -/
@[expose] noncomputable def diagBlockCLM (T : E →ₗ[ℝ] E) : OneFormVal E →L[ℝ] OneFormVal E :=
  LinearMap.toContinuousLinearMap (diagBlockLin T)

theorem diagBlockCLM_apply (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    diagBlockCLM T w = diagBlock T w := rfl

/-- `∂_θ` commutes with the constant matrix `diag(T)`. -/
theorem planeAngularV_diagBlock (T : E →ₗ[ℝ] E) {v : (Fin 2 → ℝ) → OneFormVal E}
    (hv : Differentiable ℝ v) (x : Fin 2 → ℝ) :
    planeAngularV (fun z => diagBlock T (v z)) x = diagBlock T (planeAngularV v x) := by
  have hl : DifferentiableAt ℝ (fun r : ℝ => x + r • planeRot x) 0 :=
    (differentiableAt_id.smul_const _).const_add x
  have h : HasDerivAt (fun r : ℝ => v (x + r • planeRot x)) (planeAngularV v x) 0 :=
    ((hv _).comp (0 : ℝ) hl).hasDerivAt
  exact ((diagBlockCLM T).hasFDerivAt.comp_hasDerivAt 0 h).deriv

/-- The full spatial stationary phased operator
`L f = Δ f + 2 Rot(T) f + (|x|²/4) diag(T²) f + diag(T) ∂_θ f`
(the right-hand side of `stationaryMehlerFTheta_hasDerivAt_time`). -/
@[expose] noncomputable def stationaryPhasedOpV (T : E →ₗ[ℝ] E)
    (f : (Fin 2 → ℝ) → OneFormVal E) (x : Fin 2 → ℝ) : OneFormVal E :=
  planeLapV f x + (2 : ℝ) • rotBlock T (f x) + (planeSq x / 4) • diagBlock (T ∘ₗ T) (f x)
    + diagBlock T (planeAngularV f x)

/-- **Green identity for the stationary phased operator**:
for real skew `T`, `u ∈ C²_c(ℝ², E²)` and `v ∈ C²(ℝ², E²)`,
`∫ ⟪L u, v⟫ = ∫ ⟪u, L v⟫`. -/
theorem integral_inner_stationaryPhasedOpV_eq {T : E →ₗ[ℝ] E}
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v))
    {u v : (Fin 2 → ℝ) → OneFormVal E} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u)
    (hv : ContDiff ℝ 2 v) :
    ∫ x, inner ℝ (stationaryPhasedOpV T u x) (v x) =
      ∫ x, inner ℝ (u x) (stationaryPhasedOpV T v x) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hud : Differentiable ℝ u := hu1.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv1.differentiable (by simp)
  -- the zero-order part, written on the test field
  set R : (Fin 2 → ℝ) → OneFormVal E := fun x =>
    (2 : ℝ) • rotBlock T (v x) + (planeSq x / 4) • diagBlock (T ∘ₗ T) (v x) with hRdef
  set Dv : (Fin 2 → ℝ) → OneFormVal E := fun x => diagBlock T (v x) with hDv
  have hL : (fun x => inner ℝ (stationaryPhasedOpV T u x) (v x)) = fun x =>
      inner ℝ (planeLapV u x) (v x) + inner ℝ (u x) (R x)
        - inner ℝ (planeAngularV u x) (Dv x) := by
    funext x
    simp only [stationaryPhasedOpV, hRdef, hDv, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_rotBlock_of_skew hT,
      inner_diagBlock_comp_self_of_skew hT, inner_diagBlock_of_skew hT]
    ring
  have hR : (fun x => inner ℝ (u x) (stationaryPhasedOpV T v x)) = fun x =>
      inner ℝ (u x) (planeLapV v x) + inner ℝ (u x) (R x)
        + inner ℝ (u x) (diagBlock T (planeAngularV v x)) := by
    funext x
    simp only [stationaryPhasedOpV, hRdef, inner_add_right, real_inner_smul_right]
    try ring
  -- regularity of the pieces
  have hPP (f : (Fin 2 → ℝ) → OneFormVal E) (hf : ContDiff ℝ 2 f) (j : Fin 2) :
      Continuous (planePartialV j (planePartialV j f)) :=
    continuous_planePartialV (contDiff_planePartialV hf j) j
  have hLapEq (f : (Fin 2 → ℝ) → OneFormVal E) : planeLapV f =
      planePartialV 0 (planePartialV 0 f) + planePartialV 1 (planePartialV 1 f) :=
    funext fun x => by simp [planeLapV, Fin.sum_univ_two]
  have hLapC (f : (Fin 2 → ℝ) → OneFormVal E) (hf : ContDiff ℝ 2 f) :
      Continuous (planeLapV f) := by
    rw [hLapEq]
    exact (hPP f hf 0).add (hPP f hf 1)
  have hLapS : HasCompactSupport (planeLapV u) := by
    have hj (j : Fin 2) : HasCompactSupport (planePartialV j (planePartialV j u)) :=
      hasCompactSupport_planePartialV (contDiff_planePartialV hu j)
        (hasCompactSupport_planePartialV hu1 hs j) j
    rw [hLapEq]
    exact (hj 0).add (hj 1)
  have hsq : Continuous planeSq := by
    unfold planeSq
    fun_prop
  have hrot : Continuous fun x => rotBlock T (v x) := by
    have h := (rotBlockLin T).continuous_of_finiteDimensional.comp hvd.continuous
    simpa only [Function.comp_def, rotBlockLin_apply] using h
  have hdiag2 : Continuous fun x => diagBlock (T ∘ₗ T) (v x) := by
    have h := (diagBlockLin (T ∘ₗ T)).continuous_of_finiteDimensional.comp hvd.continuous
    simpa only [Function.comp_def, diagBlockLin_apply] using h
  have h2 : Continuous fun _ : Fin 2 → ℝ => (2 : ℝ) := continuous_const
  have hRc : Continuous R := by
    rw [hRdef]
    exact (h2.smul hrot).add ((hsq.div_const 4).smul hdiag2)
  have hDvc : ContDiff ℝ 1 Dv := by
    have h := (diagBlockCLM T).contDiff.comp hv1
    simpa only [hDv, Function.comp_def, diagBlockCLM_apply] using h
  have hI1 : Integrable fun x => inner ℝ (planeLapV u x) (v x) :=
    integrable_inner_of_hasCompactSupport_left (hLapC u hu) hLapS hvd.continuous
  have hI2 : Integrable fun x => inner ℝ (u x) (R x) :=
    integrable_inner_of_hasCompactSupport_left hud.continuous hs hRc
  have hI3 : Integrable fun x => inner ℝ (planeAngularV u x) (Dv x) :=
    integrable_inner_of_hasCompactSupport_left (continuous_planeAngularV hu1)
      (hasCompactSupport_planeAngularV hu1 hs) hDvc.continuous
  have hJ1 : Integrable fun x => inner ℝ (u x) (planeLapV v x) :=
    integrable_inner_of_hasCompactSupport_left hud.continuous hs (hLapC v hv)
  have hD : Continuous fun x => diagBlock T (planeAngularV v x) := by
    have h := (diagBlockCLM T).continuous.comp (continuous_planeAngularV hv1)
    simpa only [Function.comp_def, diagBlockCLM_apply] using h
  have hJ3 : Integrable fun x => inner ℝ (u x) (diagBlock T (planeAngularV v x)) :=
    integrable_inner_of_hasCompactSupport_left hud.continuous hs hD
  have hI12 : Integrable fun x => inner ℝ (planeLapV u x) (v x) + inner ℝ (u x) (R x) :=
    hI1.add hI2
  have hJ12 : Integrable fun x => inner ℝ (u x) (planeLapV v x) + inner ℝ (u x) (R x) :=
    hJ1.add hI2
  have hAng : ∫ x, inner ℝ (planeAngularV u x) (Dv x) =
      -∫ x, inner ℝ (u x) (diagBlock T (planeAngularV v x)) := by
    rw [integral_inner_planeAngularV_eq_neg hu1 hs hDvc]
    simp only [hDv, planeAngularV_diagBlock T hvd]
  rw [hL, hR, integral_sub hI12 hI3, integral_add hI1 hI2,
    integral_add hJ12 hJ3, integral_add hJ1 hI2, hAng,
    integral_inner_planeLapV_eq hu hs hv, sub_neg_eq_add]

end Green

end YangMillsGlobal
