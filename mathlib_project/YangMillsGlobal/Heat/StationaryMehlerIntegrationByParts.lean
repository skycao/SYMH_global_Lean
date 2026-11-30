/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerLocalized
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Plane integration by parts for the stationary Mehler Duhamel argument

Source: `Yang-Mills_Global.tex` L5946 and L5969–5975 (the Duhamel pairing for the stationary Mehler
kernel moves plane derivatives from the solution onto the test field).

This file proves the Euclidean integration-by-parts identity on `ℝ²` for the vector-valued plane
derivative `planePartialV`:
`∫ ⟪∂_j u, φ⟫ = -∫ ⟪u, ∂_j φ⟫` for `u` of class `C¹` with compact support and `φ` of class `C¹`,
and its second-order consequence `∫ ⟪Δ u, φ⟫ = ∫ ⟪u, Δ φ⟫` for `u, φ` of class `C²`, `u`
compactly supported. No integrability is assumed: it follows from continuity and compact
support.
-/

public section

open MeasureTheory

namespace YangMillsGlobal

section PlaneIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a `C¹` field, `planePartialV j u` is the Fréchet derivative applied to `e_j`. -/
theorem planePartialV_eq_fderiv_fun {u : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 1 u) (j : Fin 2) :
    planePartialV j u = fun x => fderiv ℝ u x (Pi.single j 1) :=
  funext fun x => planePartialV_eq_fderiv ((hu.differentiable (by simp)) x) j

/-- `planePartialV j u` is continuous for a `C¹` field. -/
theorem continuous_planePartialV {u : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 1 u) (j : Fin 2) :
    Continuous (planePartialV j u) := by
  rw [planePartialV_eq_fderiv_fun hu j]
  exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Compact support passes to `planePartialV j u`: `fderiv u` vanishes off `tsupport u`, since
`u` vanishes on a neighbourhood of every point of the open complement. -/
theorem hasCompactSupport_planePartialV {u : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (j : Fin 2) : HasCompactSupport (planePartialV j u) := by
  rw [planePartialV_eq_fderiv_fun hu j]
  refine (hs.fderiv (𝕜 := ℝ)).mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  exact fun h => hx (by simp [h])

/-- Internal: a pairing with a compactly supported continuous left factor is integrable. -/
theorem integrable_inner_of_hasCompactSupport_left {a b : (Fin 2 → ℝ) → E} (ha : Continuous a)
    (hs : HasCompactSupport a) (hb : Continuous b) :
    Integrable (fun x => inner ℝ (a x) (b x)) := by
  refine (ha.inner hb).integrable_of_hasCompactSupport (hs.mono fun x hx => ?_)
  rw [Function.mem_support] at hx ⊢
  exact fun h => hx (by simp [h])

/-- **Plane integration by parts** (first order, input to L5969–5975):
`∫ ⟪∂_j u, φ⟫ = -∫ ⟪u, ∂_j φ⟫` for `u ∈ C¹_c(ℝ², E)` and `φ ∈ C¹(ℝ², E)`. -/
theorem integral_inner_planePartialV_eq_neg {u φ : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) (hφ : ContDiff ℝ 1 φ) (j : Fin 2) :
    ∫ x, inner ℝ (planePartialV j u x) (φ x) = -∫ x, inner ℝ (u x) (planePartialV j φ x) := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hI1 := integrable_inner_of_hasCompactSupport_left (continuous_planePartialV hu j)
    (hasCompactSupport_planePartialV hu hs j) hφd.continuous
  have hI2 := integrable_inner_of_hasCompactSupport_left hud.continuous hs
    (continuous_planePartialV hφ j)
  have hI3 := integrable_inner_of_hasCompactSupport_left hud.continuous hs hφd.continuous
  simp only [planePartialV_eq_fderiv_fun hu j, planePartialV_eq_fderiv_fun hφ j] at hI1 hI2 ⊢
  have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (f := u) (g := φ)
    (f' := fderiv ℝ u) (g' := fderiv ℝ φ) (v := Pi.single j 1)
    (by
      convert hI1 using 1
      rfl)
    (by
      convert hI2 using 1
      rfl)
    (by
      convert hI3 using 1
      rfl)
    (fun x _ => (hud x).hasFDerivAt) (fun x _ => (hφd x).hasFDerivAt)
  change (∫ x, inner ℝ (u x) (fderiv ℝ φ x (Pi.single j 1))) =
    -(∫ x, inner ℝ (fderiv ℝ u x (Pi.single j 1)) (φ x)) at key
  rw [key, neg_neg]

/-- **Plane Green identity** (second order): `∫ ⟪Δ u, φ⟫ = ∫ ⟪u, Δ φ⟫` for
`u ∈ C²_c(ℝ², E)` and `φ ∈ C²(ℝ², E)`. -/
theorem integral_inner_planeLapV_eq {u φ : (Fin 2 → ℝ) → E} (hu : ContDiff ℝ 2 u)
    (hs : HasCompactSupport u) (hφ : ContDiff ℝ 2 φ) :
    ∫ x, inner ℝ (planeLapV u x) (φ x) = ∫ x, inner ℝ (u x) (planeLapV φ x) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hstep (j : Fin 2) :
      ∫ x, inner ℝ (planePartialV j (planePartialV j u) x) (φ x) =
        ∫ x, inner ℝ (u x) (planePartialV j (planePartialV j φ) x) := by
    rw [integral_inner_planePartialV_eq_neg (contDiff_planePartialV hu j)
        (hasCompactSupport_planePartialV hu1 hs j) hφ1 j,
      integral_inner_planePartialV_eq_neg hu1 hs (contDiff_planePartialV hφ j) j, neg_neg]
  have hIL (j : Fin 2) :
      Integrable (fun x => inner ℝ (planePartialV j (planePartialV j u) x) (φ x)) :=
    integrable_inner_of_hasCompactSupport_left
      (continuous_planePartialV (contDiff_planePartialV hu j) j)
      (hasCompactSupport_planePartialV (contDiff_planePartialV hu j)
        (hasCompactSupport_planePartialV hu1 hs j) j)
      hφ1.continuous
  have hIR (j : Fin 2) :
      Integrable (fun x => inner ℝ (u x) (planePartialV j (planePartialV j φ) x)) :=
    integrable_inner_of_hasCompactSupport_left hu1.continuous hs
      (continuous_planePartialV (contDiff_planePartialV hφ j) j)
  simp only [planeLapV, Fin.sum_univ_two, inner_add_left, inner_add_right]
  rw [integral_add (hIL 0) (hIL 1), integral_add (hIR 0) (hIR 1), hstep 0, hstep 1]

end PlaneIBP

end YangMillsGlobal
