/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Integration and the covariant derivative on the two-torus -/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_torus_coordinate_line {u : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (x : Torus2) (j : Fin 2) (r : ℝ) :
    HasDerivAt (fun z : ℝ => u (x + Pi.single j (z : AddCircle (2 * Real.pi))))
      (torusPartial j u (x + Pi.single j (r : AddCircle (2 * Real.pi)))) r := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let v : Fin 2 → ℝ := Pi.single j 1
  have hline (z : ℝ) : torusProj (ξ + z • v) =
      torusProj ξ + Pi.single j (z : AddCircle (2 * Real.pi)) := by
    ext k
    by_cases hj : k = j
    · subst k
      simp [torusProj, v]
    · simp [torusProj, v, hj]
  have h := (hu (ξ + r • v)).hasFDerivAt.comp_hasDerivAt r
    (show HasDerivAt (fun z : ℝ => ξ + z • v) v r by
      simpa only [id, one_smul] using ((hasDerivAt_id r).smul_const v).const_add ξ)
  rw [← torusPartial_torusProj (hu (ξ + r • v)), hline] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => (congrArg u (hline z)).symm)

/-- Commute a covariant derivative with a Bochner integral under integrable
bounds for the field and its covariant derivative. -/
theorem covD_integral_of_dominated {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤) (hA : Continuous A)
    (j : Fin 2) (F : P → Torus2 → E) (f d : P → ℝ)
    (hf : Integrable f μ) (hd : Integrable d μ)
    (hF : ∀ x, Integrable (fun p => F p x) μ)
    (hD : ∀ x, Integrable (fun p => covD act A j (F p) x) μ)
    (hBounds : ∀ᵐ p ∂μ, ∀ x, ‖F p x‖ ≤ f p ∧ ‖covD act A j (F p) x‖ ≤ d p)
    (hDiff : ∀ᵐ p ∂μ, Differentiable ℝ (F p ∘ torusProj)) (x : Torus2) :
    covD act A j (fun y => ∫ p, F p y ∂μ) x = ∫ p, covD act A j (F p) x ∂μ := by
  let Aop : C(Torus2, E →L[ℝ] E) :=
    ⟨fun y => act.toContinuousBilinearMap (A y j),
      act.toContinuousBilinearMap.continuous.comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hA)⟩
  have hAop (y : Torus2) (v : E) : Aop y v = act (A y j) v :=
    act.toContinuousBilinearMap_apply _ _
  have hPartial (y : Torus2) (p : P) :
      torusPartial j (F p) y = covD act A j (F p) y - Aop y (F p y) := by
    rw [covD, hAop, add_sub_cancel_right]
  let line (r : ℝ) := x + Pi.single j (r : AddCircle (2 * Real.pi))
  let D (r : ℝ) (p : P) := torusPartial j (F p) (line r)
  have hZero : line 0 = x := by simp [line]
  have hDI (r : ℝ) : Integrable (D r) μ := by
    simp only [D, hPartial]
    exact (hD (line r)).sub ((Aop (line r)).integrable_comp (hF (line r)))
  have hDnorm : ∀ᵐ p ∂μ, ∀ r ∈ (univ : Set ℝ), ‖D r p‖ ≤ d p + ‖Aop‖ * f p := by
    filter_upwards [hBounds] with p hp
    intro r _
    dsimp only [D]
    rw [hPartial]
    exact (norm_sub_le _ _).trans (add_le_add (hp _).2
      (((Aop (line r)).le_opNorm (F p (line r))).trans
        (mul_le_mul (Aop.norm_coe_le_norm _) (hp _).1 (norm_nonneg _) (norm_nonneg Aop))))
  have hFdiff : ∀ᵐ p ∂μ, ∀ r ∈ (univ : Set ℝ),
      HasDerivAt (fun r => F p (line r)) (D r p) r :=
    hDiff.mono fun p hp r _ => hasDerivAt_torus_coordinate_line hp x j r
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun r p => F p (line r)) (F' := D) (x₀ := 0) univ_mem
    (Eventually.of_forall fun r => (hF (line r)).aestronglyMeasurable) (hF (line 0))
    (hDI 0).aestronglyMeasurable hDnorm (hd.add (hf.const_mul _)) hFdiff).2
  have hTor : torusPartial j (fun y => ∫ p, F p y ∂μ) x = ∫ p, D 0 p ∂μ := hDer.deriv
  rw [covD, hTor, ← hAop]
  simp only [D, hZero, hPartial]
  rw [integral_sub (hD x) ((Aop x).integrable_comp (hF x)),
    (Aop x).integral_comp_comm (hF x), sub_add_cancel]

end YangMillsGlobal
