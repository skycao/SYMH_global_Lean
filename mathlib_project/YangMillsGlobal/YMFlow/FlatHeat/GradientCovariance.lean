/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-!
# Exact gradient covariance of the flat heat kernel on the two-torus

For the mass-one product kernel `torusHeatKernel r` (unnormalized torus volume) and every
positive time `r`, the spatial covariance of two first derivatives of a heat row is the
negative mixed second derivative of the kernel at twice the time, evaluated at the origin:

`∫ y, ∂ₖ p_r(x - y) ∂ₗ p_r(x - y) = -∂ₖ ∂ₗ p_{2r}(0)`.

The proof works on the circle factor. Writing `g_r(u) = circleHeatKernel r u` for the
periodic lift, a periodic integration by parts gives `∫ g_r'² = -∫ g_r g_r''`, and two
differentiations of the semigroup identity `g_{2r}(s) = ∫ g_r(y) g_r(y + s) dy` give
`g_{2r}''(0) = ∫ g_r g_r''`. The torus integral then factorizes over the two circles.

The mixed second derivative at the origin is computed by differentiating the circle
product twice: it vanishes off the diagonal, and on the diagonal it is
`g_τ''(0) · g_τ(0)`.
-/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

/-! ## Circle preliminaries -/

private theorem gradCov_coe_zero : ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := rfl

private theorem gradCov_circleHeatKernel_neg {r : ℝ} (hr : 0 < r) (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel r (-z) = circleHeatKernel r z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_neg, circleHeatKernel_coe r (-x) hr, circleHeatKernel_coe r x hr]
    apply congrArg ((Real.sqrt (4 * Real.pi * r))⁻¹ * ·)
    calc
      _ = ∑' n : ℤ, Real.exp (-((x + ((-n : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)) := by
        congr 1
        funext n
        push_cast
        congr 1
        ring
      _ = _ := (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => Real.exp (-((x + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)))

/-- The derivative of a circle function along the circle. -/
private noncomputable def circleDeriv (φ : AddCircle (2 * Real.pi) → ℝ)
    (z : AddCircle (2 * Real.pi)) : ℝ :=
  deriv (fun s : ℝ => φ (z + (s : AddCircle (2 * Real.pi)))) 0

private theorem gradCov_deriv_comp_add_zero (F : ℝ → ℝ) (u : ℝ) :
    deriv (fun s : ℝ => F (u + s)) 0 = deriv F u := by
  rw [deriv_comp_const_add, add_zero]

/-- On the covering line, the circle derivative is the ordinary derivative of the lift. -/
private theorem circleDeriv_coe (φ : AddCircle (2 * Real.pi) → ℝ) (u : ℝ) :
    circleDeriv φ (u : AddCircle (2 * Real.pi)) =
      deriv (fun v : ℝ => φ (v : AddCircle (2 * Real.pi))) u := by
  have h := gradCov_deriv_comp_add_zero (fun v : ℝ => φ (v : AddCircle (2 * Real.pi))) u
  simp only [AddCircle.coe_add] at h
  exact h

private theorem gradCov_continuous_of_coe {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous (fun u : ℝ => f (u : AddCircle (2 * Real.pi)))) : Continuous f := by
  apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  exact hf

private theorem gradCov_iteratedDeriv_two (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem hasDerivAt_circleLift {φ : AddCircle (2 * Real.pi) → ℝ}
    (hφ : Differentiable ℝ (fun u : ℝ => φ (u : AddCircle (2 * Real.pi)))) (u : ℝ) :
    HasDerivAt (fun v : ℝ => φ (v : AddCircle (2 * Real.pi)))
      (circleDeriv φ (u : AddCircle (2 * Real.pi))) u := by
  rw [circleDeriv_coe]
  exact (hφ u).hasDerivAt

private theorem hasDerivAt_circleLine {φ : AddCircle (2 * Real.pi) → ℝ}
    (hφ : Differentiable ℝ (fun u : ℝ => φ (u : AddCircle (2 * Real.pi))))
    (z : AddCircle (2 * Real.pi)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => φ (z + (t : AddCircle (2 * Real.pi))))
      (circleDeriv φ (z + (s : AddCircle (2 * Real.pi)))) s := by
  induction z using QuotientAddGroup.induction_on with
  | H b =>
    have h := (hasDerivAt_circleLift hφ (b + s)).comp_const_add b s
    simpa only [AddCircle.coe_add] using h

/-- Periodic fundamental theorem of calculus on one period cell. -/
private theorem gradCov_intervalIntegral_eq_zero {F F' : ℝ → ℝ}
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F')
    (hper : F (2 * Real.pi) = F 0) :
    (∫ u in (0 : ℝ)..(2 * Real.pi), F' u) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    (hF'.intervalIntegrable _ _), hper, sub_self]

/-- Differentiation under the circle integral of a translate. -/
private theorem hasDerivAt_integral_mul_add_coe {ψ φ φ' : AddCircle (2 * Real.pi) → ℝ}
    (hψ : Continuous ψ) (hφ : Continuous φ) (hφ' : Continuous φ')
    (hline : ∀ (z : AddCircle (2 * Real.pi)) (s : ℝ),
      HasDerivAt (fun t : ℝ => φ (z + (t : AddCircle (2 * Real.pi))))
        (φ' (z + (s : AddCircle (2 * Real.pi)))) s)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y, ψ y * φ (y + (t : AddCircle (2 * Real.pi))))
      (∫ y, ψ y * φ' (y + (x : AddCircle (2 * Real.pi)))) x := by
  have hFc (t : ℝ) : Continuous (fun y : AddCircle (2 * Real.pi) =>
      ψ y * φ (y + (t : AddCircle (2 * Real.pi)))) :=
    hψ.mul (hφ.comp (continuous_id.add continuous_const))
  have hF'c (t : ℝ) : Continuous (fun y : AddCircle (2 * Real.pi) =>
      ψ y * φ' (y + (t : AddCircle (2 * Real.pi)))) :=
    hψ.mul (hφ'.comp (continuous_id.add continuous_const))
  have hG : Continuous (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) =>
      ψ p.1 * φ' (p.1 + p.2)) :=
    (hψ.comp continuous_fst).mul (hφ'.comp (continuous_fst.add continuous_snd))
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set
    (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)))).exists_bound_of_continuousOn
      hG.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (s := (univ : Set ℝ)) (x₀ := x)
    (F := fun (t : ℝ) y => ψ y * φ (y + (t : AddCircle (2 * Real.pi))))
    (F' := fun (t : ℝ) y => ψ y * φ' (y + (t : AddCircle (2 * Real.pi))))
    (bound := fun _ => M) univ_mem
    (Eventually.of_forall fun t => (hFc t).aestronglyMeasurable)
    ((hFc x).integrable_of_hasCompactSupport (.of_compactSpace _))
    (hF'c x).aestronglyMeasurable
    (Eventually.of_forall fun y (t : ℝ) _ => hM (y, (t : AddCircle (2 * Real.pi))) (mem_univ _))
    (integrable_const _)
    (Eventually.of_forall fun y t _ => (hline y t).const_mul (ψ y))).2

/-! ## Regularity of the circle factor and its derivatives -/

private theorem contDiff_circleLift {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => circleHeatKernel r (u : AddCircle (2 * Real.pi))) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (r, u)) := contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp (contDiffOn_circleHeatKernel_lift.comp hc.contDiffOn
    (fun _ _ => ⟨hr, mem_univ _⟩))

private theorem differentiable_circleLift {r : ℝ} (hr : 0 < r) :
    Differentiable ℝ (fun u : ℝ => circleHeatKernel r (u : AddCircle (2 * Real.pi))) :=
  (contDiff_circleLift hr).differentiable (by simp)

private theorem differentiable_circleDerivLift {r : ℝ} (hr : 0 < r) :
    Differentiable ℝ
      (fun u : ℝ => circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi))) := by
  have h : (fun u : ℝ => circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi))) =
      iteratedDeriv 1 (fun v : ℝ => circleHeatKernel r (v : AddCircle (2 * Real.pi))) := by
    funext u
    rw [circleDeriv_coe, iteratedDeriv_one]
  rw [h]
  exact (contDiff_circleLift hr).differentiable_iteratedDeriv 1
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))

private theorem circleDeriv_circleDeriv_circleHeatKernel_coe (r u : ℝ) :
    circleDeriv (circleDeriv (circleHeatKernel r)) (u : AddCircle (2 * Real.pi)) =
      deriv (deriv (fun v : ℝ => circleHeatKernel r (v : AddCircle (2 * Real.pi)))) u := by
  have h : (fun v : ℝ => circleDeriv (circleHeatKernel r) (v : AddCircle (2 * Real.pi))) =
      deriv (fun v : ℝ => circleHeatKernel r (v : AddCircle (2 * Real.pi))) :=
    funext (circleDeriv_coe (circleHeatKernel r))
  rw [circleDeriv_coe, h]

private theorem circleDeriv_circleDeriv_circleHeatKernel_zero (τ : ℝ) :
    circleDeriv (circleDeriv (circleHeatKernel τ)) 0 =
      deriv (deriv (fun v : ℝ => circleHeatKernel τ (v : AddCircle (2 * Real.pi)))) 0 := by
  have h := circleDeriv_circleDeriv_circleHeatKernel_coe τ 0
  rwa [gradCov_coe_zero] at h

private theorem continuous_circleDerivDerivLift {r : ℝ} (hr : 0 < r) :
    Continuous (fun u : ℝ =>
      circleDeriv (circleDeriv (circleHeatKernel r)) (u : AddCircle (2 * Real.pi))) := by
  have h := (contDiff_circleLift hr).continuous_iteratedDeriv 2 (by simp)
  rw [gradCov_iteratedDeriv_two] at h
  exact h.congr fun u => (circleDeriv_circleDeriv_circleHeatKernel_coe r u).symm

private theorem continuous_circleHeatKernel_aux {r : ℝ} (hr : 0 < r) :
    Continuous (circleHeatKernel r) :=
  gradCov_continuous_of_coe (contDiff_circleLift hr).continuous

private theorem continuous_circleDeriv_aux {r : ℝ} (hr : 0 < r) :
    Continuous (circleDeriv (circleHeatKernel r)) :=
  gradCov_continuous_of_coe (differentiable_circleDerivLift hr).continuous

private theorem continuous_circleDeriv_circleDeriv_aux {r : ℝ} (hr : 0 < r) :
    Continuous (circleDeriv (circleDeriv (circleHeatKernel r))) :=
  gradCov_continuous_of_coe (continuous_circleDerivDerivLift hr)

/-- The circle factor is even, so its first derivative vanishes at the origin. -/
private theorem circleDeriv_circleHeatKernel_zero {τ : ℝ} (hτ : 0 < τ) :
    circleDeriv (circleHeatKernel τ) 0 = 0 := by
  have hc := circleDeriv_coe (circleHeatKernel τ) 0
  rw [gradCov_coe_zero] at hc
  rw [hc]
  have heven : (fun v : ℝ => circleHeatKernel τ ((-v : ℝ) : AddCircle (2 * Real.pi))) =
      fun v : ℝ => circleHeatKernel τ (v : AddCircle (2 * Real.pi)) := by
    funext v
    rw [AddCircle.coe_neg, gradCov_circleHeatKernel_neg hτ]
  have h := deriv_comp_neg (fun v : ℝ => circleHeatKernel τ (v : AddCircle (2 * Real.pi))) 0
  simp only [neg_zero] at h
  rw [heven] at h
  linarith

/-! ## Circle integrals -/

/-- The semigroup identity, written with a translate in the second factor. -/
private theorem integral_circleHeatKernel_mul_add {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (∫ y, circleHeatKernel r y * circleHeatKernel r (y + (s : AddCircle (2 * Real.pi)))) =
      circleHeatKernel (2 * r) (s : AddCircle (2 * Real.pi)) := by
  rw [← gradCov_circleHeatKernel_neg (show (0 : ℝ) < 2 * r by positivity)
      (s : AddCircle (2 * Real.pi)), two_mul r,
    ← integral_circleHeatKernel_mul_sub hr hr]
  congr 1
  funext y
  rw [show -(s : AddCircle (2 * Real.pi)) - y = -(y + (s : AddCircle (2 * Real.pi))) by abel,
    gradCov_circleHeatKernel_neg hr]

/-- The square integral of the circle factor is its diagonal value at twice the time. -/
private theorem integral_circleHeatKernel_mul_self {r : ℝ} (hr : 0 < r) :
    (∫ y, circleHeatKernel r y * circleHeatKernel r y) = circleHeatKernel (2 * r) 0 := by
  have h := integral_circleHeatKernel_mul_sub hr hr (0 : AddCircle (2 * Real.pi))
  simp only [zero_sub, gradCov_circleHeatKernel_neg hr] at h
  rw [two_mul r]
  exact h

/-- Two differentiations of the semigroup identity at the origin. -/
private theorem deriv_deriv_circleLift_two_mul_zero {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun v : ℝ => circleHeatKernel (2 * r) (v : AddCircle (2 * Real.pi)))) 0 =
      ∫ y, circleHeatKernel r y * circleDeriv (circleDeriv (circleHeatKernel r)) y := by
  have hc0 := continuous_circleHeatKernel_aux hr
  have hc1 := continuous_circleDeriv_aux hr
  have hc2 := continuous_circleDeriv_circleDeriv_aux hr
  have hH (s : ℝ) := hasDerivAt_integral_mul_add_coe hc0 hc0 hc1
    (hasDerivAt_circleLine (φ := circleHeatKernel r) (differentiable_circleLift hr)) s
  have hH1 := hasDerivAt_integral_mul_add_coe hc0 hc1 hc2
    (hasDerivAt_circleLine (φ := circleDeriv (circleHeatKernel r))
      (differentiable_circleDerivLift hr)) 0
  have hfun : (fun v : ℝ => circleHeatKernel (2 * r) (v : AddCircle (2 * Real.pi))) =
      fun s : ℝ => ∫ y, circleHeatKernel r y *
        circleHeatKernel r (y + (s : AddCircle (2 * Real.pi))) :=
    funext fun s => (integral_circleHeatKernel_mul_add hr s).symm
  have hderiv : deriv (fun v : ℝ => circleHeatKernel (2 * r) (v : AddCircle (2 * Real.pi))) =
      fun s : ℝ => ∫ y, circleHeatKernel r y *
        circleDeriv (circleHeatKernel r) (y + (s : AddCircle (2 * Real.pi))) := by
    rw [hfun]
    exact funext fun s => (hH s).deriv
  rw [hderiv, hH1.deriv]
  simp only [gradCov_coe_zero, add_zero]

/-- Periodic integration by parts combined with the differentiated semigroup identity. -/
private theorem integral_circleDeriv_mul_self {r : ℝ} (hr : 0 < r) :
    (∫ y, circleDeriv (circleHeatKernel r) y * circleDeriv (circleHeatKernel r) y) =
      -deriv (deriv (fun v : ℝ => circleHeatKernel (2 * r) (v : AddCircle (2 * Real.pi)))) 0 := by
  rw [deriv_deriv_circleLift_two_mul_zero hr]
  have hl0 := (contDiff_circleLift hr).continuous
  have hl1 := (differentiable_circleDerivLift hr).continuous
  have hl2 := continuous_circleDerivDerivLift hr
  have hd0 := hasDerivAt_circleLift (φ := circleHeatKernel r) (differentiable_circleLift hr)
  have hd1 := hasDerivAt_circleLift (φ := circleDeriv (circleHeatKernel r))
    (differentiable_circleDerivLift hr)
  have hzero : (∫ u in (0 : ℝ)..(2 * Real.pi),
      (circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi)) *
          circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi)) +
        circleHeatKernel r (u : AddCircle (2 * Real.pi)) *
          circleDeriv (circleDeriv (circleHeatKernel r)) (u : AddCircle (2 * Real.pi)))) = 0 :=
    gradCov_intervalIntegral_eq_zero (fun u => (hd0 u).mul (hd1 u))
      ((hl1.mul hl1).add (hl0.mul hl2)) (by simp [AddCircle.coe_period])
  have hi1 : IntervalIntegrable (fun u : ℝ =>
      circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi)) *
        circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi))) volume 0
      (2 * Real.pi) := (hl1.mul hl1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ =>
      circleHeatKernel r (u : AddCircle (2 * Real.pi)) *
        circleDeriv (circleDeriv (circleHeatKernel r)) (u : AddCircle (2 * Real.pi))) volume 0
      (2 * Real.pi) := (hl0.mul hl2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2] at hzero
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  linarith

/-- The first derivative of the circle factor is orthogonal to the factor. -/
private theorem integral_circleDeriv_mul_circleHeatKernel {r : ℝ} (hr : 0 < r) :
    (∫ y, circleDeriv (circleHeatKernel r) y * circleHeatKernel r y) = 0 := by
  have hl0 := (contDiff_circleLift hr).continuous
  have hl1 := (differentiable_circleDerivLift hr).continuous
  have hd0 := hasDerivAt_circleLift (φ := circleHeatKernel r) (differentiable_circleLift hr)
  have hzero : (∫ u in (0 : ℝ)..(2 * Real.pi),
      2 * (circleDeriv (circleHeatKernel r) (u : AddCircle (2 * Real.pi)) *
        circleHeatKernel r (u : AddCircle (2 * Real.pi)))) = 0 :=
    gradCov_intervalIntegral_eq_zero (fun u => ((hd0 u).mul (hd0 u)).congr_deriv (by ring))
      (continuous_const.mul (hl1.mul hl0)) (by simp [AddCircle.coe_period])
  rw [intervalIntegral.integral_const_mul] at hzero
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  linarith

/-! ## Partial derivatives of circle products on the torus -/

private theorem torusPartial_zero_prod (A B : AddCircle (2 * Real.pi) → ℝ) (w : Torus2) :
    torusPartial 0 (fun z : Torus2 => A (z 0) * B (z 1)) w = circleDeriv A (w 0) * B (w 1) := by
  let z (s : ℝ) : Torus2 := w + Pi.single (0 : Fin 2) (s : AddCircle (2 * Real.pi))
  have h : (fun s : ℝ => A (z s 0) * B (z s 1)) =
      fun s : ℝ => A (w 0 + (s : AddCircle (2 * Real.pi))) * B (w 1) := by
    funext s
    simp [z]
  change deriv (fun s : ℝ => A (z s 0) * B (z s 1)) 0 = _
  rw [h, deriv_mul_const_field, circleDeriv]

private theorem torusPartial_one_prod (A B : AddCircle (2 * Real.pi) → ℝ) (w : Torus2) :
    torusPartial 1 (fun z : Torus2 => A (z 0) * B (z 1)) w = A (w 0) * circleDeriv B (w 1) := by
  let z (s : ℝ) : Torus2 := w + Pi.single (1 : Fin 2) (s : AddCircle (2 * Real.pi))
  have h : (fun s : ℝ => A (z s 0) * B (z s 1)) =
      fun s : ℝ => A (w 0) * B (w 1 + (s : AddCircle (2 * Real.pi))) := by
    funext s
    simp [z]
  change deriv (fun s : ℝ => A (z s 0) * B (z s 1)) 0 = _
  rw [h, deriv_const_mul_field, circleDeriv]

private theorem torusHeatKernel_eq_circle_prod (τ : ℝ) :
    torusHeatKernel τ =
      fun z : Torus2 => circleHeatKernel τ (z 0) * circleHeatKernel τ (z 1) := by
  funext z
  rw [torusHeatKernel, Fin.prod_univ_two]

private theorem torusPartial_zero_torusHeatKernel_apply (τ : ℝ) (z : Torus2) :
    torusPartial 0 (torusHeatKernel τ) z =
      circleDeriv (circleHeatKernel τ) (z 0) * circleHeatKernel τ (z 1) := by
  rw [torusHeatKernel_eq_circle_prod]
  exact torusPartial_zero_prod (circleHeatKernel τ) (circleHeatKernel τ) z

private theorem torusPartial_one_torusHeatKernel_apply (τ : ℝ) (z : Torus2) :
    torusPartial 1 (torusHeatKernel τ) z =
      circleHeatKernel τ (z 0) * circleDeriv (circleHeatKernel τ) (z 1) := by
  rw [torusHeatKernel_eq_circle_prod]
  exact torusPartial_one_prod (circleHeatKernel τ) (circleHeatKernel τ) z

private theorem torusPartial_zero_torusHeatKernel (τ : ℝ) :
    torusPartial 0 (torusHeatKernel τ) =
      fun z : Torus2 => circleDeriv (circleHeatKernel τ) (z 0) * circleHeatKernel τ (z 1) :=
  funext (torusPartial_zero_torusHeatKernel_apply τ)

private theorem torusPartial_one_torusHeatKernel (τ : ℝ) :
    torusPartial 1 (torusHeatKernel τ) =
      fun z : Torus2 => circleHeatKernel τ (z 0) * circleDeriv (circleHeatKernel τ) (z 1) :=
  funext (torusPartial_one_torusHeatKernel_apply τ)

private theorem torusPartial_zero_zero_torusHeatKernel (τ : ℝ) :
    torusPartial 0 (torusPartial 0 (torusHeatKernel τ)) 0 =
      circleDeriv (circleDeriv (circleHeatKernel τ)) 0 * circleHeatKernel τ 0 := by
  have h := torusPartial_zero_prod (circleDeriv (circleHeatKernel τ)) (circleHeatKernel τ)
    (0 : Torus2)
  rw [torusPartial_zero_torusHeatKernel]
  exact h

private theorem torusPartial_one_one_torusHeatKernel (τ : ℝ) :
    torusPartial 1 (torusPartial 1 (torusHeatKernel τ)) 0 =
      circleHeatKernel τ 0 * circleDeriv (circleDeriv (circleHeatKernel τ)) 0 := by
  have h := torusPartial_one_prod (circleHeatKernel τ) (circleDeriv (circleHeatKernel τ))
    (0 : Torus2)
  rw [torusPartial_one_torusHeatKernel]
  exact h

private theorem torusPartial_zero_one_torusHeatKernel {τ : ℝ} (hτ : 0 < τ) :
    torusPartial 0 (torusPartial 1 (torusHeatKernel τ)) 0 = 0 := by
  have h := torusPartial_zero_prod (circleHeatKernel τ) (circleDeriv (circleHeatKernel τ))
    (0 : Torus2)
  rw [torusPartial_one_torusHeatKernel, h]
  simp only [Pi.zero_apply, circleDeriv_circleHeatKernel_zero hτ, mul_zero]

private theorem torusPartial_one_zero_torusHeatKernel {τ : ℝ} (hτ : 0 < τ) :
    torusPartial 1 (torusPartial 0 (torusHeatKernel τ)) 0 = 0 := by
  have h := torusPartial_one_prod (circleDeriv (circleHeatKernel τ)) (circleHeatKernel τ)
    (0 : Torus2)
  rw [torusPartial_zero_torusHeatKernel, h]
  simp only [Pi.zero_apply, circleDeriv_circleHeatKernel_zero hτ, mul_zero]

private theorem gradCov_fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ## Torus integrals of circle products -/

private theorem integral_torus_circle_prod (A B : AddCircle (2 * Real.pi) → ℝ) :
    (∫ z : Torus2, A (z 0) * B (z 1)) = (∫ u, A u) * ∫ v, B v := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have h := he.integral_comp'
    (fun w : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) => A w.1 * B w.2)
  rw [integral_prod_mul A B] at h
  exact h

private theorem integral_torus_circle_prod_mul (A B C D : AddCircle (2 * Real.pi) → ℝ) :
    (∫ y : Torus2, A (y 0) * B (y 1) * (C (y 0) * D (y 1))) =
      (∫ u, A u * C u) * ∫ v, B v * D v := by
  calc
    (∫ y : Torus2, A (y 0) * B (y 1) * (C (y 0) * D (y 1))) =
        ∫ y : Torus2, (A (y 0) * C (y 0)) * (B (y 1) * D (y 1)) := by
      congr 1
      funext y
      ring
    _ = (∫ u, A u * C u) * ∫ v, B v * D v :=
      integral_torus_circle_prod (fun u => A u * C u) (fun v => B v * D v)

/-! ## Main results -/

/-- Mixed second derivatives of the flat torus heat kernel at the origin, by two
differentiations of the circle product: they vanish off the diagonal, and on the
diagonal they equal the second derivative of the periodic circle lift at the origin
times the circle factor at the origin. -/
theorem torusPartial_torusPartial_torusHeatKernel_zero {τ : ℝ} (hτ : 0 < τ) (k l : Fin 2) :
    torusPartial k (torusPartial l (torusHeatKernel τ)) 0 =
      if k = l then
        iteratedDeriv 2 (fun u : ℝ => circleHeatKernel τ (u : AddCircle (2 * Real.pi))) 0 *
          circleHeatKernel τ 0
      else 0 := by
  have hDD : iteratedDeriv 2 (fun u : ℝ => circleHeatKernel τ (u : AddCircle (2 * Real.pi))) 0 =
      circleDeriv (circleDeriv (circleHeatKernel τ)) 0 := by
    rw [gradCov_iteratedDeriv_two, circleDeriv_circleDeriv_circleHeatKernel_zero]
  rcases gradCov_fin_two_cases k with rfl | rfl <;>
    rcases gradCov_fin_two_cases l with rfl | rfl
  · rw [ite_eq_left rfl, hDD, torusPartial_zero_zero_torusHeatKernel]
  · rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), torusPartial_zero_one_torusHeatKernel hτ]
  · rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), torusPartial_one_zero_torusHeatKernel hτ]
  · rw [ite_eq_left rfl, hDD, torusPartial_one_one_torusHeatKernel]
    ring

/-- Exact gradient covariance of the flat heat row: for every positive time `r`, every
output point `x` and all coordinates `k, l`, the integral over the torus of
`∂ₖ p_r(x - y) ∂ₗ p_r(x - y)` equals `-∂ₖ ∂ₗ p_{2r}(0)`. -/
theorem integral_torusPartial_torusHeatKernel_sub_mul {r : ℝ} (hr : 0 < r) (x : Torus2)
    (k l : Fin 2) :
    (∫ y, torusPartial k (torusHeatKernel r) (x - y) *
        torusPartial l (torusHeatKernel r) (x - y)) =
      -torusPartial k (torusPartial l (torusHeatKernel (2 * r))) 0 := by
  have h2r : (0 : ℝ) < 2 * r := by positivity
  have htrans : (∫ y, torusPartial k (torusHeatKernel r) (x - y) *
        torusPartial l (torusHeatKernel r) (x - y)) =
      ∫ y, torusPartial k (torusHeatKernel r) y * torusPartial l (torusHeatKernel r) y :=
    integral_sub_left_eq_self
      (fun z : Torus2 =>
        torusPartial k (torusHeatKernel r) z * torusPartial l (torusHeatKernel r) z)
      volume x
  have hD := integral_circleDeriv_mul_self hr
  have hK := integral_circleHeatKernel_mul_self hr
  have hC := integral_circleDeriv_mul_circleHeatKernel hr
  rw [htrans]
  rcases gradCov_fin_two_cases k with rfl | rfl <;>
    rcases gradCov_fin_two_cases l with rfl | rfl
  · rw [torusPartial_zero_zero_torusHeatKernel, circleDeriv_circleDeriv_circleHeatKernel_zero]
    simp only [torusPartial_zero_torusHeatKernel_apply]
    rw [integral_torus_circle_prod_mul (circleDeriv (circleHeatKernel r)) (circleHeatKernel r)
      (circleDeriv (circleHeatKernel r)) (circleHeatKernel r), hD, hK]
    ring
  · rw [torusPartial_zero_one_torusHeatKernel h2r, neg_zero]
    simp only [torusPartial_zero_torusHeatKernel_apply, torusPartial_one_torusHeatKernel_apply]
    rw [integral_torus_circle_prod_mul (circleDeriv (circleHeatKernel r)) (circleHeatKernel r)
      (circleHeatKernel r) (circleDeriv (circleHeatKernel r)), hC, zero_mul]
  · rw [torusPartial_one_zero_torusHeatKernel h2r, neg_zero]
    simp only [torusPartial_zero_torusHeatKernel_apply, torusPartial_one_torusHeatKernel_apply]
    rw [integral_torus_circle_prod_mul (circleHeatKernel r) (circleDeriv (circleHeatKernel r))
      (circleDeriv (circleHeatKernel r)) (circleHeatKernel r), hC, mul_zero]
  · rw [torusPartial_one_one_torusHeatKernel, circleDeriv_circleDeriv_circleHeatKernel_zero]
    simp only [torusPartial_one_torusHeatKernel_apply]
    rw [integral_torus_circle_prod_mul (circleHeatKernel r) (circleDeriv (circleHeatKernel r))
      (circleHeatKernel r) (circleDeriv (circleHeatKernel r)), hD, hK]
    ring

/-- The gradient covariance coefficients of the flat heat row in closed form: diagonal
entries are `-g''_{2r}(0) g_{2r}(0)` for the periodic circle lift `g_{2r}`, and the
off-diagonal entries vanish. -/
theorem integral_torusPartial_torusHeatKernel_sub_mul_eq_ite {r : ℝ} (hr : 0 < r)
    (x : Torus2) (k l : Fin 2) :
    (∫ y, torusPartial k (torusHeatKernel r) (x - y) *
        torusPartial l (torusHeatKernel r) (x - y)) =
      -(if k = l then
          iteratedDeriv 2
              (fun u : ℝ => circleHeatKernel (2 * r) (u : AddCircle (2 * Real.pi))) 0 *
            circleHeatKernel (2 * r) 0
        else 0) := by
  rw [integral_torusPartial_torusHeatKernel_sub_mul hr x k l,
    torusPartial_torusPartial_torusHeatKernel_zero (show (0 : ℝ) < 2 * r by positivity) k l]

/-- Directional form: the square integral of one coordinate derivative of the heat row
is `-g''_{2r}(0) g_{2r}(0)`. -/
theorem integral_sq_torusPartial_torusHeatKernel_sub {r : ℝ} (hr : 0 < r) (x : Torus2)
    (j : Fin 2) :
    (∫ y, torusPartial j (torusHeatKernel r) (x - y) ^ 2) =
      -(iteratedDeriv 2 (fun u : ℝ => circleHeatKernel (2 * r) (u : AddCircle (2 * Real.pi))) 0 *
        circleHeatKernel (2 * r) 0) := by
  simp only [pow_two]
  rw [integral_torusPartial_torusHeatKernel_sub_mul_eq_ite hr x j j, ite_eq_left rfl]

end YangMillsGlobal

end
