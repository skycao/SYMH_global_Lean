/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.MehlerModel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # The scalar phased Mehler kernel and its evolution equation -/

public section

namespace YangMillsGlobal

/-! ## The phased equation at positive times (L5375–5377) -/

/-- ∂_j for ℂ-valued functions on ℝ², mirroring `planePartial`. -/
@[expose] noncomputable def planePartialC (j : Fin 2) (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  deriv (fun s : ℝ => f (x + Pi.single j s)) 0

/-- Δ for ℂ-valued functions on ℝ², mirroring `planeLap`. -/
@[expose] noncomputable def planeLapC (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  ∑ j : Fin 2, planePartialC j (planePartialC j f) x

/-- e_θ(x) = (−x₂, x₁) (Notation L5342). -/
@[expose] def planeRot (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- ∂_θ = ∂_{e_θ}, the directional derivative along e_θ (L5345). -/
@[expose] noncomputable def planeAngular (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  deriv (fun s : ℝ => f (x + s • planeRot x)) 0

theorem planeRot_apply_zero (x : Fin 2 → ℝ) : planeRot x 0 = -x 1 := rfl
theorem planeRot_apply_one (x : Fin 2 → ℝ) : planeRot x 1 = x 0 := rfl

private theorem single_zero_apply_zero : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 1 :=
  Pi.single_eq_same _ _
private theorem single_zero_apply_one : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 :=
  Pi.single_eq_of_ne (by decide) _
private theorem single_one_apply_zero : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 :=
  Pi.single_eq_of_ne (by decide) _
private theorem single_one_apply_one : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 :=
  Pi.single_eq_same _ _

private theorem planeSingle_eq_smul (j : Fin 2) (s : ℝ) :
    (Pi.single j s : Fin 2 → ℝ) = s • Pi.single j 1 := by
  ext i
  by_cases h : i = j <;> simp [h]

private theorem planeSq_add_smul (w v : Fin 2 → ℝ) (s : ℝ) :
    planeSq (w + s • v) = planeSq w + 2 * s * (w 0 * v 0 + w 1 * v 1) + s ^ 2 * planeSq v := by
  simp only [planeSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem phase_add_smul (x y v : Fin 2 → ℝ) (s : ℝ) :
    (x + s • v) 0 * y 1 - (x + s • v) 1 * y 0 =
      (x 0 * y 1 - x 1 * y 0) + s * (v 0 * y 1 - v 1 * y 0) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Coordinate derivatives of the phase φ(x) = (λ/2)(x₁y₂ − x₂y₁) -/

theorem planePartial_phase (lam : ℝ) (y : Fin 2 → ℝ) (j : Fin 2) :
    planePartial j (fun z : Fin 2 → ℝ => lam / 2 * (z 0 * y 1 - z 1 * y 0)) =
      fun _ => lam / 2 * ((Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 * y 1 -
        (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1 * y 0) := by
  funext x
  unfold planePartial
  have hfun : (fun s : ℝ => lam / 2 * ((x + Pi.single j s : Fin 2 → ℝ) 0 * y 1 -
      (x + Pi.single j s : Fin 2 → ℝ) 1 * y 0)) =
      fun s : ℝ => lam / 2 * ((x 0 * y 1 - x 1 * y 0) +
        s * ((Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 * y 1 -
          (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1 * y 0)) := by
    funext s
    rw [planeSingle_eq_smul j s, phase_add_smul]
  rw [hfun]
  exact ((((hasDerivAt_id' (x := (0 : ℝ))).mul_const _).const_add _).const_mul _).deriv.trans
    (by ring)

/-- ∂₁φ = (λ/2) y₂. -/
theorem planePartial_phase_zero (lam : ℝ) (y x : Fin 2 → ℝ) :
    planePartial 0 (fun z : Fin 2 → ℝ => lam / 2 * (z 0 * y 1 - z 1 * y 0)) x = lam / 2 * y 1 := by
  rw [planePartial_phase, single_zero_apply_zero, single_zero_apply_one]
  ring

/-- ∂₂φ = −(λ/2) y₁. -/
theorem planePartial_phase_one (lam : ℝ) (y x : Fin 2 → ℝ) :
    planePartial 1 (fun z : Fin 2 → ℝ => lam / 2 * (z 0 * y 1 - z 1 * y 0)) x =
      -(lam / 2 * y 0) := by
  rw [planePartial_phase, single_one_apply_zero, single_one_apply_one]
  ring

/-- ∂_j²φ = 0. -/
theorem planePartial_planePartial_phase (lam : ℝ) (y : Fin 2 → ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    planePartial j (planePartial j fun z : Fin 2 → ℝ => lam / 2 * (z 0 * y 1 -
      z 1 * y 0)) x = 0 := by
  rw [planePartial_phase]
  simp [planePartial]

/-! ### Directional derivative of 𝔪_λ^θ -/

/-- Logarithmic directional derivative of 𝔪_λ^θ(s, y; t, ·) at x along v:
−2b⟨x − y, v⟩ + i(λ/2)(v₁y₂ − v₂y₁), with b = mehlerRate λ (t − s). -/
@[expose] noncomputable def mehlerGrad (lam s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x v : Fin 2 → ℝ) : ℂ :=
  ((-(2 * mehlerRate lam (t - s) * ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1)) : ℝ) : ℂ) +
    Complex.I * ((lam / 2 * (v 0 * y 1 - v 1 * y 0) : ℝ) : ℂ)

theorem hasDerivAt_mehlerPhase_line (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x v : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ => mehlerPhase lam s0 y t (x + s • v))
      (mehlerGrad lam s0 y t x v * mehlerPhase lam s0 y t x) 0 := by
  have hfun : (fun s : ℝ => mehlerPhase lam s0 y t (x + s • v)) = fun s : ℝ =>
      ((mehlerAmp lam (t - s0) * Real.exp (-(mehlerRate lam (t - s0) *
          (planeSq (x - y) + 2 * s * ((x - y) 0 * v 0 + (x - y) 1 * v 1) +
            s ^ 2 * planeSq v))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((lam / 2 * ((x 0 * y 1 - x 1 * y 0) +
          s * (v 0 * y 1 - v 1 * y 0)) : ℝ) : ℂ)) := by
    funext s
    rw [mehlerPhase, mehlerKernel, add_sub_right_comm, planeSq_add_smul, phase_add_smul]
  rw [hfun]
  have hq : HasDerivAt (fun s : ℝ => planeSq (x - y) +
      2 * s * ((x - y) 0 * v 0 + (x - y) 1 * v 1) + s ^ 2 * planeSq v)
      (2 * ((x - y) 0 * v 0 + (x - y) 1 * v 1)) 0 :=
    (((((hasDerivAt_id' (x := (0 : ℝ))).const_mul 2).mul_const
      ((x - y) 0 * v 0 + (x - y) 1 * v 1)).const_add (planeSq (x - y))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (planeSq v))).congr_deriv (by norm_num)
  have hR := ((hq.const_mul (mehlerRate lam (t - s0))).neg.exp.const_mul
    (mehlerAmp lam (t - s0))).ofReal_comp
  have hφ : HasDerivAt (fun s : ℝ => lam / 2 * ((x 0 * y 1 - x 1 * y 0) +
      s * (v 0 * y 1 - v 1 * y 0))) (lam / 2 * (1 * (v 0 * y 1 - v 1 * y 0))) 0 :=
    (((hasDerivAt_id' (x := (0 : ℝ))).mul_const _).const_add _).const_mul _
  have hE := (hφ.ofReal_comp.const_mul Complex.I).cexp
  refine (hR.mul hE).congr_deriv ?_
  simp only [mehlerPhase, mehlerKernel, mehlerGrad, mul_zero, zero_mul, add_zero, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Pi.sub_apply, Pi.neg_apply]
  push_cast
  ring

theorem hasDerivAt_mehlerGrad_line (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x v w : Fin 2 → ℝ) :
    HasDerivAt (fun s : ℝ => mehlerGrad lam s0 y t (x + s • v) w)
      ((-(2 * mehlerRate lam (t - s0) * (v 0 * w 0 + v 1 * w 1)) : ℝ) : ℂ) 0 := by
  have hfun : (fun s : ℝ => mehlerGrad lam s0 y t (x + s • v) w) = fun s : ℝ =>
      mehlerGrad lam s0 y t x w +
        ((s * (-(2 * mehlerRate lam (t - s0) * (v 0 * w 0 + v 1 * w 1))) : ℝ) : ℂ) := by
    funext s
    simp only [mehlerGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hfun]
  exact ((((hasDerivAt_id' (x := (0 : ℝ))).mul_const
    (-(2 * mehlerRate lam (t - s0) * (v 0 * w 0 + v 1 * w 1)))).ofReal_comp).const_add
      (mehlerGrad lam s0 y t x w)).congr_deriv (by rw [one_mul])

/-- ∂_j 𝔪_λ^θ = G_j · 𝔪_λ^θ. -/
theorem planePartialC_mehlerPhase (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (j : Fin 2) :
    planePartialC j (mehlerPhase lam s0 y t) =
      fun x => mehlerGrad lam s0 y t x (Pi.single j 1) * mehlerPhase lam s0 y t x := by
  funext x
  unfold planePartialC
  rw [show (fun s : ℝ => mehlerPhase lam s0 y t (x + Pi.single j s)) =
      fun s : ℝ => mehlerPhase lam s0 y t (x + s • Pi.single j 1) from
    funext fun s => by rw [planeSingle_eq_smul j s]]
  exact (hasDerivAt_mehlerPhase_line lam s0 y t x _).deriv

/-- ∂_j² 𝔪_λ^θ = (−2b + G_j²) 𝔪_λ^θ (coefficient left unevaluated in j). -/
theorem planePartialC_planePartialC_mehlerPhase (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ)
    (j : Fin 2) (x : Fin 2 → ℝ) :
    planePartialC j (planePartialC j (mehlerPhase lam s0 y t)) x =
      ((-(2 * mehlerRate lam (t - s0) *
          ((Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 0 +
            (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1 * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1)) : ℝ) : ℂ) *
          mehlerPhase lam s0 y t x +
        mehlerGrad lam s0 y t x (Pi.single j 1) *
          (mehlerGrad lam s0 y t x (Pi.single j 1) * mehlerPhase lam s0 y t x) := by
  rw [planePartialC_mehlerPhase]
  unfold planePartialC
  rw [show (fun s : ℝ => mehlerGrad lam s0 y t (x + Pi.single j s) (Pi.single j 1) *
      mehlerPhase lam s0 y t (x + Pi.single j s)) =
      fun s : ℝ => mehlerGrad lam s0 y t (x + s • Pi.single j 1) (Pi.single j 1) *
        mehlerPhase lam s0 y t (x + s • Pi.single j 1) from
    funext fun s => by rw [planeSingle_eq_smul j s]]
  have h := (hasDerivAt_mehlerGrad_line lam s0 y t x (Pi.single j 1) (Pi.single j 1)).mul
    (hasDerivAt_mehlerPhase_line lam s0 y t x (Pi.single j 1))
  have hprod :
      ((fun s : ℝ => mehlerGrad lam s0 y t (x + s • Pi.single j 1) (Pi.single j 1)) *
        (fun s : ℝ => mehlerPhase lam s0 y t (x + s • Pi.single j 1))) =
      (fun s : ℝ => mehlerGrad lam s0 y t (x + s • Pi.single j 1) (Pi.single j 1) *
        mehlerPhase lam s0 y t (x + s • Pi.single j 1)) :=
    funext fun s => Pi.mul_apply _ _ s
  have hd := h.deriv
  rw [hprod] at hd
  simpa only [zero_smul, add_zero] using hd

/-- ∂_θ 𝔪_λ^θ = G_θ · 𝔪_λ^θ. -/
theorem planeAngular_mehlerPhase (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    planeAngular (mehlerPhase lam s0 y t) x =
      mehlerGrad lam s0 y t x (planeRot x) * mehlerPhase lam s0 y t x :=
  (hasDerivAt_mehlerPhase_line lam s0 y t x (planeRot x)).deriv

/-- Explicit angular coefficient: G_θ = 2b(x₁y₂ − x₂y₁) − i(λ/2)⟨x, y⟩. -/
theorem mehlerGrad_planeRot (lam s0 : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    mehlerGrad lam s0 y t x (planeRot x) =
      ((2 * mehlerRate lam (t - s0) * (x 0 * y 1 - x 1 * y 0) : ℝ) : ℂ) -
        Complex.I * ((lam / 2 * (x 0 * y 0 + x 1 * y 1) : ℝ) : ℂ) := by
  simp only [mehlerGrad, planeRot_apply_zero, planeRot_apply_one]
  push_cast
  ring

/-- (L5375–5377) at positive times: ∂_t 𝔪_λ^θ = Δ𝔪_λ^θ − (λ²/4)|x|² 𝔪_λ^θ + iλ ∂_θ 𝔪_λ^θ,
i.e. (∂_t − Δ + (λ²/4)|x|² − iλ∂_θ) 𝔪_λ^θ(s, y; ·, ·) = 0 on (s, ∞) × ℝ², all real λ. -/
theorem mehlerPhase_hasDerivAt_time (lam s0 : ℝ) (y : Fin 2 → ℝ) {t : ℝ} (ht : s0 < t)
    (x : Fin 2 → ℝ) :
    HasDerivAt (fun τ => mehlerPhase lam s0 y τ x)
      (planeLapC (mehlerPhase lam s0 y t) x
        - ((lam ^ 2 / 4 * planeSq x : ℝ) : ℂ) * mehlerPhase lam s0 y t x
        + Complex.I * (lam : ℂ) * planeAngular (mehlerPhase lam s0 y t) x) t := by
  have hK := HasDerivAt.comp_sub_const t s0
    (mehlerKernel_hasDerivAt_time lam (sub_pos.2 ht) (x - y))
  have hlap : planeLap (mehlerKernel lam (t - s0)) (x - y) =
      (4 * mehlerRate lam (t - s0) ^ 2 * planeSq (x - y) - 4 * mehlerRate lam (t - s0)) *
        mehlerKernel lam (t - s0) (x - y) :=
    planeLap_planeGauss (mehlerAmp lam (t - s0)) (mehlerRate lam (t - s0)) (x - y)
  refine (hK.ofReal_comp.mul_const (Complex.exp (Complex.I *
    ((lam / 2 * (x 0 * y 1 - x 1 * y 0) : ℝ) : ℂ)))).congr_deriv ?_
  rw [hlap]
  calc _ = (((4 * mehlerRate lam (t - s0) ^ 2 * planeSq (x - y) - 4 * mehlerRate lam (t - s0)
          - lam ^ 2 / 4 * planeSq (x - y)) : ℝ) : ℂ) * mehlerPhase lam s0 y t x := by
        rw [mehlerPhase]; push_cast; ring
    _ = _ := by
        rw [planeLapC, Fin.sum_univ_two, planePartialC_planePartialC_mehlerPhase,
          planePartialC_planePartialC_mehlerPhase, planeAngular_mehlerPhase]
        generalize mehlerPhase lam s0 y t x = u
        simp only [mehlerGrad, planeRot_apply_zero, planeRot_apply_one, single_zero_apply_zero,
          single_zero_apply_one, single_one_apply_zero, single_one_apply_one, planeSq,
          Pi.sub_apply]
        push_cast
        linear_combination (-(((lam : ℂ) ^ 2 / 4 * ((y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2) -
          (lam : ℂ) ^ 2 / 2 * ((x 0 : ℂ) * (y 0 : ℂ) + (x 1 : ℂ) * (y 1 : ℂ)))) * u) *
          Complex.I_sq

/-- Residual form of (L5375–5377): the operator ∂_t − Δ + (λ²/4)|x|² − iλ∂_θ kills 𝔪_λ^θ. -/
theorem mehlerPhase_equation (lam s0 : ℝ) (y : Fin 2 → ℝ) {t : ℝ} (ht : s0 < t)
    (x : Fin 2 → ℝ) :
    deriv (fun τ => mehlerPhase lam s0 y τ x) t - planeLapC (mehlerPhase lam s0 y t) x
      + ((lam ^ 2 / 4 * planeSq x : ℝ) : ℂ) * mehlerPhase lam s0 y t x
      - Complex.I * (lam : ℂ) * planeAngular (mehlerPhase lam s0 y t) x = 0 := by
  rw [(mehlerPhase_hasDerivAt_time lam s0 y ht x).deriv]
  ring

/-! ## The phased kernel -/

/-- The phase has modulus one. -/
theorem norm_mehlerPhase (lam s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    ‖mehlerPhase lam s y t x‖ = |mehlerKernel lam (t - s) (x - y)| := by
  rw [mehlerPhase, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Scalar (L5463–5466): |𝔪_λ^θ(s, y; t, x)| ≤ p(t − s, x − y) for s < t, all real λ. -/
theorem norm_mehlerPhase_le_heat (lam s : ℝ) (y : Fin 2 → ℝ) {t : ℝ} (hst : s < t)
    (x : Fin 2 → ℝ) :
    ‖mehlerPhase lam s y t x‖ ≤ mehlerKernel 0 (t - s) (x - y) := by
  rw [norm_mehlerPhase, abs_of_pos (mehlerKernel_pos lam (sub_pos.2 hst) _)]
  exact mehlerKernel_le_heat lam (sub_pos.2 hst) _

/-- Scalar mode of (L5464): |e^{2λ(t−s)} 𝔪_λ^θ(s, y; t, x)| ≤ e^{2|λ|(t−s)} p(t − s, x − y). -/
theorem norm_exp_mul_mehlerPhase_le (lam s : ℝ) (y : Fin 2 → ℝ) {t : ℝ} (hst : s < t)
    (x : Fin 2 → ℝ) :
    ‖(Real.exp (2 * lam * (t - s)) : ℂ) * mehlerPhase lam s y t x‖ ≤
      Real.exp (2 * |lam| * (t - s)) * mehlerKernel 0 (t - s) (x - y) := by
  rw [norm_mul, norm_mehlerPhase, Complex.norm_real, Real.norm_eq_abs, ← abs_mul]
  exact abs_exp_mul_mehlerKernel_le lam (sub_pos.2 hst) (x - y)

end YangMillsGlobal

end
