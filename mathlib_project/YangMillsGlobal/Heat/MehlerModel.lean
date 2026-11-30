/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YangMillsGlobal.Frozen.Heat.CurvAct
public import YangMillsGlobal.Frozen.Heat.DiagBlock

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d

/-!
# The stationary two-dimensional Mehler model

Source: `Yang-Mills_Global.tex` §4 subsection "Perturbing around a Yang–Mills connection"
(L5336): the scalar Mehler kernel (L5356–5361), the classical part of its equation (L5363–5365),
the phased kernel (L5367–5374), the curvature block Rot(X) (L5386, L5446) with its curvature
matching and self-adjointness (L5396–5399) and its signed eigenvectors (L5447–5449).

The classical equation is on positive time. The stationary curvature block is expressed
on the same `OneFormVal` carrier as the covariant curvature operator.
The scalar Gaussian bound holds for all real Mehler parameters (L5463–5466).
-/

public section

namespace YangMillsGlobal

/-! ## Plane carriers (ℝ² = `Fin 2 → ℝ`; Euclidean length written out, not the sup norm) -/

/-- |x|² on ℝ². -/
@[expose] def planeSq (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- ∂_j on ℝ², mirroring `torusPartial`. -/
@[expose] noncomputable def planePartial (j : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s : ℝ => f (x + Pi.single j s)) 0

/-- Δ on ℝ², mirroring `flatLap`. -/
@[expose] noncomputable def planeLap (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin 2, planePartial j (planePartial j f) x

theorem planeSq_add_single (x : Fin 2 → ℝ) (j : Fin 2) (s : ℝ) :
    planeSq (x + Pi.single j s) = planeSq x + 2 * s * x j + s ^ 2 := by
  fin_cases j <;> simp [planeSq] <;> ring

theorem hasDerivAt_planeGauss_line (a b : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => a * Real.exp (-(b * planeSq (x + Pi.single j s))))
      (-(2 * b * x j) * (a * Real.exp (-(b * planeSq x)))) 0 := by
  simp_rw [planeSq_add_single]
  have h1 : HasDerivAt (fun s : ℝ => planeSq x + 2 * s * x j) (2 * 1 * x j) 0 :=
    (((hasDerivAt_id' (x := (0 : ℝ))).const_mul 2).mul_const (x j)).const_add (planeSq x)
  have hp : HasDerivAt (fun s : ℝ => planeSq x + 2 * s * x j + s ^ 2) (2 * x j) 0 :=
    (h1.add (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)
  refine ((hp.const_mul b).neg.exp.const_mul a).congr_deriv ?_
  simp only [Pi.neg_apply, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
  ring

theorem planePartial_planeGauss (a b : ℝ) (j : Fin 2) :
    planePartial j (fun y => a * Real.exp (-(b * planeSq y))) =
      fun x => -(2 * b * x j) * (a * Real.exp (-(b * planeSq x))) := by
  funext x
  unfold planePartial
  exact (hasDerivAt_planeGauss_line a b x j).deriv

theorem hasDerivAt_planeGaussPartial_line (a b : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => -(2 * b * ((x + Pi.single j s : Fin 2 → ℝ) j)) *
        (a * Real.exp (-(b * planeSq (x + Pi.single j s)))))
      ((4 * b ^ 2 * x j ^ 2 - 2 * b) * (a * Real.exp (-(b * planeSq x)))) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (x + Pi.single j s : Fin 2 → ℝ) j) 1 0 := by
    simpa using (hasDerivAt_id' (x := (0 : ℝ))).const_add (x j)
  refine (((hc.const_mul (2 * b)).neg).mul (hasDerivAt_planeGauss_line a b x j)).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.single_zero, add_zero]
  ring

theorem planeLap_planeGauss (a b : ℝ) (x : Fin 2 → ℝ) :
    planeLap (fun y => a * Real.exp (-(b * planeSq y))) x =
      (4 * b ^ 2 * planeSq x - 4 * b) * (a * Real.exp (-(b * planeSq x))) := by
  have hj (j : Fin 2) :
      planePartial j (planePartial j fun y => a * Real.exp (-(b * planeSq y))) x =
        (4 * b ^ 2 * x j ^ 2 - 2 * b) * (a * Real.exp (-(b * planeSq x))) := by
    rw [planePartial_planeGauss]
    exact (hasDerivAt_planeGaussPartial_line a b x j).deriv
  rw [planeLap, Fin.sum_univ_two, hj 0, hj 1, planeSq]
  ring

/-! ## Scalar Mehler kernel (L5356–5361) -/

/-- Amplitude λ/(4π sinh λt); for λ = 0 the heat-kernel amplitude 1/(4πt) (L5358, L5361). -/
@[expose] noncomputable def mehlerAmp (lam t : ℝ) : ℝ :=
  if lam = 0 then 1 / (4 * Real.pi * t) else lam / (4 * Real.pi * Real.sinh (lam * t))

/-- Gaussian rate λ/(4 tanh λt) = λ cosh λt /(4 sinh λt); for λ = 0, 1/(4t) (L5358, L5361). -/
@[expose] noncomputable def mehlerRate (lam t : ℝ) : ℝ :=
  if lam = 0 then 1 / (4 * t) else lam * Real.cosh (lam * t) / (4 * Real.sinh (lam * t))

/-- The Mehler kernel 𝔪_λ(t, x) on (0, ∞) × ℝ² (L5356–5361); 𝔪_0 = p^Euc. -/
@[expose] noncomputable def mehlerKernel (lam t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  mehlerAmp lam t * Real.exp (-(mehlerRate lam t * planeSq x))

theorem mehlerAmp_zero (t : ℝ) : mehlerAmp 0 t = 1 / (4 * Real.pi * t) := ite_eq_left rfl
theorem mehlerRate_zero (t : ℝ) : mehlerRate 0 t = 1 / (4 * t) := ite_eq_left rfl
theorem mehlerAmp_of_ne {lam : ℝ} (h : lam ≠ 0) (t : ℝ) :
    mehlerAmp lam t = lam / (4 * Real.pi * Real.sinh (lam * t)) := ite_eq_right h
theorem mehlerRate_of_ne {lam : ℝ} (h : lam ≠ 0) (t : ℝ) :
    mehlerRate lam t = lam * Real.cosh (lam * t) / (4 * Real.sinh (lam * t)) := ite_eq_right h

private theorem mehler_sinh_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    Real.sinh (lam * t) ≠ 0 := fun h =>
  mul_ne_zero hlam ht.ne' (Real.sinh_injective (h.trans Real.sinh_zero.symm))

/-- Source form with tanh (L5358). -/
theorem mehlerKernel_eq_source {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) (x : Fin 2 → ℝ) :
    mehlerKernel lam t x = lam / (4 * Real.pi * Real.sinh (lam * t)) *
      Real.exp (-(lam * planeSq x / (4 * Real.tanh (lam * t)))) := by
  have hs := mehler_sinh_ne_zero hlam ht
  have hc : Real.cosh (lam * t) ≠ 0 := (Real.cosh_pos _).ne'
  rw [mehlerKernel, mehlerAmp_of_ne hlam, mehlerRate_of_ne hlam, Real.tanh_eq_sinh_div_cosh]
  congr 2
  field_simp

/-- 𝔪_0 is the Euclidean heat kernel (4πt)⁻¹ e^{−|x|²/4t} (L5361). -/
theorem mehlerKernel_zero (t : ℝ) (x : Fin 2 → ℝ) :
    mehlerKernel 0 t x = 1 / (4 * Real.pi * t) * Real.exp (-(1 / (4 * t) * planeSq x)) := by
  rw [mehlerKernel, mehlerAmp_zero, mehlerRate_zero]

/-- Amplitude ODE a' = −4ab. -/
theorem hasDerivAt_mehlerAmp (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mehlerAmp lam) (-4 * mehlerAmp lam t * mehlerRate lam t) t := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  by_cases hlam : lam = 0
  · subst hlam
    have h := (hasDerivAt_const t (1 : ℝ)).div
      ((hasDerivAt_id' (x := t)).const_mul (4 * Real.pi))
      (mul_ne_zero (mul_ne_zero four_ne_zero hπ) ht0)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => mehlerAmp_zero s)).congr_deriv ?_
    rw [mehlerAmp_zero, mehlerRate_zero]
    field_simp
    ring
  · have hs := mehler_sinh_ne_zero hlam ht
    have hd : HasDerivAt (fun s : ℝ => 4 * Real.pi * Real.sinh (lam * s))
        (4 * Real.pi * (Real.cosh (lam * t) * (lam * 1))) t :=
      (((hasDerivAt_id' (x := t)).const_mul lam).sinh).const_mul (4 * Real.pi)
    have h := (hasDerivAt_const t lam).div hd (mul_ne_zero (mul_ne_zero four_ne_zero hπ) hs)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => mehlerAmp_of_ne hlam s)).congr_deriv ?_
    rw [mehlerAmp_of_ne hlam, mehlerRate_of_ne hlam]
    field_simp
    ring

/-- Rate Riccati ODE b' = λ²/4 − 4b² (holds identically by the quotient rule). -/
theorem hasDerivAt_mehlerRate (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mehlerRate lam) (lam ^ 2 / 4 - 4 * mehlerRate lam t ^ 2) t := by
  have ht0 : t ≠ 0 := ht.ne'
  by_cases hlam : lam = 0
  · subst hlam
    have h := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' (x := t)).const_mul 4)
      (mul_ne_zero four_ne_zero ht0)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => mehlerRate_zero s)).congr_deriv ?_
    rw [mehlerRate_zero]
    field_simp
    ring
  · have hs := mehler_sinh_ne_zero hlam ht
    have hn : HasDerivAt (fun s : ℝ => lam * Real.cosh (lam * s))
        (lam * (Real.sinh (lam * t) * (lam * 1))) t :=
      (((hasDerivAt_id' (x := t)).const_mul lam).cosh).const_mul lam
    have hd : HasDerivAt (fun s : ℝ => 4 * Real.sinh (lam * s))
        (4 * (Real.cosh (lam * t) * (lam * 1))) t :=
      (((hasDerivAt_id' (x := t)).const_mul lam).sinh).const_mul 4
    have h := hn.div hd (mul_ne_zero four_ne_zero hs)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => mehlerRate_of_ne hlam s)).congr_deriv ?_
    rw [mehlerRate_of_ne hlam]
    field_simp

/-- Classical part of (L5363–5365): ∂_t 𝔪_λ = Δ𝔪_λ − (λ²/4)|x|² 𝔪_λ for t > 0, all real λ.
The time derivative is evaluated at a positive time. -/
theorem mehlerKernel_hasDerivAt_time (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    HasDerivAt (fun s => mehlerKernel lam s x)
      (planeLap (mehlerKernel lam t) x - lam ^ 2 / 4 * planeSq x * mehlerKernel lam t x) t := by
  have hlap : planeLap (mehlerKernel lam t) x =
      (4 * mehlerRate lam t ^ 2 * planeSq x - 4 * mehlerRate lam t) * mehlerKernel lam t x :=
    planeLap_planeGauss (mehlerAmp lam t) (mehlerRate lam t) x
  have h := (hasDerivAt_mehlerAmp lam ht).mul
    (((hasDerivAt_mehlerRate lam ht).mul_const (planeSq x)).neg.exp)
  refine h.congr_deriv ?_
  rw [hlap, mehlerKernel]
  simp only [Pi.neg_apply]
  ring

/-! ## Phased kernel (L5367–5374) -/

/-- 𝔪_λ^θ(s, y; t, x) = 𝔪_λ(t − s, x − y) e^{i(λ/2)(x₁y₂ − x₂y₁)}; the λ = 0 case of L5370
is automatic since the phase is then 1. -/
@[expose] noncomputable def mehlerPhase (lam s : ℝ) (y : Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  (mehlerKernel lam (t - s) (x - y) : ℂ) *
    Complex.exp (Complex.I * ((lam / 2 * (x 0 * y 1 - x 1 * y 0) : ℝ) : ℂ))

/-- 𝔪_λ^θ(0, 0; t, x) = 𝔪_λ(t, x) (L5374). -/
theorem mehlerPhase_zero_pole (lam t : ℝ) (x : Fin 2 → ℝ) :
    mehlerPhase lam 0 0 t x = mehlerKernel lam t x := by
  simp [mehlerPhase]

/-! ## The curvature block Rot(X) on E² (L5386, L5396–5399, L5444–5449) -/

section Rot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rot(X)(u, v) = (Xv, −Xu) (L5386); block form [[0, X], [−X, 0]] (L5446). -/
@[expose] noncomputable def rotBlock (T : E →ₗ[ℝ] E) (w : OneFormVal E) : OneFormVal E :=
  WithLp.toLp 2 ![T (w 1), -T (w 0)]

/-- The vector (u, v) ∈ E². -/
@[expose] def blockPair (u v : E) : OneFormVal E := WithLp.toLp 2 ![u, v]

@[simp] theorem rotBlock_apply_zero (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlock T w 0 = T (w 1) := rfl
@[simp] theorem rotBlock_apply_one (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlock T w 1 = -T (w 0) := rfl
@[simp] theorem diagBlock_apply (T : E →ₗ[ℝ] E) (w : OneFormVal E) (i : Fin 2) :
    diagBlock T w i = T (w i) := rfl
@[simp] theorem blockPair_apply_zero (u v : E) : blockPair u v 0 = u := rfl
@[simp] theorem blockPair_apply_one (u v : E) : blockPair u v 1 = v := rfl

/-- Remark L5398: in two dimensions the curvature F_A(x) acting on E² is Rot(F_A^{12}(x)).
No hypotheses: uses only F_{jj} = 0 and F_{10} = −F_{01}. -/
theorem curvAct_eq_rotBlock {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (x : Torus2) (w : OneFormVal E) :
    curvAct S act A x w = rotBlock (act (curvature S A x 0 1)) w := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · change (∑ l : Fin 2, act (curvature S A x 0 l) (w l)) = act (curvature S A x 0 1) (w 1)
    rw [Fin.sum_univ_two, curvature_self S A x 0, map_zero, LinearMap.zero_apply, zero_add]
  · change (∑ l : Fin 2, act (curvature S A x 1 l) (w l)) = -act (curvature S A x 0 1) (w 0)
    rw [Fin.sum_univ_two, curvature_self S A x 1, map_zero, LinearMap.zero_apply, add_zero,
      curvature_swap S A x 0 1, map_neg, LinearMap.neg_apply]

/-- Rot(X)² = −X² (diagonal). -/
theorem rotBlock_rotBlock (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlock T (rotBlock T w) = -diagBlock (T ∘ₗ T) w := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp

/-- Rot(X) commutes with the diagonal X, hence with 𝓛_X (used at L5456–5459). -/
theorem rotBlock_diagBlock_comm (T : E →ₗ[ℝ] E) (w : OneFormVal E) :
    rotBlock T (diagBlock T w) = diagBlock T (rotBlock T w) := by
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp

/-- Internal: Rot(T) is symmetric when T is skew. -/
theorem inner_rotBlock_of_skew {T : E →ₗ[ℝ] E}
    (hT : ∀ u v : E, inner ℝ (T u) v = -inner ℝ u (T v)) (w z : OneFormVal E) :
    inner ℝ (rotBlock T w) z = inner ℝ w (rotBlock T z) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one,
    inner_neg_left, inner_neg_right, hT]
  ring

/-- L5399 for the adjoint representation: Rot(ad X) is self-adjoint. -/
theorem inner_rotBlock_bracket {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) (X : 𝔤) (w z : OneFormVal 𝔤) :
    inner ℝ (rotBlock (S.bracket X) w) z = inner ℝ w (rotBlock (S.bracket X) z) :=
  inner_rotBlock_of_skew (S.inner_bracket_left X) w z

/-- Rotation block: X² = −λ² on u (L5431). -/
theorem sq_apply_of_rotation {T : E →ₗ[ℝ] E} {lam : ℝ} {u v : E}
    (hu : T u = -(lam • v)) (hv : T v = lam • u) : T (T u) = -(lam ^ 2) • u := by
  rw [hu, map_neg, map_smul, hv, smul_smul, ← neg_smul, sq]

/-- +λ eigenvectors (u, v), (v, −u) of Rot(X) (L5447–5448). -/
theorem rotBlock_pair_pos {T : E →ₗ[ℝ] E} {lam : ℝ} {u v : E}
    (hu : T u = -(lam • v)) (hv : T v = lam • u) :
    rotBlock T (blockPair u v) = lam • blockPair u v ∧
      rotBlock T (blockPair v (-u)) = lam • blockPair v (-u) := by
  constructor <;> refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [hu, hv]

/-- −λ eigenvectors (v, u), (u, −v) of Rot(X) (L5448–5449). -/
theorem rotBlock_pair_neg {T : E →ₗ[ℝ] E} {lam : ℝ} {u v : E}
    (hu : T u = -(lam • v)) (hv : T v = lam • u) :
    rotBlock T (blockPair v u) = (-lam) • blockPair v u ∧
      rotBlock T (blockPair u (-v)) = (-lam) • blockPair u (-v) := by
  constructor <;> refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [hu, hv]

end Rot

/-! ## Two hyperbolic inequalities -/

/-- z ≤ sinh z for z ≥ 0 (monotonicity of sinh w − w). -/
theorem mehler_self_le_sinh {z : ℝ} (hz : 0 ≤ z) : z ≤ Real.sinh z := by
  have hg : ∀ w : ℝ, HasDerivAt (fun w : ℝ => Real.sinh w - w) (Real.cosh w - 1) w := fun w =>
    (Real.hasDerivAt_sinh w).sub (hasDerivAt_id' (x := w))
  have hmono : Monotone (fun w : ℝ => Real.sinh w - w) :=
    monotone_of_deriv_nonneg (fun w => (hg w).differentiableAt)
      (fun w => by rw [(hg w).deriv]; linarith [Real.one_le_cosh w])
  have h := hmono hz
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

private theorem mehler_mul_sinh_nonneg (z : ℝ) : 0 ≤ z * Real.sinh z := by
  rcases le_total 0 z with hz | hz
  · exact mul_nonneg hz ((mehler_self_le_sinh hz).trans' hz)
  · have h := mehler_self_le_sinh (neg_nonneg.2 hz)
    rw [Real.sinh_neg] at h
    exact mul_nonneg_of_nonpos_of_nonpos hz (by linarith)

/-- sinh z ≤ z cosh z for z ≥ 0 (i.e. tanh z ≤ z); derivative of z cosh z − sinh z is z sinh z. -/
theorem mehler_sinh_le_mul_cosh {z : ℝ} (hz : 0 ≤ z) : Real.sinh z ≤ z * Real.cosh z := by
  have hg : ∀ w : ℝ, HasDerivAt (fun w : ℝ => w * Real.cosh w - Real.sinh w)
      (w * Real.sinh w) w := fun w =>
    (((hasDerivAt_id' (x := w)).mul (Real.hasDerivAt_cosh w)).sub
      (Real.hasDerivAt_sinh w)).congr_deriv (by ring)
  have hmono : Monotone (fun w : ℝ => w * Real.cosh w - Real.sinh w) :=
    monotone_of_deriv_nonneg (fun w => (hg w).differentiableAt)
      (fun w => by rw [(hg w).deriv]; exact mehler_mul_sinh_nonneg w)
  have h := hmono hz
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  linarith

/-! ## Evenness in λ -/

theorem mehlerAmp_neg (lam t : ℝ) : mehlerAmp (-lam) t = mehlerAmp lam t := by
  by_cases h : lam = 0
  · subst h; rw [neg_zero]
  · rw [mehlerAmp_of_ne (neg_ne_zero.2 h), mehlerAmp_of_ne h]
    simp only [neg_mul, Real.sinh_neg, mul_neg, neg_div_neg_eq]

theorem mehlerRate_neg (lam t : ℝ) : mehlerRate (-lam) t = mehlerRate lam t := by
  by_cases h : lam = 0
  · subst h; rw [neg_zero]
  · rw [mehlerRate_of_ne (neg_ne_zero.2 h), mehlerRate_of_ne h]
    simp only [neg_mul, Real.sinh_neg, Real.cosh_neg, mul_neg, neg_div_neg_eq]

/-! ## Comparison with the heat kernel, λ > 0 -/

private theorem mehlerAmp_bounds_of_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    0 < mehlerAmp lam t ∧ mehlerAmp lam t ≤ mehlerAmp 0 t := by
  have hz : 0 < lam * t := mul_pos hlam ht
  have hzs := mehler_self_le_sinh hz.le
  have hs : 0 < Real.sinh (lam * t) := hz.trans_le hzs
  have h4π : 0 < 4 * Real.pi := mul_pos four_pos Real.pi_pos
  rw [mehlerAmp_of_ne hlam.ne', mehlerAmp_zero]
  refine ⟨div_pos hlam (mul_pos h4π hs), ?_⟩
  rw [div_le_div_iff₀ (mul_pos h4π hs) (mul_pos h4π ht)]
  nlinarith [mul_le_mul_of_nonneg_left hzs h4π.le]

private theorem mehlerRate_ge_of_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    mehlerRate 0 t ≤ mehlerRate lam t := by
  have hz : 0 < lam * t := mul_pos hlam ht
  have hs : 0 < Real.sinh (lam * t) := hz.trans_le (mehler_self_le_sinh hz.le)
  have hc := mehler_sinh_le_mul_cosh hz.le
  rw [mehlerRate_of_ne hlam.ne', mehlerRate_zero,
    div_le_div_iff₀ (mul_pos four_pos ht) (mul_pos four_pos hs)]
  nlinarith

/-! ## All real λ -/

theorem mehlerAmp_pos (lam : ℝ) {t : ℝ} (ht : 0 < t) : 0 < mehlerAmp lam t := by
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [← mehlerAmp_neg lam t]; exact (mehlerAmp_bounds_of_pos (neg_pos.2 h) ht).1
  · rw [mehlerAmp_zero]; exact div_pos one_pos (mul_pos (mul_pos four_pos Real.pi_pos) ht)
  · exact (mehlerAmp_bounds_of_pos h ht).1

/-- λ t / sinh(λ t) ≤ 1: the amplitude is at most the heat amplitude 1/(4πt). -/
theorem mehlerAmp_le_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) : mehlerAmp lam t ≤ mehlerAmp 0 t := by
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [← mehlerAmp_neg lam t]; exact (mehlerAmp_bounds_of_pos (neg_pos.2 h) ht).2
  · exact le_rfl
  · exact (mehlerAmp_bounds_of_pos h ht).2

/-- λ coth(λ t)/4 ≥ 1/(4t): the Gaussian rate is at least the heat rate. -/
theorem mehlerRate_ge_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) : mehlerRate 0 t ≤ mehlerRate lam t := by
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [← mehlerRate_neg lam t]; exact mehlerRate_ge_of_pos (neg_pos.2 h) ht
  · exact le_rfl
  · exact mehlerRate_ge_of_pos h ht

theorem planeSq_nonneg (x : Fin 2 → ℝ) : 0 ≤ planeSq x := by
  unfold planeSq; positivity

theorem mehlerKernel_pos (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    0 < mehlerKernel lam t x :=
  mul_pos (mehlerAmp_pos lam ht) (Real.exp_pos _)

/-- 𝔪_λ(t, x) ≤ 𝔪_0(t, x) = p^Euc(t, x) for t > 0, all real λ. -/
theorem mehlerKernel_le_heat (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    mehlerKernel lam t x ≤ mehlerKernel 0 t x := by
  unfold mehlerKernel
  exact mul_le_mul (mehlerAmp_le_heat lam ht)
    (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (mehlerRate_ge_heat lam ht) (planeSq_nonneg x))))
    (Real.exp_pos _).le (mehlerAmp_pos 0 ht).le

/-- Source form: 𝔪_λ(t, x) ≤ (4πt)⁻¹ e^{−|x|²/4t}. -/
theorem mehlerKernel_le_heat_source (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    mehlerKernel lam t x ≤ 1 / (4 * Real.pi * t) * Real.exp (-(1 / (4 * t) * planeSq x)) :=
  (mehlerKernel_le_heat lam ht x).trans_eq (mehlerKernel_zero t x)

/-- The mode factor e^{2λt} of 𝔰_X^F (L5460): |e^{2λt} 𝔪_λ(t, x)| ≤ e^{2|λ|t} p(t, x). -/
theorem abs_exp_mul_mehlerKernel_le (lam : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    |Real.exp (2 * lam * t) * mehlerKernel lam t x| ≤
      Real.exp (2 * |lam| * t) * mehlerKernel 0 t x := by
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (mehlerKernel_pos lam ht x))]
  exact mul_le_mul
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self lam]) ht.le))
    (mehlerKernel_le_heat lam ht x) (mehlerKernel_pos lam ht x).le (Real.exp_pos _).le

end YangMillsGlobal

end
