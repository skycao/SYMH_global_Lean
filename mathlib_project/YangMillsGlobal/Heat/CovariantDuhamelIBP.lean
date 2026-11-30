/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.CovariantRegularity
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Scalar-to-curvature intertwining of the actual covariant heat kernels

Internal results toward `lemma:higher-regularity-covd-ibp` (L6070–L6094). Nothing here
is the source lemma, and it is not reported as such.

Along a smooth Yang–Mills flow `B` on `(0, T]`, the covariant gradient carries the
scalar covariant heat equation `(∂_t − Δ_B) u = 0` to the curvature-coupled one-form
equation `(∂_t − Δ_B − 2 F_B) ∇_B u = 0`. This is
`isClassicalSolOn_covariantGradient_of_isYMFlowOn`: the term `act (∂_t B_j)` cancels
the covariant divergence of the curvature left by the spatial commutator. The
curvature kernel reproduces classical solutions from any positive time
(`integral_covHeatKernelCurv_apply_classical_eq`). Together these give, for actual
witnesses `p` (`IsCovHeatKernel`) and `q` (`IsCovHeatKernelCurv`) on a positive slab,
any Lie-compatible skew action and smooth data `φ`:

  `∇_{B(t)} ∫ p(s, y; t, ·) φ(y) dy = ∫ q(s, y; t, ·) ∇_{B(s)} φ(y) dy`.

## The extra Gronwall loss of the direct route

Combined with the pointwise Gaussian bound for `q`, the intertwining gives the
first-order bound `‖∇ P_{s,t} φ‖_∞ ≤ exp(∫_s^t ‖2F_B‖_∞) ‖∇ φ‖_∞`. The scalar
operator itself is a contraction with no Gronwall factor
(`integrable_and_norm_integral_covHeatKernel_apply_le`), and the scalar statement
at L6091 has no Gronwall factor either. Moving derivatives onto the curvature
kernel this way therefore costs the factor `Gr_T(C_0 F)` at every order `k ≥ 1`.
The scalar estimate as printed cannot be obtained this way unless that factor is
absorbed, for example by bounding `T` or `‖F‖`, which the source does not do.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
/-- A kernel row dominated by a multiple of the flat heat kernel maps bounded data
to bounded data with the same multiple, since the flat row has mass one. -/
private theorem norm_integral_apply_le_of_le_torusHeatKernel
    {Q : Torus2 → OneFormVal E →L[ℝ] OneFormVal E} {v : Torus2 → OneFormVal E}
    {G M d : ℝ} (hd : 0 < d) (hG : 0 ≤ G) (x : Torus2)
    (hQ : ∀ y, ‖Q y‖ ≤ G * torusHeatKernel d (x - y)) (hv : ∀ y, ‖v y‖ ≤ M) :
    ‖∫ y, Q y (v y)‖ ≤ G * M := by
  have hK : Continuous (fun y : Torus2 => torusHeatKernel d (x - y)) :=
    (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
  have hInt : Integrable (fun y : Torus2 => G * M * torusHeatKernel d (x - y)) volume :=
    (hK.const_mul (G * M)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPoint (y : Torus2) : ‖Q y (v y)‖ ≤ G * M * torusHeatKernel d (x - y) := by
    calc
      _ ≤ ‖Q y‖ * ‖v y‖ := (Q y).le_opNorm _
      _ ≤ (G * torusHeatKernel d (x - y)) * M :=
        mul_le_mul (hQ y) (hv y) (norm_nonneg _)
          (mul_nonneg hG (torusHeatKernel_pos hd _).le)
      _ = _ := by ring
  calc
    _ ≤ ∫ y, G * M * torusHeatKernel d (x - y) :=
      norm_integral_le_of_norm_le hInt (Eventually.of_forall hPoint)
    _ = _ := by
      rw [integral_const_mul, integral_sub_left_eq_self (torusHeatKernel d) volume x,
        integral_torusHeatKernel hd, mul_one]

/-- Zero-order bound for the actual curvature-coupled propagator on one positive
time slice. Bounded one-form data stay bounded, with the Gronwall factor of the
curvature potential over the lag. Internal ingredient of the zero-order curvature
Duhamel estimate. -/
theorem integrable_and_norm_integral_isCovHeatKernelCurv_apply_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {v : Torus2 → OneFormVal E} (hv : Continuous v) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M)
    (x : Torus2) :
    Integrable (fun y => q s y t x (v y)) volume ∧
      ‖∫ y, q s y t x (v y)‖ ≤
        Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) * M := by
  have hQ : Continuous (fun y => q s y t x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    apply continuous_of_continuous_comp_torusProj
    let point (y : Fin 2 → ℝ) := (s, y, t, ξ)
    have hPoint : Continuous point :=
      continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    exact continuousOn_univ.mp (hq.1.continuousOn.comp hPoint.continuousOn
      (fun _ _ => ⟨hs, hst, ht⟩))
  refine ⟨(hQ.clm_apply hv).integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  exact norm_integral_apply_le_of_le_torusHeatKernel (sub_pos.mpr hst) (Real.exp_pos _).le x
    (fun y => norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew
      (hB.1.of_le (by simp)) hq hs hst ht y x) hM

/-- Intertwining for classical solutions. Along a smooth Yang–Mills flow, the
covariant gradient of a classical scalar covariant heat solution on `[a, T]` with
`0 < a` is propagated from each intermediate time `r` by the actual
curvature-coupled kernel. -/
theorem covariantGradient_classical_eq_integral_isCovHeatKernelCurv
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T a r t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (ha : 0 < a) (har : a ≤ r) (hrt : r < t) (ht : t ≤ T)
    {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn (fun b => covLap act (B b)) (Icc a T) u)
    (x : Torus2) :
    covariantGradient act (B t) (u t) x =
      ∫ y, q r y t x (covariantGradient act (B r) (u r) y) := by
  have haT : a < T := (har.trans_lt hrt).trans_le ht
  have hg : IsClassicalSolOn (fun b => covLapCurv S act (B b)) (Icc a T)
      (fun b => covariantGradient act (B b) (u b)) :=
    isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact ha haT le_rfl hB hu
  have hBr : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc r T ×ˢ univ) :=
    hB.1.mono (fun _ hz => ⟨⟨(ha.trans_le har).trans_le hz.1.1, hz.1.2⟩, hz.2⟩)
  exact (integral_covHeatKernelCurv_apply_classical_eq S act hskew hq har
    (ha.trans_le har) hrt ht hBr hg x).symm

/-- Scalar-to-curvature heat gradient intertwining for smooth data. With actual
witnesses `p` and `q` along a smooth Yang–Mills flow on `(0, T]`, for a
Lie-compatible skew action, smooth `φ` and `0 < s < t ≤ T`,
`∇_{B(t)} ∫ p(s, y; t, ·) φ(y) dy = ∫ q(s, y; t, ·) ∇_{B(s)} φ(y) dy`. -/
theorem covariantGradient_integral_isCovHeatKernel_eq
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {φ : Torus2 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) (x : Torus2) :
    covariantGradient act (B t) (fun z => ∫ y, p s y t z (φ y)) x =
      ∫ y, q s y t x (covariantGradient act (B s) φ y) := by
  obtain ⟨u, hu, hu₀, hRep⟩ := hp.2 s ⟨hs, hst.trans_le ht⟩ φ hφ
  have hut : u t = fun z => ∫ y, p s y t z (φ y) := funext (hRep t ⟨hst, ht⟩)
  have h := covariantGradient_classical_eq_integral_isCovHeatKernelCurv S act hact hskew hB
    hq hs le_rfl hst ht hu x
  rw [hut, hu₀] at h
  exact h

/-- First-order bound obtained from the intertwining (direct route). The gradient
of the actual scalar propagator of smooth data is bounded by the supremum of the
data's gradient times the curvature Gronwall factor. The scalar propagator itself
has no such factor. -/
theorem norm_covariantGradient_integral_isCovHeatKernel_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {φ : Torus2 → E} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ torusProj)) {M : ℝ}
    (hM : ∀ y, ‖covariantGradient act (B s) φ y‖ ≤ M) (x : Torus2) :
    ‖covariantGradient act (B t) (fun z => ∫ y, p s y t z (φ y)) x‖ ≤
      Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) * M := by
  rw [covariantGradient_integral_isCovHeatKernel_eq S act hact hskew hB hp hq hs hst ht hφ x]
  have hbs : ContDiff ℝ (⊤ : ℕ∞) (B s ∘ torusProj) :=
    contDiff_torusLift_slice hB.1 ⟨hs, hst.le.trans ht⟩
  have hgrad : Continuous (covariantGradient act (B s) φ) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    apply continuous_of_continuous_comp_torusProj
    exact (contDiff_covD_comp_torusProj act (m := 0)
      (hbs.of_le (by simp)) (hφ.of_le (by simp)) j).continuous
  exact (integrable_and_norm_integral_isCovHeatKernelCurv_apply_le
    S act hskew hB hq hs hst ht hgrad hM x).2

end YangMillsGlobal.Proofs

end
