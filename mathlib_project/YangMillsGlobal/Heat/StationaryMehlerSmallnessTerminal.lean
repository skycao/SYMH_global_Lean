/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSmallnessDuhamel

import YangMillsGlobal.Heat.OperatorColumnLaplacian
import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity
import YangMillsGlobal.Prelim.CovariantCommutators
import Mathlib.Topology.Order.DenselyOrdered

/-! # The terminal wall of the quantitative Mehler comparison -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal.Proofs

private theorem continuousOn_fixed_spatial_slice {F : Type*} [TopologicalSpace F]
    {f : ℝ × (Fin 2 → ℝ) → F} {s r : Set ℝ} (h : ContinuousOn f (r ×ˢ univ))
    (hs : s ⊆ r) (x : Fin 2 → ℝ) :
    ContinuousOn (fun t => f (t, x)) s :=
  h.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
    (fun _ ht => ⟨hs ht, mem_univ _⟩)

private theorem continuousOn_scaled_adjoint_apply_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : ℝ → E →L[ℝ] E} {Q f : ℝ → E} {s : Set ℝ}
    (hP : ContinuousOn P s) (hQ : ContinuousOn Q s) (hf : ContinuousOn f s) (a : ℝ) :
    ContinuousOn (fun t => a • ((P t).adjoint (Q t) - f t)) s := by
  let adj : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : ContinuousOn (fun t => adj (P t)) s := adj.continuous.comp_continuousOn hP
  have hv : ContinuousOn (fun t => adj (P t) (Q t)) s := hAdj.clm_apply hQ
  exact (continuousOn_const (c := a)).smul (hv.sub hf)

private theorem le_terminal_of_continuousOn {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (T / 2) T)) (hg : ContinuousOn g (Icc (T / 2) T))
    (hle : ∀ t ∈ Ioo 0 T, f t ≤ g t) :
    f T ≤ g T := by
  have hHalf : T / 2 < T := half_lt_self hT
  have hMem : T ∈ Icc (T / 2) T := ⟨hHalf.le, le_rfl⟩
  have : NeBot (𝓝[Ioo (T / 2) T] T) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hHalf.ne])
  refine le_of_tendsto_of_tendsto
    ((hf T hMem).mono Ioo_subset_Icc_self) ((hg T hMem).mono Ioo_subset_Icc_self) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hle t ⟨(half_pos hT).trans ht.1, ht.2⟩

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem continuousOn_localizedRayTransportSkew_terminal_slice
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (hT : 0 < T)
    (y x : Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → ℝ) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    ContinuousOn (fun t => localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hskew)
      hB.1.continuousOn ψ y t (torusProj (y + x))) (Icc (T / 2) T) := by
  intro _
  let D := oneFormDiagonalAction act
  let hSkew := oneFormDiagonalAction_inner_skew act hskew
  let ξ := centredCellLift y (torusProj (y + x)) - y
  have hJoint : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      transportAlongRay D hSkew hB.1.continuousOn y p.1 p.2 1)
      (Icc 0 (T - 0) ×ˢ univ) := fun p hp =>
    (differentiableWithinAt_transportAlongRay_lagWalls
      D hSkew hB.1 y hT (p := p) hp.1 (r := 1) ⟨zero_le_one, le_rfl⟩).continuousWithinAt
  have hSub : Icc (T / 2) T ⊆ Icc 0 (T - 0) := fun _ ht =>
    ⟨(half_pos hT).le.trans ht.1, by simpa only [sub_zero] using ht.2⟩
  have hSlice : ContinuousOn (fun t : ℝ =>
      transportAlongRay D hSkew hB.1.continuousOn y t ξ 1) (Icc (T / 2) T) :=
    continuousOn_fixed_spatial_slice hJoint hSub ξ
  change ContinuousOn (fun t : ℝ =>
    ψ ξ • transportAlongRay D hSkew hB.1.continuousOn y t ξ 1) (Icc (T / 2) T)
  exact (continuousOn_const (c := ψ ξ)).smul hSlice

private theorem continuousOn_timeZeroTraceSkew_terminal_slice
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hT : 0 < T)
    (y x : Fin 2 → ℝ) (e : OneFormVal E) :
    ContinuousOn (fun t => curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj x) e)
      (Icc (T / 2) T) := by
  let F (p : ℝ × (Fin 2 → ℝ)) :=
    curvatureKernelTimeZeroTrace q p.1 (torusProj y) (torusProj p.2) e
  have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) F (Icc (T / 2) T ×ˢ univ) :=
    (isClassicalSolOn_curvatureKernelTimeZeroTrace_column_of_skewAction S act hskew hB hq
      (a := T / 2) (b := T)
      (half_pos hT) (half_lt_self hT) le_rfl (torusProj y) e).1
  exact continuousOn_fixed_spatial_slice (f := F) hSmooth.continuousOn Subset.rfl x

private theorem continuousOn_stationaryMehler_terminal_slice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E →ₗ[ℝ] E) (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    {T : ℝ} (hT : 0 < T) (x : Fin 2 → ℝ) (e : OneFormVal E) :
    ContinuousOn (fun t => stationaryMehlerF X hX t x e) (Icc (T / 2) T) := by
  let F (p : ℝ × (Fin 2 → ℝ)) := stationaryMehlerF X hX p.1 p.2 e
  have hSmooth : ContDiffOn ℝ 2 F (Ioi 0 ×ˢ univ) :=
    (contDiffOn_stationaryMehlerF_column_positive hX e).of_le (by simp)
  have hSub : Icc (T / 2) T ⊆ Ioi 0 := fun _ ht => (half_pos hT).trans_le ht.1
  exact continuousOn_fixed_spatial_slice (f := F) hSmooth.continuousOn hSub x

/-- The actual cutoff Mehler remainder is continuous in time up to the terminal
wall on a strictly positive closed slab. -/
theorem continuousOn_localizedMehlerTimeZeroRemainderSkew_terminal_slice
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hT : 0 < T)
    (y x : Fin 2 → ℝ) (e : OneFormVal E) (ψ χ : (Fin 2 → ℝ) → ℝ) :
    ContinuousOn (fun t => localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ t x)
      (Icc (T / 2) T) := by
  let : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let D := oneFormDiagonalAction act
  let hSkew := oneFormDiagonalAction_inner_skew act hskew
  let P (t : ℝ) := localizedRayTransportOperator D hSkew hB.1.continuousOn ψ y t
    (torusProj (y + x))
  let Q (t : ℝ) := curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + x)) e
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let f (t : ℝ) := stationaryMehlerF (act F₀) (hskew F₀) t x e
  have hP : ContinuousOn P (Icc (T / 2) T) :=
    continuousOn_localizedRayTransportSkew_terminal_slice S act hskew hB hT y x ψ
  have hQ : ContinuousOn Q (Icc (T / 2) T) :=
    continuousOn_timeZeroTraceSkew_terminal_slice S act hskew hB hq hT y (y + x) e
  have hf : ContinuousOn f (Icc (T / 2) T) :=
    continuousOn_stationaryMehler_terminal_slice (act F₀) (hskew F₀) hT x e
  change ContinuousOn (fun t => χ x • ((P t).adjoint (Q t) - f t)) (Icc (T / 2) T)
  exact continuousOn_scaled_adjoint_apply_sub hP hQ hf (χ x)

private theorem continuousOn_terminal_gaussian_profile {T : ℝ} (hT : 0 < T)
    (C c₀ A d e : ℝ) :
    ContinuousOn (fun t => C * (c₀ + t ^ (10 : ℕ)) * A * t ^ (-1 : ℝ) *
      Real.exp (-(d / t)) * e) (Icc (T / 2) T) := by
  have hne : ∀ t ∈ Icc (T / 2) T, t ≠ 0 := fun _ ht =>
    ((half_pos hT).trans_le ht.1).ne'
  have hExp : ContinuousOn (fun t : ℝ => Real.exp (-(d / t))) (Icc (T / 2) T) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const.div continuousOn_id hne).neg)
  simp_rw [Real.rpow_neg_one]
  exact (((((continuousOn_const.mul (continuousOn_const.add (continuousOn_id.pow 10))).mul
    continuousOn_const).mul (continuousOn_id.inv₀ hne)).mul hExp).mul continuousOn_const)

/-- The quantitative actual Mehler remainder estimate, including the positive
terminal time. The Gaussian rate and coefficient are those of the interior estimate. -/
theorem eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian_Ioc
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ y : Fin 2 → ℝ, ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        ContDiff ℝ 2 χ → tsupport χ ⊆ Metric.closedBall 0 (1 / 10) →
        (∀ z, ‖z‖ < δ → χ z = 1) →
        (∀ z ∈ tsupport χ, ∀ᶠ w in 𝓝 z, ψ w = 1) →
        (∀ z ∈ tsupport χ, |χ z| ≤ M ∧ (∀ j, |planePartial j χ z| ≤ M) ∧
          |planeLap χ z| ≤ M ∧ |planeAngularV χ z| ≤ M) →
        ∀ b ∈ Ioc 0 T, ∀ (x : Fin 2 → ℝ) (e : OneFormVal E),
          let L := ‖act.toContinuousBilinearMap‖
          ‖localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ b x‖ ≤
            C * (c₀ + b ^ (10 : ℕ)) * Real.exp ((C₀ + 3 + 6 * L) * T * Φ) *
              b ^ (-1 : ℝ) * Real.exp (-(c * planeSq x / b)) * ‖e‖ := by
  filter_upwards
    [eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian
      S act hskew hLie hδ hM]
    with C₀ hInterior
  obtain ⟨c, C, hc, hC, hInterior⟩ := hInterior
  refine ⟨c, C, hc, hC, ?_⟩
  intro T B hB q hq hT₁ Υ Φ c₀ hΥ hΦ hGrad hCurv hTime hSmall y hPole
    ψ χ hψ ρ hρ hψρ hχ hχs hχflat hψχ hχbounds b hb x e L
  let A := Real.exp ((C₀ + 3 + 6 * L) * T * Φ)
  let g (t : ℝ) := C * (c₀ + t ^ (10 : ℕ)) * A * t ^ (-1 : ℝ) *
    Real.exp (-((c * planeSq x) / t)) * ‖e‖
  let f (t : ℝ) := ‖localizedMehlerTimeZeroRemainderSkew S act hskew hB q y e ψ χ t x‖
  have hle (t : ℝ) (ht : t ∈ Ioo 0 T) : f t ≤ g t :=
    hInterior hB hq hT₁ hΥ hΦ hGrad hCurv hTime hSmall y hPole
      hψ hρ hψρ hχ hχs hχflat hψχ hχbounds t ht x e
  change f b ≤ g b
  rcases hb.2.lt_or_eq with hlt | heq
  · exact hle b ⟨hb.1, hlt⟩
  · have hT : 0 < T := hb.1.trans_le hb.2
    have hf : ContinuousOn f (Icc (T / 2) T) :=
      (continuousOn_localizedMehlerTimeZeroRemainderSkew_terminal_slice
        S act hskew hB hq hT y x e ψ χ).norm
    have hg : ContinuousOn g (Icc (T / 2) T) :=
      continuousOn_terminal_gaussian_profile hT C c₀ A (c * planeSq x) ‖e‖
    rw [heq]
    exact le_terminal_of_continuousOn hT hf hg hle

end SkewAction

/-- The adjoint remainder is continuous up to the positive terminal time. -/
theorem continuousOn_localizedMehlerTimeZeroRemainder_terminal_slice
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hT : 0 < T)
    (y x : Fin 2 → ℝ) (e : OneFormVal 𝔤) (ψ χ : (Fin 2 → ℝ) → ℝ) :
    ContinuousOn (fun t => localizedMehlerTimeZeroRemainder S hB q y e ψ χ t x)
      (Icc (T / 2) T) := by
  exact continuousOn_localizedMehlerTimeZeroRemainderSkew_terminal_slice
    S S.bracket S.inner_bracket_left hB hq hT y x e ψ χ

/-- The quantitative adjoint comparison through the positive terminal time. -/
theorem eventually_exists_norm_localizedMehlerTimeZeroRemainder_le_smallness_gaussian_Ioc
    (S : YMHSetting n 𝔤 V) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q → T ≤ 1 →
        ∀ {Υ Φ c₀ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        (∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ) →
        T * (1 + T * Φ) ^ 5 * Υ * (1 + T * Υ) ^ 5 ≤ c₀ →
        ∀ y : Fin 2 → ℝ, ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ →
        ∀ {ρ : ℝ}, ρ < Real.pi → tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ} →
        ContDiff ℝ 2 χ → tsupport χ ⊆ Metric.closedBall 0 (1 / 10) →
        (∀ z, ‖z‖ < δ → χ z = 1) →
        (∀ z ∈ tsupport χ, ∀ᶠ w in 𝓝 z, ψ w = 1) →
        (∀ z ∈ tsupport χ, |χ z| ≤ M ∧ (∀ j, |planePartial j χ z| ≤ M) ∧
          |planeLap χ z| ≤ M ∧ |planeAngularV χ z| ≤ M) →
        ∀ b ∈ Ioc 0 T, ∀ (x : Fin 2 → ℝ) (e : OneFormVal 𝔤),
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ‖localizedMehlerTimeZeroRemainder S hB q y e ψ χ b x‖ ≤
            C * (c₀ + b ^ (10 : ℕ)) * Real.exp ((C₀ + 3 + 6 * L) * T * Φ) *
              b ^ (-1 : ℝ) * Real.exp (-(c * planeSq x / b)) * ‖e‖ := by
  exact eventually_exists_norm_localizedMehlerTimeZeroRemainderSkew_le_smallness_gaussian_Ioc
    S S.bracket S.inner_bracket_left S.bracket_act hδ hM

end YangMillsGlobal.Proofs

end
