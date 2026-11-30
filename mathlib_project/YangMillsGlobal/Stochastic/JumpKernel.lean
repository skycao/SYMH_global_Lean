/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Stochastic.DerivativeCurvatureBandMoments
public import YangMillsGlobal.Stochastic.RefinedExpectations
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.YMFlow.TorusCalculus

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Gauge.RoughGaugeAction
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Stochastic.ShiftedFieldKernels
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

/-!
# Glued curvature kernel across a jump time

Internal helpers for #107, `Yang-Mills_Global.tex` L12428–12442 and L12562–12620.
-/

public section

namespace YangMillsGlobal

section TorusParametricIntegral

open Filter MeasureTheory Set
open scoped ContDiff Topology

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Internal (torus calculus).
Every torus point admits a representative in the closed fundamental cube. -/
theorem torusParam_exists_cube_rep (y : Torus2) :
    ∃ η ∈ (Set.univ.pi fun _ : Fin 2 => Icc (0 : ℝ) (2 * Real.pi)), torusProj η = y := by
  have (i : Fin 2) : ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      (t : AddCircle (2 * Real.pi)) = y i := by
    have hi : y i ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    simpa only [zero_add, Set.mem_image] using hi
  choose η hη hη' using this
  exact ⟨η, fun i _ => hη i, funext fun i => hη' i⟩

/-- Internal (torus calculus).
A smooth lifted family has continuous torus slices. -/
theorem torusParam_continuous_slice {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set X} {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))))
    {x : X} (hx : x ∈ U) : Continuous (f x) := by
  apply continuous_of_continuous_comp_torusProj
  rw [← continuousOn_univ]
  exact hf.continuousOn.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩)

/-- Internal (torus calculus).
Differentiate a torus slice in the parameter. -/
theorem torusParam_hasFDerivAt_slice {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set X} (hU : IsOpen U) {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))))
    {x : X} (hx : x ∈ U) (η : Fin 2 → ℝ) :
    HasFDerivAt (fun x' => f x' (torusProj η))
      ((fderiv ℝ (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (x, η)).comp
        (ContinuousLinearMap.inl ℝ X (Fin 2 → ℝ))) x := by
  have hO : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  have hxη : (x, η) ∈ U ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨hx, mem_univ η⟩
  have hD := (hf.contDiffAt (hO.mem_nhds hxη)).differentiableAt (by simp)
  change HasFDerivAt ((fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) ∘
    fun x' => (x', η)) _ x
  exact hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x η)

/-- Internal (torus calculus).
The parameter derivative is jointly smooth on the lift. -/
theorem torusParam_contDiffOn_fderiv {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set X} (hU : IsOpen U) {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : X × (Fin 2 → ℝ) => fderiv ℝ (fun x' => f x' (torusProj p.2)) p.1)
      (U ×ˢ (univ : Set (Fin 2 → ℝ))) := by
  let F (p : X × (Fin 2 → ℝ)) := f p.1 (torusProj p.2)
  have hO : IsOpen (U ×ˢ (univ : Set (Fin 2 → ℝ))) := hU.prod isOpen_univ
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) (U ×ˢ (univ : Set (Fin 2 → ℝ))) :=
    hf.fderiv_of_isOpen hO (by simp)
  refine (hd.clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inl ℝ X (Fin 2 → ℝ)))).congr ?_
  intro p hp
  exact (torusParam_hasFDerivAt_slice hU hf hp.1 p.2).fderiv

variable [FiniteDimensional ℝ X]

/-- Differentiation under the torus integral. -/
private theorem torusParam_hasFDerivAt_integral {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {U : Set X} (hU : IsOpen U) {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))))
    {x₀ : X} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ y, f x y) (∫ y, fderiv ℝ (fun x' => f x' y) x₀) x₀ := by
  let D (x : X) (y : Torus2) : X →L[ℝ] W := fderiv ℝ (fun x' => f x' y) x
  have hD := torusParam_contDiffOn_fderiv hU hf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hsub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Q) :=
    (isCompact_closedBall x₀ (r / 2)).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hD.continuousOn.mono fun p hp => ⟨hsub hp.1, mem_univ p.2⟩)
  have hbound : ∀ x ∈ Metric.closedBall x₀ (r / 2), ∀ y, ‖D x y‖ ≤ M := by
    intro x hx y
    obtain ⟨η, hη, rfl⟩ := torusParam_exists_cube_rep y
    exact hM (x, η) ⟨hx, hη⟩
  have hDiff : ∀ x ∈ U, ∀ y, HasFDerivAt (fun x' => f x' y) (D x y) x := by
    intro x hx y
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (torusParam_hasFDerivAt_slice hU hf hx η).differentiableAt.hasFDerivAt
  have hDcont : Continuous (D x₀) := torusParam_continuous_slice (f := D) hD hx₀
  have hmeas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (f x) (volume : Measure Torus2) := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (torusParam_continuous_slice hf hx).aestronglyMeasurable
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := f) (F' := D) (μ := (volume : Measure Torus2)) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x₀ (half_pos hr)) hmeas
    ((torusParam_continuous_slice hf hx₀).integrable_of_hasCompactSupport (.of_compactSpace _))
    hDcont.aestronglyMeasurable
    (Eventually.of_forall fun y x hx => hbound x hx y)
    (integrable_const _)
    (Eventually.of_forall fun y x hx => hDiff x (hsub hx) y)

private theorem torusParam_contDiffOn_nat {U : Set X} (hU : IsOpen U) (k : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {f : X → Torus2 → W},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
        (U ×ˢ (univ : Set (Fin 2 → ℝ))) →
      ContDiffOn ℝ (k : ℕ∞ω) (fun x => ∫ y, f x y) U := by
  induction k with
  | zero =>
    intro W _ _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (torusParam_hasFDerivAt_integral hU hf hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro W _ _ _ f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx =>
      (torusParam_hasFDerivAt_integral hU hf hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply (ih (f := fun x y => fderiv ℝ (fun x' => f x' y) x)
      (torusParam_contDiffOn_fderiv hU hf)).congr
    intro x hx
    exact (torusParam_hasFDerivAt_integral hU hf hx).hasFDerivWithinAt.fderivWithin
      (hU.uniqueDiffWithinAt hx)

/-- Internal. Joint smoothness on the lift `U × ℝ²` gives smoothness of the torus integral
(unnormalised Haar volume) on the open parameter set `U`. -/
theorem contDiffOn_torusIntegral_of_lift {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {U : Set X} (hU : IsOpen U) {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ y, f x y) U := by
  rw [contDiffOn_infty]
  intro k
  exact torusParam_contDiffOn_nat hU k hf

/-- Internal. Composite form for semigroup kernels: `x ↦ ∫ z, A x z ∘ B x z`. -/
theorem contDiffOn_torusIntegral_comp_of_lift {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set X} (hU : IsOpen U)
    {A B : X → Torus2 → E →L[ℝ] E}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ))))
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (U ×ˢ (univ : Set (Fin 2 → ℝ)))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ z, (A x z).comp (B x z)) U :=
  contDiffOn_torusIntegral_of_lift (f := fun x z => (A x z).comp (B x z)) hU (hA.clm_comp hB)

end TorusParametricIntegral

section GaussianJoin

open MeasureTheory Set

/-- Internal (L12432). The composed operator kernel of two continuous kernels on the torus
is Bochner integrable. -/
theorem integrable_kernel_comp_of_continuous
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P Q : Torus2 → W →L[ℝ] W} (hP : Continuous P) (hQ : Continuous Q) :
    Integrable (fun z => (Q z).comp (P z)) volume :=
  (hQ.clm_comp hP).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal (L12432). Generic join: if the earlier kernel `P` (source `y`) has Gaussian
bound with lag `a` and the later kernel `Q` (target `x`) has Gaussian bound with lag `b`,
the composed kernel `∫ z, Q z ∘ P z` has Gaussian bound with lag `a + b` and the product of
the growth factors. No measurability is needed: the majorant is continuous and integrable,
and the Bochner integral of a non-integrable integrand is `0`. -/
theorem norm_integral_kernel_comp_le_torusHeatKernel_add
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P Q : Torus2 → W →L[ℝ] W} {a b G H : ℝ} (ha : 0 < a) (hb : 0 < b) {y x : Torus2}
    (hP : ∀ z, ‖P z‖ ≤ G * torusHeatKernel a (z - y))
    (hQ : ∀ z, ‖Q z‖ ≤ H * torusHeatKernel b (x - z)) :
    ‖∫ z, (Q z).comp (P z)‖ ≤ H * G * torusHeatKernel (a + b) (x - y) := by
  have hka : Continuous (fun z : Torus2 => torusHeatKernel a (z - y)) :=
    (continuous_torusHeatKernel ha).comp (continuous_id.sub continuous_const)
  have hkb : Continuous (fun z : Torus2 => torusHeatKernel b (x - z)) :=
    (continuous_torusHeatKernel hb).comp (continuous_const.sub continuous_id)
  have hgInt : Integrable
      (fun z : Torus2 => H * G * (torusHeatKernel a (z - y) * torusHeatKernel b (x - z)))
      volume :=
    (continuous_const.mul (hka.mul hkb)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    ‖∫ z, (Q z).comp (P z)‖ ≤ ∫ z, ‖(Q z).comp (P z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, H * G * (torusHeatKernel a (z - y) * torusHeatKernel b (x - z)) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _)
        hgInt (Filter.Eventually.of_forall fun z => ?_)
      calc
        ‖(Q z).comp (P z)‖ ≤ ‖Q z‖ * ‖P z‖ := (Q z).opNorm_comp_le (P z)
        _ ≤ (H * torusHeatKernel b (x - z)) * (G * torusHeatKernel a (z - y)) :=
          mul_le_mul (hQ z) (hP z) (norm_nonneg _) ((norm_nonneg _).trans (hQ z))
        _ = H * G * (torusHeatKernel a (z - y) * torusHeatKernel b (x - z)) := by ring
    _ = H * G * torusHeatKernel (a + b) (x - y) := by
      rw [integral_const_mul]
      congr 1
      simpa only [mul_comm, add_comm] using integral_torusHeatKernel_sub_mul_sub hb ha x y

/-- Copy of the private `continuous_fundamentalSol_spatial_pair` of `Heat/KernelComposition`. -/
private theorem continuous_fundamentalSol_spatial_pair_join
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let Q (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := (s, v.1, t, v.2)
  have hQ : Continuous Q :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuousOn_univ.mp (hp.1.continuousOn.comp hQ.continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

variable {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L12432). At the jump time `τ`, the actual pre-jump curvature kernel's column
`z ↦ q s y τ z` is continuous. -/
theorem continuous_isCovHeatKernelCurv_jump_column
    (S : YMHSetting n 𝔤 V) {τ s : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket τ B q) (hs : 0 < s) (hsτ : s < τ) (y : Torus2) :
    Continuous (fun z => q s y τ z) :=
  (continuous_fundamentalSol_spatial_pair_join
    (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (B r)) τ q from hq)
    hs hsτ le_rfl).comp (continuous_const.prodMk continuous_id)

noncomputable local instance jumpCompositionOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- Internal (L12432). The joined kernel across the jump is Bochner integrable in `z`
whenever the restarted kernel's row `z ↦ Kp z x` is continuous. -/
theorem integrable_isCovHeatKernelCurv_jump_join
    (S : YMHSetting n 𝔤 V) {τ s : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket τ B q) (hs : 0 < s) (hsτ : s < τ)
    {Kp : Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (y x : Torus2)
    (hKc : Continuous (fun z => Kp z x)) :
    Integrable (fun z => (Kp z x).comp (q s y τ z)) volume :=
  integrable_kernel_comp_of_continuous
    (continuous_isCovHeatKernelCurv_jump_column S hq hs hsτ y) hKc

/-- Internal (L12428–12432, `e:jump_heat_kernel_bound`, `s < τ < t`). The actual pre-jump
curvature kernel `q⁻ s y τ z` (flow on `(0, τ]`), joined at the jump with a restarted kernel
`Kp z x` (instantiate `Kp z x := K⁺ 0 z x`) that has Gaussian bound with lag `t - τ`, obeys a
Gaussian bound with lag `t - s` and the product of the two growth factors. Conditional on the
restarted kernel's bound `hK`; not the source statement. -/
theorem norm_integral_isCovHeatKernelCurv_jump_join_le
    (S : YMHSetting n 𝔤 V) {τ s t H : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 τ) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket τ B q)
    (hs : 0 < s) (hsτ : s < τ) (hτt : τ < t)
    {Kp : Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (y x : Torus2)
    (hK : ∀ z, ‖Kp z x‖ ≤ H * torusHeatKernel (t - τ) (x - z)) :
    ‖∫ z, (Kp z x).comp (q s y τ z)‖ ≤
      H * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          (∫ r in s..τ, ⨆ w : Torus2, ‖curvature S (B r) w 0 1‖)) *
        torusHeatKernel (t - s) (x - y) := by
  have h := norm_integral_kernel_comp_le_torusHeatKernel_add
    (P := fun z => q s y τ z) (Q := fun z => Kp z x)
    (sub_pos.2 hsτ) (sub_pos.2 hτt)
    (fun z => Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel
      S hB hq hs hsτ le_rfl y z)
    hK
  rwa [show τ - s + (t - τ) = t - s by ring] at h

end GaussianJoin

section Rotation

open MeasureTheory

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `R = rotBlock id` as a linear isometry equivalence (copy of the private
`refinedRotation`, `Stochastic/RefinedExpectations.lean`). -/
private noncomputable def jumpRotBlockId {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : OneFormVal E ≃ₗᵢ[ℝ] OneFormVal E where
  toFun := rotBlock LinearMap.id
  invFun := fun v => -rotBlock LinearMap.id v
  map_add' v w := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp [add_comm]⟩)
  map_smul' c v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  left_inv v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  right_inv v := PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
  norm_map' v := by
    change ‖rotBlock LinearMap.id v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, rotBlock_apply_zero, rotBlock_apply_one,
      LinearMap.id_apply, norm_neg, add_comm]

omit [FiniteDimensional ℝ 𝔤] in
private theorem rotBlock_id_neg_rotBlock_id (w : OneFormVal 𝔤) :
    rotBlock LinearMap.id (-rotBlock LinearMap.id w) = w :=
  PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)

omit [FiniteDimensional ℝ 𝔤] in
private theorem neg_rotBlock_id_rotBlock_id (w : OneFormVal 𝔤) :
    -rotBlock LinearMap.id (rotBlock LinearMap.id w) = w :=
  PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (L12471–12472 and L12580–12594, the rotation through a composed kernel). If the
operator kernels `Q z` and `P z` both commute with `R = rotBlock id`, then so does the Bochner
composite `∫ Q(z) P(z) dμ(z)`. Conjugation `K ↦ R K R⁻¹` is a continuous linear equivalence of
the operator space, so it passes through the integral with no integrability hypothesis. -/
theorem integral_clm_comp_rotBlock_id_comm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q P : α → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (hQ : ∀ z w, Q z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (Q z w))
    (hP : ∀ z w, P z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (P z w))
    (v : OneFormVal 𝔤) :
    (∫ z, (Q z).comp (P z) ∂μ) (rotBlock LinearMap.id v) =
      rotBlock LinearMap.id ((∫ z, (Q z).comp (P z) ∂μ) v) := by
  let R : OneFormVal 𝔤 ≃L[ℝ] OneFormVal 𝔤 := jumpRotBlockId.toContinuousLinearEquiv
  let C := R.arrowCongr R
  have hcomp (z : α) : (Q z).comp (P z) = C ((Q z).comp (P z)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change Q z (P z w) = rotBlock LinearMap.id (Q z (P z (-rotBlock LinearMap.id w)))
    rw [← hQ, ← hP, rotBlock_id_neg_rotBlock_id]
  have hint : (∫ z, (Q z).comp (P z) ∂μ) = C (∫ z, (Q z).comp (P z) ∂μ) :=
    (integral_congr_ae (Filter.Eventually.of_forall hcomp)).trans
      (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) C _)
  calc (∫ z, (Q z).comp (P z) ∂μ) (rotBlock LinearMap.id v)
      = C (∫ z, (Q z).comp (P z) ∂μ) (rotBlock LinearMap.id v) :=
        congrArg (fun K : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 => K (rotBlock LinearMap.id v)) hint
    _ = rotBlock LinearMap.id ((∫ z, (Q z).comp (P z) ∂μ)
          (-rotBlock LinearMap.id (rotBlock LinearMap.id v))) := rfl
    _ = rotBlock LinearMap.id ((∫ z, (Q z).comp (P z) ∂μ) v) := by
        rw [neg_rotBlock_id_rotBlock_id]

/-- Internal (L12473–12478, curl of a rotation-commuting terminal field). If every `K x'`
commutes with `R`, then `curl_A (K · v)(x) = −∇_A^*(K · (R v))(x)`: the two terminal functions
`x' ↦ K x' (R v)` and `x' ↦ R (K x' v)` are equal as whole functions, then apply
`covCodiff_rotBlock_id`. No regularity is needed. -/
theorem covariantCurl_eq_neg_covCodiff_rotBlock_id_of_comm (S : YMHSetting n 𝔤 V)
    (K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (hK : ∀ x' w, K x' (rotBlock LinearMap.id w) = rotBlock LinearMap.id (K x' w))
    (A : Torus2 → OneFormVal 𝔤) (v : OneFormVal 𝔤) (x : Torus2) :
    covariantCurl S A (fun x' => K x' v) x =
      -covCodiff S.bracket A (fun x' => K x' (rotBlock LinearMap.id v)) x := by
  have hfun : (fun x' => K x' (rotBlock LinearMap.id v)) =
      fun x' => rotBlock LinearMap.id (K x' v) := funext fun x' => hK x' v
  rw [hfun, covCodiff_rotBlock_id, neg_neg]

/-- Internal (L12580–12594, the formula for the jump module). For the composed terminal kernel
`x' ↦ ∫ Q(x', z) P(z) dμ(z)`, with outgoing `Q(x', z)` and incoming `P(z)` columns commuting
with `R`: `curl_A(∫ Q P · v)(x) = −∇_A^*(∫ Q P · (R v))(x)`. -/
theorem covariantCurl_integral_clm_comp_eq_neg_covCodiff_rotBlock_id (S : YMHSetting n 𝔤 V)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Q : Torus2 → α → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (P : α → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (hQ : ∀ x' z w, Q x' z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (Q x' z w))
    (hP : ∀ z w, P z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (P z w))
    (A : Torus2 → OneFormVal 𝔤) (v : OneFormVal 𝔤) (x : Torus2) :
    covariantCurl S A (fun x' => (∫ z, (Q x' z).comp (P z) ∂μ) v) x =
      -covCodiff S.bracket A
        (fun x' => (∫ z, (Q x' z).comp (P z) ∂μ) (rotBlock LinearMap.id v)) x :=
  covariantCurl_eq_neg_covCodiff_rotBlock_id_of_comm S
    (fun x' => ∫ z, (Q x' z).comp (P z) ∂μ)
    (fun x' w => integral_clm_comp_rotBlock_id_comm (Q x') P (hQ x') hP w) A v x

noncomputable local instance jumpRotationOperatorGroup :
    NormedAddCommGroup (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (integrability of the composed integrand). Continuous columns on the compact torus
give a Bochner-integrable composite. The rotation lemmas above do not use this. -/
theorem integrable_clm_comp_of_continuous {Q P : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : Continuous Q) (hP : Continuous P) :
    Integrable (fun z => (Q z).comp (P z)) :=
  (hQ.clm_comp hP).integrable_of_hasCompactSupport (.of_compactSpace _)

end Rotation

section JumpKernel

open Filter MeasureTheory Set
open scoped ContDiff Topology

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem jump_isYMFlowOn_shift {S : YMHSetting n 𝔤 V} {a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc a b) B) :
    IsYMFlowOn S (Icc 0 (b - a)) (fun r => B (a + r)) :=
  (hB.comp_const_add a).mono fun r hr =>
    show a + r ∈ Icc a b from ⟨by linarith [hr.1], by linarith [hr.2]⟩

omit [FiniteDimensional ℝ 𝔤] in
private theorem jump_sourceSlice_shift {σ b : ℝ}
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ b, ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) :
    ∀ t ∈ Ioc 0 (b - σ), ∀ x z,
      Tendsto (fun r => qp r z t x) (𝓝[>] 0) (𝓝 (Kp (σ + t) x z)) := by
  intro t ht x z
  simpa only [add_sub_cancel_left] using hKp (σ + t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ x z

private theorem continuous_jump_sourceSlice {S : YMHSetting n 𝔤 V} {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) :
    Continuous (fun p : Torus2 × Torus2 => Kp t p.1 p.2) := by
  simpa only [add_sub_cancel] using
    continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice S (jump_isYMFlowOn_shift hBp) hqp
      (jump_sourceSlice_shift hKp) (sub_pos.mpr ht.1) (sub_le_sub_right ht.2 σ)

private theorem jump_integral_comp_assoc {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {L R : Torus2 → W →L[ℝ] W} {K : Torus2 → Torus2 → W →L[ℝ] W}
    (hL : Continuous L) (hR : Continuous R)
    (hK : Continuous (fun p : Torus2 × Torus2 => K p.1 p.2)) :
    (∫ z, (∫ w, (L w).comp (K w z)).comp (R z)) =
      ∫ w, (L w).comp (∫ z, (K w z).comp (R z)) := by
  let M := ContinuousLinearMap.compL ℝ W W W
  have hleft (z : Torus2) : (∫ w, (L w).comp (K w z)).comp (R z) =
      ∫ w, (L w).comp ((K w z).comp (R z)) := by
    change M.flip (R z) (∫ w, (L w).comp (K w z)) = _
    have hc : Continuous (fun w => (L w).comp (K w z)) :=
      hL.clm_comp (hK.comp (continuous_id.prodMk (continuous_const (y := z))))
    rw [← (M.flip (R z)).integral_comp_comm
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun w =>
      ContinuousLinearMap.comp_assoc (L w) (K w z) (R z))
  have hright (w : Torus2) : (L w).comp (∫ z, (K w z).comp (R z)) =
      ∫ z, (L w).comp ((K w z).comp (R z)) := by
    have hc : Continuous (fun z => (K w z).comp (R z)) :=
      (hK.comp ((continuous_const (y := w)).prodMk continuous_id)).clm_comp hR
    exact ((M (L w)).integral_comp_comm
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  simp only [hleft, hright]
  have hf := (hL.comp continuous_snd).clm_comp
    ((hK.comp continuous_swap).clm_comp (hR.comp continuous_fst))
  exact integral_integral_swap (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem contDiffOn_jump_preKernel_lift {S : YMHSetting n 𝔤 V} {a σ : ℝ}
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) =>
        qm (p.1.1 - a) (torusProj p.1.2) (σ - a) (torusProj p.2))
      ((Ioo a σ ×ˢ univ) ×ˢ univ) := by
  refine hqm.1.comp
    ((((contDiff_fst.comp contDiff_fst).sub contDiff_const).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn)
    (fun p hp => ⟨sub_pos.mpr hp.1.1.1, sub_lt_sub_right hp.1.1.2 _, le_rfl⟩)

/-- Internal (L12423–12426 `notation:tstop` and L12433–12434; the `B⁺` kernel at source time `σ`
exists, so `hKp` is not vacuous). Route: `exists_tendsto_isCovHeatKernelCurv_sourceSlice` for
`Bp(σ + ·)` on `[0, a + 2 − σ]` (`IsYMFlowOn.comp_const_add`, preimage of `Icc σ (a + 2)`),
`b = t − σ`, and choice. -/
theorem exists_tendsto_isCovHeatKernelCurv_jumpSlice (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp) :
    ∃ Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
      ∀ t ∈ Ioc σ (a + 2), ∀ x z, Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0)
        (𝓝 (Kp t x z)) := by
  classical
  have hex (t : ℝ) (ht : t ∈ Ioc σ (a + 2)) (x : Torus2) :
      ∃ K : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
        ∀ z, Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (K z)) := by
    obtain ⟨K, _, hK⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S
      (jump_isYMFlowOn_shift hBp) hqp (sub_pos.mpr ht.1) (sub_le_sub_right ht.2 σ) x
    exact ⟨K, hK⟩
  exact ⟨fun t x z => if ht : t ∈ Ioc σ (a + 2) then (hex t ht x).choose z else 0,
    fun t ht x z => by simpa only [dite_eq_left ht] using (hex t ht x).choose_spec z⟩

/-- Internal (Q2: the glued kernel is the frozen propagation from `σ` of `𝔮⁻(s, y; σ, ·) w`;
L12433–12434, L6229–6243). For `a < s < σ < t ≤ a + 2`, if `u₀` is represented by
`z ↦ 𝔮⁻(s, y; σ, z) w` and `v` is the frozen propagation of `u₀` along `B⁺(σ + ·)` on
`(0, a + 2 − σ]`, then `v(t − σ, x) = Q(s, y; t, x) w`. Route:
`IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice` (`f` continuous by `hqm.1` at the
terminal face `σ − a`), then `hQ` and `ContinuousLinearMap.integral_apply`. -/
theorem IsCovHeatPropagationCurv.apply_eq_jumpKernel (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {s : ℝ} (hs : s ∈ Ioo a σ) (y : Torus2)
    (w : OneFormVal 𝔤) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z w))
    {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => Bp (σ + τ)) u₀ v)
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2) :
    v (t - σ) x = Q s y t x w := by
  have hqmC := continuous_isCovHeatKernelCurv_jump_column S hqm
    (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) y
  rw [IsCovHeatPropagationCurv.apply_eq_integral_sourceSlice (jump_isYMFlowOn_shift hBp)
    hqp hκ hκ₂ hu₀ (hqmC.clm_apply continuous_const) hv (sub_pos.mpr ht.1)
    (sub_le_sub_right ht.2 σ) (hKp t ht x), hQ s hs y t ht x,
    ContinuousLinearMap.integral_apply
      (integrable_isCovHeatKernelCurv_jump_join S hqm (sub_pos.mpr hs.1)
        (Kp := fun z x => Kp t x z) (sub_lt_sub_right hs.2 a) y x
        ((continuous_jump_sourceSlice hBp hqp hKp ht).comp
          (continuous_const.prodMk continuous_id)))]
  rfl

/-- Internal (L12433–12434, the semigroup property of the glued kernel through `m ∈ (σ, t)`).
For `a < s < σ < m < t ≤ a + 2`, `Q(s, y; t, x) = ∫_w 𝔮⁺(m, w; t, x) Q(s, y; m, w) dw`. Route:
`hQ` at `t` and `m`, `eq_integral_comp_of_tendsto_isCovHeatKernelCurv_sourceSlice` for `Kp`
(`Bp(σ + ·)`, `m − σ < t − σ`), and Fubini for the bounded continuous integrands (Gaussian
bounds, `continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice`; `ContinuousLinearMap.compL`
commutes with the Bochner integral).
The proof obtains integrability from continuity on the compact torus and its product. -/
theorem jumpKernel_eq_integral_comp (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {m t : ℝ} (hσm : σ < m) (hmt : m < t) (ht : t ≤ a + 2) :
    ∀ s ∈ Ioo a σ, ∀ y x,
      Q s y t x = ∫ w, (qp (m - σ) w (t - σ) x).comp (Q s y m w) := by
  intro s hs y x
  have hm : m ∈ Ioc σ (a + 2) := ⟨hσm, hmt.le.trans ht⟩
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσm.trans hmt, ht⟩
  have hcomp (z : Torus2) : Kp t x z = ∫ w, (qp (m - σ) w (t - σ) x).comp (Kp m w z) := by
    simpa only [add_sub_cancel] using eq_integral_comp_of_tendsto_isCovHeatKernelCurv_sourceSlice
      S (jump_isYMFlowOn_shift hBp) hqp (jump_sourceSlice_shift hKp)
      (sub_pos.mpr hσm) (sub_lt_sub_right hmt σ) (sub_le_sub_right ht σ) x z
  have hL : Continuous (fun w => qp (m - σ) w (t - σ) x) :=
    (continuous_fundamentalSol_spatial_pair_join
      (show IsFundamentalSolOn _ _ qp from hqp)
      (sub_pos.mpr hσm) (sub_lt_sub_right hmt σ) (sub_le_sub_right ht σ)).comp
      (continuous_id.prodMk continuous_const)
  simp only [hQ s hs y _ ht' x, hQ s hs y m hm, hcomp]
  exact jump_integral_comp_assoc hL
    (continuous_isCovHeatKernelCurv_jump_column S hqm
      (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) y)
    (continuous_jump_sourceSlice hBp hqp hKp hm)

/-- Internal (J2a; L12429–12434, `e:jump_heat_kernel_bound` for a pre-jump flow singular at `a`).
The statement of `norm_jumpKernel_le` with `hBm` on `Ioc a σ`. The exponent `∫_s^σ` is finite for
`s > a` without `hInt`. Route: the proof of `norm_jumpKernel_le` verbatim; it uses `hBm` only as
`(jump_isYMFlowOn_shift hBm).mono Ioc_subset_Icc_self`, which becomes the `Ioc` translation
(`IsYMFlowOn.comp_const_add` and `IsYMFlowOn.mono` onto `Ioc 0 (σ − a)`). Prove this first and
re-prove `norm_jumpKernel_le` as its 2-line corollary (`hBm.mono Ioc_subset_Icc_self`). -/
theorem norm_jumpKernel_le_of_Ioc (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y x : Torus2) :
    ‖Q s y t x‖ ≤
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in s..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
          ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
        torusHeatKernel (t - s) (x - y) := by
  let F (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let c := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have hp (z : Torus2) :
      ‖Kp t x z‖ ≤ Real.exp (c * ∫ r in σ..t, F Bp r) * torusHeatKernel (t - σ) (x - z) := by
    have h := norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice S (jump_isYMFlowOn_shift hBp) hqp
      (sub_pos.mpr ht.1) (sub_le_sub_right ht.2 σ) (hKp t ht x z)
    change _ ≤ Real.exp (c * ∫ r in (0 : ℝ)..(t - σ), F Bp (σ + r)) * _ at h
    simpa only [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel] using h
  rw [hQ s hs y t ht x]
  have h := norm_integral_isCovHeatKernelCurv_jump_join_le S (t := t - a)
    (H := Real.exp (c * ∫ r in σ..t, F Bp r)) (Kp := fun z x => Kp t x z)
    ((hBm.comp_const_add a).mono fun r hr => show a + r ∈ Ioc a σ from
      ⟨by linarith [hr.1], by linarith [hr.2]⟩) hqm
    (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) (sub_lt_sub_right ht.1 a) y x
    (fun z => by simpa only [sub_sub_sub_cancel_right] using hp z)
  change _ ≤ Real.exp (c * ∫ r in σ..t, F Bp r) *
    Real.exp (c * ∫ r in (s - a)..(σ - a), F Bm (a + r)) *
    torusHeatKernel ((t - a) - (s - a)) (x - y) at h
  rw [intervalIntegral.integral_comp_add_left, add_sub_cancel, add_sub_cancel,
    ← Real.exp_add, sub_sub_sub_cancel_right] at h
  simpa only [← mul_add, add_comm (∫ r in σ..t, F Bp r)] using h

/-- Internal (L12429–12434, `e:jump_heat_kernel_bound` for `𝔮_B`, `s < σ < t`). For
`a < s < σ < t ≤ a + 2`,
`‖Q(s, y; t, x)‖ ≤ exp(2‖[·,·]‖ (∫_s^σ sup|F_{B⁻}| + ∫_σ^t sup|F_{B⁺}|)) p(t − s, x − y)`
(the source's `Gr_{[s,t]}(C₀F_B)(t − s)^{−1}e^{−c|x−y|²/(t−s)}` with the flat kernel).
Route: `hQ`, `norm_integral_le_integral_norm`, `ContinuousLinearMap.opNorm_comp_le`;
`norm_le_of_tendsto_isCovHeatKernelCurv_sourceSlice` for `Kp` (exponent translated by
`intervalIntegral.integral_comp_add_left`),
`Proofs.norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel` for `qm` (`Bm(a + ·)` on
`Ioc 0 (σ − a)`), and the flat semigroup `integral_torusHeatKernel_mul_sub`
after `z ↦ z + y` (`torusHeatKernel_neg`).
The proof uses the existing Gaussian join estimate for the composition and semigroup step. -/
theorem norm_jumpKernel_le (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Icc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y x : Torus2) :
    ‖Q s y t x‖ ≤
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in s..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
          ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
        torusHeatKernel (t - s) (x - y) := by
  exact norm_jumpKernel_le_of_Ioc S (hBm.mono Ioc_subset_Icc_self) hBp hqm hqp hKp hQ hs ht y x

/-- Internal (L12433–12441; smoothness of the glued kernel in the noise variables on `(a, σ)`,
which makes every window `[r, σ'] ⊂ (a, σ)` admissible; up to `σ` only boundedness is used,
`norm_jumpKernel_le`). For `t ∈ (σ, a + 2]` and `x`, `(s, y) ↦ Q(s, y; t, x)` is smooth on
`(a, σ) × 𝕋²`. Route: `hQ` on the open set (`ContDiffOn.congr`), then
`contDiffOn_torusIntegral_of_lift` with
`F (s, η) z = (Kp t x z).comp (qm (s − a) (torusProj η) (σ − a) z)`: smooth in `(s, η)` by `hqm.1`
on `{0 < s' < t' ≤ σ − a}` at `t' = σ − a`; the derivatives are `(Kp t x z).comp (D^k qm …)`,
jointly continuous by `hqm.1` and `continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice`.
The proof uses `contDiffOn_torusIntegral_of_lift` with the smooth lifted source slice. -/
theorem contDiffOn_jumpKernel_source (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 (torusProj p.2) t x)
      (Ioo a σ ×ˢ univ) := by
  obtain ⟨K, hK, hlim⟩ := exists_tendsto_isCovHeatKernelCurv_sourceSlice S
    (jump_isYMFlowOn_shift hBp) hqp (sub_pos.mpr ht.1) (sub_le_sub_right ht.2 σ) x
  have heq : Kp t x = K := funext fun z => tendsto_nhds_unique (hKp t ht x z) (hlim z)
  -- The finite-dimensional extra coordinate places the parameter in the operator universe.
  let U : Set ((ℝ × (Fin 2 → ℝ)) × OneFormVal 𝔤) := (Ioo a σ ×ˢ univ) ×ˢ univ
  let F (p : (ℝ × (Fin 2 → ℝ)) × OneFormVal 𝔤) (z : Torus2) :=
    (K z).comp (qm (p.1.1 - a) (torusProj p.1.2) (σ - a) z)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ((ℝ × (Fin 2 → ℝ)) × OneFormVal 𝔤) × (Fin 2 → ℝ) =>
        F p.1 (torusProj p.2)) (U ×ˢ univ) :=
    ((hK.comp contDiff_snd).contDiffOn).clm_comp
      ((contDiffOn_jump_preKernel_lift hqm).comp
        (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun _ hp => ⟨hp.1.1, hp.2⟩))
  have hInt := contDiffOn_torusIntegral_of_lift
    (show IsOpen U from (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ) hF
  refine (hInt.comp (contDiff_id.prodMk (contDiff_const (c := (0 : OneFormVal 𝔤)))).contDiffOn
    (fun p hp => show (p, (0 : OneFormVal 𝔤)) ∈ U from ⟨hp, mem_univ _⟩)).congr ?_
  intro p hp
  rw [hQ p.1 hp.1 (torusProj p.2) t ht x, heq]
  rfl


/-- Internal (torus calculus).
Differentiate a lifted family under a continuously weighted integral. -/
theorem jump_hasFDerivAt_integral_clm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {W F : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set X} (hU : IsOpen U) {f : X → Torus2 → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (U ×ˢ univ))
    {L : Torus2 → W →L[ℝ] F} (hL : Continuous L) {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun p => ∫ z, L z (f p z))
      (∫ z, (L z).comp (fderiv ℝ (fun p => f p z) x)) x := by
  let D (p : X) (z : Torus2) := (L z).comp (fderiv ℝ (fun p' => f p' z) p)
  have hD := torusParam_contDiffOn_fderiv hU hf
  have hDc : ContinuousOn (fun p : X × (Fin 2 → ℝ) => D p.1 (torusProj p.2)) (U ×ˢ univ) :=
    ((hL.comp (torusProj_isOpenQuotientMap.continuous.comp continuous_snd)).continuousOn).clm_comp
      hD.continuousOn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let C : Set (Fin 2 → ℝ) := univ.pi fun _ => Icc 0 (2 * Real.pi)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (x := x) (r := r / 2)).prod
    (show IsCompact C from isCompact_univ_pi fun _ => isCompact_Icc)).exists_bound_of_continuousOn
      (hDc.mono fun p hp => ⟨hsub hp.1, mem_univ p.2⟩)
  have hbound (p : X) (hp : p ∈ Metric.closedBall x (r / 2)) (z : Torus2) : ‖D p z‖ ≤ M := by
    obtain ⟨η, hη, rfl⟩ := torusParam_exists_cube_rep z
    exact hM (p, η) ⟨hp, hη⟩
  have hDiff (p : X) (hp : p ∈ U) (z : Torus2) :
      HasFDerivAt (fun p' => L z (f p' z)) (D p z) p := by
    obtain ⟨η, rfl⟩ := torusProj_surjective z
    exact (L _).hasFDerivAt.comp p
      (torusParam_hasFDerivAt_slice hU hf hp η).differentiableAt.hasFDerivAt
  have hcont (p : X) (hp : p ∈ U) : Continuous (fun z => L z (f p z)) :=
    hL.clm_apply (torusParam_continuous_slice hf hp)
  have hDcont : Continuous (D x) :=
    hL.clm_comp (torusParam_continuous_slice (f := fun p z => fderiv ℝ (fun p' => f p' z) p) hD hx)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p z => L z (f p z)) (F' := D) (μ := (volume : Measure Torus2))
    (bound := fun _ => M) (Metric.closedBall_mem_nhds x (half_pos hr))
    (Eventually.mono (hU.mem_nhds hx) fun p hp => (hcont p hp).aestronglyMeasurable)
    ((hcont x hx).integrable_of_hasCompactSupport (.of_compactSpace _))
    hDcont.aestronglyMeasurable (Eventually.of_forall fun z p hp => hbound p hp z)
    (integrable_const _) (Eventually.of_forall fun z p hp => hDiff p (hsub hp) z)

/-- Internal (torus calculus).
A continuously weighted integral is smooth to every finite order. -/
theorem jump_contDiffOn_integral_clm_nat {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {U : Set X} (hU : IsOpen U) (k : ℕ) :
    ∀ {W F : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : X → Torus2 → W} {L : Torus2 → W →L[ℝ] F},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => f p.1 (torusProj p.2)) (U ×ˢ univ) →
      Continuous L → ContDiffOn ℝ (k : ℕ∞ω) (fun x => ∫ z, L z (f x z)) U := by
  induction k with
  | zero =>
    intro W F _ _ _ _ _ f L hf hL
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx =>
      (jump_hasFDerivAt_integral_clm hU hf hL hx).continuousAt.continuousWithinAt
  | succ k ih =>
    intro W F _ _ _ _ _ f L hf hL
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx =>
      (jump_hasFDerivAt_integral_clm hU hf hL hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (ih (f := fun x z => fderiv ℝ (fun p => f p z) x)
      (L := fun z => ContinuousLinearMap.compL ℝ X W F (L z))
      (torusParam_contDiffOn_fderiv hU hf)
      ((ContinuousLinearMap.compL ℝ X W F).continuous.comp hL)).congr ?_
    intro x hx
    exact (jump_hasFDerivAt_integral_clm hU hf hL hx).hasFDerivWithinAt.fderivWithin
      (hU.uniqueDiffWithinAt hx)


private theorem jump_covDTerminalKernel_integral_comp {W : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {A : Torus2 → Torus2 → W →L[ℝ] W}
    (hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      A (torusProj p.2) (torusProj p.1)))
    {B : Torus2 → W →L[ℝ] W} (hB : Continuous B)
    (C : Torus2 → W →L[ℝ] W) (k : Fin 2) (x : Torus2) :
    covDTerminalKernel C k (fun x => ∫ w, (A w x).comp (B w)) x =
      ∫ w, (covDTerminalKernel C k (A w) x).comp (B w) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let M := ContinuousLinearMap.compL ℝ W W W
  let L (w : Torus2) := M.flip (B w)
  have hL : Continuous L := M.flip.continuous.comp hB
  let f (η : Fin 2 → ℝ) (w : Torus2) := A w (torusProj η)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      f p.1 (torusProj p.2)) ((univ : Set (Fin 2 → ℝ)) ×ˢ univ) := hA.contDiffOn
  have hI := jump_hasFDerivAt_integral_clm isOpen_univ hf hL (mem_univ ξ)
  let d (w : Torus2) := (L w).comp (fderiv ℝ (fun η => f η w) ξ)
  have hDc : Continuous d := hL.clm_comp (torusParam_continuous_slice
    (f := fun η w => fderiv ℝ (fun v => f v w) η)
    (torusParam_contDiffOn_fderiv isOpen_univ hf) (mem_univ ξ))
  change HasFDerivAt ((fun x => ∫ w, (A w x).comp (B w)) ∘ torusProj) (∫ w, d w) ξ at hI
  have hpoint (w : Torus2) : d w (Pi.single k 1) =
      (torusPartial k (A w) (torusProj ξ)).comp (B w) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective w
    have h := (hA.comp (contDiff_id.prodMk (contDiff_const (c := η)))).differentiable (by simp) ξ
    change DifferentiableAt ℝ (A (torusProj η) ∘ torusProj) ξ at h
    rw [torusPartial_torusProj h]
    rfl
  have hF : Continuous (fun w => (A w (torusProj ξ)).comp (B w)) :=
    hL.clm_apply (torusParam_continuous_slice hf (mem_univ ξ))
  unfold covDTerminalKernel
  rw [torusPartial_torusProj hI.differentiableAt, hI.fderiv,
    ContinuousLinearMap.integral_apply
      (hDc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  change (∫ w, d w (Pi.single k 1)) +
    M (C (torusProj ξ)) (∫ w, (A w (torusProj ξ)).comp (B w)) = _
  rw [← (M (C (torusProj ξ))).integral_comp_comm
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hdInt : Integrable (fun w => d w (Pi.single k 1)) volume :=
    (hDc.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hCInt : Integrable (fun w => M (C (torusProj ξ)) ((A w (torusProj ξ)).comp (B w))) volume :=
    ((M (C (torusProj ξ))).continuous.comp hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_add hdInt hCInt]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change d w (Pi.single k 1) + (C (torusProj ξ)).comp ((A w (torusProj ξ)).comp (B w)) =
    (torusPartial k (A w) (torusProj ξ) + (C (torusProj ξ)).comp (A w (torusProj ξ))).comp (B w)
  rw [hpoint, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]

private theorem continuous_jump_join {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {L R : Torus2 → Torus2 → W →L[ℝ] W}
    (hL : Continuous (fun p : Torus2 × Torus2 => L p.1 p.2))
    (hR : Continuous (fun p : Torus2 × Torus2 => R p.1 p.2)) :
    Continuous (fun p : Torus2 × Torus2 => ∫ z, (L z p.2).comp (R p.1 z)) := by
  have hc : Continuous (fun p : (Torus2 × Torus2) × Torus2 => (L p.2 p.1.2).comp (R p.1.1 p.2)) :=
    (hL.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).clm_comp
      (hR.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ)
    (f := fun (p : Torus2 × Torus2) z => (L z p.2).comp (R p.1 z)) hc isCompact_univ

private theorem continuous_jumpKernel_spatial (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) :
    Continuous (fun p : Torus2 × Torus2 => Q s p.1 t p.2) :=
  (continuous_jump_join (L := fun z x => Kp t x z) (R := fun y z => qm (s - a) y (σ - a) z)
    ((continuous_jump_sourceSlice hBp hqp hKp ht).comp continuous_swap)
    (continuous_fundamentalSol_spatial_pair_join
      (show IsFundamentalSolOn (fun r => covLapCurv S S.bracket (Bm (a + r))) (σ - a) qm from hqm)
      (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) le_rfl)).congr
    (fun p => (hQ s hs p.1 t ht p.2).symm)

private theorem terminalGradient_jumpKernel_eq_integral_comp (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s m t : ℝ} (hs : s ∈ Ioo a σ) (hσm : σ < m) (hmt : m < t) (ht : t ≤ a + 2)
    (k : Fin 2) (y x : Torus2) :
    curvatureTerminalGradientKernel S Bp Q k s y t x =
      ∫ w, (curvatureTerminalGradientKernel S (fun r => Bp (σ + r)) qp k
        (m - σ) w (t - σ) x).comp (Q s y m w) := by
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      qp (m - σ) (torusProj p.2) (t - σ) (torusProj p.1)) :=
    hqp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)))
      (fun _ => ⟨sub_pos.mpr hσm, sub_lt_sub_right hmt σ, sub_le_sub_right ht σ⟩)
  have hB : Continuous (Q s y m) :=
    (continuous_jumpKernel_spatial S hBp hqm hqp hKp hQ hs ⟨hσm, hmt.le.trans ht⟩).comp
      (continuous_const.prodMk continuous_id)
  unfold curvatureTerminalGradientKernel
  simp only [add_sub_cancel]
  rw [show Q s y t = _ from
    funext (jumpKernel_eq_integral_comp S hBp hqm hqp hKp hQ hσm hmt ht s hs y)]
  exact jump_covDTerminalKernel_integral_comp hA hB _ k x

private theorem continuous_jump_postGradient (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {m t : ℝ} (hσm : σ < m) (hmt : m < t) (ht : t ≤ a + 2) (k : Fin 2) :
    Continuous (fun p : Torus2 × Torus2 =>
      curvatureTerminalGradientKernel S (fun r => Bp (σ + r)) qp k (m - σ) p.1 (t - σ) p.2) := by
  have hB : Continuous (Bp t) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice hBp.1 ⟨(hσm.trans hmt).le, ht⟩).continuous
  have hB' : Continuous (Bp (σ + (t - σ))) := by simpa only [add_sub_cancel] using hB
  exact (fluctuation_continuous_terminalGradient S (sub_le_sub_right ht σ) hB' hqp k).comp
    ((continuous_const (y := (⟨m - σ, sub_pos.mpr hσm, sub_lt_sub_right hmt σ⟩ :
      Ioo (0 : ℝ) (t - σ)))).prodMk continuous_id)


/-- Internal (L12435–12441 and L13227–13236; smoothness of the differentiated glued kernel
`∇^k_{B(t)} Q(·, ·; t, x)` in the noise variables on `(a, σ)`). Route: `jumpKernel_eq_integral_comp`
at `m = (σ + t)/2`, differentiated in `x` under the integral (as
`terminalGradientKernel_shift_eq_integral_comp`; `∇^k` uses `Bp t`, which is the connection of
`Bp(σ + ·)` at `t − σ`), then `contDiffOn_torusIntegral_of_lift` with the
continuous weight `w ↦ ∇^k 𝔮⁺(m, w; t, x)` and the `(s, y)`-derivatives of `Q(·, ·; m, w)` from the
proof of `contDiffOn_jumpKernel_source` (continuous in `w` by
`continuous_of_tendsto_isCovHeatKernelCurv_sourceSlice`).
After Fubini, the proof uses the lifted differentiation argument of
`contDiffOn_torusIntegral_of_lift` with a continuous operator weight. -/
theorem contDiffOn_terminalGradient_jumpKernel_source (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) =>
        curvatureTerminalGradientKernel S Bp Q k p.1 (torusProj p.2) t x)
      (Ioo a σ ×ˢ univ) := by
  let m := (σ + t) / 2
  have hσm : σ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  have hm : m ∈ Ioc σ (a + 2) := ⟨hσm, hmt.le.trans ht.2⟩
  let A := fun w => curvatureTerminalGradientKernel S (fun r => Bp (σ + r)) qp k
    (m - σ) w (t - σ) x
  have hA : Continuous A :=
    (continuous_jump_postGradient S hBp hqp hσm hmt ht.2 k).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hK := continuous_jump_sourceSlice hBp hqp hKp hm
  let L (z : Torus2) := ∫ w, (A w).comp (Kp m w z)
  have hL : Continuous L := by
    exact (continuous_jump_join (L := fun w _ => A w) (R := fun z w => Kp m w z)
      (hA.comp continuous_fst) (hK.comp continuous_swap)).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  let M := ContinuousLinearMap.compL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) (OneFormVal 𝔤)
  have hInt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => ∫ z, (L z).comp (qm (p.1 - a) (torusProj p.2) (σ - a) z))
      (Ioo a σ ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro j
    exact jump_contDiffOn_integral_clm_nat (isOpen_Ioo.prod isOpen_univ) j
      (W := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
      (f := fun (p : ℝ × (Fin 2 → ℝ)) z => qm (p.1 - a) (torusProj p.2) (σ - a) z)
      (L := fun z => M (L z)) (contDiffOn_jump_preKernel_lift hqm) (M.continuous.comp hL)
  refine hInt.congr fun p hp => ?_
  rw [terminalGradient_jumpKernel_eq_integral_comp S hBp hqm hqp hKp hQ hp.1 hσm hmt ht.2 k]
  simp only [hQ p.1 hp.1 (torusProj p.2) m hm]
  exact (jump_integral_comp_assoc hA
    (continuous_isCovHeatKernelCurv_jump_column S hqm
      (sub_pos.mpr hp.1.1) (sub_lt_sub_right hp.1.2 a) (torusProj p.2)) hK).symm

/-- Internal (L13146–13261; joint continuity of `Q(s, ·; t, ·)` and `∇^k Q(s, ·; t, ·)` in
`(y, x)`, used for the field point and the per-slice kernel lemmas). For `a < s < σ < t ≤ a + 2`.
Route: `jumpKernel_eq_integral_comp` at `m = (σ + t)/2` (and its `x`-differentiated form);
dominated convergence with `𝔮⁺(m, w; t, x)`, `∇^k 𝔮⁺(m, w; t, x)` jointly continuous in `(w, x)`
(`hqp.1`, compact) and `Q(s, ·; m, w)` continuous in `y` (`contDiffOn_jumpKernel_source` at `m`),
bounded by `norm_jumpKernel_le`.
The proof uses joint continuity of the compact torus integrands directly.
The pre-jump flow hypothesis of earlier versions was unused and has been removed. -/
theorem continuous_jumpKernel_field (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) :
    Continuous (fun p : Torus2 × Torus2 => Q s p.1 t p.2) ∧
      ∀ k : Fin 2, Continuous (fun p : Torus2 × Torus2 =>
        curvatureTerminalGradientKernel S Bp Q k s p.1 t p.2) := by
  let m := (σ + t) / 2
  have hσm : σ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  refine ⟨continuous_jumpKernel_spatial S hBp hqm hqp hKp hQ hs ht, fun k => ?_⟩
  have hOut := continuous_jump_postGradient S hBp hqp hσm hmt ht.2 k
  have hIn := continuous_jumpKernel_spatial S hBp hqm hqp hKp hQ hs ⟨hσm, hmt.le.trans ht.2⟩
  exact (continuous_jump_join
    (L := fun w x => curvatureTerminalGradientKernel S (fun r => Bp (σ + r)) qp k
      (m - σ) w (t - σ) x) (R := fun y w => Q s y m w) hOut hIn).congr fun p =>
    (terminalGradient_jumpKernel_eq_integral_comp S hBp hqm hqp hKp hQ hs hσm hmt ht.2 k
      p.1 p.2).symm


private theorem jump_integral_curvaturePotential_le (S : YMHSetting n 𝔤 V)
    {m t : ℝ} (hmt : m < t) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc m t ×ˢ univ)) :
    (∫ r in m..t, ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖) ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ *
        (∫ r in m..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) := by
  have hc := continuous_curvature_on_torus_slab S hmt hB
  obtain ⟨hF, hFle⟩ := continuousOn_iSup_norm_torus_slab
    (F := fun r z => curvature S (B r) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hc))
  have hp : Continuous (fun p : Icc m t × Torus2 =>
      Proofs.curvatureHeatPotential S S.bracket (B p.1) p.2) := by
    unfold Proofs.curvatureHeatPotential
    exact ((Proofs.curvatureHeatAction S.bracket).continuous.comp hc).const_smul (2 : ℝ)
  have hp' := (continuousOn_iSup_norm_torus_slab
    (F := fun r => Proofs.curvatureHeatPotential S S.bracket (B r)) hp).1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hmt.le (hp'.intervalIntegrable_of_Icc hmt.le)
    ((hF.const_mul _).intervalIntegrable_of_Icc hmt.le) ?_
  intro r hr
  exact ciSup_le fun z => (Proofs.norm_curvatureHeatPotential_bracket_le S (B r) z).trans
    (mul_le_mul_of_nonneg_left (hFle r hr z) (by positivity))

private theorem exists_norm_jump_postGradient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
      ∀ {m t : ℝ}, 0 < m → m < t → t ≤ T → t - m ≤ 1 → ∀ (k : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S B q k m y t x‖ ≤
          C * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
            (∫ r in m..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖)) *
          (1 + weightedCurvatureGradient01L1 S S.bracket B m t) / Real.sqrt (t - m) *
          torusHeatKernel (8 * (t - m)) (x - y) := by
  obtain ⟨C₀, hC₀, hgrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hflat⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  let C := Real.sqrt (C₀ * D)
  refine ⟨C * (32 * Real.pi), by dsimp [C]; positivity, ?_⟩
  intro S T B hB q hq m t hm hmt ht hlag k y x
  let d := t - m
  let F := 1 + weightedCurvatureGradient01L1 S S.bracket B m t
  let P := ∫ r in m..t, ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S S.bracket (B r) z‖
  let J := ∫ r in m..t, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let G := Real.exp (-‖x - y‖ ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hmt
  have hF₀ : 0 ≤ weightedCurvatureGradient01L1 S S.bracket B m t :=
    intervalIntegral.integral_nonneg hmt.le fun r _ =>
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
        (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hP : P ≤ 2 * ‖S.bracket.toContinuousBilinearMap‖ * J :=
    jump_integral_curvaturePotential_le S hmt (B := B)
      ((hB.1.of_le (by simp)).mono (prod_mono
        (fun _ hr => ⟨hm.trans_le hr.1, hr.2.trans ht⟩) Subset.rfl))
  have hG₂ : Real.exp (-‖x - y‖ ^ 2 / (8 * d)) = G ^ 2 := by
    dsimp only [G]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring_nf
  have hLag := hflat hd hlag (x - y)
  rw [hG₂] at hLag
  have hraw : ‖curvatureTerminalGradientKernel S B q k m y t x‖ ≤
      Real.exp (2 * P) * (C * F * G / (d * Real.sqrt d)) := by
    have h₀ : 0 ≤ Real.exp (2 * P) * (C * F * G / (d * Real.sqrt d)) := by
      dsimp only [C, G]
      positivity
    apply (sq_le_sq₀ (norm_nonneg (curvatureTerminalGradientKernel S B q k m y t x)) h₀).1
    refine (hgrad S hB hq hm hmt ht hlag k y x).trans ?_
    have hF₂ : 1 + weightedCurvatureGradient01L1 S S.bracket B m t ^ 2 ≤ F ^ 2 := by
      dsimp only [F]
      nlinarith
    calc
      _ ≤ Real.exp (4 * P) * (C₀ * F ^ 2 * (D * G ^ 2 / d) / d ^ 2) := by
        have hp := (torusHeatKernel_pos hd (x - y)).le
        gcongr
      _ = _ := by
        dsimp only [C]
        simp only [mul_pow, div_pow, ← Real.exp_nat_mul,
          Real.sq_sqrt (mul_nonneg hC₀.le hD.le), Real.sq_sqrt hd.le]
        push_cast
        rw [show (2 : ℝ) * (2 * P) = 4 * P by ring]
        field_simp [hd.ne']
  have hExp : Real.exp (2 * P) ≤ Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) := by
    apply Real.exp_le_exp.mpr
    linarith only [hP]
  have hHeat := exp_neg_norm_sq_le_torusHeatKernel hd (x - y)
  have hHeat₀ := (torusHeatKernel_pos (show 0 < 8 * d by positivity) (x - y)).le
  refine hraw.trans ?_
  calc
    _ ≤ Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) *
        (C * F * (32 * Real.pi * d * torusHeatKernel (8 * d) (x - y)) / (d * Real.sqrt d)) := by
      dsimp only [C]
      gcongr
    _ = _ := by
      change _ = C * (32 * Real.pi) * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ * J) *
        F / Real.sqrt d * torusHeatKernel (8 * d) (x - y)
      field_simp [hd.ne', (Real.sqrt_pos.2 hd).ne']


/-- Internal (J2b; L12433–12441 and L13249–13261, the `k = 1` terminal-gradient bound of the glued
kernel for a pre-jump flow singular at `a`). The statement of
`exists_norm_terminalGradient_jumpKernel_le` with `IsYMFlowOn S (Ioc a σ) Bm`. Route: its proof
verbatim; `hBm` enters only through `norm_jumpKernel_le`, replaced by `norm_jumpKernel_le_of_Ioc`.
Re-prove `exists_norm_terminalGradient_jumpKernel_le` as its corollary (same constant). -/
theorem exists_norm_terminalGradient_jumpKernel_le_of_Ioc :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsYMFlowOn S (Ioc a σ) Bm → IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      ∀ {s m t : ℝ}, a < s → s < σ → σ < m → m < t → t ≤ a + 2 → t - m ≤ 1 →
      ∀ (k : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S Bp Q k s y t x‖ ≤
          C * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in s..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp m t) / Real.sqrt (t - m) *
            torusHeatKernel (8 * (t - m) + (m - s)) (x - y) := by
  obtain ⟨C, hC, hgrad⟩ := exists_norm_jump_postGradient_le (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S a σ Bm Bp qm qp Kp Q hBm hBp hqm hqp hKp hQ s m t has hsσ hσm hmt ht hlag k y x
  let curvSup (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
    ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let J (B : ℝ → Torus2 → OneFormVal 𝔤) (u v : ℝ) := ∫ r in u..v, curvSup B r
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let F := 1 + weightedCurvatureGradient01L1 S S.bracket Bp m t
  let d := t - m
  have hd : 0 < d := sub_pos.mpr hmt
  have hs : s ∈ Ioo a σ := ⟨has, hsσ⟩
  have hm : m ∈ Ioc σ (a + 2) := ⟨hσm, hmt.le.trans ht⟩
  have hlag' : t - σ - (m - σ) = d := sub_sub_sub_cancel_right t m σ
  let A (w : Torus2) := curvatureTerminalGradientKernel S (fun r => Bp (σ + r)) qp
    k (m - σ) w (t - σ) x
  have hOut (w : Torus2) :
      ‖A w‖ ≤ C * Real.exp (4 * K * J Bp m t) * F / Real.sqrt d *
        torusHeatKernel (8 * d) (x - w) := by
    have h := hgrad S ((jump_isYMFlowOn_shift hBp).mono Ioc_subset_Icc_self) hqp
      (sub_pos.mpr hσm) (sub_lt_sub_right hmt σ) (sub_le_sub_right ht σ)
      (hlag'.trans_le hlag) k w x
    change ‖A w‖ ≤ C * Real.exp (4 * K * (∫ r in (m - σ)..(t - σ), curvSup Bp (σ + r))) *
      (1 + weightedCurvatureGradient01L1 S S.bracket (fun r => Bp (σ + r)) (m - σ) (t - σ)) /
      Real.sqrt (t - σ - (m - σ)) * torusHeatKernel (8 * (t - σ - (m - σ))) (x - w) at h
    simpa only [hlag', weightedCurvatureGradient01L1_comp_const_add,
      intervalIntegral.integral_comp_add_left, add_sub_cancel, J, F] using h
  rw [terminalGradient_jumpKernel_eq_integral_comp S hBp hqm hqp hKp hQ hs hσm hmt ht k y x]
  have hjoin := norm_integral_kernel_comp_le_torusHeatKernel_add
    (P := Q s y m) (Q := A) (sub_pos.mpr (hsσ.trans hσm)) (show 0 < 8 * d by positivity)
    (fun w => norm_jumpKernel_le_of_Ioc S hBm hBp hqm hqp hKp hQ hs hm y w)
    hOut
  rw [add_comm (m - s)] at hjoin
  refine hjoin.trans ?_
  have hBpSlab : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => Bp p.1 (torusProj p.2))
      (Icc σ t ×ˢ univ) := (hBp.1.of_le (by simp)).mono
    (prod_mono (Icc_subset_Icc_right ht) Subset.rfl)
  have hcurv := continuous_curvature_on_torus_slab S (hσm.trans hmt) hBpSlab
  have hcont := (continuousOn_iSup_norm_torus_slab (F := fun r z => curvature S (Bp r) z 0 1)
    ((continuous_apply 1).comp ((continuous_apply 0).comp hcurv))).1
  have hi := hcont.intervalIntegrable_of_Icc (μ := volume) (hσm.trans hmt).le
  have hJadd : J Bp σ m + J Bp m t = J Bp σ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by simpa only [uIcc_of_le hσm.le, uIcc_of_le (hσm.trans hmt).le] using
        Icc_subset_Icc_right hmt.le))
      (hi.mono_set (by simpa only [uIcc_of_le hmt.le, uIcc_of_le (hσm.trans hmt).le] using
        Icc_subset_Icc_left hσm.le))
  have hJ₀ : 0 ≤ J Bm s σ + J Bp σ m :=
    add_nonneg (intervalIntegral.integral_nonneg hsσ.le fun _ _ =>
      Real.iSup_nonneg fun _ => norm_nonneg _)
      (intervalIntegral.integral_nonneg hσm.le fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hExp : Real.exp (4 * K * J Bp m t) * Real.exp (2 * K * (J Bm s σ + J Bp σ m)) ≤
      Real.exp (4 * K * (J Bm s σ + J Bp σ t)) := by
    rw [← Real.exp_add, ← hJadd]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (norm_nonneg S.bracket.toContinuousBilinearMap) hJ₀]
  have hF : 0 ≤ F := by
    apply add_nonneg zero_le_one
    exact intervalIntegral.integral_nonneg hmt.le fun _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
        (Real.iSup_nonneg fun _ => norm_nonneg _))
  let P := torusHeatKernel (8 * d + (m - s)) (x - y)
  have hP : 0 ≤ P := (torusHeatKernel_pos
    (add_pos (by positivity) (sub_pos.mpr (hsσ.trans hσm))) _).le
  change (C * Real.exp (4 * K * J Bp m t) * F / Real.sqrt d) *
      Real.exp (2 * K * (J Bm s σ + J Bp σ m)) * P ≤
    C * Real.exp (4 * K * (J Bm s σ + J Bp σ t)) * F / Real.sqrt d * P
  calc
    _ = (C * F / Real.sqrt d) *
        (Real.exp (4 * K * J Bp m t) * Real.exp (2 * K * (J Bm s σ + J Bp σ m))) * P := by ring
    _ ≤ (C * F / Real.sqrt d) * Real.exp (4 * K * (J Bm s σ + J Bp σ t)) * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hP
    _ = _ := by ring

/-- Internal (L12435–12442, `e:jump_heat_kernel_bound_derivatives`, `k = 1` in direction `k`;
the semigroup at an intermediate time `m ∈ (σ, t)` with `t − m ≤ 1`, so that only positive-time
`B⁺` gradients enter). For `a < s < σ < m < t ≤ a + 2`, `t − m ≤ 1`:
`‖∇^k_{B(t)} Q(s, y; t, x)‖ ≤ C e^{E} (1 + 𝓕_{[m,t],1}) (t − m)^{−1/2} p(8(t − m) + (m − s), x − y)`
with the explicit exponent `E =` `4‖[·,·]‖(∫_s^σ sup|F_{B⁻}| + ∫_σ^t sup|F_{B⁺}|)`. At
`m = (σ + t)/2` this is the printed bound (`𝓕_{[m,t],1} ≤ 𝓕_{[σ,t],1}`, `(t − m)^{−1/2} =
√2 (t − σ)^{−1/2}`; source uses `𝓕_{[σ,t],1}` and the intermediate time `σ`). Route: the
`x`-differentiated `jumpKernel_eq_integral_comp` at `m`; the first-gradient Gaussian bound for
`Bp(σ + ·)` on `[m − σ, t − σ]` as in `exists_norm_curvatureTerminalGradientKernel_le_comp`
(its proof, `exists_norm_sq_curvatureTerminalGradientKernel_le` and
`Proofs.exists_torusHeatKernel_le_gaussian_of_le_one`); `norm_jumpKernel_le` on `[s, m]`; the flat
semigroup.
The proof establishes the estimate for every admissible `m` via the Gaussian join lemma. -/
theorem exists_norm_terminalGradient_jumpKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsYMFlowOn S (Icc a σ) Bm → IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      ∀ {s m t : ℝ}, a < s → s < σ → σ < m → m < t → t ≤ a + 2 → t - m ≤ 1 →
      ∀ (k : Fin 2) (y x : Torus2),
        ‖curvatureTerminalGradientKernel S Bp Q k s y t x‖ ≤
          C * Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in s..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp m t) / Real.sqrt (t - m) *
            torusHeatKernel (8 * (t - m) + (m - s)) (x - y) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_terminalGradient_jumpKernel_le_of_Ioc (n := n) (𝔤 := 𝔤) (V := V)
  exact ⟨C, hC, fun S _ _ _ _ _ _ _ _ hBm hBp hqm hqp hKp hQ _ _ _ h1 h2 h3 h4 h5 h6 k y x =>
    h S (hBm.mono Ioc_subset_Icc_self) hBp hqm hqp hKp hQ h1 h2 h3 h4 h5 h6 k y x⟩

/-! ## Jump kernel from the propagation, and target smoothness (#107) -/

/-- Internal (J1a; Q2, L12433–12434, L6229–6243: the frozen §10.3 anchors give the glued kernel
by the propagation from `σ`, and this is the `hQ` formula of the JumpKernel lemmas). Statement
copied from `s10plan/ProbeHQ.lean` (`probe_jumpKernel_formula_of_propagation`, proved there in
8 lines). Route: `ext v`; `IsCovHeatPropagationCurv.apply_eq_jumpKernel` with
`Q' := fun s y t x => ∫ z, (Kp t x z).comp (qm (s − a) y (σ − a) z)` and `hQ' := rfl`, then
`add_sub_cancel` (`σ + (t − σ) = t`). No `Bm` flow hypothesis is used. -/
theorem jumpKernel_eq_integral_comp_of_isCovHeatPropagationCurv (S : YMHSetting n 𝔤 V)
    {a σ κ : ℝ} {Bp Bm : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    (hprop : ∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => Bp (σ + τ)) u₀
          (fun τ x => Q s y (σ + τ) x v)) :
    ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z) := by
  intro s hs y t ht x
  ext1 v
  obtain ⟨u₀, hu₀, hv⟩ := hprop s hs y v
  have h := IsCovHeatPropagationCurv.apply_eq_jumpKernel S hBp hqm hqp hKp
    (Q := fun s y t x => ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    (fun _ _ _ _ _ _ => rfl) hκ hκ₂ hs y v hu₀ hv ht x
  simpa only [add_sub_cancel] using h

/-- Internal (J1b; L12423–12426, L12433–12434: the post-jump data `qp`, `Kp` of the JumpKernel
lemmas exist for the anchors' background). Statement copied from `s10plan/ProbeHQ.lean`
(`probe_exists_jump_data`, proved there in 7 lines). Route:
`existsUnique_isCovHeatKernelCurv_of_liftedEvolution` (`Heat/CovariantKernelExistence`) for
`Bp(σ + ·)` on `Ioc 0 (a + 2 − σ)` (`IsYMFlowOn.comp_const_add`, `IsYMFlowOn.mono`), then
`exists_tendsto_isCovHeatKernelCurv_jumpSlice`. -/
theorem exists_jumpKernel_data (S : YMHSetting n 𝔤 V) {a σ : ℝ} (hσ : σ < a + 2)
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp) :
    ∃ qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp ∧
      ∃ Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
        ∀ t ∈ Ioc σ (a + 2), ∀ x z,
          Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)) := by
  have hB' : IsYMFlowOn S (Ioc 0 (a + 2 - σ)) (fun τ => Bp (σ + τ)) :=
    (jump_isYMFlowOn_shift hBp).mono Ioc_subset_Icc_self
  obtain ⟨⟨qp, hqp⟩, -⟩ :=
    existsUnique_isCovHeatKernelCurv_of_liftedEvolution S (sub_pos.mpr hσ) hB'
  exact ⟨qp, hqp, exists_tendsto_isCovHeatKernelCurv_jumpSlice S hBp hqp⟩

/-- Internal (L12473–12485 with the jump; smoothness of the glued kernel in the field point, needed
for the curl/div of its columns to be linear in the vector and for differentiation under the noise
integral). For `a < s < σ < t ≤ a + 2`, `x ↦ Q(s, y; t, x)` is smooth on the lift. Statement
unchanged from revision 2. Route (rev3, inside `Stochastic/JumpKernel`, no #293, no `hBm`):
`jumpKernel_eq_integral_comp` at `m = (σ + t)/2` gives
`Q(s, y; t, x) = ∫_w 𝔮⁺(m − σ, w; t − σ, x) ∘ Q(s, y; m, w)`; then the private
`jump_contDiffOn_integral_clm_nat` (every `k`, then `contDiffOn_infty`) with `U = univ`,
`f ξ w = qp (m − σ) w (t − σ) (torusProj ξ)` (jointly smooth in the lifted `(ξ, w)` by `hqp.1`,
`0 < m − σ < t − σ ≤ a + 2 − σ`) and the weight
`L w = (ContinuousLinearMap.compL ℝ _ _ _).flip (Q s y m w)` (continuous by the private
`continuous_jumpKernel_spatial`, which takes no `hBm`). Revision 2's #293 route
(`contDiffOn_torusIntegral_comp_of_lift` with the closed source slice) stays an alternative.
Binder order follows the implemented JumpKernel (`{Bp} (hBp) {Bm}`, no `hBm`). -/
theorem contDiff_jumpKernel_target (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Fin 2 → ℝ => Q s y t (torusProj ξ)) := by
  let m := (σ + t) / 2
  have hσm : σ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  have hm : m ∈ Ioc σ (a + 2) := ⟨hσm, hmt.le.trans ht.2⟩
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      qp (m - σ) (torusProj p.2) (t - σ) (torusProj p.1)) :=
    hqp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)))
      (fun _ => ⟨sub_pos.mpr hσm, sub_lt_sub_right hmt σ, sub_le_sub_right ht.2 σ⟩)
  have hB : Continuous (Q s y m) :=
    (continuous_jumpKernel_spatial S hBp hqm hqp hKp hQ hs hm).comp
      (continuous_const.prodMk continuous_id)
  let M := ContinuousLinearMap.compL ℝ (OneFormVal 𝔤) (OneFormVal 𝔤) (OneFormVal 𝔤)
  let L (w : Torus2) := M.flip (Q s y m w)
  have hL : Continuous L := M.flip.continuous.comp hB
  have hInt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun ξ : Fin 2 → ℝ => ∫ w, (qp (m - σ) w (t - σ) (torusProj ξ)).comp (Q s y m w))
      univ := by
    rw [contDiffOn_infty]
    intro k
    exact jump_contDiffOn_integral_clm_nat isOpen_univ k
      (W := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
      (f := fun ξ w => qp (m - σ) w (t - σ) (torusProj ξ)) hA.contDiffOn hL
  exact contDiffOn_univ.mp (hInt.congr fun ξ _ =>
    jumpKernel_eq_integral_comp S hBp hqm hqp hKp hQ hσm hmt ht.2 s hs y (torusProj ξ))

end JumpKernel

end YangMillsGlobal

end
