/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.MixedFirstKernelGradients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Fourier
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Second terminal covariant derivatives of the scalar heat kernel -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant Hessian with the first derivative in the outer index
and the second derivative in the inner index. -/
@[expose] noncomputable def covariantHessian (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (y : Torus2) :
    OneFormVal (OneFormVal E) :=
  covariantGradientOneForm act A (covariantGradient act A u) y

/-- The ordered terminal covariant Hessian of a kernel, as an operator
on the representation space. Direction j differentiates direction i. -/
@[expose] noncomputable def covariantHessianKernel (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (K : Torus2 → E →L[ℝ] E) (x : Torus2)
    (i j : Fin 2) : E →L[ℝ] E :=
  covDTerminalKernel (kernelConnection act A j) j
    (covDTerminalKernel (kernelConnection act A i) i K) x

/-- Squared curvature control for a common terminal smoothing window.
Time is measured from the source in both terms. -/
@[expose] noncomputable def secondTerminalCurvatureControlSq (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s t +
    (weightedCurvatureGradient01L1 S act B s t) ^ 2

namespace Proofs

private noncomputable abbrev higherLift {W : Type*} (f : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := f p.1 (torusProj p.2)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
/-- The coordinate order of the Hessian agrees with the ordered covariant derivative. -/
theorem covariantHessian_apply (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) (u : Torus2 → E) (x : Torus2) (i j : Fin 2) :
    covariantHessian act A u x i j = covD act A j (covD act A i u) x :=
  rfl

omit [FiniteDimensional ℝ 𝔨] in
private theorem terminal_operator_derivative_apply
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (i : Fin 2)
    {K : Torus2 → E →L[ℝ] E} (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (x : Torus2) (w : E) :
    covDTerminalKernel (kernelConnection act A i) i K x w =
      covD act A i (fun z => K z w) x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let L := ContinuousLinearMap.apply ℝ E w
  have hK' := (hK.differentiable (by simp) ξ).hasFDerivAt
  have h' := L.hasFDerivAt.comp ξ hK'
  change HasFDerivAt ((fun z => K z w) ∘ torusProj) _ ξ at h'
  change torusPartial i K (torusProj ξ) w + act (A (torusProj ξ) i) (K (torusProj ξ) w) =
    torusPartial i (fun z => K z w) (torusProj ξ) + act (A (torusProj ξ) i) (K (torusProj ξ) w)
  rw [torusPartial_torusProj hK'.differentiableAt, torusPartial_torusProj h'.differentiableAt,
    h'.fderiv]
  rfl

/-- Evaluation of the operator-valued Hessian is the corresponding
coordinate of the differentiated vector-valued column. -/
theorem covariantHessianKernel_apply_of_contDiff
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {A : Torus2 → OneFormVal 𝔨}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ 2 (K ∘ torusProj)) (x : Torus2) (i j : Fin 2) (w : E) :
    covariantHessianKernel act A K x i j w =
      covariantHessian act A (fun z => K z w) x i j := by
  let C := kernelConnection act A i
  have hC : ContDiff ℝ 1 (C ∘ torusProj) := by
    change ContDiff ℝ 1 ((fun z => act.toContinuousBilinearMap (A z i)) ∘ torusProj)
    exact act.toContinuousBilinearMap.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp hA)
  have hPart : ContDiff ℝ 1 (torusPartial i K ∘ torusProj) := by
    let e : Fin 2 → ℝ := Pi.single i 1
    let L := ContinuousLinearMap.apply ℝ (E →L[ℝ] E) e
    have h := L.contDiff.comp (hK.fderiv_right (m := 1) (by norm_num))
    rw [show torusPartial i K ∘ torusProj = L ∘ fderiv ℝ (K ∘ torusProj) from
      funext (fun ξ => torusPartial_torusProj (hK.differentiable (by simp) ξ) i)]
    exact h
  have hD : ContDiff ℝ 1 ((covDTerminalKernel C i K) ∘ torusProj) :=
    hPart.add (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp hC).clm_apply
      (hK.of_le one_le_two))
  rw [covariantHessianKernel, terminal_operator_derivative_apply act A j hD,
    covariantHessian_apply]
  congr 1
  funext z
  exact terminal_operator_derivative_apply act A i (hK.of_le one_le_two) z w

private theorem continuous_kernel_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun v : Torus2 × Torus2 => p s v.1 t v.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hp.1.continuousOn.comp
    (continuous_const.prodMk (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

private theorem column_classical_of_composition
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {L : ℝ → (Torus2 → W) → Torus2 → W} {T s a b : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → W →L[ℝ] W}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    (y : Torus2) (w : W)
    (hcomp : ∀ t ∈ Ioc a b, ∀ x, p s y t x = ∫ z, (p a z t x).comp (p s y a z)) :
    IsClassicalSolOn L (Icc a b) (fun t x => p s y t x w) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  let f (z : Torus2) := p s (torusProj η) a z w
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp
      (hp.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hab.le.trans hb⟩))
  obtain ⟨u, hu, _, huRep⟩ := hp.2 a ⟨hs.trans hsa, hab.trans_le hb⟩ f hφ
  have hColumn :
      ContDiffOn ℝ (⊤ : ℕ∞) (higherLift (fun t x => p s (torusProj η) t x w))
        (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ W w).contDiff.comp_contDiffOn
      (hp.1.comp (contDiff_const.prodMk
        (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).contDiffOn
        (fun _ hv => ⟨hs, hsa.trans_le hv.1.1, hv.1.2.trans hb⟩))
  refine ⟨hColumn, ?_⟩
  have hEq : EqOn u (fun t x => p s (torusProj η) t x w) (Ioo a b) := by
    intro t ht
    funext x
    change u t x = p s (torusProj η) t x w
    rw [huRep t ⟨ht.1, ht.2.le.trans hb⟩ x, hcomp t ⟨ht.1, ht.2.le⟩ x]
    have hLeft : Continuous (fun z => p a z t x) :=
      (continuous_kernel_pair hp (hs.trans hsa) ht.1 (ht.2.le.trans hb)).comp
        (continuous_id.prodMk continuous_const)
    have hRight : Continuous (fun z => p s (torusProj η) a z) :=
      (continuous_kernel_pair hp hs hsa (hab.le.trans hb)).comp
        (continuous_const.prodMk continuous_id)
    have hInt : Integrable (fun z => (p a z t x).comp (p s (torusProj η) a z)) volume :=
      (hLeft.clm_comp hRight).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hInt w).symm
  intro t ht x
  rw [interior_Icc] at ht
  have huD := hu.2 t (by rw [interior_Icc]; exact ⟨ht.1, ht.2.trans_le hb⟩) x
  rw [hEq ht] at huD
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  exact huD.congr_of_eventuallyEq (hNear.mono fun r hr => congrFun (hEq hr).symm x)

/-- Every positive-gap scalar kernel column is a classical solution on a
strictly later slab, with its own smooth data at the start of that slab. -/
theorem isClassicalSolOn_isCovHeatKernel_column
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a b T : ℝ} (hs : 0 < s) (hsa : s < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a T ×ˢ univ))
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsCovHeatKernel act T B p) (y : Torus2) (w : E) :
    IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) (fun r z => p s y r z w) :=
  column_classical_of_composition hp hs hsa hab hb y w
    (fun _ hr z => isCovHeatKernel_comp act hskew hp hs hsa hr.1 (hr.2.trans hb) hB y z)

/-- The exact second differentiated scalar heat equation. Its two derivative
indices each see a curvature action and the force is the covariant derivative
of the curvature potential applied to the first gradient. -/
theorem covariantHessian_evolution_of_isYMFlowOn
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → E}
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a b) u) :
    let g := fun r => covariantGradient act (B r) (u r)
    let H := fun r => covariantHessian act (B r) (u r)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => H p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (y : Torus2) (i j : Fin 2),
      HasDerivAt (fun v => H v y i j)
        (covLapCurv S act (B r) (fun z => H r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (H r y l j)) +
          curvatureGradientForcing S act (B r) y (g r y) i j) r := by
  have hg := isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact ha hab hb hB hu
  exact covariantGradientOneForm_evolution_of_isYMFlowOn S act hact ha hab hb hB hg

/-- The exact evolution of the covariant Hessian of a scalar kernel column
at a positive interior terminal time. -/
theorem hasDerivAt_covariantHessian_isCovHeatKernel_terminal
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hst : s < t) (ht : t < T) (y x : Torus2) (w : E) (i j : Fin 2) :
    let g := fun r => covariantGradient act (B r) (fun z => p s y r z w)
    let H := fun r => covariantHessian act (B r) (fun z => p s y r z w)
    HasDerivAt (fun v => H v x i j)
      (covLapCurv S act (B t) (fun z => H t z i) x j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B t) x i l) (H t x l j)) +
        curvatureGradientForcing S act (B t) x (g t x) i j) t := by
  let a := (s + t) / 2
  let b := (t + T) / 2
  have hsa : s < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htb : t < b := by dsimp only [b]; linarith
  have hbT : b ≤ T := by dsimp only [b]; linarith
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (higherLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu := isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa (hat.trans htb) hbT
    hBa hp y w
  have h := covariantHessian_evolution_of_isYMFlowOn S act hact (hs.trans hsa)
    (hat.trans htb) hbT hB hu
  exact h.2 t ⟨hat, htb⟩ x i j

private theorem contDiffOn_curvature_component_lift
    (S : YMHSetting n 𝔨 V) {a b : ℝ} (hab : a < b) {m : ℕ∞ω}
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (m + 1) (higherLift B) (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ m (higherLift (fun r y => curvature S (B r) y i j))
      (Icc a b ×ˢ univ) := by
  have hBi (i : Fin 2) :
      ContDiffOn ℝ (m + 1) (higherLift (fun r y => B r y i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) i).contDiff.comp_contDiffOn hB
  have hp (i j : Fin 2) :=
    contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab (hBi j) i
  exact ((hp i j).sub (hp j i)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hBi i).of_le (by simp))).clm_apply ((hBi j).of_le (by simp)))

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem higher_sup_norm_continuous {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → Torus2 → W} {a b : ℝ}
    (hf : Continuous (fun p : Icc a b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ⨆ y : Torus2, ‖f r y‖) (Icc a b) ∧
    ∀ r ∈ Icc a b, ∀ y, ‖f r y‖ ≤ ⨆ z : Torus2, ‖f r z‖ := by
  let C : C(Icc a b × Torus2, W) := ⟨_, hf⟩
  have hC (r : Icc a b) : ‖C.curry r‖ = ⨆ y : Torus2, ‖f r y‖ :=
    ContinuousMap.norm_eq_iSup_norm (C.curry r)
  refine ⟨?_, fun r hr y => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖)
    rw [show (fun r : Icc a b => ⨆ y : Torus2, ‖f r y‖) =
      (fun r => ‖C.curry r‖) from funext (fun r => (hC r).symm)]
    exact C.curry.continuous.norm
  · rw [← hC ⟨r, hr⟩]
    exact ContinuousMap.norm_coe_le_norm (C.curry ⟨r, hr⟩) y

private theorem higher_curvature_fields_continuous
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 2 (higherLift B) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 0 1) ∧
    Continuous (fun p : Icc a b × Torus2 => curvatureHeatPotential S act (B p.1) p.2) ∧
    Continuous (fun p : Icc a b × Torus2 =>
      covariantGradient S.bracket (B p.1) (fun z => curvature S (B p.1) z 0 1) p.2) := by
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 1 (higherLift (fun r y => curvature S (B r) y i j)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_component_lift S hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hB) i j
  have hFc (i j : Fin 2) : Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j) (hF i j).continuousOn
  refine ⟨hFc 0 1, ((curvatureHeatAction act).continuous.comp
    (continuous_pi fun i => continuous_pi (hFc i))).const_smul (2 : ℝ), ?_⟩
  have hd (j : Fin 2) : Continuous (fun p : Icc a b × Torus2 =>
      covD S.bracket (B p.1) j (F p.1) p.2) := by
    apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (F r))
    have hp := contDiffOn_torusPartial_lift (f := F) hab (m := 0)
      (by simpa only [zero_add] using hF 0 1) j
    have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).continuous.comp_continuousOn
      hB.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hb).clm_apply (hF 0 1).continuousOn)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔨)).symm.continuous.comp
    (continuous_pi hd)

private theorem integral_mono_subinterval {s a b t : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hn : ∀ r ∈ Icc s t, 0 ≤ f r) :
    (∫ r in a..b, f r) ≤ ∫ r in s..t, f r := by
  refine intervalIntegral.integral_mono_interval hsa hab hbt ?_
    (hf.intervalIntegrable_of_Icc (hsa.trans (hab.trans hbt)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hn r (Ioc_subset_Icc_self hr)

private theorem zeroth_control_nonneg
    (S : YMHSetting n 𝔨 V) (B : ℝ → Torus2 → OneFormVal 𝔨) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ weightedCurvature01L2Sq S B s t :=
  intervalIntegral.integral_nonneg hst (fun _ hr => mul_nonneg
    (sub_nonneg.mpr hr.1) (sq_nonneg _))

private theorem terminal_weighted_force_le_one {s a t N : ℝ}
    (hst : s < t) (hat : a < t) (hmid : (s + t) / 2 ≤ a)
    (hlen : t - a = (t - s) / (2 * (1 + N)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t)) (hfn : ∀ r ∈ Icc s t, 0 ≤ f r)
    (hN : (∫ r in s..t, Real.sqrt (r - s) * f r) ^ 2 ≤ N) :
    (∫ r in a..t, Real.sqrt (r - a) * f r) ≤ 1 := by
  let d := t - s
  let δ := t - a
  let F (r : ℝ) := Real.sqrt (r - s) * f r
  let M := ∫ r in s..t, F r
  let k := Real.sqrt (2 * δ / d)
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hsa : s ≤ a := by linarith
  have hN' : 0 ≤ N := (sq_nonneg M).trans hN
  have hden : 0 < 1 + N := by positivity
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le (fun r hr =>
    mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hksq : k ^ 2 = 2 * δ / d := Real.sq_sqrt (by positivity)
  have hkM : k * M ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg hk hM) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    rw [mul_pow, hksq, one_pow]
    have heq : 2 * δ / d = 1 / (1 + N) := by
      change δ = d / (2 * (1 + N)) at hlen
      rw [hlen]
      field_simp [ne_of_gt hd, ne_of_gt hden]
    rw [heq]
    exact (div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_iff₀ hden).mpr (by nlinarith only [hN]))
  have hScale (r : ℝ) (hr : r ∈ Icc a t) :
      Real.sqrt (r - a) ≤ k * Real.sqrt (r - s) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hksq, Real.sq_sqrt (sub_nonneg.mpr hr.1),
      Real.sq_sqrt (sub_nonneg.mpr (hsa.trans hr.1))]
    calc
      _ ≤ δ := by dsimp only [δ]; linarith [hr.2]
      _ = (2 * δ / d) * (d / 2) := by field_simp [ne_of_gt hd]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [d]; linarith [hr.1]) (by positivity)
  have hF : ContinuousOn F (Icc s t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul hf
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul (hf.mono hsub)
  calc
    _ ≤ ∫ r in a..t, k * F r := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (((hF.mono hsub).const_mul k).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
      change _ ≤ k * (Real.sqrt (r - s) * f r)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hScale r hr) (hfn r (hsub hr))
    _ = k * ∫ r in a..t, F r := intervalIntegral.integral_const_mul _ _
    _ ≤ k * M := mul_le_mul_of_nonneg_left (integral_mono_subinterval hsa hat.le le_rfl hF
      (fun r hr => mul_nonneg (Real.sqrt_nonneg _) (hfn r hr))) hk
    _ ≤ 1 := hkM

/-- A common terminal window bounds the integrated tensor potential and
the elapsed-time weighted forcing from the first curvature derivative. -/
theorem exists_terminal_window_integral_covariantHessian_rate_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + secondTerminalCurvatureControlSq S act B s t)) ∧
      (∫ r in a..t, 4 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
        Real.sqrt (r - a) * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
            (fun y => curvature S (B r) y 0 1) z‖))) ≤ 5 := by
  let M := secondTerminalCurvatureControlSq S act B s t
  let M₀ := (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s t
  let M₁ := weightedCurvatureGradient01L1 S act B s t
  let d := t - s
  let δ := d / (2 * (1 + M))
  let a := t - δ
  have hd : 0 < d := sub_pos.mpr hst
  have hM₀ : 0 ≤ M₀ := mul_nonneg (sq_nonneg _) (zeroth_control_nonneg S B hst.le)
  have hM : M = M₀ + M₁ ^ 2 := rfl
  have hM' : 0 ≤ M := hM.symm ▸ add_nonneg hM₀ (sq_nonneg _)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hLen : t - a = δ := by dsimp only [a]; ring
  obtain ⟨a₀, hmid₀, ha₀t, hLen₀, hSmall₀⟩ :=
    exists_terminal_window_integral_curvatureHeatPotential_le S act hB hs hst ht
  have hδ₀ : δ ≤ t - a₀ := by
    rw [hLen₀]
    change d / (2 * (1 + M)) ≤ d / (2 * (1 + M₀))
    exact div_le_div_of_nonneg_left hd.le (by positivity) (by rw [hM]; nlinarith [sq_nonneg M₁])
  have ha₀a : a₀ ≤ a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have hmid : (s + t) / 2 ≤ a := hmid₀.trans ha₀a
  have hsa₀ : s ≤ a₀ := by linarith
  have hsa : s ≤ a := hsa₀.trans ha₀a
  refine ⟨a, hmid, hat, hLen, ?_⟩
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let F (r : ℝ) (z : Torus2) :=
    covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let f (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖F r z‖
  have hBs : ContDiffOn ℝ 2 (higherLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  have hc := higher_curvature_fields_continuous S act hst hBs
  obtain ⟨hκ, hκ'⟩ := higher_sup_norm_continuous (f := R) hc.2.1
  obtain ⟨hF, hF'⟩ := higher_sup_norm_continuous (f := F) hc.2.2
  have hκn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ κ r :=
    (norm_nonneg (R r 0)).trans (hκ' r hr 0)
  have hfn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ f r :=
    mul_nonneg (by positivity) ((norm_nonneg (F r 0)).trans (hF' r hr 0))
  have hf : ContinuousOn f (Icc s t) := hF.const_mul _
  have hκSmall : (∫ r in a..t, κ r) ≤ 1 :=
    (integral_mono_subinterval ha₀a hat.le le_rfl (hκ.mono (Icc_subset_Icc_left hsa₀))
      (fun r hr => hκn r (Icc_subset_Icc_left hsa₀ hr))).trans hSmall₀
  have hMSq : (∫ r in s..t, Real.sqrt (r - s) * f r) ^ 2 ≤ M := by
    change M₁ ^ 2 ≤ M
    rw [hM]
    exact le_add_of_nonneg_left hM₀
  have hFSmall := terminal_weighted_force_le_one hst hat hmid hLen hf hfn hMSq
  have hFcont : ContinuousOn (fun r => Real.sqrt (r - a) * f r) (Icc a t) :=
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn.mul
      (hf.mono (Icc_subset_Icc_left hsa))
  change (∫ r in a..t, 4 * κ r + Real.sqrt (r - a) * f r) ≤ 5
  rw [intervalIntegral.integral_add
    (((hκ.mono (Icc_subset_Icc_left hsa)).const_mul 4).intervalIntegrable_of_Icc hat.le)
    (hFcont.intervalIntegrable_of_Icc hat.le), intervalIntegral.integral_const_mul]
  linarith only [hκSmall, hFSmall]

private theorem flat_hessian_column_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

private theorem weighted_zeroth_curvature_prefix_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hsa : s ≤ a) (hat : a ≤ t) (hst : s < t) (ht : t ≤ T) :
    weightedCurvature01L2Sq S B s a ≤ weightedCurvature01L2Sq S B s t := by
  let F (r : ℝ) (z : Torus2) := curvature S (B r) z 0 1
  have hBs : ContDiffOn ℝ 2 (higherLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨hf, _⟩ := higher_sup_norm_continuous (f := F)
    (higher_curvature_fields_continuous S act hst hBs).1
  exact integral_mono_subinterval le_rfl hsa hat
    ((continuousOn_id.sub continuousOn_const).mul (hf.pow 2))
    (fun _ hr => mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))

/-- The squared second terminal derivative of an actual scalar kernel
column. The two derivative steps together cost one quadratic curvature
factor in the unsquared norm and preserve the full flat heat lag. -/
theorem exists_norm_covariantHessian_isCovHeatKernel_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantHessian act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
        C * (1 + secondTerminalCurvatureControlSq S act B s t) ^ 2 * ‖w‖ ^ 2 *
          torusHeatKernel (t - s) (x - y) / (t - s) ^ 3 := by
  obtain ⟨C, hC, hFirst⟩ :=
    exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq
      (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨8 * C * Real.exp 5, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let M := secondTerminalCurvatureControlSq S act B s t
  let A := 1 + M
  let K := torusHeatKernel d (x - y)
  let G := ‖covariantHessian act (B t) (fun z => p s y t z w) x‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := add_nonneg
    (mul_nonneg (sq_nonneg _) (zeroth_control_nonneg S B hst.le)) (sq_nonneg _)
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨a, hmid, hat, hLen, hSmall⟩ :=
    exists_terminal_window_integral_covariantHessian_rate_le S act hB hs hst ht
  have hsa : s < a := by linarith
  let e := a - s
  let δ := t - a
  have he : 0 < e := sub_pos.mpr hsa
  have hδ : 0 < δ := sub_pos.mpr hat
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (higherLift B) (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨(hs.trans hsa).trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  let u (r : ℝ) (z : Torus2) := p s y r z w
  let g (r : ℝ) := covariantGradient act (B r) (u r)
  have hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a t) u :=
    isClassicalSolOn_isCovHeatKernel_column act hskew hs hsa hat ht hBa hp y w
  have hg : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc a t) g :=
    isClassicalSolOn_covariantGradient_of_isYMFlowOn S act hact (hs.trans hsa) hat ht hB hu
  let J := ∫ r in a..t, 4 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
    Real.sqrt (r - a) * (2 * ‖act.toContinuousBilinearMap‖ *
      (⨆ z : Torus2, ‖covariantGradient S.bracket (B r) (fun y => curvature S (B r) y 0 1) z‖))
  have hLoc : δ * G ≤ Real.exp J *
      (∫ z, torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2) :=
    lag_mul_norm_covariantGradientOneForm_sq_le S act hact hskew (hs.trans hsa) hat ht hB hg x
  have hPref := weighted_zeroth_curvature_prefix_le S act hB hs hsa.le hat.le hst ht
  have hFactor :
      1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s a ≤ A := by
    have h := mul_le_mul_of_nonneg_left hPref (sq_nonneg (2 * ‖act.toContinuousBilinearMap‖))
    dsimp only [A, M, secondTerminalCurvatureControlSq]
    linarith only [h, sq_nonneg (weightedCurvatureGradient01L1 S act B s t)]
  let C' := 4 * C * A * ‖w‖ ^ 2 / d ^ 2
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hPoint (z : Torus2) : ‖g a z‖ ^ 2 ≤ C' * torusHeatKernel e (z - y) := by
    have h := hFirst S act hact hskew hB hp hs hsa (hat.le.trans ht) (by linarith) y z w
    have hKz := (torusHeatKernel_pos he (z - y)).le
    have hehalf : d / 2 ≤ e := by dsimp only [d, e]; linarith
    have hDiv : (d / 2) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by positivity) hehalf 2
    calc
      _ ≤ C * (1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 *
          weightedCurvature01L2Sq S B s a) * ‖w‖ ^ 2 *
            torusHeatKernel e (z - y) / e ^ 2 := h
      _ ≤ C * A * ‖w‖ ^ 2 * torusHeatKernel e (z - y) / e ^ 2 := by
        gcongr
      _ ≤ C * A * ‖w‖ ^ 2 * torusHeatKernel e (z - y) / (d / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDiv
      _ = _ := by dsimp only [C']; field_simp [ne_of_gt hd]; ring
  have hgC : Continuous (g a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := g) hg.1 (left_mem_Icc.mpr hat.le)).continuous
  have hKδ : Continuous (fun z : Torus2 => torusHeatKernel δ (x - z)) :=
    (continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)
  have hKe : Continuous (fun z : Torus2 => torusHeatKernel e (z - y)) :=
    (continuous_torusHeatKernel he).comp (continuous_id.sub continuous_const)
  have hI : (∫ z, torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2) ≤ C' * K := calc
    _ ≤ ∫ z, C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y)) := by
      refine integral_mono
        ((hKδ.mul (hgC.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hKδ.mul hKe).const_mul C').integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      change torusHeatKernel δ (x - z) * ‖g a z‖ ^ 2 ≤
        C' * (torusHeatKernel δ (x - z) * torusHeatKernel e (z - y))
      rw [mul_left_comm C']
      exact mul_le_mul_of_nonneg_left (hPoint z) (torusHeatKernel_pos hδ _).le
    _ = _ := by
      rw [integral_const_mul, flat_hessian_column_convolution he hδ x y,
        show e + δ = d by dsimp only [e, δ, d]; ring]
  have hBound : d / (2 * A) * G ≤ Real.exp 5 * (C' * K) := calc
    _ = δ * G := congrArg (fun l : ℝ => l * G) hLen.symm
    _ ≤ Real.exp J * (C' * K) := hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg J))
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hSmall)
      (mul_nonneg hC' (torusHeatKernel_pos hd _).le)
  change G ≤ 8 * C * Real.exp 5 * A ^ 2 * ‖w‖ ^ 2 * K / d ^ 3
  apply (le_div_iff₀ (pow_pos hd 3)).mpr
  calc
    G * d ^ 3 = 2 * A * d ^ 2 * (d / (2 * A) * G) := by
      field_simp [ne_of_gt hA]
    _ ≤ 2 * A * d ^ 2 * (Real.exp 5 * (C' * K)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by dsimp only [C']; field_simp [ne_of_gt hd]; ring

/-- Second terminal covariant derivatives at positive source time have the
order-two heat scaling and a quadratic curvature loss. -/
theorem exists_norm_covariantHessian_isCovHeatKernel_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantHessian act (B t) (fun z => p s y t z w) x‖ ≤
        C * (1 + secondTerminalCurvatureControlSq S act B s t) * ‖w‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / (t - s) ^ 2 := by
  obtain ⟨C, hC, hHess⟩ := exists_norm_covariantHessian_isCovHeatKernel_sq_le
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let M := secondTerminalCurvatureControlSq S act B s t
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hM : 0 ≤ M := add_nonneg
    (mul_nonneg (sq_nonneg _) (zeroth_control_nonneg S B hst.le)) (sq_nonneg _)
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hK : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  change _ ≤ Real.sqrt (C * D) * (1 + M) * ‖w‖ * Q / d ^ 2
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ C * (1 + M) ^ 2 * ‖w‖ ^ 2 * torusHeatKernel d (x - y) / d ^ 3 :=
      hHess S act hact hskew hB hp hs hst ht hone y x w
    _ ≤ C * (1 + M) ^ 2 * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / d ^ 3 := by gcongr
    _ = _ := by
      simp only [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hC.le hD.le)]
      field_simp [ne_of_gt hd]

/-- Operator-norm form of the order-two terminal Gaussian estimate for
each ordered pair of covariant derivatives. -/
theorem exists_norm_covariantHessianKernel_isCovHeatKernel_le_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (i j : Fin 2),
      ‖covariantHessianKernel act (B t) (p s y t) x i j‖ ≤
        C * (1 + secondTerminalCurvatureControlSq S act B s t) *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / (t - s) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_covariantHessian_isCovHeatKernel_le_gaussian
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x i j
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hK : ContDiff ℝ 2 (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hp'.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hA : ContDiff ℝ 1 (B t ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hst, ht⟩
  have hM : 0 ≤ secondTerminalCurvatureControlSq S act B s t := add_nonneg
    (mul_nonneg (sq_nonneg _) (zeroth_control_nonneg S B hst.le)) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  rw [covariantHessianKernel_apply_of_contDiff act hA hK]
  let H := covariantHessian act (B t) (fun z => p s y t z w) x
  calc
    _ ≤ ‖H i‖ := PiLp.norm_apply_le (H i) j
    _ ≤ ‖H‖ := PiLp.norm_apply_le H i
    _ ≤ C * (1 + secondTerminalCurvatureControlSq S act B s t) * ‖w‖ *
          Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / (t - s) ^ 2 :=
      h S act hact hskew hB hp hs hst ht hone y x w
    _ = _ := by ring

end Proofs
end YangMillsGlobal
