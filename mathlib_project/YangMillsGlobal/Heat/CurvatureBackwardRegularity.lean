/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.BackwardRegularity
public import YangMillsGlobal.Heat.CurvatureGradientLocalization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Heat.BackwardCurvatureKernelEquation
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.ContinuationComparison
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # Source derivatives of the curvature-coupled heat kernel -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The time-reversal contribution to the differentiated curvature equation,
with the original one-form component on the outside. -/
@[expose] noncomputable def reverseCurvatureDivergenceForce (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (y : Torus2)
    (u : OneFormVal E) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => reverseCovariantGradientForce S act A y (u i))

namespace Proofs

private noncomputable abbrev curvatureBackwardLift {W : Type*} (f : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W :=
  f p.1 (torusProj p.2)

private theorem reverse_connection_contDiff (S : YMHSetting n 𝔨 V) {a b σ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (ha : 0 < σ - b) (hb : σ - a ≤ T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift (fun r => B (σ - r))) (Icc a b ×ˢ univ) := by
  have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => (σ - p.1, p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact hB.1.comp hMap.contDiffOn (fun p hp =>
    ⟨⟨ha.trans_le (sub_le_sub_left hp.1.2 σ), (sub_le_sub_left hp.1.1 σ).trans hb⟩, hp.2⟩)

omit [FiniteDimensional ℝ 𝔨] [FiniteDimensional ℝ E] in
private theorem covD_add_curvature_source (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔨) {u v : Torus2 → E}
    (hu : Differentiable ℝ (u ∘ torusProj)) (hv : Differentiable ℝ (v ∘ torusProj))
    (j : Fin 2) (y : Torus2) :
    covD act A j (fun z => u z + v z) y = covD act A j u y + covD act A j v y := by
  change covD act A j (u + v) y = _
  unfold covD
  rw [torusPartial_add_lift hu hv, Pi.add_apply, map_add]
  abel

private theorem contDiffOn_curvature_source_lift (S : YMHSetting n 𝔨 V)
    {a b : ℝ} (hab : a < b) {A : ℝ → Torus2 → OneFormVal 𝔨}
    (hA : ContDiffOn ℝ 2 (curvatureBackwardLift A) (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ 1 (curvatureBackwardLift (fun r y => curvature S (A r) y i j))
      (Icc a b ×ˢ univ) := by
  let Ai (k : Fin 2) (r : ℝ) (y : Torus2) := A r y k
  have hA' (k : Fin 2) :
      ContDiffOn ℝ 2 (curvatureBackwardLift (Ai k)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hA
  have hi := contDiffOn_torusPartial_lift (f := Ai j) hab (m := 1) (hA' j) i
  have hj := contDiffOn_torusPartial_lift (f := Ai i) hab (m := 1) (hA' i) j
  exact (hi.sub hj).add ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
    ((hA' i).of_le (by simp))).clm_apply ((hA' j).of_le (by simp)))

/-- The differentiated curved equation on a reversed Yang–Mills slab. It
contains one curvature action on each index, the derivative of the curvature
potential, and twice the action of the frozen covariant divergence. -/
theorem reverse_covariantGradientOneForm_evolution
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    {a b σ T : ℝ} (hab : a < b) (ha : 0 < σ - b) (hb : σ - a ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc a b) u) :
    let A := fun r => B (σ - r)
    let g := fun r => covariantGradientOneForm act (A r) (u r)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => g p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) ∧
    ∀ r ∈ Ioo a b, ∀ (y : Torus2) (i j : Fin 2),
      HasDerivAt (fun v => g v y i j)
        (covLapCurv S act (A r) (fun z => g r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (A r) y i l) (g r y l j)) +
          curvatureGradientForcing S act (A r) y (u r y) i j +
          reverseCurvatureDivergenceForce S act (A r) y (u r y) i j) r := by
  let A (r : ℝ) := B (σ - r)
  let g (r : ℝ) := covariantGradientOneForm act (A r) (u r)
  let U (i : Fin 2) (r : ℝ) (y : Torus2) := u r y i
  have hAs := reverse_connection_contDiff (a := a) (b := b) (σ := σ) S hB ha hb
  have hUi (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift (U i))
      (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i).contDiff.comp_contDiffOn hu.1
  have hAi (j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift (fun r y => A r y j)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) j).contDiff.comp_contDiffOn hAs
  change ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift g) (Icc a b ×ˢ univ) ∧ _
  refine ⟨?_, ?_⟩
  · apply contDiffOn_piLp'
    intro i
    apply contDiffOn_piLp'
    intro j
    have h := contDiffOn_torusPartial_lift (f := U i) hab (m := (⊤ : ℕ∞))
      (by simpa using hUi i) j
    exact h.add ((act.toContinuousBilinearMap.contDiff.comp_contDiffOn (hAi j)).clm_apply (hUi i))
  · intro r hr y i j
    have hrI := Ioo_subset_Icc_self hr
    have hr' : r ∈ interior (Icc a b) := by rwa [interior_Icc]
    have hA := contDiff_torusLift_slice (f := A) hAs hrI
    have hAt (j : Fin 2) : ContDiff ℝ 2 ((fun z => A r z j) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun t z => A t z j) (hAi j) hrI).of_le (by simp)
    have hUt (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (U i r ∘ torusProj) :=
      contDiff_torusLift_slice (f := U i) (hUi i) hrI
    have hF (i l : Fin 2) : ContDiff ℝ 1 ((fun z => curvature S (A r) z i l) ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun t z => curvature S (A t) z i l)
        (contDiffOn_curvature_source_lift S hab (hAs.of_le (by simp)) i l) hrI
    let G (z : Torus2) := curvatureHeatPotential S act (A r) z (u r z) i
    have hG : ContDiff ℝ 1 (G ∘ torusProj) := by
      simp only [G, curvatureHeatPotential_apply, curvAct, PiLp.smul_apply, Fin.sum_univ_two]
      exact ((act.toContinuousBilinearMap.contDiff.comp (hF i 0)).clm_apply
        ((hUt 0).of_le (by simp)) |>.add ((act.toContinuousBilinearMap.contDiff.comp
          (hF i 1)).clm_apply ((hUt 1).of_le (by simp)))).const_smul (2 : ℝ)
    have hDU (z : Torus2) : HasDerivAt (fun t => U i t z)
        (covLap act (A r) (U i r) z + G z) r := by
      let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
      have h := π.hasFDerivAt.comp_hasDerivAt r (hu.2 r hr' z)
      change HasDerivAt (fun t => U i t z) (π (covLapCurv S act (A r) (u r) z)) r at h
      rw [covLapCurv, map_add] at h
      change HasDerivAt (fun t => U i t z)
        (covLap act (A r) (U i r) z + ((2 : ℝ) • curvAct S act (A r) z (u r z)) i) r at h
      simpa only [G, curvatureHeatPotential_apply] using h
    have hLap : ContDiff ℝ 1 (covLap act (A r) (U i r) ∘ torusProj) :=
      contDiff_covLap_comp_torusProj act (hA.of_le (by simp)) ((hUt i).of_le (by simp))
    have hDA := hasDerivAt_ymFlow_reverse_connection S hB
      (ha.trans_le (sub_le_sub_left hr.2.le σ)) ((sub_lt_sub_left hr.1 σ).trans_le hb) y
    have hComm := hasDerivAt_covD_heat_commutator S act hact hr'
      ((hUi i).of_le (by simp)) hDU hAt ((hUt i).of_le (by simp)) j y hDA
    rw [covD_add_curvature_source act (A r) (hLap.differentiable (by simp))
      (hG.differentiable (by simp)), add_sub_cancel_left,
      covD_curvatureHeatPotential_component S act hact (A r)
        (fun i l => (hF i l).differentiable (by simp))
        (fun l => (hUt l).differentiable (by simp)) i j y] at hComm
    have hEq : covLapCurv S act (A r) (fun z => g r z i) y j =
        covLap act (A r) (covD act (A r) j (U i r)) y + (2 : ℝ) •
          ∑ l : Fin 2, act (curvature S (A r) y j l) (covD act (A r) l (U i r) y) := rfl
    change HasDerivAt (fun v => g v y i j)
      (covLapCurv S act (A r) (fun z => g r z i) y j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (A r) y i l) (g r y l j)) +
        curvatureGradientForcing S act (A r) y (u r y) i j +
        reverseCurvatureDivergenceForce S act (A r) y (u r y) i j) r
    rw [hEq]
    refine hComm.congr_deriv ?_
    have hForce : reverseCurvatureDivergenceForce S act (A r) y (u r y) i j =
        (2 : ℝ) • act (covDivCurvature S (A r) y j) (u r y i) := rfl
    rw [hForce]
    simp only [A, U, g, curvatureGradientForcing, PiLp.toLp_apply, two_smul]
    abel

/-- The source time of the actual adjoint row carries the negative of the
reversed differentiated generator, component by component. -/
theorem hasDerivAt_covariantGradientOneForm_isCovHeatKernelCurv_adjoint_source
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y x : Torus2) (w : OneFormVal E) (i j : Fin 2) :
    let u := fun r z => (q r z t x).adjoint w
    let g := fun r => covariantGradientOneForm act (B r) (u r)
    HasDerivAt (fun r => g r y i j)
      (-(covLapCurv S act (B s) (fun z => g s z i) y j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B s) y i l) (g s y l j)) +
        curvatureGradientForcing S act (B s) y (u s y) i j +
        reverseCurvatureDivergenceForce S act (B s) y (u s y) i j)) s := by
  let σ := (s + t) / 2
  let b := σ - s / 2
  have hs' : 0 < σ - b := by dsimp only [b]; linarith
  have hσ : σ - 0 < t := by dsimp only [σ]; linarith
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift B) (Icc (σ - b) T ×ˢ univ) :=
    hB.1.mono (fun _ hp => ⟨⟨hs'.trans_le hp.1.1, hp.1.2⟩, hp.2⟩)
  have hu := isClassicalSolOn_isCovHeatKernelCurv_adjoint_reverse S act hskew hB' hq
    hs' hσ ht x w
  have hr : σ - s ∈ Ioo 0 b := by constructor <;> dsimp [σ, b] <;> linarith
  have h := reverse_covariantGradientOneForm_evolution S act hact (hr.1.trans hr.2)
    hs' (hσ.le.trans ht) hB hu
  simpa only [sub_sub_cancel, Function.comp_def] using
    (h.2 (σ - s) hr y i j).comp_const_sub σ s

/-- The divergence acts independently on the two original form
components, so its norm bound has the same coefficient as in the
scalar reversed equation. -/
theorem norm_reverseCurvatureDivergenceForce_le (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (y : Torus2) (u : OneFormVal E) :
    ‖reverseCurvatureDivergenceForce S act A y u‖ ≤
      (2 * ‖act.toContinuousBilinearMap‖ * ‖covDivCurvature S A y‖) * ‖u‖ := by
  let D := covDivCurvature S A y
  let L := ‖act.toContinuousBilinearMap‖
  let F : OneFormVal (OneFormVal E) := WithLp.toLp 2 (fun i =>
    WithLp.toLp 2 (fun j => act (D j) (u i)))
  have h (i : Fin 2) :
      ‖F i‖ ^ 2 ≤ (L * ‖D‖) ^ 2 * ‖u i‖ ^ 2 := by
    calc
      _ = ∑ j : Fin 2, ‖act (D j) (u i)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ (F i)
      _ ≤ ∑ j : Fin 2, (L * ‖D j‖ * ‖u i‖) ^ 2 := by
        exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
          (act.toContinuousBilinearMap.le_opNorm₂ (D j) (u i)) 2
      _ = _ := by
        simp only [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        ring
  have hF : ‖F‖ ≤ L * ‖D‖ * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [L]; positivity)).mp
    rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ F, PiLp.norm_sq_eq_of_L2 _ u, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h i
  have hEq : reverseCurvatureDivergenceForce S act A y u = (2 : ℝ) • F := rfl
  rw [hEq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left hF (by norm_num)).trans_eq (by ring)

private noncomputable def transposeCurvatureGradient
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun j => WithLp.toLp 2 (fun i => g i j))

omit [FiniteDimensional ℝ E] in
private theorem norm_transposeCurvatureGradient (g : OneFormVal (OneFormVal E)) :
    ‖transposeCurvatureGradient g‖ = ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, transposeCurvatureGradient]
  ring

omit [FiniteDimensional ℝ E] in
private theorem norm_component_curvature_action_le (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) :
    ‖(WithLp.toLp 2 (fun i => R (g i)) : OneFormVal (OneFormVal E))‖ ≤ ‖R‖ * ‖g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖R (g i)‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖g i‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2

private theorem contDiff_torusPartial_scalar_one {f : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))
  rw [show (torusPartial j f ∘ torusProj) =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ (f ∘ torusProj) from
    funext (fun y => torusPartial_torusProj (hf.differentiable (by simp) y) j)]
  exact h

private theorem flatLap_scalar_add {f g : Torus2 → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (hg : ContDiff ℝ 2 (g ∘ torusProj)) (y : Torus2) :
    flatLap (fun z => f z + g z) y = flatLap f y + flatLap g y := by
  unfold flatLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := torusPartial_add_lift (hf.differentiable (by simp)) (hg.differentiable (by simp)) j
  have hh := torusPartial_add_lift (differentiable_torusPartial_lift hf j)
    (differentiable_torusPartial_lift hg j) j y
  change torusPartial j (torusPartial j (f + g)) y = _
  rw [funext h]
  exact hh

private theorem flatLap_scalar_mul (c : ℝ) (f : Torus2 → ℝ) (x : Torus2) :
    flatLap (fun y => c * f y) x = c * flatLap f x := by
  have h (j : Fin 2) (f : Torus2 → ℝ) :
      torusPartial j (fun y => c * f y) = fun y => c * torusPartial j f y := by
    funext y
    exact deriv_const_mul_field c
  unfold flatLap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j f, h j (torusPartial j f)])

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_form_of_components
    {f : ℝ → OneFormVal E} {f' : OneFormVal E} {r : ℝ}
    (hf : ∀ i : Fin 2, HasDerivAt (fun t => f t i) (f' i) r) :
    HasDerivAt f f' r := by
  have h : HasDerivAt (fun t i => f t i) (fun i => f' i) r := hasDerivAt_pi.mpr hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => E)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt r h

private theorem hasDerivAt_form_norm_sq_of_components
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u : ℝ → Torus2 → OneFormVal W} {r : ℝ}
    (hu : ContDiff ℝ 2 (u r ∘ torusProj)) (y : Torus2) (d : Fin 2 → ℝ)
    (h : ∀ i : Fin 2, HasDerivAt (fun t => ‖u t y i‖ ^ 2)
      (flatLap (fun z => ‖u r z i‖ ^ 2) y + d i) r) :
    HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y + ∑ i : Fin 2, d i) r := by
  have hsmooth (i : Fin 2) : ContDiff ℝ 2 ((fun z => ‖u r z i‖ ^ 2) ∘ torusProj) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => W) i).contDiff.comp hu).norm_sq (𝕜 := ℝ)
  have hnorm (z : Torus2) (t : ℝ) : ‖u t z‖ ^ 2 = ‖u t z 0‖ ^ 2 + ‖u t z 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [show (fun t => ‖u t y‖ ^ 2) = fun t => ‖u t y 0‖ ^ 2 + ‖u t y 1‖ ^ 2 from
      funext (hnorm y),
    show (fun z => ‖u r z‖ ^ 2) = fun z => ‖u r z 0‖ ^ 2 + ‖u r z 1‖ ^ 2 from
      funext (fun z => hnorm z r), flatLap_scalar_add (hsmooth 0) (hsmooth 1), Fin.sum_univ_two]
  exact ((h 0).add (h 1)).congr_deriv (by ring)

private theorem hasDerivAt_oneForm_norm_sq_curvature_forced
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {A : Torus2 → OneFormVal 𝔨} {u : ℝ → Torus2 → OneFormVal E} {r : ℝ}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 2 (u r ∘ torusProj))
    (y : Torus2) {F : OneFormVal E}
    (hd : HasDerivAt (fun t => u t y) (covLapOneForm act A (u r) y + F) r) :
    HasDerivAt (fun t => ‖u t y‖ ^ 2)
      (flatLap (fun z => ‖u r z‖ ^ 2) y + (2 * inner ℝ (u r y) F -
        2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖covD act A j (fun z => u r z i) y‖ ^ 2)) r := by
  let d (i : Fin 2) := 2 * inner ℝ (u r y i) (F i) -
    2 * ∑ j : Fin 2, ‖covD act A j (fun z => u r z i) y‖ ^ 2
  have h (i : Fin 2) : HasDerivAt (fun t => ‖u t y i‖ ^ 2)
      (flatLap (fun z => ‖u r z i‖ ^ 2) y + d i) r := by
    let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i
    have hi := π.hasFDerivAt.comp_hasDerivAt r hd
    rw [map_add] at hi
    change HasDerivAt (fun t => u t y i) (covLap act A (fun z => u r z i) y + F i) r at hi
    have hu' : ContDiff ℝ 2 ((fun z => u r z i) ∘ torusProj) := π.contDiff.comp hu
    have hh := hasDerivAt_norm_sq_covHeat_of_skew act hskew (u := fun t z => u t z i) hA hu' y hi
    exact hh.congr_deriv (by simp only [d, add_sub_cancel_left]; ring)
  have hc := hasDerivAt_form_norm_sq_of_components hu y d h
  apply hc.congr_deriv
  simp only [d, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private noncomputable def derivativeCurvatureAction (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  WithLp.toLp 2 (fun i => R (g i))

private noncomputable def gradientCurvatureCoupling (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) : OneFormVal (OneFormVal E) :=
  derivativeCurvatureAction R g +
    transposeCurvatureGradient (derivativeCurvatureAction R (transposeCurvatureGradient g))

omit [FiniteDimensional ℝ E] in
private theorem norm_gradientCurvatureCoupling_le (R : OneFormVal E →L[ℝ] OneFormVal E)
    (g : OneFormVal (OneFormVal E)) :
    ‖gradientCurvatureCoupling R g‖ ≤ 2 * ‖R‖ * ‖g‖ := by
  calc
    _ ≤ ‖derivativeCurvatureAction R g‖ +
        ‖transposeCurvatureGradient (derivativeCurvatureAction R (transposeCurvatureGradient g))‖ :=
      norm_add_le _ _
    _ ≤ ‖R‖ * ‖g‖ + ‖R‖ * ‖g‖ := by
      rw [norm_transposeCurvatureGradient]
      exact add_le_add (norm_component_curvature_action_le R g)
        ((norm_component_curvature_action_le R (transposeCurvatureGradient g)).trans_eq
          (by rw [norm_transposeCurvatureGradient]))
    _ = _ := by ring

private theorem coupled_first_order_quadratic_bound {w c f U G : ℝ}
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hf : 0 ≤ f) :
    2 * c * U ^ 2 + w * (4 * c * G ^ 2 + 2 * f * G * U) ≤
      (4 * c + Real.sqrt w * f) * (U ^ 2 + w * G ^ 2) := by
  let d := Real.sqrt w
  have hsq : d ^ 2 = w := Real.sq_sqrt hw
  have hD : 0 ≤ d * f := mul_nonneg (Real.sqrt_nonneg _) hf
  have h : w * (2 * f * G * U) ≤ d * f * (U ^ 2 + w * G ^ 2) := calc
    _ = d * f * (2 * U * (d * G)) := by rw [← hsq]; ring
    _ ≤ d * f * (U ^ 2 + (d * G) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (U - d * G)]) hD
    _ = _ := by rw [mul_pow, hsq]
  have hnon : 0 ≤ c * U ^ 2 := mul_nonneg hc (sq_nonneg _)
  change _ ≤ (4 * c + d * f) * (U ^ 2 + w * G ^ 2)
  nlinarith only [h, hnon]

private theorem reverse_curvature_bernstein_residual
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a r : ℝ} (har : a ≤ r) {B : ℝ → Torus2 → OneFormVal 𝔨}
    {u : ℝ → Torus2 → OneFormVal E} (hB : ContDiff ℝ 1 (B r ∘ torusProj))
    (hU : ContDiff ℝ 2 (u r ∘ torusProj))
    (hG : ContDiff ℝ 2 (covariantGradientOneForm act (B r) (u r) ∘ torusProj))
    (y : Torus2) {c f : ℝ} (hc : ‖curvatureHeatPotential S act (B r) y‖ ≤ c)
    (hf : 2 * ‖act.toContinuousBilinearMap‖ *
        ‖covDivCurvature S (B r) y‖ ≤ f)
    (hu : HasDerivAt (fun t => u t y) (covLapCurv S act (B r) (u r) y) r)
    (hg : let g := fun t => covariantGradientOneForm act (B t) (u t)
      ∀ i j : Fin 2, HasDerivAt (fun t => g t y i j)
        (covLapCurv S act (B r) (fun z => g r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) +
          curvatureGradientForcing S act (B r) y (u r y) i j +
          reverseCurvatureDivergenceForce S act (B r) y (u r y) i j) r) :
    let P := fun t z => ‖u t z‖ ^ 2 + (t - a) * ‖covariantGradientOneForm act (B t) (u t) z‖ ^ 2
    deriv (fun t => P t y) r - flatLap (P r) y ≤
      (4 * c + Real.sqrt (r - a) * (2 * f)) * P r y := by
  let g (t : ℝ) := covariantGradientOneForm act (B t) (u t)
  let R := curvatureHeatPotential S act (B r) y
  let Q := curvatureGradientForcing S act (B r) y (u r y) +
    reverseCurvatureDivergenceForce S act (B r) y (u r y)
  let J := gradientCurvatureCoupling R (g r y) + Q
  let P (t : ℝ) (z : Torus2) := ‖u t z‖ ^ 2 + (t - a) * ‖g t z‖ ^ 2
  let D (i : Fin 2) := ∑ j : Fin 2, ∑ k : Fin 2,
    ‖covD act (B r) k (fun z => g r z i j) y‖ ^ 2
  have hnorm : (∑ i : Fin 2, ∑ j : Fin 2, ‖covD act (B r) j (fun z => u r z i) y‖ ^ 2) =
      ‖g r y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, g, covariantGradientOneForm, covariantGradient]
  have huD : HasDerivAt (fun t => u t y) (covLapOneForm act (B r) (u r) y + R (u r y)) r := by
    simpa only [R, curvatureHeatPotential_apply, covLapCurv] using hu
  have h₁ := hasDerivAt_oneForm_norm_sq_curvature_forced act hskew (u := u) hB hU y huD
  rw [hnorm] at h₁
  have hgi (i : Fin 2) : ContDiff ℝ 2 ((fun z => g r z i) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => OneFormVal E) i).contDiff.comp hG
  have hgD (i : Fin 2) : HasDerivAt (fun t => g t y i)
      (covLapOneForm act (B r) (fun z => g r z i) y + J i) r := by
    apply hasDerivAt_form_of_components
    intro j
    have h := hg i j
    have h' : HasDerivAt (fun t => g t y i j)
        (covLapCurv S act (B r) (fun z => g r z i) y j +
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) + Q i j) r :=
      h.congr_deriv (by simp only [Q, PiLp.add_apply]; abel)
    have hJ : J i j = R (g r y i) j +
        (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) + Q i j := by
      suffices R (transposeCurvatureGradient (g r y) j) i =
          (2 : ℝ) • (∑ l : Fin 2, act (curvature S (B r) y i l) (g r y l j)) by
        change (R (g r y i) j + R (transposeCurvatureGradient (g r y) j) i) + Q i j = _
        rw [this]
      dsimp only [R]
      rw [curvatureHeatPotential_apply]
      rfl
    change HasDerivAt (fun t => g t y i j)
      (covLapOneForm act (B r) (fun z => g r z i) y j + J i j) r
    rw [hJ]
    have hL : covLapCurv S act (B r) (fun z => g r z i) y j =
        covLapOneForm act (B r) (fun z => g r z i) y j + R (g r y i) j := rfl
    rw [hL] at h'
    exact h'.congr_deriv (by abel)
  have hdg (i : Fin 2) : HasDerivAt (fun t => ‖g t y i‖ ^ 2)
      (flatLap (fun z => ‖g r z i‖ ^ 2) y + (2 * inner ℝ (g r y i) (J i) - 2 * D i)) r :=
    hasDerivAt_oneForm_norm_sq_curvature_forced act hskew (u := fun t z => g t z i)
      hB (hgi i) y (hgD i)
  have h₂ := hasDerivAt_form_norm_sq_of_components (u := g) hG y
    (fun i => 2 * inner ℝ (g r y i) (J i) - 2 * D i) hdg
  have h₂' : HasDerivAt (fun t => ‖g t y‖ ^ 2)
      (flatLap (fun z => ‖g r z‖ ^ 2) y + (2 * inner ℝ (g r y) J - 2 * ∑ i, D i)) r := by
    apply h₂.congr_deriv
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hP := h₁.add (((hasDerivAt_id r).sub_const a).mul h₂')
  change HasDerivAt (fun t => P t y)
    (flatLap (fun z => ‖u r z‖ ^ 2) y + (2 * inner ℝ (u r y) (R (u r y)) - 2 * ‖g r y‖ ^ 2) +
      (1 * ‖g r y‖ ^ 2 + (r - a) * (flatLap (fun z => ‖g r z‖ ^ 2) y +
        (2 * inner ℝ (g r y) J - 2 * ∑ i, D i)))) r at hP
  have hLap : flatLap (P r) y = flatLap (fun z => ‖u r z‖ ^ 2) y +
      (r - a) * flatLap (fun z => ‖g r z‖ ^ 2) y := by
    have hNu : ContDiff ℝ 2 ((fun z => ‖u r z‖ ^ 2) ∘ torusProj) :=
      hU.norm_sq (𝕜 := ℝ)
    have hNg : ContDiff ℝ 2 ((fun z => (r - a) * ‖g r z‖ ^ 2) ∘ torusProj) :=
      contDiff_const.mul (hG.norm_sq (𝕜 := ℝ))
    dsimp only [P]
    rw [flatLap_scalar_add hNu hNg, flatLap_scalar_mul]
  change deriv (fun t => P t y) r - flatLap (P r) y ≤
    (4 * c + Real.sqrt (r - a) * (2 * f)) * P r y
  rw [hP.deriv, hLap]
  simp only [one_mul]
  have hNu : inner ℝ (u r y) (R (u r y)) ≤ c * ‖u r y‖ ^ 2 := calc
    _ ≤ ‖u r y‖ * ‖R (u r y)‖ := real_inner_le_norm _ _
    _ ≤ ‖u r y‖ * (c * ‖u r y‖) := mul_le_mul_of_nonneg_left
      ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have hF : 2 * ‖act.toContinuousBilinearMap‖ *
      ‖covariantGradient S.bracket (B r) (fun z => curvature S (B r) z 0 1) y‖ ≤ f := by
    rwa [← norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
  have hQu : ‖Q‖ ≤ (2 * f) * ‖u r y‖ := by
    apply (norm_add_le _ _).trans
    have hQ₁ := (norm_curvatureGradientForcing_le S act (B r) y (u r y)).trans
      (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
    have hQ₂ := (norm_reverseCurvatureDivergenceForce_le S act (B r) y (u r y)).trans
      (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    linarith only [hQ₁, hQ₂]
  have hJnorm : ‖J‖ ≤ 2 * c * ‖g r y‖ + (2 * f) * ‖u r y‖ := calc
    _ ≤ ‖gradientCurvatureCoupling R (g r y)‖ + ‖Q‖ := norm_add_le _ _
    _ ≤ 2 * c * ‖g r y‖ + (2 * f) * ‖u r y‖ := add_le_add
      ((norm_gradientCurvatureCoupling_le R _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (norm_nonneg _)))
      hQu
  have hNg : inner ℝ (g r y) J ≤ 2 * c * ‖g r y‖ ^ 2 + (2 * f) * ‖g r y‖ * ‖u r y‖ := calc
    _ ≤ ‖g r y‖ * ‖J‖ := real_inner_le_norm _ _
    _ ≤ ‖g r y‖ * (2 * c * ‖g r y‖ + (2 * f) * ‖u r y‖) :=
      mul_le_mul_of_nonneg_left hJnorm (norm_nonneg _)
    _ = _ := by ring
  have hD : 0 ≤ ∑ i, D i :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hW : 0 ≤ r - a := sub_nonneg.mpr har
  have hG' := mul_le_mul_of_nonneg_left hNg (show 0 ≤ 2 * (r - a) by positivity)
  have hD' := mul_nonneg hW hD
  have hfn : 0 ≤ f := (mul_nonneg (by positivity) (norm_nonneg _)).trans hf
  have hbound := coupled_first_order_quadratic_bound (U := ‖u r y‖) (G := ‖g r y‖) hW
    ((norm_nonneg _).trans hc) (show 0 ≤ 2 * f by positivity)
  dsimp only [P]
  nlinarith only [hNu, hG', hD', hbound, sq_nonneg ‖g r y‖]

private theorem localization_continuous_sup_norm {W : Type*} [NormedAddCommGroup W]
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

private theorem hasDerivAt_flatHeat_scalar_eq_lap {d : ℝ} (hd : 0 < d)
    (f : C(Torus2, ℝ)) (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal r) f x)
      (flatLap (flatHeatEvolution (Real.toNNReal d) f) x) d := by
  let δ := Real.toNNReal d
  have hδ : (δ : ℝ) = d := Real.coe_toNNReal _ hd.le
  have hδ' : (0 : ℝ) < δ := by rwa [hδ]
  have h₁ (j : Fin 2) (g : C(Torus2, ℝ)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) :
      torusPartial j (flatHeatEvolution δ g) =
        flatHeatEvolution δ ⟨torusPartial j g, continuous_torusPartial hg j⟩ := by
    funext y
    rw [flatHeatEvolution_torusPartial_eq j hδ' g hg,
      flatHeatEvolutionPartial_eq_torusPartial j hδ' g y]
  let g (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j f, continuous_torusPartial (hf.of_le one_le_two) j⟩
  let h (j : Fin 2) : C(Torus2, ℝ) :=
    ⟨torusPartial j (torusPartial j f), continuous_torusPartial
      (contDiff_torusPartial_scalar_one hf j) j⟩
  have h₂ (j : Fin 2) : torusPartial j (torusPartial j (flatHeatEvolution δ f)) x =
      flatHeatEvolution δ (h j) x := by
    rw [h₁ j f (hf.of_le one_le_two)]
    exact congrFun (h₁ j (g j) (contDiff_torusPartial_scalar_one hf j)) x
  apply (hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian hd f x hf).congr_deriv
  change _ = flatLap (flatHeatEvolution δ f) x
  simp only [flatLap, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [h₂ j, flatHeatEvolution_apply_pos_kernel_sub hδ', hδ]
    rfl
  · intro j _
    have hk : Continuous (fun z => torusHeatKernel d (x - z)) :=
      (continuous_torusHeatKernel hd).comp (continuous_const.sub continuous_id)
    exact (hk.smul (h j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem continuous_reverse_curvature_coefficients
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 2 (curvatureBackwardLift B) (Icc a b ×ˢ univ)) :
    Continuous (fun p : Icc a b × Torus2 => curvatureHeatPotential S act (B p.1) p.2) ∧
    Continuous (fun p : Icc a b × Torus2 =>
      covariantGradient S.bracket (B p.1) (fun z => curvature S (B p.1) z 0 1) p.2) := by
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 1 (curvatureBackwardLift (fun r y => curvature S (B r) y i j))
        (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_source_lift S hab hB i j
  have hFc (i j : Fin 2) : Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j) (hF i j).continuousOn
  refine ⟨((curvatureHeatAction act).continuous.comp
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

private theorem flat_heat_comparison_zero {b : ℝ} (hb : 0 < b)
    {P DP : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (curvatureBackwardLift P) (Icc 0 b ×ˢ univ))
    (hder : ∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun t => P t y) (DP r y) r)
    {α : ℝ → ℝ} (hα : ContinuousOn α (Icc 0 b))
    (hsub : ∀ r ∈ Ioo 0 b, ∀ y, DP r y - flatLap (P r) y ≤ α r * P r y)
    (x : Torus2) :
    P b x ≤ Real.exp (∫ r in 0..b, α r) *
      (∫ y, torusHeatKernel b (x - y) * P 0 y) := by
  let A : C(Icc 0 b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hα⟩
  let β := IccExtend hb.le A
  have hβ : Continuous β := A.continuous.Icc_extend'
  have hval {r : ℝ} (hr : r ∈ Icc 0 b) : β r = α r := by
    rw [show β = IccExtend hb.le A from rfl, IccExtend_of_mem _ _ hr]
    rfl
  let μ (r : ℝ) := Real.exp (-(∫ t in 0..r, β t))
  have hμ : Continuous μ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := volume) (fun u v => hβ.intervalIntegrable u v) 0).neg
  have hμd (r : ℝ) : HasDerivAt μ (-β r * μ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right (hβ.intervalIntegrable 0 r)
      hβ.aestronglyMeasurable.stronglyMeasurableAtFilter hβ.continuousAt).neg.exp
    simpa only [μ, Pi.neg_apply, mul_comm] using h
  have hBase := contDiff_torusLift_slice (f := P) hP (left_mem_Icc.mpr hb.le)
  let f : C(Torus2, ℝ) := ⟨P 0, continuous_of_continuous_comp_torusProj hBase.continuous⟩
  let H (r : ℝ) (y : Torus2) := flatHeatEvolution (Real.toNNReal r) f y
  let Q (r : ℝ) (y : Torus2) := μ r * P r y - H r y
  let D (r : ℝ) (y : Torus2) :=
    μ r * (DP r y - β r * P r y) - flatLap (H r) y
  have hH : Continuous (curvatureBackwardLift H) :=
    continuous_eval.comp ((continuous_flatHeatEvolution f).comp
      (continuous_real_toNNReal.comp continuous_fst) |>.prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_snd))
  have hQ : ContinuousOn (curvatureBackwardLift Q) (Icc 0 b ×ˢ univ) :=
    (((hμ.comp continuous_fst).continuousOn).mul hP.continuousOn).sub hH.continuousOn
  have hHs (r : ℝ) (hr : r ∈ Ioo 0 b) : ContDiff ℝ 2 (H r ∘ torusProj) :=
    (contDiff_torusLift_slice (f := H) (contDiffOn_flatHeatEvolution_positive f) hr.1).of_le
      (by simp)
  have hPs (r : ℝ) (hr : r ∈ Ioo 0 b) : ContDiff ℝ 2 (P r ∘ torusProj) :=
    contDiff_torusLift_slice (f := P) hP (Ioo_subset_Icc_self hr)
  have hQsp (r : ℝ) (hr : r ∈ Ioo 0 b) : ContDiff ℝ 2 (Q r ∘ torusProj) :=
    (contDiff_const.mul (hPs r hr)).sub (hHs r hr)
  have hQder (r : ℝ) (hr : r ∈ Ioo 0 b) (y : Torus2) :
      HasDerivAt (fun v => Q v y) (D r y) r := by
    have h := ((hμd r).mul (hder r hr y)).sub
      (hasDerivAt_flatHeat_scalar_eq_lap hr.1 f hBase y)
    exact h.congr_deriv (by dsimp only [D, H]; ring)
  have hineq (r : ℝ) (hr : r ∈ Ioo 0 b) (y : Torus2) :
      D r y - flatLap (Q r) y ≤ 0 * Q r y + 0 := by
    have hLap : flatLap (Q r) y = μ r * flatLap (P r) y - flatLap (H r) y := by
      have hPm : ContDiff ℝ 2 ((fun z => μ r * P r z) ∘ torusProj) :=
        contDiff_const.mul (hPs r hr)
      have hHm : ContDiff ℝ 2 ((fun z => -H r z) ∘ torusProj) := (hHs r hr).neg
      dsimp only [Q]
      simp only [sub_eq_add_neg]
      rw [flatLap_scalar_add hPm hHm, flatLap_scalar_mul,
        show (fun z => -H r z) = (fun z => (-1 : ℝ) * H r z) from funext (fun z => by simp),
        flatLap_scalar_mul]
      ring
    rw [hLap]
    dsimp only [D]
    have hres : DP r y - β r * P r y - flatLap (P r) y ≤ 0 := by
      rw [hval (Ioo_subset_Icc_self hr)]
      linarith only [hsub r hr y]
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ μ r from Real.exp_nonneg _) hres
    nlinarith only [hh]
  have h0 (y : Torus2) : Q 0 y ≤ 0 := by simp [Q, H, μ, f]
  have h := heatSubsolution_le_exp (c := 0) (d := 0) (M := 0) (b := b)
    le_rfl le_rfl hQ hQsp hQder hineq h0
  have hlim : ContinuousWithinAt (fun r => Q r x) (Ico 0 b) b := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hcv : ContinuousOn (fun r => Q r (torusProj ξ)) (Icc 0 b) :=
      hQ.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    exact (hcv.continuousWithinAt (right_mem_Icc.mpr hb.le)).mono Ico_subset_Icc_self
  have hbmem : b ∈ closure (Ico 0 b) := by
    rw [closure_Ico hb.ne]
    exact ⟨hb.le, le_rfl⟩
  let hn : NeBot (𝓝[Ico 0 b] b) := mem_closure_iff_nhdsWithin_neBot.mp hbmem
  have hmem : ∀ᶠ r in 𝓝[Ico 0 b] b, r ∈ Ico 0 b := self_mem_nhdsWithin
  have hEnd : Q b x ≤ 0 := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (hmem.mono fun r hr => by simpa only [zero_mul, mul_zero, add_zero] using h r hr x)
  have hInt : (∫ t in 0..b, β t) = ∫ t in 0..b, α t := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hval (by rwa [uIcc_of_le hb.le] at ht)
  have hmul : μ b * P b x ≤ H b x := sub_nonpos.mp hEnd
  change Real.exp (-(∫ t in 0..b, β t)) * P b x ≤ flatHeatEvolution (Real.toNNReal b) f x at hmul
  rw [hInt, flatHeatEvolution_apply_pos_kernel_sub (by rwa [Real.coe_toNNReal _ hb.le]),
    Real.coe_toNNReal _ hb.le] at hmul
  simp only [f, ContinuousMap.coe_mk, smul_eq_mul] at hmul
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (∫ r in 0..b, α r))
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

private theorem hasDerivAt_time_slice_of_contDiffOn {b : ℝ} {P : ℝ → Torus2 → ℝ}
    (hP : ContDiffOn ℝ 2 (curvatureBackwardLift P) (Icc 0 b ×ˢ univ))
    (r : ℝ) (hr : r ∈ Ioo 0 b) (y : Torus2) :
    HasDerivAt (fun v => P v y) (deriv (fun v => P v y) r) r := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  have h : ContDiffOn ℝ 2 (fun t => P t (torusProj ξ)) (Icc 0 b) :=
    hP.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, mem_univ _⟩)
  exact ((h.differentiableOn (by simp) r (Ioo_subset_Icc_self hr)).differentiableAt
    (Icc_mem_nhds hr.1 hr.2)).hasDerivAt

/-- First covariant gradient smoothing on a reversed curved slab. In two
dimensions the divergence and differentiated curvature potential are both
controlled by the norm of the covariant gradient of the independent curvature
component. The derivative has a square-root elapsed-time weight. -/
theorem lag_mul_norm_reverse_covariantGradientOneForm_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {b σ T : ℝ} (hb : 0 < b) (hs : 0 < σ - b) (hσ : σ ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u : ℝ → Torus2 → OneFormVal E}
    (hu : IsClassicalSolOn (fun r => covLapCurv S act (B (σ - r))) (Icc 0 b) u)
    (y : Torus2) :
    b * ‖covariantGradientOneForm act (B (σ - b)) (u b) y‖ ^ 2 ≤
      Real.exp (∫ r in 0..b,
        4 * (⨆ z : Torus2, ‖curvatureHeatPotential S act (B (σ - r)) z‖) +
        Real.sqrt r * (2 * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covDivCurvature S (B (σ - r)) z‖)))) *
        (∫ z, torusHeatKernel b (y - z) * ‖u 0 z‖ ^ 2) := by
  let A (r : ℝ) := B (σ - r)
  let g (r : ℝ) := covariantGradientOneForm act (A r) (u r)
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (A r) z
  let F (r : ℝ) (z : Torus2) :=
    covariantGradient S.bracket (A r) (fun y => curvature S (A r) y 0 1) z
  let D (r : ℝ) (z : Torus2) := covDivCurvature S (A r) z
  let c (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let f (r : ℝ) := 2 * ‖act.toContinuousBilinearMap‖ * ⨆ z : Torus2, ‖D r z‖
  let α (r : ℝ) := 4 * c r + Real.sqrt r * (2 * f r)
  let P (r : ℝ) (z : Torus2) := ‖u r z‖ ^ 2 + r * ‖g r z‖ ^ 2
  have hσ' : σ - 0 ≤ T := by simpa using hσ
  have hAs : ContDiffOn ℝ 2 (curvatureBackwardLift A) (Icc 0 b ×ˢ univ) :=
    (reverse_connection_contDiff S hB hs hσ').of_le (by simp)
  have hg := reverse_covariantGradientOneForm_evolution S act hact hb hs hσ' hB hu
  have hc := continuous_reverse_curvature_coefficients S act hb hAs
  obtain ⟨hR, hR'⟩ := localization_continuous_sup_norm (f := R) hc.1
  obtain ⟨hF, hF'⟩ := localization_continuous_sup_norm (f := F) hc.2
  have hD (r : ℝ) (z : Torus2) : ‖D r z‖ = ‖F r z‖ :=
    norm_covDivCurvature_eq_norm_covariantGradient_curvature01 S (A r) z
  have hDsup (r : ℝ) : (⨆ z : Torus2, ‖D r z‖) = ⨆ z : Torus2, ‖F r z‖ := by
    simp only [hD]
  have hf : ContinuousOn f (Icc 0 b) := by
    simp only [f, hDsup]
    exact hF.const_mul _
  have hα : ContinuousOn α (Icc 0 b) := (hR.const_mul _).add
    (Real.continuous_sqrt.continuousOn.mul (hf.const_mul _))
  have hGs : ContDiffOn ℝ 2 (curvatureBackwardLift g) (Icc 0 b ×ˢ univ) := hg.1.of_le (by simp)
  have hUs : ContDiffOn ℝ 2 (curvatureBackwardLift u) (Icc 0 b ×ˢ univ) := hu.1.of_le (by simp)
  have hTime : ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => q.1) (Icc 0 b ×ˢ univ) :=
    contDiff_fst.contDiffOn
  have hP : ContDiffOn ℝ 2 (curvatureBackwardLift P) (Icc 0 b ×ˢ univ) :=
    (hUs.norm_sq (𝕜 := ℝ)).add (hTime.mul (hGs.norm_sq (𝕜 := ℝ)))
  have hsub (r : ℝ) (hr : r ∈ Ioo 0 b) (z : Torus2) :
      deriv (fun v => P v z) r - flatLap (P r) z ≤ α r * P r z := by
    have hrI := Ioo_subset_Icc_self hr
    have hA := (contDiff_torusLift_slice (f := A) hAs hrI).of_le one_le_two
    have hu' := contDiff_torusLift_slice (f := u) hUs hrI
    have hg' := contDiff_torusLift_slice (f := g) hGs hrI
    have hfb : 2 * ‖act.toContinuousBilinearMap‖ * ‖D r z‖ ≤ f r := by
      simp only [hD, f]
      exact mul_le_mul_of_nonneg_left (hF' r hrI z) (by positivity)
    simpa only [sub_zero] using
      reverse_curvature_bernstein_residual S act hskew (a := 0) (B := A) (u := u)
        (c := c r) (f := f r) hr.1.le hA hu' hg' z
        (hR' r hrI z) hfb (hu.2 r (by rwa [interior_Icc]) z) (hg.2 r hr z)
  have h := flat_heat_comparison_zero hb hP (hasDerivAt_time_slice_of_contDiffOn hP) hα hsub y
  have h0 : P 0 = fun z => ‖u 0 z‖ ^ 2 := funext (fun z => by simp [P])
  rw [h0] at h
  exact (le_add_of_nonneg_left (sq_nonneg ‖u b y‖)).trans h

private theorem curved_row_circle_heat_even {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d (-z) = circleHeatKernel d z := by
  induction z using QuotientAddGroup.induction_on with
  | H ξ =>
    rw [← AddCircle.coe_neg, circleHeatKernel_coe d (-ξ) hd, circleHeatKernel_coe d ξ hd]
    apply congrArg ((Real.sqrt (4 * Real.pi * d))⁻¹ * ·)
    calc
      _ = ∑' n : ℤ, Real.exp (-((ξ + ((-n : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d)) := by
        congr 1
        funext n
        push_cast
        congr 1
        ring
      _ = _ := (Equiv.neg ℤ).tsum_eq
        (fun n : ℤ => Real.exp (-((ξ + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * d)))

private theorem flat_curved_row_convolution {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) :
    (∫ z, torusHeatKernel d (y - z) * torusHeatKernel e (x - z)) =
      torusHeatKernel (d + e) (x - y) := by
  have hneg (z : Torus2) : torusHeatKernel d (-z) = torusHeatKernel d z := by
    unfold torusHeatKernel
    exact Finset.prod_congr rfl (fun j _ => curved_row_circle_heat_even hd (z j))
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel d (y - z) * torusHeatKernel e (x - z)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [show y - (z + y) = -z by abel, hneg,
        show x - (z + y) = (x - y) - z by abel]
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

omit [FiniteDimensional ℝ E] in
private theorem integrate_curved_adjoint_datum_sq {d e C J : ℝ} (hd : 0 < d) (he : 0 < e)
    (x y : Torus2) (w : OneFormVal E) {u : Torus2 → OneFormVal E} (hu : Continuous u)
    (h : ∀ z, ‖u z‖ ≤ (J * torusHeatKernel e (x - z)) * ‖w‖)
    (hC : ∀ z, torusHeatKernel e z ≤ C) :
    (∫ z, torusHeatKernel d (y - z) * ‖u z‖ ^ 2) ≤
      J ^ 2 * C * ‖w‖ ^ 2 * torusHeatKernel (d + e) (x - y) := by
  let F (z : Torus2) := torusHeatKernel d (y - z)
  let G (z : Torus2) := torusHeatKernel e (x - z)
  have hF : Continuous F := (continuous_torusHeatKernel hd).comp
    (continuous_const.sub continuous_id)
  have hG : Continuous G := (continuous_torusHeatKernel he).comp
    (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ z, (J ^ 2 * C * ‖w‖ ^ 2) * (F z * G z) := by
      refine integral_mono
        ((hF.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hF.mul hG).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have hFn : 0 ≤ F z := (torusHeatKernel_pos hd _).le
      have hGn : 0 ≤ G z := (torusHeatKernel_pos he _).le
      have hsq : ‖u z‖ ^ 2 ≤ J ^ 2 * G z ^ 2 * ‖w‖ ^ 2 := by
        simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      have hGsq : G z ^ 2 ≤ C * G z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hC (x - z)) hGn
      calc
        _ ≤ F z * (J ^ 2 * G z ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hFn
        _ ≤ F z * (J ^ 2 * (C * G z) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hGsq (sq_nonneg _)) (sq_nonneg _)) hFn
        _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (J ^ 2 * C * ‖w‖ ^ 2 * ·) (flat_curved_row_convolution hd he x y)

/-- The squared source derivative of the actual curvature-kernel adjoint has the
full-lag flat heat profile. The source time enters through the minimum time
margin and through the weighted curvature and divergence control. -/
theorem exists_norm_covariantGradientOneForm_curv_adjoint_sq_le_sourceControl :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantGradientOneForm act (B s) (fun z => (q s z t x).adjoint w) y‖ ^ 2 ≤
        Real.exp (2 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
          (C * (1 + sourceCovariantGradientControlSq S act B s t) * ‖w‖ ^ 2 *
            torusHeatKernel (t - s) (x - y) / (min s (t - s) * (t - s))) := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨4 * Real.exp 6 * C, by positivity, ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let τ := t - s
  let m := min s τ
  let M := sourceCovariantGradientControlSq S act B s t
  let G := ‖covariantGradientOneForm act (B s) (fun z => (q s z t x).adjoint w) y‖ ^ 2
  let K := torusHeatKernel τ (x - y)
  have hτ : 0 < τ := sub_pos.mpr hst
  have hm : 0 < m := lt_min hs hτ
  have hM : 0 ≤ M := add_nonneg (intervalIntegral.integral_nonneg hst.le
    (fun _ hr => mul_nonneg (hs.le.trans hr.1) (sq_nonneg _))) (sq_nonneg _)
  obtain ⟨a, hsa, hmid, hLen, hSmall⟩ :=
    exists_source_window_reverse_covariantGradient_rate_le S act hB hs hst ht
  have hat : a < t := by linarith
  let d := a - s
  let e := t - a
  have hd : 0 < d := sub_pos.mpr hsa
  have he : 0 < e := sub_pos.mpr hat
  have hs' : 0 < a - d := by simpa only [d, sub_sub_cancel] using hs
  have ha' : a - 0 < t := by simpa only [sub_zero] using hat
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (curvatureBackwardLift B) (Icc (a - d) T ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨hs'.trans_le h.1.1, h.1.2⟩, h.2⟩)
  let u (r : ℝ) (z : Torus2) := (q (a - r) z t x).adjoint w
  have hu : IsClassicalSolOn (fun r => covLapCurv S act (B (a - r))) (Icc 0 d) u :=
    isClassicalSolOn_isCovHeatKernelCurv_adjoint_reverse S act hskew hB' hq hs' ha' ht x w
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  let α (r : ℝ) := 2 * κ r + Real.sqrt (a - r) * (2 * ‖act.toContinuousBilinearMap‖ *
    (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖))
  let L := ∫ r in s..a, 2 * α r
  let J := ∫ r in a..t, κ r
  let I := ∫ r in s..t, κ r
  have hα : (∫ r in 0..d, 2 * α (a - r)) = L := by
    change (∫ r in 0..d, (fun v => 2 * α v) (a - r)) = _
    rw [intervalIntegral.integral_comp_sub_left (f := fun r => 2 * α r) a,
      show a - d = s from sub_sub_cancel a s, sub_zero]
  have hPoint := lag_mul_norm_reverse_covariantGradientOneForm_sq_le S act hact hskew
    hd hs' (hat.le.trans ht) hB hu y
  have h' : d * G ≤ Real.exp L * (∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2) := by
    rw [← hα]
    have hEq (r : ℝ) : 2 * α (a - r) = 4 * κ (a - r) +
        Real.sqrt r * (2 * (2 * ‖act.toContinuousBilinearMap‖ *
          (⨆ z : Torus2, ‖covDivCurvature S (B (a - r)) z‖))) := by
      dsimp only [α]
      rw [sub_sub_cancel]
      ring
    simp_rw [hEq]
    simpa only [d, u, G, sub_zero, sub_sub_cancel, κ, R] using hPoint
  have hU (z : Torus2) : ‖u 0 z‖ ≤ (Real.exp J * torusHeatKernel e (x - z)) * ‖w‖ := by
    simp only [u, sub_zero]
    exact ((q a z t x).adjoint.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (q a z t x)).trans_le
        (norm_isCovHeatKernelCurv_le_torusHeatKernel S act hskew (hB.1.of_le (by simp))
          hq (hs.trans hsa) hat ht z x)) (norm_nonneg _))
  have hUc : Continuous (u 0) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 (left_mem_Icc.mpr hd.le)).continuous
  have hSup (z : Torus2) : torusHeatKernel e z ≤ 2 * C / τ := calc
    _ ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * e)) / e := hFlat he (by dsimp [e]; linarith) z
    _ ≤ C / e := by
      refine div_le_div_of_nonneg_right ?_ he.le
      exact mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    _ ≤ C / (τ / 2) :=
      div_le_div_of_nonneg_left hC.le (by positivity) (by dsimp [τ, e]; linarith)
    _ = _ := by field_simp [ne_of_gt hτ]
  have hSq := integrate_curved_adjoint_datum_sq hd he x y w hUc hU hSup
  rw [show d + e = τ by dsimp only [d, e, τ]; ring] at hSq
  have hBs : ContDiffOn ℝ 2 (curvatureBackwardLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hp => ⟨⟨hs.trans_le hp.1.1, hp.1.2.trans ht⟩, hp.2⟩)
  obtain ⟨hκ, hκ'⟩ := localization_continuous_sup_norm (f := R)
    (continuous_reverse_curvature_coefficients S act hst hBs).1
  have hκsa := (hκ.mono (Icc_subset_Icc_right hat.le)).intervalIntegrable_of_Icc
    (μ := volume) hsa.le
  have hκat := (hκ.mono (Icc_subset_Icc_left hsa.le)).intervalIntegrable_of_Icc
    (μ := volume) hat.le
  have hAdd := intervalIntegral.integral_add_adjacent_intervals hκsa hκat
  have hInt : J ≤ I := by
    have hNonneg : 0 ≤ ∫ r in s..a, κ r :=
      intervalIntegral.integral_nonneg hsa.le (fun r hr =>
        (norm_nonneg (R r 0)).trans (hκ' r (Icc_subset_Icc_right hat.le hr) 0))
    change _ + J = I at hAdd
    linarith only [hNonneg, hAdd]
  have hL : L ≤ 6 := by
    dsimp only [L]
    rw [intervalIntegral.integral_const_mul]
    change (∫ r in s..a, α r) ≤ 3 at hSmall
    linarith only [hSmall]
  have hExp : Real.exp L * (Real.exp J) ^ 2 ≤ Real.exp (2 * I + 6) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hL, hInt]
  have hLoc := h'.trans (mul_le_mul_of_nonneg_left hSq (Real.exp_nonneg L))
  have hK : 0 ≤ K := (torusHeatKernel_pos hτ _).le
  have hBound : (m / (2 * (1 + M))) * G ≤
      Real.exp (2 * I + 6) * ((2 * C / τ) * ‖w‖ ^ 2 * K) := calc
    _ = d * G := congrArg (fun l : ℝ => l * G) hLen.symm
    _ ≤ Real.exp L * ((Real.exp J) ^ 2 * (2 * C / τ) * ‖w‖ ^ 2 * K) := hLoc
    _ = (Real.exp L * (Real.exp J) ^ 2) * ((2 * C / τ) * ‖w‖ ^ 2 * K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (by positivity)
  change G ≤ Real.exp (2 * I) * (4 * Real.exp 6 * C * (1 + M) * ‖w‖ ^ 2 * K / (m * τ))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hm hτ)).mpr
  calc
    G * (m * τ) = 2 * (1 + M) * τ * ((m / (2 * (1 + M))) * G) := by
      field_simp [show 1 + M ≠ 0 by positivity]
    _ ≤ 2 * (1 + M) * τ * (Real.exp (2 * I + 6) * ((2 * C / τ) * ‖w‖ ^ 2 * K)) :=
      mul_le_mul_of_nonneg_left hBound (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      field_simp [ne_of_gt hτ]
      ring

/-- The first source derivative of the actual curvature-kernel adjoint with
an intrinsic Gaussian profile and the positive source-time margin. -/
theorem exists_norm_covariantGradientOneForm_curv_adjoint_le_gaussian_sourceControl :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : OneFormVal E),
      ‖covariantGradientOneForm act (B s) (fun z => (q s z t x).adjoint w) y‖ ≤
        Real.exp (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
          (C * Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t) * ‖w‖ *
            Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) /
              (Real.sqrt (min s (t - s)) * (t - s))) := by
  obtain ⟨C, hC, hRow⟩ := exists_norm_covariantGradientOneForm_curv_adjoint_sq_le_sourceControl
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨Real.sqrt (C * D), Real.sqrt_pos.2 (mul_pos hC hD), ?_⟩
  intro S act hact hskew s t T B hB q hq hs hst ht hone y x w
  let d := t - s
  let m := min s d
  let M := sourceCovariantGradientControlSq S act B s t
  let J := ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  let Q := Real.exp (-(dist x y) ^ 2 / (16 * d))
  have hd : 0 < d := sub_pos.mpr hst
  have hm : 0 < m := lt_min hs hd
  have hM : 0 ≤ M := add_nonneg (intervalIntegral.integral_nonneg hst.le
    (fun _ hr => mul_nonneg (hs.le.trans hr.1) (sq_nonneg _))) (sq_nonneg _)
  have hQ : Q ^ 2 = Real.exp (-‖x - y‖ ^ 2 / (8 * d)) := by
    dsimp only [Q]
    rw [pow_two, ← Real.exp_add, dist_eq_norm]
    congr 1
    field_simp [ne_of_gt hd]
    ring
  have hJ : (Real.exp J) ^ 2 = Real.exp (2 * J) := by
    rw [pow_two, ← Real.exp_add, two_mul]
  have hk : torusHeatKernel d (x - y) ≤ D * Q ^ 2 / d := by
    rw [hQ]
    exact hFlat hd hone (x - y)
  change _ ≤ Real.exp J *
    (Real.sqrt (C * D) * Real.sqrt (1 + M) * ‖w‖ * Q / (Real.sqrt m * d))
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [Q]; positivity)).mp
  calc
    _ ≤ Real.exp (2 * J) * (C * (1 + M) * ‖w‖ ^ 2 *
        torusHeatKernel d (x - y) / (m * d)) := hRow S act hact hskew hB hq hs hst ht hone y x w
    _ ≤ Real.exp (2 * J) * (C * (1 + M) * ‖w‖ ^ 2 * (D * Q ^ 2 / d) / (m * d)) := by
      gcongr
    _ = _ := by
      simp only [mul_pow, div_pow, hJ, Real.sq_sqrt (mul_nonneg hC.le hD.le),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + M), Real.sq_sqrt hm.le]
      field_simp [ne_of_gt hd, ne_of_gt hm]

end Proofs
end YangMillsGlobal
