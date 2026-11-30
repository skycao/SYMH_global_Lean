/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CurvatureGradientLocalization
public import YangMillsGlobal.Heat.MixedFirstKernelGradients
public import YangMillsGlobal.Stochastic.CylindricalTimeIntegralVersion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-!
# First spatial derivatives of the curvature bands

The terminal gradient bound for the actual curvature fundamental
solution controls the time-space rows entering the differentiated
cylindrical integrals.
-/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

private theorem torusPartial_clm_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {u : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (A ∘ u) x = A (torusPartial j u x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hu' := (hu.differentiable (by simp) ξ).hasFDerivAt
  have h := A.hasFDerivAt.comp ξ hu'
  change HasFDerivAt ((A ∘ u) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hu'.differentiableAt,
    h.fderiv]
  rfl

private theorem oneFormKernelConnection_apply
    {𝔨 E : Type*} [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    (j : Fin 2) (x : Torus2) (u : OneFormVal E) (i : Fin 2) :
    oneFormKernelConnection act A j x u i = act (A x j) (u i) := by
  classical
  change ∑ l : Fin 2, act (if l = i then A x j else 0) (u l) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [hli]
  · simp

private theorem norm_oneForm_component_derivative_le
    {𝔨 E : Type*} [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨)
    {u : Torus2 → OneFormVal E} (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    ‖torusPartial j u x + oneFormKernelConnection act A j x (u x)‖ ≤
      ‖covariantGradientOneForm act A u x‖ := by
  let U := torusPartial j u x + oneFormKernelConnection act A j x (u x)
  let G := covariantGradientOneForm act A u x
  have hEq (i : Fin 2) : U i = G i j := by
    have h := torusPartial_clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) i) hu j x
    change torusPartial j (fun y => u y i) x = (torusPartial j u x) i at h
    change (torusPartial j u x) i + oneFormKernelConnection act A j x (u x) i =
      torusPartial j (fun y => u y i) x + act (A x j) (u x i)
    rw [h, oneFormKernelConnection_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖U‖ ^ 2 ≤ ‖G‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2 _ U, PiLp.norm_sq_eq_of_L2 _ G]
  exact Finset.sum_le_sum fun i _ => by
    rw [hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (G i) j) 2

section Curvature

variable {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- One terminal covariant spatial derivative of the curvature kernel. -/
@[expose] noncomputable def curvatureTerminalGradientKernel (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (j : Fin 2) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) :
    OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  covDTerminalKernel (oneFormKernelConnection S.bracket (B t) j) j (q s y t) x

private theorem contDiff_curvatureKernel_terminal_slice (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y : Torus2) :
    ContDiff ℝ 1 (q s y t ∘ torusProj) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have h : ContDiff ℝ (⊤ : ℕ∞) (q s (torusProj η) t ∘ torusProj) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  exact h.of_le (by simp)

private theorem norm_curvatureTerminalGradientKernel_apply_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (j : Fin 2) (y x : Torus2) (w : OneFormVal 𝔤) :
    ‖curvatureTerminalGradientKernel S B q j s y t x w‖ ≤
      ‖covariantGradientOneForm S.bracket (B t) (fun z => q s y t z w) x‖ := by
  have hQ := contDiff_curvatureKernel_terminal_slice S hq hs hst ht y
  let A := ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) w
  have hApply := torusPartial_clm_comp A hQ j x
  change torusPartial j (fun z => q s y t z w) x = torusPartial j (q s y t) x w at hApply
  rw [curvatureTerminalGradientKernel, covDTerminalKernel,
    add_apply, ContinuousLinearMap.comp_apply, ← hApply]
  exact norm_oneForm_component_derivative_le S.bracket (B t) (A.contDiff.comp hQ) j x

/-- The squared operator norm of each actual terminal gradient component
has the heat-kernel majorant on positive lags. -/
theorem exists_norm_sq_curvatureTerminalGradientKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (j : Fin 2) (y x : Torus2),
      ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
        Real.exp (4 * ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) *
          (C * (1 + (weightedCurvatureGradient01L1 S S.bracket B s t) ^ 2) *
            torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) := by
  obtain ⟨C, hC, hGrad⟩ := Proofs.exists_norm_covariantGradientOneForm_isCovHeatKernelCurv_sq_le
    (𝔨 := 𝔤) (E := 𝔤) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S B T s t hB q hq hs hst ht hlag j y x
  let J := ∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖
  let M := weightedCurvatureGradient01L1 S S.bracket B s t
  let A := Real.exp (4 * J) * (C * (1 + M ^ 2) * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2)
  have hA : 0 ≤ A := by
    have hK := (torusHeatKernel_pos (sub_pos.2 hst) (x - y)).le
    dsimp only [A]
    positivity
  change ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤ A
  rw [← Real.sq_sqrt hA]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro w
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt hA]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_curvatureTerminalGradientKernel_apply_le S hq hs hst ht j y x w) 2).trans ?_
  apply (hGrad S S.bracket S.bracket_act S.inner_bracket_left hB hq hs hst ht hlag y x w).trans_eq
  dsimp only [A, J, M]
  ring

private theorem continuousOn_iSup_norm_slab {W : Type*} [NormedAddCommGroup W]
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

private theorem norm_curvatureHeatPotential_bracket_le (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ‖curvatureHeatPotential S S.bracket A x‖ ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ * ‖curvature S A x 0 1‖ := by
  let C := ‖S.bracket.toContinuousBilinearMap‖
  let F := curvature S A x 0 1
  have hC : 0 ≤ C * ‖F‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC' : 0 ≤ 2 * C * ‖F‖ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
    (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hC'
  intro v
  have h₀ : curvAct S S.bracket A x v 0 = S.bracket F (v 1) := by
    change (∑ j, S.bracket (curvature S A x 0 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have h₁ : curvAct S S.bracket A x v 1 = -S.bracket F (v 0) := by
    change (∑ j, S.bracket (curvature S A x 1 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
      map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, add_zero]
  have hsq : ‖curvAct S S.bracket A x v‖ ^ 2 ≤ (C * ‖F‖ * ‖v‖) ^ 2 := calc
    _ = ‖S.bracket F (v 1)‖ ^ 2 + ‖S.bracket F (v 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h₀, h₁, norm_neg]
    _ ≤ (C * ‖F‖ * ‖v 1‖) ^ 2 + (C * ‖F‖ * ‖v 0‖) ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 1)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (S.bracket.toContinuousBilinearMap.le_opNorm₂ F (v 0)) 2)
    _ = _ := by
      rw [mul_pow _ ‖v‖, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp hsq
  rw [curvatureHeatPotential_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    2 * ‖curvAct S S.bracket A x v‖ ≤ 2 * (C * ‖F‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by ring

private noncomputable abbrev fieldLift {W : Type*} (f : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := f p.1 (torusProj p.2)

private theorem contDiffOn_curvature_component_lift
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b) {m : WithTop ℕ∞}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ (m + 1) (fieldLift B) (Icc a b ×ˢ univ)) (i j : Fin 2) :
    ContDiffOn ℝ m (fieldLift (fun r y => curvature S (B r) y i j))
      (Icc a b ×ˢ univ) := by
  have hBi (i : Fin 2) :
      ContDiffOn ℝ (m + 1) (fieldLift (fun r y => B r y i)) (Icc a b ×ˢ univ) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hB
  have hp (i j : Fin 2) :=
    contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab (hBi j) i
  exact ((hp i j).sub (hp j i)).add
    ((S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((hBi i).of_le (by simp))).clm_apply ((hBi j).of_le (by simp)))

private theorem continuous_curvatureGradient_coefficients
    (S : YMHSetting n 𝔤 V) {a b : ℝ} (hab : a < b)
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ 2 (fieldLift B) (Icc a b ×ˢ univ)) :
    (∀ i j : Fin 2, Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j)) ∧
    Continuous (fun p : Icc a b × Torus2 =>
      covariantGradient S.bracket (B p.1) (fun z => curvature S (B p.1) z 0 1) p.2) := by
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  have hF (i j : Fin 2) :
      ContDiffOn ℝ 1 (fieldLift (fun r y => curvature S (B r) y i j)) (Icc a b ×ˢ univ) :=
    contDiffOn_curvature_component_lift S hab (m := 1)
      (by simpa only [one_add_one_eq_two] using hB) i j
  have hFc (i j : Fin 2) : Continuous (fun p : Icc a b × Torus2 => curvature S (B p.1) p.2 i j) :=
    continuous_torusLift_slab (f := fun r y => curvature S (B r) y i j) (hF i j).continuousOn
  refine ⟨hFc, ?_⟩
  have hd (j : Fin 2) : Continuous (fun p : Icc a b × Torus2 =>
      covD S.bracket (B p.1) j (F p.1) p.2) := by
    apply continuous_torusLift_slab (f := fun r => covD S.bracket (B r) j (F r))
    have hp := contDiffOn_torusPartial_lift (f := F) hab (m := 0)
      (by simpa only [zero_add] using hF 0 1) j
    have hb := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp_continuousOn
      hB.continuousOn
    exact hp.continuousOn.add ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      hb).clm_apply (hF 0 1).continuousOn)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    (continuous_pi hd)

/-- The weighted initial-class bounds control the two losses in the terminal
derivative estimate uniformly over all positive source-to-terminal intervals. -/
theorem IsInitialClassFlow.exists_terminalGradient_loss_bounds
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) :
    let α := (1 + κ) / 2
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let H := T ^ (1 - α) / (1 - α)
    ∃ C D : ℝ≥0, ∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
      (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
        L * (C : ℝ) * H ∧
      0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t ∧
      weightedCurvatureGradient01L1 S S.bracket B s t ≤ L * (D : ℝ) * H := by
  intro α L H
  have hα : α < 1 := by dsimp only [α]; linarith
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hB : IsYMFlowOn S (Ioc 0 T) B := hI.1.2.1
  obtain ⟨C, _, hCurv⟩ := hI.exists_integral_curvatureSup_le hκ
  obtain ⟨d, hd⟩ := hI.2.2
  let D := d.toNNReal
  refine ⟨C, D, ?_⟩
  intro s t hs hst ht
  let β := (2 + κ) / 2
  let F (r : ℝ) (y : Torus2) := curvature S (B r) y 0 1
  let R (r : ℝ) (y : Torus2) := curvatureHeatPotential S S.bracket (B r) y
  let Df (r : ℝ) (y : Torus2) := covariantGradient S.bracket (B r) (F r) y
  let m (r : ℝ) := ⨆ y : Torus2, ‖F r y‖
  let g (r : ℝ) := ⨆ y : Torus2, ‖Df r y‖
  let k (r : ℝ) := ⨆ y : Torus2, ‖R r y‖
  have hS : ContDiffOn ℝ 2 (fieldLift B) (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ hr =>
      ⟨⟨hs.trans_le hr.1.1, hr.1.2.trans ht⟩, hr.2⟩)
  obtain ⟨hF, hDf⟩ := continuous_curvatureGradient_coefficients S hst hS
  have hR : Continuous (fun p : Icc s t × Torus2 => R p.1 p.2) :=
    ((curvatureHeatAction S.bracket).continuous.comp
      (continuous_pi fun i => continuous_pi (hF i))).const_smul (2 : ℝ)
  obtain ⟨hkc, _⟩ := continuousOn_iSup_norm_slab (f := R) hR
  obtain ⟨hgc, hg⟩ := continuousOn_iSup_norm_slab (f := Df) hDf
  obtain ⟨hmc, hm⟩ := continuousOn_iSup_norm_slab (f := F) (hF 0 1)
  have hPot (r : ℝ) (hr : r ∈ Icc s t) : k r ≤ L * m r := by
    apply ciSup_le
    intro z
    exact (norm_curvatureHeatPotential_bracket_le S (B r) z).trans
      (mul_le_mul_of_nonneg_left (hm r hr z) hL)
  have hJ : (∫ r in s..t, k r) ≤ L * (C : ℝ) * H := by
    calc
      _ ≤ ∫ r in s..t, L * m r := intervalIntegral.integral_mono_on hst.le
        (hkc.intervalIntegrable_of_Icc hst.le)
        ((hmc.const_mul L).intervalIntegrable_of_Icc hst.le) hPot
      _ = L * ∫ r in s..t, m r := intervalIntegral.integral_const_mul L m
      _ ≤ L * (C : ℝ) * H := by
        rw [mul_assoc L (C : ℝ) H]
        apply mul_le_mul_of_nonneg_left _ hL
        calc
          _ ≤ (C : ℝ) * t ^ (1 - α) / (1 - α) :=
            hCurv s t hs.le hst.le ht
          _ ≤ (C : ℝ) * H := by
            change (C : ℝ) * t ^ (1 - α) / (1 - α) ≤
              (C : ℝ) * (T ^ (1 - α) / (1 - α))
            rw [← mul_div_assoc (C : ℝ) (T ^ (1 - α)) (1 - α)]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hs.trans hst).le ht (by linarith)) C.coe_nonneg)
              (by linarith)
  have hgn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ g r :=
    (norm_nonneg (Df r 0)).trans (hg r hr 0)
  have hPow (r : ℝ) (hr : r ∈ Icc s t) : g r ≤ (D : ℝ) * r ^ (-β) := by
    have hr0 := hs.trans_le hr.1
    apply ciSup_le
    intro z
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hr0 _), mul_comm]
    have h := hd r ⟨hr0, hr.2.trans ht⟩ z
    rw [norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact h.trans (Real.le_coe_toNNReal _)
  let p (r : ℝ) := (L * (D : ℝ)) * r ^ (-α)
  let f (r : ℝ) := Real.sqrt (r - s) * (L * g r)
  have hp (a b : ℝ) : IntervalIntegrable p volume a b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).const_mul _
  have hf : IntervalIntegrable f volume s t :=
    (((Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).continuousOn).mul
      (hgc.const_mul L)).intervalIntegrable_of_Icc hst.le
  have hf0 (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ f r :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL (hgn r hr))
  have hfLe (r : ℝ) (hr : r ∈ Icc s t) : f r ≤ p r := by
    have he : Real.sqrt r * r ^ (-β) = r ^ (-α) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hs.trans_le hr.1)]
      congr 1
      dsimp only [α, β]
      ring
    calc
      _ ≤ Real.sqrt r * (L * g r) := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (sub_le_self _ hs.le)) (mul_nonneg hL (hgn r hr))
      _ ≤ Real.sqrt r * (L * ((D : ℝ) * r ^ (-β))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPow r hr) hL)
          (Real.sqrt_nonneg _)
      _ = p r := by
        change Real.sqrt r * (L * ((D : ℝ) * r ^ (-β))) = (L * (D : ℝ)) * r ^ (-α)
        rw [← he]
        ring
  refine ⟨hJ, intervalIntegral.integral_nonneg hst.le hf0, ?_⟩
  calc
    (∫ r in s..t, f r) ≤ ∫ r in s..t, p r :=
      intervalIntegral.integral_mono_on hst.le hf (hp s t) hfLe
    _ ≤ ∫ r in 0..T, p r :=
      intervalIntegral.integral_mono_interval hs.le hst.le ht
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
          mul_nonneg (mul_nonneg hL D.coe_nonneg) (Real.rpow_nonneg hr.1.le _)) (hp 0 T)
    _ = L * (D : ℝ) * H := by
      dsimp only [p, H]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]

private theorem norm_lagLocalizedCovariantHeatKernel_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  have hmul : rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) ≤ 1 := calc
    _ ≤ 1 * χ (N ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hr.2 hc.1
    _ ≤ 1 := by simpa only [one_mul] using hc.2
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

private theorem lintegral_sq_lagLocalized_le_of_heat_majorant
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {A : ℝ} (hA : 0 ≤ A) (ε : ℝ) {N : ℝ} (hN : 0 < N) (t : ℝ) (x : Torus2)
    (hK : ∀ s ∈ Ioc (0 : ℝ) t, s < t → ∀ y : Torus2,
      ‖K s y t x‖ ^ 2 ≤ A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2) :
    (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
      ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ₑ ^ 2) ≤
      ENNReal.ofReal (4096 * A * N ^ 2) := by
  let J := lagLocalizedCovariantHeatKernel K ρ χ ε N t x
  let V := Icc (t - 16 * (N ^ 2)⁻¹) t
  let M := A * (16 * N ^ 2) ^ 2
  have hN₂ : 0 < N ^ 2 := pow_pos hN _
  have hM : 0 ≤ M := mul_nonneg hA (sq_nonneg _)
  have hV : MeasurableSet V := measurableSet_Icc
  have hInner (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ V.indicator (fun _ => ENNReal.ofReal M) s := by
    by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
    · have hlag : 0 < t - s := by
        by_contra! h
        exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
          (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos hN₂.le h))
      have hlagU : t - s ≤ 16 * (N ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hN₂).2 (by simpa only [mul_comm] using hband.2)
      have hsV : s ∈ V := ⟨by linarith, hs.2⟩
      have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
        (div_le_iff₀ hlag).2 (by nlinarith only [hband.1])
      let k (y : Torus2) := torusHeatKernel (t - s) (x - y)
      have hk (y : Torus2) : 0 ≤ k y := (torusHeatKernel_pos hlag _).le
      have hkC : Continuous k :=
        (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
      have hkInt : Integrable k volume :=
        hkC.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [indicator_of_mem hsV]
      calc
        _ ≤ ∫⁻ y : Torus2, ENNReal.ofReal (M * k y) := by
          apply lintegral_mono
          intro y
          change ‖J s y‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (M * k y)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          calc
            ‖J s y‖ ^ 2 ≤ ‖K s y t x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
              (norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y) 2
            _ ≤ A * k y / (t - s) ^ 2 := hK s hs (sub_pos.1 hlag) y
            _ = (A * (1 / (t - s)) ^ 2) * k y := by
              rw [div_pow, one_pow]
              ring
            _ ≤ M * k y := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hInv 2) hA) (hk y)
        _ = ENNReal.ofReal M := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hkInt.const_mul M)
              (ae_of_all _ fun y => mul_nonneg hM (hk y)),
            integral_const_mul]
          have hMass : (∫ y : Torus2, k y) = 1 := by
            let τ := (t - s).toNNReal
            have hτ : (τ : ℝ) = t - s := Real.coe_toNNReal _ hlag.le
            have h := flatHeatEvolution_apply_pos_kernel_sub (t := τ)
              (show (0 : ℝ) < τ by rw [hτ]; exact hlag) (ContinuousMap.const Torus2 (1 : ℝ)) x
            rw [flatHeatEvolution_const] at h
            simpa only [ContinuousMap.const_apply, smul_eq_mul, mul_one, hτ, k] using h.symm
          rw [hMass, mul_one]
    · have hz : ∀ y, J s y = 0 := fun y =>
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband
      simp only [hz, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le]
  change (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖J s y‖ₑ ^ 2) ≤ _
  calc
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) t, V.indicator (fun _ => ENNReal.ofReal M) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))]
        with s hs
      exact hInner s hs
    _ ≤ ∫⁻ s, V.indicator (fun _ => ENNReal.ofReal M) s :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (4096 * A * N ^ 2) := by
      rw [lintegral_indicator_const hV]
      have hv : volume V = ENNReal.ofReal (16 * (N ^ 2)⁻¹) := by
        change volume (Icc (t - 16 * (N ^ 2)⁻¹) t) = _
        rw [Real.volume_Icc, _root_.sub_sub_cancel]
      rw [hv, ← ENNReal.ofReal_mul hM]
      congr 1
      dsimp only [M]
      field_simp [hN.ne']
      ring

/-- The actual derivative rows of the localized curvature kernel have
squared time-space size of order `N²`, uniformly in the temporal regulator. -/
theorem IsInitialClassFlow.exists_lintegral_sq_lagLocalizedCurvatureGradient_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let α := (1 + κ) / 2
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let H := T ^ (1 - α) / (1 - α)
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C D : ℝ≥0,
      (∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
        (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
          L * (C : ℝ) * H ∧
        0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t ∧
        weightedCurvatureGradient01L1 S S.bracket B s t ≤ L * (D : ℝ) * H) ∧
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ t ∈ Icc (0 : ℝ) T, ∀ (j : Fin 2) (x : Torus2),
        (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2,
          ‖lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
            ρ χ ε N t x s y‖ₑ ^ 2) ≤
          ENNReal.ofReal (C₀ * Real.exp (4 * (L * (C : ℝ) * H)) *
            (1 + (L * (D : ℝ) * H) ^ 2) * N ^ 2) := by
  intro α L H
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, D, hLoss⟩ := hI.exists_terminalGradient_loss_bounds hκ
  refine ⟨4096 * C₀, by positivity, C, D, hLoss, ?_⟩
  intro ρ χ hρ hχ hSupp ε N hN t ht j x
  let A := Real.exp (4 * (L * (C : ℝ) * H)) * C₀ * (1 + (L * (D : ℝ) * H) ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) (hst : s < t) (y : Torus2) :
      ‖curvatureTerminalGradientKernel S B q j s y t x‖ ^ 2 ≤
        A * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2 := by
    have hLag : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    obtain ⟨hJ, hM0, hM⟩ := hLoss hs.1 hst ht.2
    have hExp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 4))
    have hM₂ := pow_le_pow_left₀ hM0 hM 2
    have hHeat := (torusHeatKernel_pos (sub_pos.2 hst) (x - y)).le
    calc
      _ ≤ _ := hGrad S hI.1.2.1 hq hs.1 hst ht.2 hLag j y x
      _ ≤ Real.exp (4 * (L * (C : ℝ) * H)) *
          (C₀ * (1 + (L * (D : ℝ) * H) ^ 2) * torusHeatKernel (t - s) (x - y) /
            (t - s) ^ 2) := by gcongr
      _ = _ := by dsimp only [A]; ring
  refine (lintegral_sq_lagLocalized_le_of_heat_majorant _ hρ hχ hSupp hA ε hN t x hK).trans_eq ?_
  congr 1
  dsimp only [A]
  ring

private abbrev KernelCover := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)

private def positiveKernelSlab (T : ℝ) : Set KernelCover :=
  {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}

private theorem uniqueDiffOn_positiveKernelSlab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (positiveKernelSlab T) := by
  let X := Fin 2 → ℝ
  let a : KernelCover →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (X × ℝ × X)
  let b : KernelCover →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ X).comp
    ((LinearMap.snd ℝ X (ℝ × X)).comp (LinearMap.snd ℝ ℝ (X × ℝ × X)))
  have hConv : Convex ℝ (positiveKernelSlab T) := by
    rw [show positiveKernelSlab T = ({p | 0 < a p} ∩ {p | 0 < (b - a) p}) ∩
        {p | b p ≤ T} by
      ext p
      change (0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T) ↔
        (0 < p.1 ∧ 0 < p.2.2.1 - p.1) ∧ p.2.2.1 ≤ T
      simp only [sub_pos, and_assoc]]
    have h := (convex_halfSpace_gt a.isLinear (0 : ℝ)).inter
      (convex_halfSpace_gt (b - a).isLinear (0 : ℝ))
    exact h.inter (convex_halfSpace_le b.isLinear T)
  let O : Set KernelCover := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < T}
  have hb : Continuous (fun p : KernelCover => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hOpen : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hb).inter (isOpen_lt hb continuous_const))
  have hSub : O ⊆ positiveKernelSlab T := fun _ p => ⟨p.1, p.2.1, p.2.2.le⟩
  let p : KernelCover := (T / 3, 0, 2 * T / 3, 0)
  have hp : p ∈ O := ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith,
    by dsimp only [p]; linarith⟩
  exact uniqueDiffOn_convex hConv ⟨p, interior_maximal hSub hOpen hp⟩

private theorem contDiffOn_curvatureTerminalGradientKernel
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover => curvatureTerminalGradientKernel S B q j
      p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (positiveKernelSlab T) := by
  let X := Fin 2 → ℝ
  let Y := OneFormVal 𝔤
  let D := positiveKernelSlab T
  let Q (p : KernelCover) := q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let w : KernelCover := (0, 0, 0, Pi.single j 1)
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q D := hq.1
  have hFd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ Q D) D :=
    hQ.fderivWithin (uniqueDiffOn_positiveKernelSlab hT) (by simp)
  have hPartial : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      torusPartial j (q p.1 (torusProj p.2.1) p.2.2.1) (torusProj p.2.2.2)) D := by
    refine ((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) w).contDiff.comp_contDiffOn hFd).congr ?_
    rintro ⟨s, η, t, ξ⟩ hp
    let p : KernelCover := (s, η, t, ξ)
    let g (v : X) : KernelCover := (s, η, t, v)
    let L : X →L[ℝ] KernelCover := (0 : X →L[ℝ] ℝ).prod
      ((0 : X →L[ℝ] X).prod ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)))
    have hg : HasFDerivAt g L ξ := (hasFDerivAt_const s ξ).prodMk
      ((hasFDerivAt_const η ξ).prodMk ((hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ)))
    have hD : HasFDerivWithinAt Q (fderivWithin ℝ Q D p) D p :=
      (hQ.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hSlice := hD.comp_hasFDerivAt ξ hg
      (Eventually.of_forall (fun v => show g v ∈ D from hp))
    change HasFDerivAt (q s (torusProj η) t ∘ torusProj) _ ξ at hSlice
    change torusPartial j (q s (torusProj η) t) (torusProj ξ) = fderivWithin ℝ Q D p w
    rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
    rfl
  have htx : ContDiff ℝ (⊤ : ℕ∞) (fun p : KernelCover => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      B p.2.2.1 (torusProj p.2.2.2)) D :=
    hB.1.comp htx.contDiffOn (fun p hp =>
      ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, mem_univ _⟩)
  have hBj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      B p.2.2.1 (torusProj p.2.2.2) j) D :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB'
  let diag : 𝔤 →L[ℝ] (Fin 2 → Fin 2 → 𝔤) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun l => if l = i then ContinuousLinearMap.id ℝ 𝔤 else 0
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      oneFormKernelConnection S.bracket (B p.2.2.1) j (torusProj p.2.2.2)) D := by
    refine (((curvatureHeatAction S.bracket).comp diag).contDiff.comp_contDiffOn hBj).congr ?_
    intro p _
    rw [oneFormKernelConnection, Function.comp_apply, ContinuousLinearMap.comp_apply]
    apply congrArg (curvatureHeatAction S.bracket)
    funext i l
    change (if l = i then B p.2.2.1 (torusProj p.2.2.2) j else 0) =
      (if l = i then ContinuousLinearMap.id ℝ 𝔤 else 0) (B p.2.2.1 (torusProj p.2.2.2) j)
    split_ifs <;> rfl
  exact hPartial.add (hA.clm_comp hQ)

section RealizedRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
private theorem kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel
    {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (positiveKernelSlab T))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let δ := (N ^ 2)⁻¹ / 32
  let A : Set (ℝ × X) := Ioo 0 (t : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((t : ℝ) - δ) ×ˢ univ
  let J (z : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t
    (torusProj ξ) z.1 (torusProj z.2)
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  have hS : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (t : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩
  have htρ : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => (t : ℝ) - z.1) :=
    contDiff_const.sub contDiff_fst
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      rhoEps ρ ε ((t : ℝ) - z.1) * χ (N ^ 2 * ((t : ℝ) - z.1))) :=
    (htρ.comp hlag).mul (hχ.comp (contDiff_const.mul hlag))
  let g (z : ℝ × X) : ℝ × X × ℝ × X := (z.1, z.2, t, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hraw := hK.comp (s := A) hg.contDiffOn
    (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := hcoeff.contDiffOn.smul hraw
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × X => (0 : Y →L[ℝ] Y)) B :=
      contDiffOn_const
    refine hc.congr ?_
    intro z hz
    have hδ' : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : (t : ℝ) - z.1 < δ := by
      have hl : (t : ℝ) - δ < z.1 := hz.1
      linarith
    have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 := by
      calc
        _ < N ^ 2 * δ := mul_lt_mul_of_pos_left hs hn
        _ < _ := by rw [hδ']; norm_num
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t (torusProj ξ)
      z.1 (torusProj z.2) fun h => (not_le_of_gt hsmall) h.1
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hS⟩

private theorem continuous_terminal_lagLocalizedKernelRow
    {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (positiveKernelSlab T))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) (j : Fin (Module.finrank ℝ Y))
    (z : ℝ × Torus2) :
    Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn
      (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z) := by
  let X := Icc (0 : ℝ) T
  let f (t : X) :=
    cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j 0 t z
  by_cases hz : 0 < z.1
  · obtain ⟨ξ, hξ⟩ := torusProj_surjective x
    obtain ⟨η, hη⟩ := torusProj_surjective z.2
    let δ := (N ^ 2)⁻¹ / 32
    have hn : 0 < N ^ 2 := pow_pos hN _
    have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
    let A : Set X := Subtype.val ⁻¹' Ioi z.1
    let B : Set X := Subtype.val ⁻¹' Iio (z.1 + δ)
    have hA : IsOpen A := isOpen_Ioi.preimage continuous_subtype_val
    have hB : IsOpen B := isOpen_Iio.preimage continuous_subtype_val
    have hU : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro t
      by_cases h : z.1 < (t : ℝ)
      · exact Or.inl h
      · exact Or.inr ((le_of_not_gt h).trans_lt (lt_add_of_pos_right _ hδ))
    let g (t : X) : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) := (z.1, η, t, ξ)
    have hg : Continuous g := continuous_const.prodMk
      (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const))
    have hBase : ContinuousOn (fun t : X => K z.1 z.2 t x) A := by
      rw [← hξ, ← hη]
      exact hK.continuousOn.comp hg.continuousOn fun t ht => ⟨hz, ht, t.2.2⟩
    have hLag : Continuous (fun t : X => (t : ℝ) - z.1) :=
      continuous_subtype_val.sub continuous_const
    have hRho : Continuous (rhoEps ρ ε) :=
      hρ.1.continuous.comp (continuous_const.mul continuous_id)
    have hCoeff : Continuous (fun t : X => rhoEps ρ ε ((t : ℝ) - z.1) *
        χ (N ^ 2 * ((t : ℝ) - z.1))) :=
      (hRho.comp hLag).mul (hχ.continuous.comp (continuous_const.mul hLag))
    have hOp : ContinuousOn
        (fun t : X => lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2) A :=
      hCoeff.continuousOn.smul hBase
    have hAdj := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Y) (F := Y)).continuous
      |>.comp_continuousOn hOp
    have h₁ : ContinuousOn f A := by
      refine (hAdj.clm_apply (continuousOn_const (c := stdOrthonormalBasis ℝ Y j))).congr ?_
      intro t ht
      have hm : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) := ⟨hz, ht.le⟩
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = _
      rw [indicator_of_mem hm, cylindricalKernelRow_eq_adjoint]
      rfl
    have h₂ : ContinuousOn f B := by
      refine (continuousOn_const (c := (0 : Y))).congr ?_
      intro t ht
      have hd : N ^ 2 * δ = 1 / 32 := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
      have hs : (t : ℝ) - z.1 < δ := by have hh : (t : ℝ) < z.1 + δ := ht; linarith
      have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 :=
        (mul_lt_mul_of_pos_left hs hn).trans (by rw [hd]; norm_num)
      have hzero := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x
        z.1 z.2 (fun h => (not_le_of_gt hsmall) h.1)
      change (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
        (cylindricalKernelRow (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) j) z = 0
      by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
      · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint, hzero]
        simp
      · exact indicator_of_notMem h _
    exact continuousOn_univ.mp (hU ▸ h₁.union_of_isOpen h₂ hA hB)
  · have h : f = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) from
        fun h => hz h.1) _
    change Continuous f
    rw [h]
    exact continuous_const

private theorem continuous_lagLocalized_closedRows
    {T : ℝ} {K : Icc (0 : ℝ) T → ℝ → Torus2 → Y →L[ℝ] Y}
    {j : Fin (Module.finrank ℝ Y)}
    (F : Icc (0 : ℝ) T → cylindricalIntervalClosure Y)
    (hF : ∀ t, (F t : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (K t) j 0 t)
    (C : ℝ≥0)
    (hC : ∀ (t : Icc (0 : ℝ) T) s, s ∈ Ioc (0 : ℝ) (t : ℝ) →
      ∀ y, ‖K t s y‖ ≤ (C : ℝ))
    (hCont : ∀ z : ℝ × Torus2,
      Continuous (fun t : Icc (0 : ℝ) T => cylindricalKernelRowOn (K t) j 0 t z)) :
    Continuous F := by
  let μ : Measure (ℝ × Torus2) := volume
  let f (t : Icc (0 : ℝ) T) : Lp Y 2 μ := F t
  let R (t : Icc (0 : ℝ) T) := cylindricalKernelRowOn (K t) j 0 t
  let A : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) T
  have hA : MeasurableSet A := measurableSet_Ioc.preimage measurable_fst
  let D := A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2))
  have hz (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) (hn : z ∉ A) : R t z = 0 := by
    have hn' : z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ) :=
      fun hm => hn ⟨hm.1, hm.2.trans t.2.2⟩
    exact indicator_of_notMem hn' _
  have hM (t : Icc (0 : ℝ) T) (z : ℝ × Torus2) : ‖R t z‖ ≤ (C : ℝ) := by
    change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
      (cylindricalKernelRow (K t) j) z‖ ≤ _
    by_cases h : z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)
    · rw [indicator_of_mem h, cylindricalKernelRow_eq_adjoint]
      calc
        _ ≤ ‖(K t z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
          (K t z.1 z.2).adjoint.le_opNorm _
        _ = ‖K t z.1 z.2‖ := by rw [ContinuousLinearMap.adjoint.norm_map,
          (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
        _ ≤ _ := hC t z.1 h z.2
    · rw [indicator_of_notMem h, norm_zero]
      exact C.coe_nonneg
  have hFin : (∫⁻ z, D z ∂μ) ≠ ⊤ := by
    have hμ : μ A ≠ ⊤ := by
      have he : A = Ioc (0 : ℝ) T ×ˢ (univ : Set Torus2) := by
        ext z
        simp [A]
      change (volume : Measure (ℝ × Torus2)) A ≠ ⊤
      rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    change (∫⁻ z, A.indicator (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z ∂μ) ≠ ⊤
    rw [lintegral_indicator_const hA]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  apply continuous_induced_rng.2
  change Continuous f
  apply continuous_iff_continuousAt.2
  intro t
  change Tendsto f (𝓝 t) (𝓝 (f t))
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm' f (f t)]
  have hMeas (u : Icc (0 : ℝ) T) : AEStronglyMeasurable (R u - R t) μ :=
    ((Lp.aestronglyMeasurable (f u)).congr (hF u)).sub
      ((Lp.aestronglyMeasurable (f t)).congr (hF t))
  let g (u : Icc (0 : ℝ) T) (z : ℝ × Torus2) := ‖R u z - R t z‖ₑ ^ (2 : ℕ)
  have hlim : Tendsto (fun u => ∫⁻ z, g u z ∂μ) (𝓝 t) (𝓝 0) := by
    rw [← lintegral_zero (α := ℝ × Torus2) (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence' D ?_ ?_ hFin ?_
    · exact Eventually.of_forall fun u =>
        (show AEMeasurable (fun z => ‖(R u - R t) z‖ₑ) μ from (hMeas u).enorm).pow_const _
    · refine Eventually.of_forall fun u => ae_of_all _ fun z => ?_
      by_cases h : z ∈ A
      · change ‖R u z - R t z‖ₑ ^ (2 : ℕ) ≤ A.indicator
          (fun _ => ENNReal.ofReal ((2 * (C : ℝ)) ^ 2)) z
        rw [indicator_of_mem h, ENNReal.ofReal_pow (by positivity)]
        refine pow_le_pow_left' (b := ENNReal.ofReal (2 * (C : ℝ))) ?_ 2
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        exact (norm_sub_le _ _).trans (by linarith [hM u z, hM t z])
      · simp only [g, hz u z h, hz t z h, sub_zero, enorm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), zero_le]
    · refine ae_of_all _ fun z => ?_
      have hp (s : ℝ≥0∞) : s ^ (2 : ℝ) = s ^ (2 : ℕ) := by
        exact_mod_cast ENNReal.rpow_natCast s 2
      have hc : Continuous (fun u : Icc (0 : ℝ) T => ‖R u z - R t z‖ₑ ^ (2 : ℝ)) :=
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp
          ((hCont z).sub (continuous_const (y := R t z))).enorm
      simpa only [g, sub_self, enorm_zero, hp,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using hc.tendsto t
  have hnorm (u : Icc (0 : ℝ) T) :
      eLpNorm (⇑(f u) - ⇑(f t)) 2 μ = (∫⁻ z, g u z ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae ((hF u).sub (hF t)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (hMeas u),
      ENNReal.toReal_ofNat]
    simp only [g, Pi.sub_apply]
    congr 1
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R u z - R t z‖ₑ 2
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hlim)

private theorem norm_sq_closedKernelRow_le
    {K : ℝ → Torus2 → Y →L[ℝ] Y} {j : Fin (Module.finrank ℝ Y)} {t U : ℝ}
    (hU : 0 ≤ U) {F : cylindricalIntervalClosure Y}
    (hF : (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn K j 0 t)
    (hvar : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y : Torus2, ‖K s y‖ₑ ^ 2) ≤
      ENNReal.ofReal U) :
    ‖F‖ ^ 2 ≤ U := by
  let μ : Measure (ℝ × Torus2) := volume
  let f : Lp Y 2 μ := F
  let R := cylindricalKernelRowOn K j 0 t
  have hR : AEStronglyMeasurable R μ := (Lp.aestronglyMeasurable f).congr hF
  have hF₂ : ‖f‖ₑ ^ (2 : ℕ) = ∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hF,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hR,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
    exact lintegral_congr fun z => by exact_mod_cast ENNReal.rpow_natCast ‖R z‖ₑ 2
  have hm : μ = (volume : Measure ℝ).prod (volume : Measure Torus2) :=
    Measure.volume_eq_prod _ _
  have hProd : AEMeasurable (fun z => ‖R z‖ₑ ^ (2 : ℕ))
      ((volume : Measure ℝ).prod (volume : Measure Torus2)) := by
    rw [← hm]
    exact (hR.enorm : AEMeasurable (fun z => ‖R z‖ₑ) μ).pow_const _
  have hpt (s : ℝ) :
      (∫⁻ y : Torus2, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Ioc (0 : ℝ) t).indicator (fun s => ∫⁻ y : Torus2, ‖K s y‖ₑ ^ (2 : ℕ)) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem hs]
      apply lintegral_mono
      intro y
      change ‖(Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator
        (cylindricalKernelRow K j) (s, y)‖ₑ ^ 2 ≤ _
      rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs)]
      have hn : ‖cylindricalKernelRow K j (s, y)‖ ≤ ‖K s y‖ := by
        rw [cylindricalKernelRow_eq_adjoint]
        calc
          _ ≤ ‖(K s y).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
            (K s y).adjoint.le_opNorm _
          _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map,
            (stdOrthonormalBasis ℝ Y).norm_eq_one j, mul_one]
      exact pow_le_pow_left' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hn) 2
    · rw [indicator_of_notMem hs]
      have hzero (y : Torus2) : R (s, y) = 0 :=
        indicator_of_notMem (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) t from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, le_refl]
  have hbound : ‖f‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal U := by
    rw [hF₂, hm, lintegral_prod _ hProd]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator measurableSet_Ioc]
    exact hvar
  apply (ENNReal.ofReal_le_ofReal_iff hU).1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact hbound

end RealizedRows

private theorem exists_norm_lagLocalizedCurvatureGradient_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
        ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  obtain ⟨C₀, hC₀, hGrad⟩ := exists_norm_sq_curvatureTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C, D, hLoss⟩ := hI.exists_terminalGradient_loss_bounds hκ
  obtain ⟨C₁, hC₁, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let α := (1 + κ) / 2
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let H := T ^ (1 - α) / (1 - α)
  let A := Real.exp (4 * (L * (C : ℝ) * H)) * C₀ * (1 + (L * (D : ℝ) * H) ^ 2)
  let K := curvatureTerminalGradientKernel S B q j
  let M₂ := (A * C₁) * (16 * N ^ 2) ^ 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨⟨Real.sqrt M₂, Real.sqrt_nonneg _⟩, fun t ht s hs x y => ?_⟩
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hLag : 0 < t - s := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h))
    have hslt := sub_pos.1 hLag
    have hOne : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
      (div_le_iff₀ hLag).2 (by nlinarith only [hband.1])
    obtain ⟨hJ, hM₀, hM⟩ := hLoss hs.1 hslt ht.2
    have hExp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 4))
    have hM₂ := pow_le_pow_left₀ hM₀ hM 2
    have hHeat0 := (torusHeatKernel_pos hLag (x - y)).le
    have hHeat : torusHeatKernel (t - s) (x - y) ≤ C₁ / (t - s) := by
      refine (hFlat hLag hOne (x - y)).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC₁.le
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (sq_nonneg _)) (by positivity)))) hLag.le
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ ‖K s y t x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y) 2
      _ ≤ _ := hGrad S hI.1.2.1 hq hs.1 hslt ht.2 hOne j y x
      _ ≤ Real.exp (4 * (L * (C : ℝ) * H)) *
          (C₀ * (1 + (L * (D : ℝ) * H) ^ 2) * (C₁ / (t - s)) / (t - s) ^ 2) := by gcongr
      _ = (A * C₁) * (1 / (t - s)) ^ 3 := by
        dsimp only [A]
        rw [div_pow, one_pow]
        field_simp [ne_of_gt hLag]
      _ ≤ M₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hInv 3) (mul_nonneg hA hC₁.le)
  · have h := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband
    change ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ Real.sqrt M₂
    rw [h, norm_zero]
    exact Real.sqrt_nonneg _

private theorem exists_lagLocalizedCurvatureGradient_closedRows
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) (x : Torus2) :
    let J t := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
      ρ χ ε N t x
    ∃ F : ℝ → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
        cylindricalIntervalClosure (OneFormVal 𝔤),
      (∀ i, ContinuousOn (fun t => F t i) (Icc (0 : ℝ) T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i,
        (F t i : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (J t) i 0 t) ∧
      ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (w ω) (J t) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral (F t) ω)) := by
  intro J
  let Y := OneFormVal 𝔤
  let D := Icc (0 : ℝ) T
  let I := Fin (Module.finrank ℝ Y)
  have hK := contDiffOn_curvatureTerminalGradientKernel S hI.1.1 hI.1.2.1 hq j
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedCurvatureGradient_le hI hκ hT hq j hρ hχ hSupp ε N
  have hRow (t : D) : ∃ F : I → cylindricalIntervalClosure Y,
      (∀ i, (F i : Lp Y 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (J t) i 0 t) ∧
      (0 < (t : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral (w ω) (J t) r t)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.cylindricalVectorIntegral F ω))) := by
    by_cases ht : 0 < (t : ℝ)
    · let u : ℝ≥0 := ⟨t, t.2.1⟩
      have hu : 0 < u := NNReal.coe_pos.1 ht
      have hSmooth : KernelSmoothOnPositiveTails (J t) u :=
        kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel hK hρ hχsmooth
          hSupp ε hN (t := u) t.2.2 x
      have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (u : ℝ)) (y : Torus2) :
          ‖J t s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
        simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t t.2 s hs x y
      let hLp (i : I) := memLp_cylindricalKernelInitialRow_of_power hu hSmooth i
        (γ := 0) le_rfl (by norm_num) M hEnv
      let F (i : I) := cylindricalKernelInitialInput hu hSmooth (hLp i)
      refine ⟨F, fun i => (hLp i).coeFn_toLp, fun _ => ?_⟩
      obtain ⟨_, _, _, _, _, hLim⟩ :=
        hW.exists_continuous_lowerCutoff_noisePathIntegral_of_power hu hSmooth
          (γ := 0) le_rfl (by norm_num) M hEnv
      exact hLim.mono (fun _ hω => hω.2)
    · have ht' : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
      refine ⟨fun _ => 0, fun i => ?_, fun h => (ht h).elim⟩
      rw [show cylindricalKernelRowOn (J t) i 0 t = 0 by
        simp only [ht', cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty,
          Pi.zero_def]]
      exact Lp.coeFn_zero (E := Y) (p := 2) (μ := (volume : Measure (ℝ × Torus2)))
  choose F hF hPath using hRow
  have hCont (i : I) : Continuous (fun t => F t i) :=
    continuous_lagLocalized_closedRows (K := fun t => J t) (fun t => F t i)
      (fun t => hF t i) M (fun t s hs y => hM t t.2 s hs x y)
      (continuous_terminal_lagLocalizedKernelRow hK hρ hχsmooth hSupp ε hN x i)
  let F' (t : ℝ) (i : I) := if ht : t ∈ D then F ⟨t, ht⟩ i else 0
  refine ⟨F', fun i => ?_, fun t ht i => ?_, fun t ht => ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.2
    convert hCont i using 1
    funext t
    change F' t i = F t i
    exact dite_eq_left (show (t : ℝ) ∈ D from t.2)
  · have he : F' t i = F ⟨t, ht⟩ i := dite_eq_left (show t ∈ D from ht)
    rw [he]
    exact hF ⟨t, ht⟩ i
  · have ht' : t ∈ D := ⟨ht.1.le, ht.2⟩
    have hEq : F' t = F ⟨t, ht'⟩ := funext fun i => dite_eq_left ht'
    rw [hEq]
    exact hPath ⟨t, ht'⟩ ht.1

/-- Fixed-time and fixed-interval second moments of the actual localized
terminal derivative kernel. The version is driven by the same cylindrical
Wiener process and agrees with the frozen lower-cutoff limit at each
fixed positive terminal time. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedCurvatureGradient_moment_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) :
    let α := (1 + κ) / 2
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let H := T ^ (1 - α) / (1 - α)
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C D : ℝ≥0,
      (∀ {s t : ℝ}, 0 < s → s < t → t ≤ T →
        (∫ r in s..t, ⨆ z : Torus2, ‖curvatureHeatPotential S S.bracket (B r) z‖) ≤
          L * (C : ℝ) * H ∧
        0 ≤ weightedCurvatureGradient01L1 S S.bracket B s t ∧
        weightedCurvatureGradient01L1 S S.bracket B s t ≤ L * (D : ℝ) * H) ∧
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
        ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N : ℝ}, 0 < N → ∀ (j : Fin 2) (x : Torus2),
        let J t := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N t x
        let M := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
          (C₀ * Real.exp (4 * (L * (C : ℝ) * H)) * (1 + (L * (D : ℝ) * H) ^ 2) * N ^ 2)
        ∃ X : ℝ × Ω → OneFormVal 𝔤, Measurable X ∧
          (∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
            Tendsto (fun r => noisePathIntegral (w ω) (J t) r t)
              (𝓝[>] (0 : ℝ)) (𝓝 (X (t, ω)))) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            MemLp (fun ω => X (t, ω)) 2 P ∧ (∫ ω, ‖X (t, ω)‖ ^ 2 ∂P) ≤ M) ∧
          ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => X (t, ω)) volume a b) ∧
            MemLp (fun ω => ∫ t in a..b, X (t, ω)) 2 P ∧
            (∫ ω, ‖∫ t in a..b, X (t, ω)‖ ^ 2 ∂P) ≤
              (b - a) * min (b - a) (32 * (N ^ 2)⁻¹) * M := by
  intro α L H
  obtain ⟨C₀, hC₀, C, D, hLoss, hVar⟩ :=
    hI.exists_lintegral_sq_lagLocalizedCurvatureGradient_le hκ hT hq
  refine ⟨C₀, hC₀, C, D, hLoss, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε N hN j x J M
  let Y := OneFormVal 𝔤
  let I := Fin (Module.finrank ℝ Y)
  let R := 16 * (N ^ 2)⁻¹
  let U := C₀ * Real.exp (4 * (L * (C : ℝ) * H)) * (1 + (L * (D : ℝ) * H) ^ 2) * N ^ 2
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let : CompleteSpace (cylindricalIntervalClosure Y) :=
    (cylindricalIntervalSteps Y).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨F, hCont, hRows, hPath⟩ := exists_lagLocalizedCurvatureGradient_closedRows hW hI
    hκ hT hq j hρ hχsmooth hχ hSupp ε hN x
  obtain ⟨X, hX, hFixed, hTime⟩ :=
    hW.exists_measurable_cylindricalVectorIntegral_timeIntegral hI.1.1.le F hCont
  have hSq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : I) : ‖F t i‖ ^ 2 ≤ U :=
    norm_sq_closedKernelRow_le hU (hRows t ht i) (hVar hρ hχ hSupp ε hN t ht j x)
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · intro t ht
    filter_upwards [hPath t ht, hFixed t ⟨ht.1.le, ht.2⟩] with ω hw hω
    rw [hω]
    exact hw
  · intro t ht
    refine ⟨MemLp.ae_eq (hFixed t ht).symm (hW.memLp_cylindricalVectorIntegral (F t)), ?_⟩
    calc
      _ = ∫ ω, ‖hW.cylindricalVectorIntegral (F t) ω‖ ^ 2 ∂P :=
        integral_congr_ae ((hFixed t ht).fun_comp (fun v : Y => ‖v‖ ^ 2))
      _ = ∑ i, ‖F t i‖ ^ 2 := hW.integral_sq_norm_cylindricalVectorIntegral (F t)
      _ ≤ ∑ _ : I, U := Finset.sum_le_sum (fun i _ => hSq t ht i)
      _ = M := by simp [I, nsmul_eq_mul, M, U, Y]
  · intro a b ha hab hb
    let K (i : I) := ∫ t in Ioc a b, F t i
    let E := (b - a) * min (b - a) (2 * R) * U
    have hSub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Icc (0 : ℝ) T :=
      ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hBound (i : I) : ‖K i‖ ^ 2 ≤ E := by
      have hInt : IntegrableOn (fun t => F t i) (Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
          (((hCont i).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
      refine norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hU hInt
        (fun t ht => hSq t (hSub t ht) i) ?_
      intro s hs t ht hGap
      exact inner_eq_zero_of_lagLocalizedCovariantHeatKernel_rows
        (curvatureTerminalGradientKernel S B q j) hSupp ρ ε hN x
        (hRows s (hSub s hs) i) (hRows t (hSub t ht) i) hGap
    have hAE := hTime ha hab hb
    have heq : (fun ω => ∫ t in a..b, X (t, ω)) =ᵐ[P] hW.cylindricalVectorIntegral K :=
      hAE.mono fun _ h => h.2
    refine ⟨hAE.mono (fun _ h => h.1),
      MemLp.ae_eq heq.symm (hW.memLp_cylindricalVectorIntegral K), ?_⟩
    calc
      _ = ∫ ω, ‖hW.cylindricalVectorIntegral K ω‖ ^ 2 ∂P :=
        integral_congr_ae (heq.fun_comp (fun v : Y => ‖v‖ ^ 2))
      _ = ∑ i, ‖K i‖ ^ 2 := hW.integral_sq_norm_cylindricalVectorIntegral K
      _ ≤ ∑ _ : I, E := Finset.sum_le_sum (fun i _ => hBound i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, I, E, M, Y,
          show 2 * R = 32 * (N ^ 2)⁻¹ by dsimp only [R]; ring]
        dsimp only [U]
        ring

end Curvature

end YangMillsGlobal
