/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeEvolutionKernel
public import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
public import YangMillsGlobal.Heat.RoughCoefficientBounds
public import YangMillsGlobal.Frozen.Analysis.NegHolderNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.YMFlow.RoughBackground
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.YMFlow.RoughBackgroundNormalizedForce
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedForce

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.FormalAdjoint
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeClassical
import YangMillsGlobal.Heat.PositiveTimeDifferentiated
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelTime
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelSmooth
import YangMillsGlobal.Heat.RoughPropagationUniqueness
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.YMFlow.RoughBackgroundClassical
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundForceGraph

/-! # Covariant variation of constants for the background remainder -/

public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Pointwise Topology

namespace YangMillsGlobal
section ForcedPairing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_innerFields (u v : C(Torus2, E)) :
    Integrable (fun x : Torus2 => inner ℝ (u x) (v x)) volume :=
  (u.continuous.inner v.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

private noncomputable def remainderPairingCLM :
    C(Torus2, E) →L[ℝ] C(Torus2, E) →L[ℝ] ℝ := by
  let L : C(Torus2, E) →ₗ[ℝ] C(Torus2, E) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ torusInnerPairing
      (by
        intro u v w
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_left]
        exact integral_add (integrable_innerFields u w) (integrable_innerFields v w))
      (by
        intro r u v
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_left,
          integral_const_mul, smul_eq_mul])
      (by
        intro u v w
        simp only [torusInnerPairing, ContinuousMap.add_apply, inner_add_right]
        exact integral_add (integrable_innerFields u v) (integrable_innerFields u w))
      (by
        intro r u v
        simp only [torusInnerPairing, ContinuousMap.smul_apply, real_inner_smul_right,
          integral_const_mul, smul_eq_mul])
  refine LinearMap.mkContinuous₂ L (volume.real (univ : Set Torus2)) (fun u v => ?_)
  have h (x : Torus2) : ‖inner ℝ (u x) (v x)‖ ≤ ‖u‖ * ‖v‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (u x) (v x)).trans
      (mul_le_mul (u.norm_coe_le_norm x) (v.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans_eq (by ring)

private theorem remainderPairingCLM_apply (u v : C(Torus2, E)) :
    remainderPairingCLM u v = torusInnerPairing u v := rfl

private theorem continuousOn_remainderPairing {I : Set ℝ} {u v : ℝ → C(Torus2, E)}
    (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    ContinuousOn (fun r => torusInnerPairing (u r) (v r)) I := by
  simpa only [Function.comp_def, remainderPairingCLM_apply] using
    ((remainderPairingCLM (E := E)).continuous.comp_continuousOn hu).clm_apply hv

private theorem hasDerivAt_apply_bilinear {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y →L[ℝ] ℝ) {u : ℝ → X} {v : ℝ → Y}
    {u' : X} {v' : Y} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => L (u r) (v r)) (L u' (v t) + L (u t) v') t := by
  have hL : HasFDerivAt L L (u t) := L.hasFDerivAt
  exact (hL.comp_hasDerivAt t hu).clm_apply hv

private theorem hasDerivAt_remainderPairing {u v : ℝ → C(Torus2, E)}
    {u' v' : C(Torus2, E)} {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun r => torusInnerPairing (u r) (v r))
      (torusInnerPairing u' (v t) + torusInnerPairing (u t) v') t := by
  simpa only [remainderPairingCLM_apply] using
    hasDerivAt_apply_bilinear (remainderPairingCLM (E := E)) hu hv

private theorem eq_zero_of_torusInnerPairing_self {u : C(Torus2, E)}
    (h : torusInnerPairing u u = 0) : u = 0 := by
  have hI := integrable_innerFields u u
  have h₀ := (integral_eq_zero_iff_of_nonneg
    (fun _ : Torus2 => real_inner_self_nonneg) hI).mp h
  have hC : Continuous (fun x : Torus2 => inner ℝ (u x) (u x)) :=
    u.continuous.inner u.continuous
  have hEq := (hC.ae_eq_iff_eq (volume : Measure Torus2) continuous_zero).mp h₀
  apply ContinuousMap.ext
  intro x
  exact inner_self_eq_zero.mp (congrFun hEq x)

variable [FiniteDimensional ℝ E]

private theorem torusInnerPairing_eq_of_parabolic_adjoint
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E) {r : ℝ}
    (hD : ∀ j, ContDiff ℝ 1 (D j r ∘ torusProj)) (hc : Continuous (c r))
    (u v P Q : C(Torus2, E))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj))
    (hP : ∀ x, P x = torusDivergenceHeatOperator D c r u x)
    (hQ : ∀ x, Q x = torusDivergenceHeatOperator (reversedAdjointDrift D)
      (reversedAdjointPotential D c) (-r) v x) :
    torusInnerPairing P v = torusInnerPairing u Q := by
  let C (x : Torus2) := c r x + ∑ j, torusPartial j (D j r) x
  have hC : Continuous C :=
    hc.add (continuous_finsetSum _ (fun j _ => continuous_torusPartial (hD j) j))
  unfold torusInnerPairing
  calc
    _ = ∫ x, inner ℝ ((∑ j, (torusPartial j (torusPartial j u) x +
          D j r x (torusPartial j u x))) + C x (u x)) (v x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hP, torusDivergenceHeatOperator, Finset.sum_add_distrib, add_assoc]
    _ = ∫ x, inner ℝ (u x) ((∑ j, (torusPartial j (torusPartial j v) x -
        (ContinuousLinearMap.adjoint (torusPartial j (D j r) x) (v x) +
          ContinuousLinearMap.adjoint (D j r x) (torusPartial j v x)))) +
          ContinuousLinearMap.adjoint (C x) (v x)) :=
      integral_inner_parabolicOperator_eq hD hC hu hv
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hQ, torusDivergenceHeatOperator, reversedAdjointPotential_add_divergence c hD]
      simp only [C, reversedAdjointDrift, neg_neg, neg_apply, map_add, map_sum, add_apply,
        sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      congr 1
      abel

/-- Pairing a forced classical path with the actual reflected adjoint
lifted evolution gives the variation-of-constants identity on a closed
slab. The adjoint initial condition is the terminal test field. -/
theorem integral_torusInnerPairing_forced_eq_sub {a b : ℝ} (hab : a < b)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u G : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hu₂ : ∀ r ∈ Ioo a b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo a b, ∃ P : C(Torus2, E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = torusDivergenceHeatOperator D c r (u r) x)
    (ψ : C(Torus2, E)) :
    let vr := liftedHeatPathCLM (neg_lt_neg hab) (reversedAdjointDrift D)
      (reversedAdjointPotential D c)
      (fun j => (contDiffOn_reversedAdjointDrift hD j).of_le (by norm_num))
      (contDiffOn_reversedAdjointPotential_one hab hD hc) ψ
    torusInnerPairing (u b) ψ -
      torusInnerPairing (u a) (liftedHeatAdjointEndpointCLM hab D c hD hc ψ) =
      ∫ r in a..b, torusInnerPairing (G r) (IccExtend (neg_le_neg hab.le) vr (-r)) := by
  let D' := reversedAdjointDrift D
  let c' := reversedAdjointPotential D c
  have hD₂ (j : Fin 2) := (hD j).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hD' (j : Fin 2) := contDiffOn_reversedAdjointDrift hD₂ j
  have hc' := contDiffOn_reversedAdjointPotential (k := 2) hab
    (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hD j) hc
  let v := liftedHeatPathCLM (neg_lt_neg hab) D' c'
    (fun j => (hD' j).of_le (by norm_num)) (hc'.of_le (by norm_num)) ψ
  have hv := isLiftedHeatSlabMild_liftedHeatPathCLM (neg_lt_neg hab) D' c'
    (fun j => (hD' j).of_le (by norm_num)) (hc'.of_le (by norm_num)) ψ
  let V (r : ℝ) := IccExtend (neg_le_neg hab.le) v (-r)
  let F (r : ℝ) := torusInnerPairing (u r) (V r)
  let H (r : ℝ) := torusInnerPairing (G r) (V r)
  have hV : Continuous V := v.continuous.Icc_extend'.comp continuous_neg
  have hF : ContinuousOn F (Icc a b) := continuousOn_remainderPairing hu hV.continuousOn
  have hH : ContinuousOn H (Icc a b) := continuousOn_remainderPairing hG hV.continuousOn
  have hDer (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F (H r) r := by
    obtain ⟨P, hP, hPval⟩ := hEq r hr
    have hr' : -r ∈ Ioo (-b) (-a) := ⟨neg_lt_neg hr.2, neg_lt_neg hr.1⟩
    obtain ⟨Q, hQ, hQval⟩ :=
      exists_hasDerivAt_heatSlabMild (neg_lt_neg hab) D' c' hD' hc' ψ v hv hr'
    have hVd : HasDerivAt V (-Q) r := by
      have h := hQ.scomp r ((hasDerivAt_id r).neg)
      simpa only [neg_one_smul, Function.comp_def, id_eq] using h
    have hVr : V r = v ⟨-r, hr'.1.le, hr'.2.le⟩ :=
      IccExtend_of_mem (neg_le_neg hab.le) v ⟨hr'.1.le, hr'.2.le⟩
    have hv₂ : ContDiff ℝ 2 (V r ∘ torusProj) := by
      rw [hVr]
      exact contDiff_two_of_heatSlabMild (neg_lt_neg hab) D' c' hD' hc' ψ v hv
        ⟨-r, hr'.1, hr'.2.le⟩
    have hQval' (x : Torus2) :
        Q x = torusDivergenceHeatOperator D' c' (-r) (V r) x := by
      rw [hVr]
      exact hQval x
    have hSpatial := torusInnerPairing_eq_of_parabolic_adjoint D c
      (fun j => (contDiff_torusLift_slice (hD j) ⟨hr.1.le, hr.2.le⟩).of_le (by simp))
      (continuous_of_continuous_comp_torusProj
        (contDiff_torusLift_slice hc ⟨hr.1.le, hr.2.le⟩).continuous)
      (u r) (V r) P Q (hu₂ r hr) hv₂ hPval hQval'
    apply (hasDerivAt_remainderPairing hP hVd).congr_deriv
    simp only [H, ← remainderPairingCLM_apply, map_add, add_apply, map_neg] at hSpatial ⊢
    rw [hSpatial]
    abel
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF hDer
    (hH.intervalIntegrable_of_Icc hab.le)
  have hb : V b = ψ := by
    change IccExtend (neg_le_neg hab.le) v (-b) = ψ
    rw [IccExtend_of_mem (neg_le_neg hab.le) v ⟨le_rfl, neg_le_neg hab.le⟩]
    exact hv.initial
  have ha : V a = liftedHeatAdjointEndpointCLM hab D c hD hc ψ := by
    change IccExtend (neg_le_neg hab.le) v (-a) = _
    rw [IccExtend_of_mem (neg_le_neg hab.le) v ⟨neg_le_neg hab.le, le_rfl⟩]
    rfl
  simpa only [F, hb, ha, H] using hFTC.symm

/-- Pairing the forced evolution with a terminal field also represents
the work term by the forward endpoint evolution from each source time. -/
theorem integral_torusInnerPairing_forced_forward_eq_sub {a b : ℝ} (hab : a < b)
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (u G : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hu₂ : ∀ r ∈ Ioo a b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo a b, ∃ P : C(Torus2, E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = torusDivergenceHeatOperator D c r (u r) x)
    (ψ : C(Torus2, E)) :
    torusInnerPairing (u b) ψ -
      torusInnerPairing (liftedHeatEndpointCLM hab D c
        (fun j => (hD j).of_le (by norm_num)) (hc.of_le (by norm_num)) (u a)) ψ =
      ∫ r in a..b, if hr : r ∈ Ioo a b then
        torusInnerPairing (liftedHeatEndpointCLM hr.2 D c
          (fun j => ((hD j).mono
            (Set.prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl)).of_le (by norm_num))
          ((hc.mono (Set.prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl)).of_le
            (by norm_num)) (G r)) ψ
        else 0 := by
  rw [torusInnerPairing_liftedHeatEndpointCLM hab D c hD hc]
  rw [integral_torusInnerPairing_forced_eq_sub hab D c hD hc u G hu hG hu₂ hEq ψ]
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro r hr
  dsimp only
  rw [dite_eq_left hr]
  let hSub : Icc r b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl
  let hDr (j : Fin 2) := (hD j).mono hSub
  let hcr := hc.mono hSub
  rw [torusInnerPairing_liftedHeatEndpointCLM hr.2 D c hDr hcr]
  let D' := reversedAdjointDrift D
  let c' := reversedAdjointPotential D c
  let hD' (j : Fin 2) := (contDiffOn_reversedAdjointDrift hD j).of_le
    (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  let hc' := contDiffOn_reversedAdjointPotential_one hab hD hc
  let v := liftedHeatPathCLM (neg_lt_neg hab) D' c' hD' hc' ψ
  have hr' : -r ∈ Icc (-b) (-a) := ⟨neg_le_neg hr.2.le, neg_le_neg hr.1.le⟩
  change torusInnerPairing (G r) (IccExtend (neg_le_neg hab.le) v (-r)) =
    torusInnerPairing (G r) (liftedHeatAdjointEndpointCLM hr.2 D c hDr hcr ψ)
  rw [IccExtend_of_mem (neg_le_neg hab.le) v hr']
  apply congrArg (torusInnerPairing (G r))
  exact liftedHeatPathCLM_apply_eq_endpoint (neg_lt_neg hr.2) hr'.2 D' c' hD' hc' ψ

end ForcedPairing

section TerminalPairing

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Integrating the canonical forward kernel in its terminal point against a field is the
time-reversed adjoint evolution of that field, evaluated at the source point. -/
private theorem integral_inner_liftedHeatKernel_eq_adjointEndpoint {b : ℝ} (hb : 0 < b)
    (D : Fin 2 → ℝ → Torus2 → W →L[ℝ] W) (c : ℝ → Torus2 → W →L[ℝ] W)
    (hD : ∀ j, ContDiffOn ℝ 3 (fun p : ℝ × (Fin 2 → ℝ) => D j p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hc : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (g : C(Torus2, W)) (y : Torus2) (v : W) :
    (∫ x, inner ℝ (g x) (liftedHeatKernel hb D c hD hc (y, x) v)) =
      inner ℝ (liftedHeatAdjointEndpointCLM hb D c hD hc g y) v := by
  have hR := liftedHeatKernel_reversedAdjoint hb D c hD hc
  have hI := isTorusIntegralKernel_liftedHeatKernel (neg_lt_neg hb) (reversedAdjointDrift D)
    (reversedAdjointPotential D c) (contDiffOn_reversedAdjointDrift hD)
    (contDiffOn_reversedAdjointPotential (k := 2) hb
      (fun j => by simpa only [show (2 : ℕ∞ω) + 1 = 3 by norm_num] using hD j) hc)
  rw [hR] at hI
  let Kf := liftedHeatKernel hb D c hD hc
  have hInt : Integrable (fun x => torusKernelAdjoint Kf (x, y) (g x)) volume :=
    (((torusKernelAdjoint Kf).continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
      g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEnd : liftedHeatAdjointEndpointCLM hb D c hD hc g y =
      ∫ x, torusKernelAdjoint Kf (x, y) (g x) := hI g y
  rw [hEnd, real_inner_comm, ← innerSL_apply_apply ℝ v,
    ← (innerSL ℝ v).integral_comp_comm hInt]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change inner ℝ (g x) (Kf (y, x) v) =
    innerSL ℝ v (ContinuousLinearMap.adjoint (Kf (y, x)) (g x))
  rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

/-- The flat heat flow at the right of time zero converges to its datum. -/
private theorem tendsto_flatHeatEvolution_toNNReal_nhdsGT (g : C(Torus2, W)) :
    Tendsto (fun b : ℝ => flatHeatEvolution (Real.toNNReal b) g) (𝓝[>] 0) (𝓝 g) := by
  have hc : Continuous (fun b : ℝ => flatHeatEvolution (Real.toNNReal b) g) :=
    (continuous_flatHeatEvolution g).comp continuous_real_toNNReal
  exact (hc.tendsto' 0 g (by simp)).mono_left nhdsWithin_le_nhds

/-- Norm comparison for one evolution that is close to the flat heat flow: split through
the flat flow of the datum and of the limiting datum. -/
private theorem norm_sub_le_of_shortTime_flat {b C : ℝ}
    {L : C(Torus2, W) →L[ℝ] C(Torus2, W)}
    (hL : ∀ g : C(Torus2, W), ‖L g - flatHeatEvolution (Real.toNNReal b) g‖ ≤
      C * ‖g‖ * (b + 2 * Real.sqrt b))
    (g g₀ : C(Torus2, W)) :
    ‖L g - g₀‖ ≤ C * ‖g‖ * (b + 2 * Real.sqrt b) + ‖g - g₀‖ +
      ‖flatHeatEvolution (Real.toNNReal b) g₀ - g₀‖ := by
  have h₁ : ‖L g - g₀‖ ≤ ‖L g - flatHeatEvolution (Real.toNNReal b) g‖ +
      ‖flatHeatEvolution (Real.toNNReal b) g - g₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub (L g) (flatHeatEvolution (Real.toNNReal b) g) g₀
  have h₂ : ‖flatHeatEvolution (Real.toNNReal b) g - g₀‖ ≤
      ‖flatHeatEvolution (Real.toNNReal b) g - flatHeatEvolution (Real.toNNReal b) g₀‖ +
        ‖flatHeatEvolution (Real.toNNReal b) g₀ - g₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub (flatHeatEvolution (Real.toNNReal b) g)
      (flatHeatEvolution (Real.toNNReal b) g₀) g₀
  have h₃ : ‖flatHeatEvolution (Real.toNNReal b) g - flatHeatEvolution (Real.toNNReal b) g₀‖ ≤
      ‖g - g₀‖ := by
    rw [← map_sub]
    exact ((flatHeatEvolution (Real.toNNReal b)).le_opNorm (g - g₀)).trans
      (mul_le_of_le_one_left (norm_nonneg (g - g₀)) (norm_flatHeatEvolution_le_one _))
  linarith [hL g]

omit [FiniteDimensional ℝ W] in
/-- Pairing a point value with `v` is controlled by the supremum norm. -/
private theorem abs_inner_apply_sub_le (u u₀ : C(Torus2, W)) (y : Torus2) (v : W) :
    |inner ℝ (u y) v - inner ℝ (u₀ y) v| ≤ ‖u - u₀‖ * ‖v‖ := by
  have hEval : ‖u y - u₀ y‖ ≤ ‖u - u₀‖ := by
    rw [← ContinuousMap.sub_apply]; exact (u - u₀).norm_coe_le_norm y
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm (u y - u₀ y) v).trans
    (mul_le_mul_of_nonneg_right hEval (norm_nonneg v))

/-- The scalar majorant of the short-time comparison tends to zero. -/
private theorem tendsto_shortTime_flat_bound (C : ℝ)
    {f : ℝ → C(Torus2, W)} {f₀ : C(Torus2, W)} (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) :
    Tendsto (fun b : ℝ => C * ‖f b‖ * (b + 2 * Real.sqrt b) + ‖f b - f₀‖ +
      ‖flatHeatEvolution (Real.toNNReal b) f₀ - f₀‖) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun b : ℝ => b + 2 * Real.sqrt b) (𝓝[>] 0) (𝓝 0) := by
    have hCont : Continuous (fun b : ℝ => b + 2 * Real.sqrt b) := by fun_prop
    exact (hCont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun b : ℝ => C * ‖f b‖ * (b + 2 * Real.sqrt b)) (𝓝[>] 0)
      (𝓝 (C * ‖f₀‖ * 0)) := (hf.norm.const_mul C).mul hd
  rw [mul_zero] at h₁
  have h₂ : Tendsto (fun b : ℝ => ‖f b - f₀‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf
  have h₃ : Tendsto (fun b : ℝ => ‖flatHeatEvolution (Real.toNNReal b) f₀ - f₀‖)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_flatHeatEvolution_toNNReal_nhdsGT f₀)
  have h := (h₁.add h₂).add h₃
  rwa [add_zero, add_zero] at h

/-- A point evaluation tested against `v` converges along short-time evolutions that are
uniformly close to the flat heat flow, applied to uniformly convergent data. -/
private theorem tendsto_inner_apply_of_shortTime_flat {ε C : ℝ} (hε : 0 < ε)
    {f : ℝ → C(Torus2, W)} {f₀ : C(Torus2, W)} (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀))
    (y : Torus2) (v : W) {I : ℝ → ℝ}
    (hI : ∀ b ∈ Ioo 0 ε, ∃ L : C(Torus2, W) →L[ℝ] C(Torus2, W),
      I b = inner ℝ (L (f b) y) v ∧
        ∀ g : C(Torus2, W), ‖L g - flatHeatEvolution (Real.toNNReal b) g‖ ≤
          C * ‖g‖ * (b + 2 * Real.sqrt b)) :
    Tendsto I (𝓝[>] 0) (𝓝 (inner ℝ (f₀ y) v)) := by
  have hB := tendsto_shortTime_flat_bound C hf
  have hS : Tendsto (fun b : ℝ => (C * ‖f b‖ * (b + 2 * Real.sqrt b) + ‖f b - f₀‖ +
      ‖flatHeatEvolution (Real.toNNReal b) f₀ - f₀‖) * ‖v‖) (𝓝[>] 0) (𝓝 (0 * ‖v‖)) :=
    hB.mul_const ‖v‖
  rw [zero_mul] at hS
  have hAbs : Tendsto (fun b : ℝ => |I b - inner ℝ (f₀ y) v|) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun b => abs_nonneg _) ?_ hS
    filter_upwards [Ioo_mem_nhdsGT hε] with b hb
    obtain ⟨L, hIb, hL⟩ := hI b hb
    rw [hIb]
    exact (abs_inner_apply_sub_le (L (f b)) f₀ y v).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le_of_shortTime_flat hL (f b) f₀) (norm_nonneg v))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hAbs

end TerminalPairing

section CurvatureCoefficients

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev curvedSlabDrift (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (j : Fin 2) (t : ℝ) :
    Torus2 → OneFormVal E →L[ℝ] OneFormVal E :=
  covLapCurvFirstOrder act.toContinuousBilinearMap (B t) j

private noncomputable abbrev curvedSlabPotential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔨) (t : ℝ) :
    Torus2 → OneFormVal E →L[ℝ] OneFormVal E :=
  covLapCurvDivergencePotential S act.toContinuousBilinearMap (B t)

private theorem contDiffOn_curvedSlabDrift (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a b : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      curvedSlabDrift act B j p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
  contDiffOn_covLapCurvFirstOrder_lift act.toContinuousBilinearMap hB j

private theorem contDiffOn_curvedSlabPotential (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {a b : ℝ} (hab : a < b) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      curvedSlabPotential S act B p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro k
  have hZ := contDiffOn_covLapCurvZerothOrder_lift S act.toContinuousBilinearMap hab
    (m := (k : ℕ∞ω)) (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hB) k.succ)
  have hD (j : Fin 2) := contDiffOn_torusPartial_lift
    (f := curvedSlabDrift act B j) hab (m := (k : ℕ∞ω)) (by
      simpa only [Nat.cast_succ] using (contDiffOn_infty.mp
        (contDiffOn_curvedSlabDrift act hB j)) k.succ) j
  simpa only [curvedSlabPotential, covLapCurvDivergencePotential, Fin.sum_univ_two]
    using hZ.sub ((hD 0).add (hD 1))

private theorem torusDivergenceHeatOperator_curvedSlab_eq (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔨} {s : ℝ}
    (hB : ContDiff ℝ 1 (B s ∘ torusProj)) {f : Torus2 → OneFormVal E}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    torusDivergenceHeatOperator (curvedSlabDrift act B) (curvedSlabPotential S act B) s f x =
      covLapCurv S act (B s) f x := by
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toContinuousBilinearMap.toLinearMap = act := by
    ext X v
    exact act.toContinuousBilinearMap_apply X v
  simpa only [torusDivergenceHeatOperator, curvedSlabDrift, curvedSlabPotential,
    covLapCurvDivergencePotential, sub_add_cancel, Finset.sum_add_distrib, add_assoc, hAct] using
    (covLapCurv_eq_sum_torusPartial_add S act.toContinuousBilinearMap hB hf x).symm

private theorem continuous_integral_kernel_apply {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {K : Torus2 → W →L[ℝ] W} (hK : Continuous K) :
    Continuous (fun g : C(Torus2, W) => ∫ y, K y (g y)) := by
  let k : C(Torus2, W →L[ℝ] W) := ⟨K, hK⟩
  have hI (f : C(Torus2, W)) : Integrable (fun y => K y (f y)) volume :=
    (hK.clm_apply f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : C(Torus2, W) →ₗ[ℝ] W :=
    { toFun := fun g => ∫ y, K y (g y)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, map_add]
        exact integral_add (hI f) (hI g)
      map_smul' := fun r g => by
        simp only [ContinuousMap.smul_apply, map_smul, integral_smul, RingHom.id_apply] }
  have hL (g : C(Torus2, W)) : ‖L g‖ ≤ (‖k‖ * (volume : Measure Torus2).real univ) * ‖g‖ := by
    have h (y : Torus2) : ‖K y (g y)‖ ≤ ‖k‖ * ‖g‖ :=
      ((K y).le_opNorm (g y)).trans (mul_le_mul (k.norm_coe_le_norm y)
        (g.norm_coe_le_norm y) (norm_nonneg (g y)) (norm_nonneg k))
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans_eq (by ring)
  exact (L.mkContinuous _ hL).continuous

private theorem tendsto_flatHeatOperator_right {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (g : C(Torus2, W)) :
    Tendsto (fun r : ℝ => flatHeatOperator r g) (𝓝[>] 0) (𝓝 g) := by
  have h := (continuousOn_flatHeatOperator_apply g).continuousWithinAt
    (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  rw [ContinuousWithinAt, flatHeatOperator_zero, ContinuousLinearMap.id_apply] at h
  exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

private theorem curvedSlabEndpoint_apply_eq_kernel
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t T : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc s t ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (g : C(Torus2, OneFormVal E)) (x : Torus2) :
    liftedHeatEndpointCLM hst (curvedSlabDrift act B) (curvedSlabPotential S act B)
      (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le (by simp))
      ((contDiffOn_curvedSlabPotential S act hst hB).of_le (by simp)) g x =
      ∫ y, q s y t x (g y) := by
  let D := curvedSlabDrift act B
  let c := curvedSlabPotential S act B
  let hD (j : Fin 2) := contDiffOn_curvedSlabDrift act hB j
  let hc := contDiffOn_curvedSlabPotential S act hst hB
  let hD₁ (j : Fin 2) := (hD j).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₁ := hc.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hst D c hD₁ hc₁
  have hF : IsFundamentalSolOn (fun r => covLapCurv S act (B r)) T q := hq
  have hEq (f : C(Torus2, OneFormVal E)) (hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj)) :
      P f x = ∫ y, q s y t x (f y) := by
    let w := liftedHeatPathCLM hst D c hD₁ hc₁ f
    let W (r : ℝ) := IccExtend hst.le w r
    have hw := isLiftedHeatSlabMild_liftedHeatPathCLM hst D c hD₁ hc₁ f
    have hwC : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc s t)
        (fun r z => W r z) := by
      refine ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild hst D c hD hc f w hw hf, ?_⟩
      intro r hr z
      rw [interior_Icc] at hr
      obtain ⟨A, hA, hAz⟩ := exists_hasDerivAt_heatSlabMild hst D c
        (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp)) f w hw hr
      have hTime := (ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp_hasDerivAt r hA
      have hWr : W r = w ⟨r, hr.1.le, hr.2.le⟩ :=
        IccExtend_of_mem hst.le w ⟨hr.1.le, hr.2.le⟩
      have hu₂ : ContDiff ℝ 2 (W r ∘ torusProj) := by
        rw [hWr]
        exact contDiff_two_of_heatSlabMild hst D c (fun j => (hD j).of_le (by simp))
          (hc.of_le (by simp)) f w hw ⟨r, hr.1, hr.2.le⟩
      have hAp : A z = covLapCurv S act (B r) (W r) z := by
        rw [← torusDivergenceHeatOperator_curvedSlab_eq S act
          ((contDiff_torusLift_slice hB ⟨hr.1.le, hr.2.le⟩).of_le (by simp)) hu₂ z, hWr]
        exact hAz z
      change HasDerivAt (fun r => W r z) (A z) r at hTime
      rwa [hAp] at hTime
    obtain ⟨v, hv, hv₀, hVert⟩ := hF.2 s ⟨hs, hst.trans_le ht⟩ f hf
    have hvC : IsClassicalSolOn (fun r => covLapCurv S act (B r)) (Icc s t) v :=
      ⟨hv.1.mono (Set.prod_mono (Icc_subset_Icc_right ht) Subset.rfl),
        fun r hr => hv.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
    have hW₀ : W s = f := by
      change IccExtend hst.le w s = f
      rw [IccExtend_of_mem hst.le w ⟨le_rfl, hst.le⟩]
      exact hw.initial
    have hU := eqOn_isClassicalSolOn_covLapCurv S act hSkew hst hB hwC hvC
      (by rw [hW₀, hv₀]) ⟨hst.le, le_rfl⟩
    have hWt : W t = P f := IccExtend_of_mem hst.le w ⟨hst.le, le_rfl⟩
    calc
      P f x = W t x := (congrArg (fun g : C(Torus2, OneFormVal E) => g x) hWt).symm
      _ = v t x := congrFun hU x
      _ = _ := hVert t ⟨hst, ht⟩ x
  have hQc : Continuous (fun y => q s y t x) := by
    apply continuous_of_continuous_comp_torusProj
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    exact (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)))
      (fun _ => ⟨hs, hst, ht⟩)).continuous
  let Q (g : C(Torus2, OneFormVal E)) := ∫ y, q s y t x (g y)
  have hT := tendsto_flatHeatOperator_right g
  have hP := ((ContinuousMap.evalCLM ℝ x).continuous.comp P.continuous).continuousAt.tendsto.comp hT
  have hQ := (continuous_integral_kernel_apply hQc).continuousAt.tendsto.comp hT
  have hNear : (fun r : ℝ => P (flatHeatOperator r g) x) =ᶠ[𝓝[>] 0]
      fun r => Q (flatHeatOperator r g) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hEq _ (contDiff_flatHeatOperator_apply (show 0 < r from hr) g)
  exact tendsto_nhds_unique_of_eventuallyEq hP hQ hNear

/-- At a positive source time the actual curvature kernel is the canonical lifted kernel of
the curvature coefficients on the slab from time zero, evaluated at that time gap. -/
private theorem liftedHeatKernelAtTimeGap_curvedSlab_eq
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {r b T : ℝ} (hr : 0 < r) (hrb : r < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    liftedHeatKernelAtTimeGap (curvedSlabDrift act B) (curvedSlabPotential S act B)
      (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le
        (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
      ((contDiffOn_curvedSlabPotential S act (hr.trans hrb) hB).of_le
        (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
      ⟨(r, b), hr.le, hrb, le_rfl⟩ (y, x) = q r y b x := by
  let D := curvedSlabDrift act B
  let c := curvedSlabPotential S act B
  have hD (j : Fin 2) := contDiffOn_curvedSlabDrift act hB j
  have hc := contDiffOn_curvedSlabPotential S act (hr.trans hrb) hB
  let hD₃ (j : Fin 2) := (hD j).of_le (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hF : IsFundamentalSolOn (fun t => covLapCurv S act (B t)) T q := hq
  have hQc : Continuous (fun p : Torus2 × Torus2 => q r p.1 b p.2) := by
    apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact (hF.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hr, hrb, hb⟩)).continuous
  let Q : C(Torus2 × Torus2, OneFormVal E →L[ℝ] OneFormVal E) := ⟨_, hQc⟩
  let hGap : LiftedHeatTimeGap 0 b := ⟨(r, b), hr.le, hrb, le_rfl⟩
  let hSub : Icc r b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc 0 b ×ˢ univ :=
    Set.prod_mono (Icc_subset_Icc_left hr.le) Subset.rfl
  have hQ : IsTorusIntegralKernel (liftedHeatEndpointCLM hrb D c
      (fun j => ((hD j).mono hSub).of_le (by simp))
      ((hc.mono hSub).of_le (by simp))) Q :=
    fun f z => curvedSlabEndpoint_apply_eq_kernel S act hSkew hr hrb hb (hB.mono hSub) hq f z
  have hK := isTorusIntegralKernel_liftedHeatKernel hrb D c
    (fun j => (hD₃ j).mono hSub) (hc₂.mono hSub)
  have hEq : liftedHeatKernelAtTimeGap D c hD₃ hc₂ hGap = Q := hK.unique hQ
  change liftedHeatKernelAtTimeGap D c hD₃ hc₂ hGap (y, x) = Q (y, x)
  rw [hEq]

/-- The actual curvature kernel at terminal time `b` converges, as the source time decreases
to zero, to the canonical lifted kernel over the full slab from time zero to `b`. -/
private theorem tendsto_curvatureKernel_liftedHeatKernel_zero
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (y x : Torus2) :
    Tendsto (fun r => q r y b x) (𝓝[>] 0)
      (𝓝 (liftedHeatKernel hb (curvedSlabDrift act B) (curvedSlabPotential S act B)
        (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le
          (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
        ((contDiffOn_curvedSlabPotential S act hb hB).of_le
          (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)) (y, x))) := by
  let D := curvedSlabDrift act B
  let c := curvedSlabPotential S act B
  let hD₃ (j : Fin 2) := (contDiffOn_curvedSlabDrift act hB j).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₂ := (contDiffOn_curvedSlabPotential S act hb hB).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hb2 : 0 < b / 2 := half_pos hb
  let φ : ℝ → LiftedHeatTimeGap 0 b := fun r =>
    ⟨(max 0 (min r (b / 2)), b), le_max_left _ _,
      max_lt hb ((min_le_right _ _).trans_lt (half_lt_self hb)), le_rfl⟩
  have hφv : Continuous (fun r : ℝ => ((max 0 (min r (b / 2)), b) : ℝ × ℝ)) :=
    (continuous_const.max (continuous_id.min continuous_const)).prodMk continuous_const
  have hφ : Continuous φ := hφv.subtype_mk _
  have hG : Continuous (fun r => liftedHeatKernelAtTimeGap D c hD₃ hc₂ (φ r) (y, x)) :=
    (continuous_eval_const (y, x)).comp
      ((continuous_liftedHeatKernelAtTimeGap D c hD₃ hc₂).comp hφ)
  have hφ₀ : φ 0 = ⟨(0, b), le_rfl, hb, le_rfl⟩ := by
    apply Subtype.ext
    change ((max 0 (min 0 (b / 2)), b) : ℝ × ℝ) = (0, b)
    rw [min_eq_left hb2.le, max_self]
  have h₀ : liftedHeatKernelAtTimeGap D c hD₃ hc₂ (φ 0) (y, x) =
      liftedHeatKernelAtTimeGap D c hD₃ hc₂ ⟨(0, b), le_rfl, hb, le_rfl⟩ (y, x) := by
    rw [hφ₀]
  have hLim : Tendsto (fun r => liftedHeatKernelAtTimeGap D c hD₃ hc₂ (φ r) (y, x)) (𝓝[>] 0)
      (𝓝 (liftedHeatKernelAtTimeGap D c hD₃ hc₂ ⟨(0, b), le_rfl, hb, le_rfl⟩ (y, x))) := by
    rw [← h₀]
    exact (hG.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hLim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb2] with r hr
  have hrb : r < b := hr.2.trans (half_lt_self hb)
  have hφr : φ r = ⟨(r, b), hr.1.le, hrb, le_rfl⟩ := by
    apply Subtype.ext
    change ((max 0 (min r (b / 2)), b) : ℝ × ℝ) = (r, b)
    rw [min_eq_left hr.2.le, max_eq_right hr.1.le]
  change liftedHeatKernelAtTimeGap D c hD₃ hc₂ (φ r) (y, x) = q r y b x
  rw [hφr]
  exact liftedHeatKernelAtTimeGap_curvedSlab_eq S act hSkew hr.1 hrb hbT hB hq y x

/-- Testing the time-zero trace of the actual curvature kernel against a field in the
terminal variable gives the time-reversed adjoint evolution of the field over `[-b, 0]`. -/
private theorem integral_inner_curvatureKernel_eq_adjointEndpoint
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {K₀ : Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK₀ : ∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K₀ y x)))
    (g : C(Torus2, OneFormVal E)) (y : Torus2) (v : OneFormVal E) :
    (∫ x, inner ℝ (g x) (K₀ y x v)) =
      inner ℝ (liftedHeatAdjointEndpointCLM hb (curvedSlabDrift act B)
        (curvedSlabPotential S act B)
        (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le
          (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
        ((contDiffOn_curvedSlabPotential S act hb hB).of_le
          (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)) g y) v := by
  have hKb (x : Torus2) : K₀ y x = liftedHeatKernel hb (curvedSlabDrift act B)
      (curvedSlabPotential S act B)
      (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le
        (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
      ((contDiffOn_curvedSlabPotential S act hb hB).of_le
        (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)) (y, x) :=
    tendsto_nhds_unique (hK₀ y x)
      (tendsto_curvatureKernel_liftedHeatKernel_zero S act hSkew hb hbT hB hq y x)
  rw [← integral_inner_liftedHeatKernel_eq_adjointEndpoint hb (curvedSlabDrift act B)
    (curvedSlabPotential S act B) _ _ g y v]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change inner ℝ (g x) (K₀ y x v) = inner ℝ (g x) (liftedHeatKernel hb (curvedSlabDrift act B)
      (curvedSlabPotential S act B)
      (fun j => (contDiffOn_curvedSlabDrift act hB j).of_le
        (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp))
      ((contDiffOn_curvedSlabPotential S act hb hB).of_le
        (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)) (y, x) v)
  rw [hKb x]

/-- On every strict positive window, a forced covariant one-form path is
the actual kernel action on its starting slice plus the time integral of
the kernel applied to its force. -/
theorem covariantCurvature_variationOfConstants
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (u G : ℝ → C(Torus2, OneFormVal E)) (hu : ContinuousOn u (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hu₂ : ∀ r ∈ Ioo a b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo a b, ∃ P : C(Torus2, OneFormVal E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = covLapCurv S act (B r) (u r) x) (x : Torus2) :
    u b x = (∫ y, q a y b x (u a y)) + ∫ r in a..b, ∫ y, q r y b x (G r y) := by
  let D := curvedSlabDrift act B
  let c := curvedSlabPotential S act B
  have hBs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc a b ×ˢ univ) := hB.1.mono (Set.prod_mono (Icc_subset_Icc ha.le hb) Subset.rfl)
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ) := (hB.1.of_le (by simp)).mono
    (Set.prod_mono (Icc_subset_Icc_right hb) Subset.rfl)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  let hD (j : Fin 2) := (contDiffOn_curvedSlabDrift act hBs j).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc := (contDiffOn_curvedSlabPotential S act hab hBs).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let P := liftedHeatEndpointCLM hab D c (fun j => (hD j).of_le (by norm_num))
    (hc.of_le (by norm_num))
  have hForce (r : ℝ) (hr : r ∈ Ioo a b) : ∃ Q : C(Torus2, OneFormVal E),
      HasDerivAt u (Q + G r) r ∧ ∀ x, Q x = torusDivergenceHeatOperator D c r (u r) x := by
    obtain ⟨Q, hQ, hQval⟩ := hEq r hr
    refine ⟨Q, hQ, fun x => (hQval x).trans ?_⟩
    exact (torusDivergenceHeatOperator_curvedSlab_eq S act
      ((contDiff_torusLift_slice hBs ⟨hr.1.le, hr.2.le⟩).of_le (by simp)) (hu₂ r hr) x).symm
  let G' := IccExtend hab.le (⟨fun s : Icc a b => G s, hG.domRestrict⟩ :
    C(Icc a b, C(Torus2, OneFormVal E)))
  have hG' : Continuous G' := hG.domRestrict.Icc_extend'
  have heqG (s : ℝ) (hs : s ∈ Icc a b) : G' s = G s := IccExtend_of_mem hab.le _ hs
  obtain ⟨J, hJ⟩ :=
    exists_continuous_covariantCurvatureHeatJet S act hq hb G' hG'.continuousOn
  let K (r : ℝ) : C(Torus2, OneFormVal E) := if hr : r ∈ Ioo a b then
    (J ⟨r, ha.trans hr.1, hr.2⟩).1.1 else 0
  have hK (r : ℝ) (hr : r ∈ Ioo a b) (x : Torus2) :
      K r x = ∫ y, q r y b x (G r y) := by
    rw [show K r = (J ⟨r, ha.trans hr.1, hr.2⟩).1.1 from dite_eq_left hr]
    rw [(hJ ⟨r, ha.trans hr.1, hr.2⟩ x).1, heqG r (Ioo_subset_Icc_self hr)]
  have hKc : ContinuousOn K (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ι (r : Ioo a b) : Ioo 0 b := ⟨r, ha.trans r.property.1, r.property.2⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    apply ((continuous_fst.comp continuous_subtype_val).comp (J.continuous.comp hι)).congr
    intro r
    change (J (ι r)).1.1 = K r
    simp only [K, dite_eq_left r.property, ι]
  let M := curvatureHeatGradientFactor S act B 0 b
  have hBN (r : ℝ) (hr : r ∈ Ioo a b) : ‖K r‖ ≤ M * ‖G r‖ := by
    apply (ContinuousMap.norm_le_of_nonempty (K r)).mpr
    intro x
    rw [hK r hr x]
    exact (norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq
      (ha.trans hr.1) hr.2 hb (G r) x).trans
      (mul_le_mul_of_nonneg_right
        (curvatureHeatGradientFactor_le_initial S act (ha.trans hr.1).le hr.2 hB₂).2
        (norm_nonneg _))
  have hI : IntervalIntegrable K volume a b := by
    have hDom := (hG.norm.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul M
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hDom ⊢
    exact hDom.mono' (hKc.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hBN))
  have hPair (ψ : C(Torus2, OneFormVal E)) :
      torusInnerPairing (u b) ψ - torusInnerPairing (P (u a)) ψ =
        torusInnerPairing (∫ r in a..b, K r) ψ := by
    have h := integral_torusInnerPairing_forced_forward_eq_sub
      hab D c hD hc u G hu hG hu₂ hForce ψ
    let L := (remainderPairingCLM (E := OneFormVal E)).flip ψ
    change torusInnerPairing (u b) ψ - torusInnerPairing (P (u a)) ψ = L (∫ r in a..b, K r)
    rw [← L.intervalIntegral_comp_comm hI, h]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro r hr
    dsimp only
    rw [dite_eq_left hr]
    let hSub : Icc r b ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
      Set.prod_mono (Icc_subset_Icc_left hr.1.le) Subset.rfl
    have hP : liftedHeatEndpointCLM hr.2 D c
        (fun j => ((hD j).mono hSub).of_le (by norm_num))
        ((hc.mono hSub).of_le (by norm_num)) (G r) = K r := by
      apply ContinuousMap.ext
      intro y
      exact (curvedSlabEndpoint_apply_eq_kernel S act hSkew
        (ha.trans hr.1) hr.2 hb (hBs.mono hSub) hq (G r) y).trans (hK r hr y).symm
    rw [hP]
    rfl
  let w := u b - (P (u a) + ∫ r in a..b, K r)
  have hw : torusInnerPairing w w = 0 := by
    have h := hPair w
    change remainderPairingCLM (u b - (P (u a) + ∫ r in a..b, K r)) w = 0
    simp only [map_sub, map_add, sub_apply, add_apply]
    simp only [← remainderPairingCLM_apply] at h
    linarith only [h]
  have hU : u b = P (u a) + ∫ r in a..b, K r :=
    sub_eq_zero.mp (eq_zero_of_torusInnerPairing_self hw)
  have hIa : (∫ r in a..b, K r) x = ∫ r in a..b, ∫ y, q r y b x (G r y) := by
    let L := ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal E) x
    change L (∫ r in a..b, K r) = _
    rw [← L.intervalIntegral_comp_comm hI]
    exact intervalIntegral.integral_congr_Ioo_of_le hab.le fun r hr => hK r hr x
  rw [hU, ContinuousMap.add_apply, hIa]
  rw [curvedSlabEndpoint_apply_eq_kernel S act hSkew ha hab hb hBs hq (u a) x]

private theorem covariantCurvature_eq_duhamel_of_vanishing_kernel_action
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (u G : ℝ → C(Torus2, OneFormVal E)) (hu : ContinuousOn u (Ioc 0 b))
    (hG : ContinuousOn G (Ioc 0 b)) (hGI : IntervalIntegrable (fun r => ‖G r‖) volume 0 b)
    (hu₂ : ∀ r ∈ Ioo 0 b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo 0 b, ∃ P : C(Torus2, OneFormVal E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = covLapCurv S act (B r) (u r) x)
    (x : Torus2) (hHLim : Tendsto (fun r => ∫ y, q r y b x (u r y)) (𝓝[>] 0) (𝓝 0)) :
    u b x = ∫ r in 0..b, ∫ y, q r y b x (G r y) := by
  let H (r : ℝ) := ∫ y, q r y b x (u r y)
  let K (r : ℝ) := ∫ y, q r y b x (G r y)
  let M := curvatureHeatGradientFactor S act B 0 b
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ) := (hB.1.of_le (by simp)).mono
    (Set.prod_mono (Icc_subset_Icc_right hbT) Subset.rfl)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hNorm (r : ℝ) (hr : r ∈ Ioo 0 b) (f : C(Torus2, OneFormVal E)) :
      ‖∫ y, q r y b x (f y)‖ ≤ M * ‖f‖ :=
    (norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq hr.1 hr.2 hbT f x).trans
      (mul_le_mul_of_nonneg_right (curvatureHeatGradientFactor_le_initial S act hr.1.le
        hr.2 hB₂).2 (norm_nonneg _))
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)]
      with r hr₀ hrb
    exact ⟨hr₀, hrb⟩
  obtain ⟨J, hJ⟩ := exists_continuous_covariantCurvatureHeatJet S act hq hbT
    G (hG.mono Ioo_subset_Ioc_self)
  have hKc : ContinuousOn K (Ioo 0 b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply ((ContinuousMap.evalCLM ℝ x).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).comp J.continuous)).congr
    exact fun r => (hJ r x).1
  have hKI : IntervalIntegrable K volume 0 b := by
    have hDom := hGI.const_mul M
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le] at hDom ⊢
    exact hDom.mono' (hKc.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun r hr => hNorm r hr (G r)))
  have hCont : ContinuousOn (fun r => ∫ s in r..b, K s) (Icc 0 b) := by
    rw [← uIcc_of_le hb.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le hb.le, IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact hKI.1
  have hKLim : Tendsto (fun r => ∫ s in r..b, K s) (𝓝[>] 0) (𝓝 (∫ s in 0..b, K s)) :=
    (hCont 0 ⟨le_rfl, hb.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hSmall.mono fun _ hr =>
        Ioo_subset_Icc_self hr)))
  have hSum := hHLim.add hKLim
  rw [zero_add] at hSum
  have hMatch : (fun r => u b x) =ᶠ[𝓝[>] (0 : ℝ)] fun r => H r + ∫ s in r..b, K s := by
    filter_upwards [hSmall] with a ha
    have hSub : Icc a b ⊆ Ioc 0 b := fun _ hr => ⟨ha.1.trans_le hr.1, hr.2⟩
    have hSub' : Ioo a b ⊆ Ioo 0 b := Ioo_subset_Ioo_left ha.1.le
    exact covariantCurvature_variationOfConstants S act hSkew ha.1 ha.2 hbT hB hq
      u G (hu.mono hSub) (hG.mono hSub) (fun r hr => hu₂ r (hSub' hr))
      (fun r hr => hEq r (hSub' hr)) x
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hSum hMatch

/-- The homogeneous term at the starting face vanishes when the actual
remainder tends to zero in the spatial supremum norm. The kernel is only
evaluated at strictly positive source times. -/
theorem covariantCurvature_eq_duhamel_of_zero_initial_limit
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (u G : ℝ → C(Torus2, OneFormVal E)) (hu : ContinuousOn u (Ioc 0 b))
    (hZero : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hG : ContinuousOn G (Ioc 0 b)) (hGI : IntervalIntegrable (fun r => ‖G r‖) volume 0 b)
    (hu₂ : ∀ r ∈ Ioo 0 b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo 0 b, ∃ P : C(Torus2, OneFormVal E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = covLapCurv S act (B r) (u r) x)
    (x : Torus2) : u b x = ∫ r in 0..b, ∫ y, q r y b x (G r y) := by
  apply covariantCurvature_eq_duhamel_of_vanishing_kernel_action S act hSkew hb hbT hB hq
    u G hu hG hGI hu₂ hEq x
  let M := curvatureHeatGradientFactor S act B 0 b
  have hB₂ : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ) := (hB.1.of_le (by simp)).mono
    (Set.prod_mono (Icc_subset_Icc_right hbT) Subset.rfl)
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  refine squeeze_zero_norm' (a := fun r => M * ‖u r‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)]
      with r hr₀ hrb
    exact (norm_integral_curvatureHeatKernel_apply_le S act hSkew hB' hq hr₀ hrb hbT (u r) x).trans
      (mul_le_mul_of_nonneg_right
        (curvatureHeatGradientFactor_le_initial S act hr₀.le hrb hB₂).2 (norm_nonneg _))
  · simpa only [norm_zero, mul_zero] using hZero.norm.const_mul M

/-- A smooth background gives a closed source-time kernel for the positive-lag curvature
kernel at a fixed separated terminal time, jointly smooth in lifted source time, source
space and terminal space. -/
theorem exists_curvatureKernel_closed_source_joint
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) :
    ∃ K : ℝ → Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
          K p.1 (torusProj p.2.1) (torusProj p.2.2))
        (Icc 0 a ×ˢ univ) ∧
      ∀ r ∈ Ioc 0 a, ∀ y x, K r y x = q r y b x := by
  let D := curvedSlabDrift act B
  let c := curvedSlabPotential S act B
  have hD (j : Fin 2) := contDiffOn_curvedSlabDrift act hB j
  have hc := contDiffOn_curvedSlabPotential S act (ha.trans hab) hB
  let hD₃ (j : Fin 2) := (hD j).of_le (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let hc₂ := hc.of_le (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  let K (r : ℝ) (y x : Torus2) :=
    if hr : 0 ≤ r ∧ r < b ∧ b ≤ b then
      liftedHeatKernelAtTimeGap D c hD₃ hc₂ ⟨(r, b), hr⟩ (y, x) else 0
  refine ⟨K, ?_, ?_⟩
  · have hMap : MapsTo
        (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => ((p.1, p.2.1), (b, p.2.2)))
        (Icc (0 : ℝ) a ×ˢ univ)
        {p : (ℝ × (Fin 2 → ℝ)) × (ℝ × (Fin 2 → ℝ)) |
          0 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ b} :=
      fun _ hp => ⟨hp.1.1, hp.1.2.trans_lt hab, le_rfl⟩
    exact (contDiffOn_infty_liftedHeatKernelOnRealTimeSpace D c hD hc).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk
        (contDiff_const.prodMk contDiff_snd.snd)).contDiffOn hMap
  · intro r hr y x
    have hrb : r < b := hr.2.trans_lt hab
    rw [show K r y x = liftedHeatKernelAtTimeGap D c hD₃ hc₂ ⟨(r, b), hr.1.le, hrb, le_rfl⟩
      (y, x) from dite_eq_left ⟨hr.1.le, hrb, le_rfl⟩]
    exact liftedHeatKernelAtTimeGap_curvedSlab_eq S act hSkew hr.1 hrb hb hB hq y x

/-- A smooth background gives a closed source-time slice of the positive-lag curvature kernel. -/
theorem exists_curvatureKernel_closed_source_slice
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (x : Torus2) :
    ∃ K : ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
        (Icc 0 a ×ˢ univ) ∧
      ∀ r ∈ Ioc 0 a, ∀ y, K r y = q r y b x := by
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S act hSkew ha hab hb hB hq
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  refine ⟨fun r y => K r y (torusProj ξ), ?_, fun r hr y => hKq r hr y _⟩
  have hMap : MapsTo (fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2, ξ))
      (Icc (0 : ℝ) a ×ˢ univ) (Icc (0 : ℝ) a ×ˢ univ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  exact hK.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn hMap

/-- Internal (L5953–5973 input: weak initial trace in the terminal variable at source time
zero). For a background smooth on `[0, T]`, let `K b y x` be the right limit at source time
zero of the actual curvature kernel `q r y b x`. Testing `x ↦ K b y x v` against fields `f b`
converging uniformly to `f₀` converges to `⟪f₀ y, v⟫` as the terminal time `b` decreases to
zero. The proof uses the time-reversed adjoint evolution on `[-b, 0]` and the uniform
short-time comparison with the flat heat flow. This supplies the terminal-variable trace
used in the Mehler comparison. -/
theorem tendsto_integral_inner_curvatureKernel_timeZeroTrace
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 T ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    {K : ℝ → Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hK : ∀ b ∈ Ioc 0 T, ∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K b y x)))
    {f : ℝ → C(Torus2, OneFormVal E)} {f₀ : C(Torus2, OneFormVal E)}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (y : Torus2) (v : OneFormVal E) :
    Tendsto (fun b => ∫ x, inner ℝ (f b x) (K b y x v)) (𝓝[>] 0)
      (𝓝 (inner ℝ (f₀ y) v)) := by
  have hD₃ (j : Fin 2) := (contDiffOn_curvedSlabDrift act hB j).of_le
    (show (3 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hc₂ := (contDiffOn_curvedSlabPotential S act hT hB).of_le
    (show (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  -- Uniform short-time comparison of the reversed adjoint evolution on `[-T, 0]`.
  obtain ⟨δ, C, hδ, -, hShort⟩ := exists_shortTime_norm_liftedHeatEndpointCLM_sub_flat_le
    (neg_lt_neg hT) (reversedAdjointDrift (curvedSlabDrift act B))
    (reversedAdjointPotential (curvedSlabDrift act B) (curvedSlabPotential S act B))
    (fun j => (contDiffOn_reversedAdjointDrift hD₃ j).of_le (show (1 : ℕ∞ω) ≤ 3 by norm_num))
    (contDiffOn_reversedAdjointPotential_one hT hD₃ hc₂)
  refine tendsto_inner_apply_of_shortTime_flat (C := C) (lt_min hδ hT) hf y v ?_
  intro b hb
  have hbT : b ≤ T := hb.2.le.trans (min_le_right _ _)
  have hbδ : b ≤ δ := hb.2.le.trans (min_le_left _ _)
  have hBb := hB.mono (Set.prod_mono (Icc_subset_Icc_right hbT) Subset.rfl)
  refine ⟨_, integral_inner_curvatureKernel_eq_adjointEndpoint S act hSkew hb.1 hbT hBb hq
    (hK b ⟨hb.1, hbT⟩) (f b) y v, fun g => ?_⟩
  have hd : (-0 : ℝ) - -b = b := by ring
  have h := hShort (m := -b) (n := -0) (neg_lt_neg hb.1) (neg_le_neg hbT) le_rfl
    (by rw [hd]; exact hbδ) g
  rw [hd] at h
  unfold liftedHeatAdjointEndpointCLM
  exact h

end CurvatureCoefficients

private theorem continuousOn_torusSlice_iteratedFDeriv {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (j : ℕ) :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => iteratedFDeriv ℝ j (f p.1 ∘ torusProj) p.2)
      (Icc a b ×ˢ univ) := by
  let Cover := Fin 2 → ℝ
  let S := Icc a b ×ˢ (univ : Set Cover)
  let F (p : ℝ × Cover) := f p.1 (torusProj p.2)
  let L := ContinuousLinearMap.inr ℝ ℝ Cover
  let R := ContinuousMultilinearMap.compContinuousLinearMapL (ι := Fin j)
    (F := ℝ) (fun _ => L)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  refine (R.continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by simp) hS)).congr ?_
  intro p hp
  let u : ℝ × Cover := (p.1, 0)
  let G (z : ℝ × Cover) := F (z + u)
  let D := (fun z : ℝ × Cover => z + u) ⁻¹' S
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G D :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz => hz)
  have hSet : D = Icc (a - p.1) (b - p.1) ×ˢ (univ : Set Cover) := by
    ext z
    change (a ≤ z.1 + p.1 ∧ z.1 + p.1 ≤ b) ∧ True ↔
      (a - p.1 ≤ z.1 ∧ z.1 ≤ b - p.1) ∧ True
    simp only [and_true, sub_le_iff_le_add, le_sub_iff_add_le]
  have hD : UniqueDiffOn ℝ D := by
    rw [hSet]
    exact (uniqueDiffOn_Icc (sub_lt_sub_right hab _)).prod uniqueDiffOn_univ
  have hp' : p.1 ∈ Icc a b := hp.1
  have hPre : L ⁻¹' D = univ := by
    ext z
    simp [D, S, L, u, hp']
  have hL : L p.2 ∈ D := by
    change p.2 ∈ L ⁻¹' D
    rw [hPre]
    exact mem_univ _
  have hU : UniqueDiffOn ℝ (L ⁻¹' D) := by rw [hPre]; exact uniqueDiffOn_univ
  have h := L.iteratedFDerivWithin_comp_right hG hD hU hL (i := j) (by simp)
  rw [hPre, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (G ∘ L) p.2 =
    (iteratedFDerivWithin ℝ j G D (L p.2)).compContinuousLinearMap (fun _ => L) at h
  have hGL : G ∘ L = f p.1 ∘ torusProj := by funext z; simp [G, F, L, u]
  have hAdd : L p.2 + u = p := by simp [L, u]
  have hDS : u +ᵥ D = S := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y + u ∈ S at hy
      simpa only [vadd_eq_add, add_comm] using hy
    · intro hz
      refine ⟨z - u, ?_, by simp [vadd_eq_add]⟩
      change z - u + u ∈ S
      simpa only [sub_add_cancel] using hz
  have hWithin : iteratedFDerivWithin ℝ j G D (L p.2) =
      iteratedFDerivWithin ℝ j F S p := by
    change iteratedFDerivWithin ℝ j (fun z => F (z + u)) D (L p.2) = _
    rw [iteratedFDerivWithin_comp_add_right, hDS, hAdd]
  rw [hGL, hWithin] at h
  exact h

private theorem iteratedFDeriv_torusSlice_congr (f : Torus2 → ℝ) (j : ℕ)
    {x y : Fin 2 → ℝ} (hxy : torusProj x = torusProj y) :
    iteratedFDeriv ℝ j (f ∘ torusProj) x = iteratedFDeriv ℝ j (f ∘ torusProj) y := by
  have ht (z : Fin 2 → ℝ) : torusProj (z + (y - x)) = torusProj z := by
    funext i
    have hi : (x i : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := congrFun hxy i
    simp [torusProj, hi]
  have hh : (fun z => (f ∘ torusProj) (z + (y - x))) = f ∘ torusProj := by
    funext z
    simp only [Function.comp_apply, ht]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f ∘ torusProj) j (y - x) x
  rw [hh, show x + (y - x) = y by abel] at h
  exact h

/-- The spatial `C^k` norms of the slices of a smooth torus field are uniformly bounded on a
closed time slab. -/
theorem exists_cNorm_le_of_contDiffOn_closed_slab {f : ℝ → Torus2 → ℝ}
    {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => f p.1 (torusProj p.2))
      (Icc a b ×ˢ univ)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, cNorm k (f s) ≤ C := by
  let Cover := Fin 2 → ℝ
  let Q : Set Cover := Set.univ.pi fun _ => Icc (0 : ℝ) (2 * Real.pi)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hRep (x : Cover) : ∃ y ∈ Q, torusProj x = torusProj y := by
    have (i : Fin 2) : ∃ y ∈ Icc (0 : ℝ) (2 * Real.pi),
        (y : AddCircle (2 * Real.pi)) = (x i : AddCircle (2 * Real.pi)) := by
      have hi : (x i : AddCircle (2 * Real.pi)) ∈
          ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Icc (0 : ℝ) (0 + 2 * Real.pi) := by
        rw [AddCircle.coe_image_Icc_eq]
        trivial
      simpa only [zero_add, Set.mem_image] using hi
    choose y hy hy' using this
    exact ⟨y, fun i _ => hy i, funext fun i => (hy' i).symm⟩
  have hM (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b, ∀ x : Cover,
      ‖iteratedFDeriv ℝ j (f s ∘ torusProj) x‖ ≤ M := by
    have hS : Icc a b ×ˢ Q ⊆ Icc a b ×ˢ (univ : Set Cover) :=
      Set.prod_mono Subset.rfl (subset_univ _)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn
      ((continuousOn_torusSlice_iteratedFDeriv hab hf j).mono hS)
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro s hs x
    obtain ⟨y, hy, hxy⟩ := hRep x
    rw [iteratedFDeriv_torusSlice_congr (f s) j hxy]
    exact (hM (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
  choose M hM hB using hM
  refine ⟨∑ j ∈ Finset.range (k + 1), M j,
    Finset.sum_nonneg fun j _ => hM j, fun s hs => ?_⟩
  exact Finset.sum_le_sum fun j _ => ciSup_le (hB j s hs)

/-- Pairing a field with vanishing negative Hölder trace against a smooth closed source slice
tends to zero. -/
theorem tendsto_integral_apply_of_negHolderTrace
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ a : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (ha : 0 < a)
    (K : ℝ → Torus2 → W →L[ℝ] W)
    (hK : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ))
    (u : ℝ → C(Torus2, W)) (U : ℝ → TestDual W)
    (hRep : ∀ s ∈ Ioc 0 a, IsRepresentedBy (U s) (u s))
    (hU : Tendsto (fun s => negHolderNorm (-κ) (U s)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => ∫ y, K s y (u s y)) (𝓝[>] 0) (𝓝 0) := by
  classical
  let I := Fin (Module.finrank ℝ W)
  let e := stdOrthonormalBasis ℝ W
  let H (s : ℝ) := ∫ y, K s y (u s y)
  let φ (i j : I) (s : ℝ) (y : Torus2) := inner ℝ (e i) (K s y (e j))
  have hφ (i j : I) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => φ i j p.1 (torusProj p.2)) (Icc 0 a ×ˢ univ) :=
    (((innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ W (e j))).contDiff).comp_contDiffOn hK
  let ψ (i j : I) (s : ℝ) : testFunctions :=
    if hs : s ∈ Icc 0 a then ⟨φ i j s, contDiff_torusLift_slice (hφ i j) hs⟩ else 0
  have hψ (i j : I) (s : ℝ) (hs : s ∈ Icc 0 a) : (ψ i j s : Torus2 → ℝ) = φ i j s := by
    rw [show ψ i j s = ⟨φ i j s, contDiff_torusLift_slice (hφ i j) hs⟩ from dite_eq_left hs]
  have hNear : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioc 0 a := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
      with s hs hs'
    exact ⟨hs, hs'.le⟩
  have hFinite : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), negHolderNorm (-κ) (U s) ≠ ⊤ :=
    (hU.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => ne_of_lt hs
  have htoReal : Tendsto (fun s => (negHolderNorm (-κ) (U s)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hU
  have hEval (i j : I) : Tendsto (fun s => U s (ψ i j s)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC, hB⟩ := exists_cNorm_le_of_contDiffOn_closed_slab ha (hφ i j) 6
    refine squeeze_zero_norm' (a := fun s => (|negNormOrderConst| * C) *
      (negHolderNorm (-κ) (U s)).toReal) ?_ ?_
    · filter_upwards [hNear, hFinite] with s hs hsFin
      have hψBound : cNorm 6 (ψ i j s : Torus2 → ℝ) ≤ C := by
        rw [hψ i j s (Ioc_subset_Icc_self hs)]
        exact hB s (Ioc_subset_Icc_self hs)
      have hψ₀ : 0 ≤ cNorm 6 (ψ i j s : Torus2 → ℝ) :=
        Finset.sum_nonneg fun j _ => Real.iSup_nonneg fun _ => norm_nonneg _
      have hN : 0 ≤ (negHolderNorm (-κ) (U s)).toReal := ENNReal.toReal_nonneg
      calc
        _ ≤ negNormOrderConst * (negHolderNorm (-κ) (U s)).toReal * cNorm 6 (ψ i j s) :=
          norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hsFin (ψ i j s)
        _ ≤ (|negNormOrderConst| * (negHolderNorm (-κ) (U s)).toReal) * cNorm 6 (ψ i j s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self negNormOrderConst) hN) hψ₀
        _ ≤ (|negNormOrderConst| * (negHolderNorm (-κ) (U s)).toReal) * C :=
          mul_le_mul_of_nonneg_left hψBound (mul_nonneg (abs_nonneg _) hN)
        _ = _ := by ring
    · simpa only [mul_zero] using htoReal.const_mul (|negNormOrderConst| * C)
  have hCoord (i : I) : Tendsto (fun s => inner ℝ (e i) (H s)) (𝓝[>] 0) (𝓝 0) := by
    have hS : Tendsto (fun s => ∑ j : I, inner ℝ (e j) (U s (ψ i j s))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, innerSL_apply_apply, map_zero, Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ fun j _ =>
          (innerSL ℝ (e j)).continuous.continuousAt.tendsto.comp (hEval i j))
    apply hS.congr'
    filter_upwards [hNear] with s hs
    let L (j : I) := innerSL ℝ (e j)
    have hKs : Continuous (K s) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hK (Ioc_subset_Icc_self hs)).continuous
    have hInt : Integrable (fun y => K s y (u s y)) volume :=
      (hKs.clm_apply (u s).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hLs (j : I) : inner ℝ (e j) (U s (ψ i j s)) =
        ∫ y, φ i j s y * inner ℝ (e j) (u s y) := by
      rw [hRep s hs (ψ i j s), hψ i j s (Ioc_subset_Icc_self hs)]
      change L j (∫ y, φ i j s y • u s y) = _
      have hI : Integrable (fun y => φ i j s y • u s y) volume := by
        have hP : Continuous (φ i j s) :=
          continuous_of_continuous_comp_torusProj
            (contDiff_torusLift_slice (hφ i j) (Ioc_subset_Icc_self hs)).continuous
        exact (hP.smul (u s).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [← (L j).integral_comp_comm hI]
      simp only [map_smul, smul_eq_mul, L, innerSL_apply_apply]
    change (∑ j : I, inner ℝ (e j) (U s (ψ i j s))) = L i (∫ y, K s y (u s y))
    rw [← (L i).integral_comp_comm hInt]
    simp only [hLs]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with y
      conv_rhs => rw [← e.sum_repr' (u s y), map_sum, map_sum]
      simp only [map_smul, L, innerSL_apply_apply, φ, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro j _
      have hP : Continuous (φ i j s) :=
        continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (hφ i j) (Ioc_subset_Icc_self hs)).continuous
      exact (hP.mul ((L j).continuous.comp (u s).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hVec := tendsto_finsetSum Finset.univ fun (i : I) _ => (hCoord i).smul_const (e i)
  have hRepr : (fun s => ∑ i : I, inner ℝ (e i) (H s) • e i) = H :=
    funext fun s => e.sum_repr' (H s)
  simpa only [hRepr, zero_smul, Finset.sum_const_zero, H] using hVec

section NegativeTrace

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a fixed terminal point the actual curvature kernel sends a
vanishing little negative Hölder trace to zero as its source time
approaches the initial face of a smooth background slab. -/
theorem tendsto_integral_curvatureHeatKernel_of_zeroTrace
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ b T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (u : ℝ → C(Torus2, OneFormVal E)) (U : ℝ → TestDual (OneFormVal E))
    (hRep : ∀ s ∈ Ioc 0 b, IsRepresentedBy (U s) (u s))
    (hU : Tendsto (fun s => negHolderNorm (-κ) (U s)) (𝓝[>] 0) (𝓝 0)) (x : Torus2) :
    Tendsto (fun s => ∫ y, q s y b x (u s y)) (𝓝[>] 0) (𝓝 0) := by
  let a := b / 2
  have ha : 0 < a := half_pos hb
  have hab : a < b := half_lt_self hb
  obtain ⟨K, hK, hEq⟩ :=
    exists_curvatureKernel_closed_source_slice S act hSkew ha hab hbT hB hq x
  have h := tendsto_integral_apply_of_negHolderTrace hκ hκ₂ ha K hK u U
    (fun s hs => hRep s ⟨hs.1, hs.2.trans hab.le⟩) hU
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)]
    with s hs hs'
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (fun A : OneFormVal E →L[ℝ] OneFormVal E => A (u s y))
      (hEq s ⟨hs, hs'.le⟩ y))

/-- Covariant Duhamel with the initial face determined by the negative
Hölder zero trace of the forced remainder. -/
theorem covariantCurvature_eq_duhamel_of_zero_negHolderTrace
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {κ b T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hb : 0 < b) (hbT : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q)
    (u G : ℝ → C(Torus2, OneFormVal E)) (hu : ContinuousOn u (Ioc 0 b))
    (U : ℝ → TestDual (OneFormVal E)) (hRep : ∀ s ∈ Ioc 0 b, IsRepresentedBy (U s) (u s))
    (hU : Tendsto (fun s => negHolderNorm (-κ) (U s)) (𝓝[>] 0) (𝓝 0))
    (hG : ContinuousOn G (Ioc 0 b)) (hGI : IntervalIntegrable (fun r => ‖G r‖) volume 0 b)
    (hu₂ : ∀ r ∈ Ioo 0 b, ContDiff ℝ 2 (u r ∘ torusProj))
    (hEq : ∀ r ∈ Ioo 0 b, ∃ P : C(Torus2, OneFormVal E),
      HasDerivAt u (P + G r) r ∧ ∀ x, P x = covLapCurv S act (B r) (u r) x)
    (x : Torus2) : u b x = ∫ r in 0..b, ∫ y, q r y b x (G r y) :=
  covariantCurvature_eq_duhamel_of_vanishing_kernel_action S act hSkew hb hbT hB hq
    u G hu hG hGI hu₂ hEq x (tendsto_integral_curvatureHeatKernel_of_zeroTrace
      S act hSkew hκ hκ₂ hb hbT (hB.1.mono (Set.prod_mono (Icc_subset_Icc_right hbT) Subset.rfl))
      hq u U hRep hU x)

end NegativeTrace

section BackgroundDifference

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A classical curvature solution has a time derivative in the space of continuous torus fields
on the open slab. -/
theorem exists_classical_curvatureField_norm_deriv (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B v : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hv : IsClassicalSolOn (fun t => covLapCurv S S.bracket (B t)) (Ioc 0 T) v) :
    ∃ Vc : ℝ → C(Torus2, OneFormVal 𝔤), ContinuousOn Vc (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, Vc t x = v t x) ∧
      (∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (Vc t ∘ torusProj)) ∧
      ∀ t ∈ Ioo 0 T, ∃ Q : C(Torus2, OneFormVal 𝔤),
        HasDerivAt Vc Q t ∧ ∀ x, Q x = covLapCurv S S.bracket (B t) (Vc t) x := by
  let I := Ioc (0 : ℝ) T
  let val : C(I × Torus2, OneFormVal 𝔤) := ⟨fun p => v p.1 p.2,
    continuous_torusLift_slab hv.1.continuousOn⟩
  let Vc (t : ℝ) : C(Torus2, OneFormVal 𝔤) := if ht : t ∈ I then val.curry ⟨t, ht⟩ else 0
  have hMap (t : ℝ) (ht : t ∈ I) : Vc t = val.curry ⟨t, ht⟩ := dite_eq_left ht
  have hVal (t : ℝ) (ht : t ∈ I) (x : Torus2) : Vc t x = v t x := by
    rw [hMap t ht]
    rfl
  have hVc : ContinuousOn Vc I := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact val.curry.continuous.congr fun t => (hMap t t.property).symm
  have hV₂ (t : ℝ) (ht : t ∈ I) : ContDiff ℝ 2 (Vc t ∘ torusProj) := by
    rw [show (Vc t : Torus2 → OneFormVal 𝔤) = v t from funext (hVal t ht)]
    exact (contDiff_torusLift_slice hv.1 ht).of_le (by simp)
  refine ⟨Vc, hVc, hVal, hV₂, ?_⟩
  intro t ht
  let a := t / 2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := half_lt_self ht.1
  have hab : a < T := hat.trans ht.2
  have hSub : Icc a T ⊆ I := fun _ hs => ⟨ha.trans_le hs.1, hs.2⟩
  have hBs := hB.1.mono (Set.prod_mono (Icc_subset_Icc_left ha.le) Subset.rfl)
  let D := curvedSlabDrift S.bracket B
  let c := curvedSlabPotential S S.bracket B
  have hD (j : Fin 2) := contDiffOn_curvedSlabDrift S.bracket hBs j
  have hc := contDiffOn_curvedSlabPotential S S.bracket hab hBs
  have hv' : IsClassicalSolOn (torusDivergenceHeatOperator D c) (Icc a T) v := by
    refine ⟨hv.1.mono (Set.prod_mono hSub Subset.rfl), ?_⟩
    intro r hr x
    have hrI : r ∈ Icc a T := interior_subset hr
    have hB₁ : ContDiff ℝ 1 (B r ∘ torusProj) :=
      (contDiff_torusLift_slice hBs hrI).of_le (by simp)
    have h₂ : ContDiff ℝ 2 (v r ∘ torusProj) :=
      (contDiff_torusLift_slice hv.1 (hSub hrI)).of_le (by simp)
    rw [torusDivergenceHeatOperator_curvedSlab_eq S S.bracket hB₁ h₂]
    exact hv.2 r (interior_mono hSub hr) x
  obtain ⟨Y, hY, hm⟩ := exists_isLiftedDivergenceHeatSlabMild_of_classical hab D c hD hc v hv'
  obtain ⟨Q, hQ, hQx⟩ := exists_hasDerivAt_heatSlabMild hab D c
    (fun j => (hD j).of_le (by simp)) (hc.of_le (by simp))
    (Y ⟨a, le_rfl, hab.le⟩) Y hm ⟨hat, ht.2⟩
  refine ⟨Q, hQ.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Icc_mem_nhds hat ht.2] with r hr
    rw [IccExtend_of_mem hab.le Y hr]
    exact ContinuousMap.ext fun x => (hVal r (hSub hr) x).trans (hY ⟨r, hr⟩ x).symm
  · intro x
    have hEq : Y ⟨t, hat.le, ht.2.le⟩ = Vc t :=
      ContinuousMap.ext fun y => (hY ⟨t, hat.le, ht.2.le⟩ y).trans
        (hVal t ⟨ht.1, ht.2.le⟩ y).symm
    have hB₁ : ContDiff ℝ 1 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hBs ⟨hat.le, ht.2.le⟩).of_le (by simp)
    have h := hQx x
    change Q x = torusDivergenceHeatOperator D c t (Y ⟨t, hat.le, ht.2.le⟩) x at h
    rw [hEq, torusDivergenceHeatOperator_curvedSlab_eq S S.bracket hB₁
      (hV₂ t ⟨ht.1, ht.2.le⟩)] at h
    exact h

private theorem torusPartial_sub_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Torus2 → E}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    torusPartial j (fun x => u x - v x) = fun x => torusPartial j u x - torusPartial j v x := by
  funext x
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hu' := hu.differentiable (by simp) y
  have hv' := hv.differentiable (by simp) y
  have h := hu'.hasFDerivAt.sub hv'.hasFDerivAt
  change HasFDerivAt ((fun x => u x - v x) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hu',
    torusPartial_torusProj hv', h.fderiv]
  rfl

private theorem contDiff_torusPartial_of_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Torus2 → E}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j u ∘ torusProj) := by
  have h := (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))
  rw [show torusPartial j u ∘ torusProj =
      (ContinuousLinearMap.apply ℝ E (Pi.single j 1)) ∘ fderiv ℝ (u ∘ torusProj) from
    funext fun y => torusPartial_torusProj (hu.differentiable (by simp) y) j]
  exact h

private theorem covLapCurv_sub_of_two (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {t : ℝ} (hB : ContDiff ℝ 1 (B t ∘ torusProj))
    {u v : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) (hv : ContDiff ℝ 2 (v ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket (B t) (fun y => u y - v y) x =
      covLapCurv S S.bracket (B t) u x - covLapCurv S S.bracket (B t) v x := by
  have hUV : ContDiff ℝ 2 ((fun y => u y - v y) ∘ torusProj) := hu.sub hv
  rw [← torusDivergenceHeatOperator_curvedSlab_eq S S.bracket hB hUV,
    ← torusDivergenceHeatOperator_curvedSlab_eq S S.bracket hB hu,
    ← torusDivergenceHeatOperator_curvedSlab_eq S S.bracket hB hv]
  have h₁ (j : Fin 2) := torusPartial_sub_of_contDiff (hu.of_le (by simp))
    (hv.of_le (by simp)) j
  have h₂ (j : Fin 2) := torusPartial_sub_of_contDiff
    (contDiff_torusPartial_of_two hu j) (contDiff_torusPartial_of_two hv j) j
  simp only [torusDivergenceHeatOperator, h₁, h₂, map_sub, Finset.sum_sub_distrib]
  abel

private theorem tendsto_negHolderNorm_sub_of_same_initial {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (U V : ℝ → TestDual (OneFormVal 𝔤))
    (hU : IsContNegHolderOn (-κ) (Icc 0 T) U) (hV : IsContNegHolderOn (-κ) (Icc 0 T) V)
    (hEq : U 0 = V 0) : Tendsto (fun s => negHolderNorm (-κ) (U s - V s)) (𝓝[>] 0) (𝓝 0) := by
  have hZ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hNear : Icc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)]
      with s hs hs'
    exact ⟨le_of_lt hs, le_of_lt hs'⟩
  have hMono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hNear)
  have hAdd := ((hU.2 0 hZ).mono_left hMono).add ((hV.2 0 hZ).mono_left hMono)
  simp only [zero_add] at hAdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAdd
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hNear] with s hs
  have hA := (hU.1 s hs).1.sub (hU.1 0 hZ).1
  have hB := (hV.1 s hs).1.sub (hV.1 0 hZ).1
  rw [show U s - V s = (U s - U 0) + -(V s - V 0) by rw [hEq]; abel]
  exact (negHolderNorm_add_le_of_isDistribution (neg_lt_zero.mpr hκ) hA hB.neg).trans_eq
    (by rw [negHolderNorm_neg])

/-- The difference between a background DeTurck perturbation and the
frozen covariant heat propagation of its same rough datum is the actual
covariant Duhamel term for the nonlinear background force. -/
theorem backgroundDeturck_remainder_eq_covariantDuhamel (S : YMHSetting n 𝔤 V)
    {κ T T₀ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T) (hTT : T ≤ T₀)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T₀ B q)
    {u₀ : TestDual (OneFormVal 𝔤)} {v : ℝ → Torus2 → OneFormVal 𝔤}
    (hv : IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v)
    (u G : ℝ → C(Torus2, OneFormVal 𝔤))
    (hu : ContinuousOn u (Ioc 0 T)) (hG : ContinuousOn G (Ioc 0 T))
    (hGI : IntervalIntegrable (fun s => ‖G s‖) volume 0 T)
    (U : ℝ → TestDual (OneFormVal 𝔤)) (hU : IsContNegHolderOn (-κ) (Icc 0 T) U)
    (hU₀ : U 0 = u₀) (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (U s) (u s))
    (hu₂ : ∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (u s ∘ torusProj))
    (hEq : ∀ s ∈ Ioo 0 T, ∃ P : C(Torus2, OneFormVal 𝔤),
      HasDerivAt u (P + G s) s ∧ ∀ x, P x = covLapCurv S S.bracket (B s) (u s) x)
    (hGval : ∀ s ∈ Ioc 0 T, ∀ y, G s y = backgroundDeturckForce S (B s) (u s) y)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (backgroundDeturckForce S (B s) (u s) y) := by
  obtain ⟨Vc, hVc, hVval, hV₂, hVD⟩ := exists_classical_curvatureField_norm_deriv S hB hv.1
  obtain ⟨Vt, hVt, hVt₀, hVrep⟩ := hv.2.1
  have hTTi : Ioc 0 T ⊆ Ioc 0 T₀ := Ioc_subset_Ioc_right hTT
  have hTTc : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc_right hTT
  have hVt' : IsContNegHolderOn (-κ) (Icc 0 T) Vt :=
    ⟨fun s hs => hVt.1 s (hTTc hs),
      fun s hs => (hVt.2 s (hTTc hs)).mono_left (nhdsWithin_mono s hTTc)⟩
  let w (s : ℝ) := u s - Vc s
  let W (s : ℝ) := U s - Vt s
  have hTr := tendsto_negHolderNorm_sub_of_same_initial hκ hT U Vt hU hVt' (hU₀.trans hVt₀.symm)
  have hW (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (W s) (w s) := by
    have hV : IsRepresentedBy (Vt s) (Vc s) := by
      rw [show (Vc s : Torus2 → OneFormVal 𝔤) = v s from funext (hVval s (hTTi hs))]
      exact hVrep s (hTTi hs)
    dsimp only [W, w]
    rw [(hRep s hs).testDual_eq (isRepresentedBy_torusContinuousTestDual (u s)),
      hV.testDual_eq (isRepresentedBy_torusContinuousTestDual (Vc s)), ← map_sub]
    exact isRepresentedBy_torusContinuousTestDual _
  have hWD (s : ℝ) (hs : s ∈ Ioo 0 T) : ∃ P : C(Torus2, OneFormVal 𝔤),
      HasDerivAt w (P + G s) s ∧ ∀ x, P x = covLapCurv S S.bracket (B s) (w s) x := by
    obtain ⟨P, hPD, hP⟩ := hEq s hs
    obtain ⟨Q, hQD, hQ⟩ := hVD s (Ioo_subset_Ioo_right hTT hs)
    have hs' : s ∈ Ioc 0 T := Ioo_subset_Ioc_self hs
    refine ⟨P - Q, ?_, fun x => ?_⟩
    · have h := hPD.sub hQD
      rwa [show P + G s - Q = (P - Q) + G s by abel] at h
    · change P x - Q x = covLapCurv S S.bracket (B s) (fun y => u s y - Vc s y) x
      rw [hP, hQ, covLapCurv_sub_of_two S
        ((contDiff_torusLift_slice hB.1 (hTTc (Ioc_subset_Icc_self hs'))).of_le (by simp))
        (hu₂ s hs') (hV₂ s (hTTi hs'))]
  have hSub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hSub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hGIt := hGI.mono_set (show [[(0 : ℝ), t]] ⊆ [[0, T]] by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2)
  have h := covariantCurvature_eq_duhamel_of_zero_negHolderTrace S S.bracket S.inner_bracket_left
    hκ hκ₂ ht.1 (ht.2.trans hTT) hB hq w G ((hu.sub (hVc.mono hTTi)).mono hSub) W
    (fun s hs => hW s (hSub hs)) hTr (hG.mono hSub) hGIt (fun r hr =>
      (hu₂ r (hSub (Ioo_subset_Ioc_self hr))).sub (hV₂ r (hTTi (hSub (Ioo_subset_Ioc_self hr)))))
    (fun r hr => hWD r (hSub' hr)) x
  change u t x - Vc t x = _ at h
  rw [hVval t (hTTi ht) x] at h
  refine h.trans (intervalIntegral.integral_congr_Ioo_of_le ht.1.le fun s hs => ?_)
  apply integral_congr_ae
  exact Eventually.of_forall fun y =>
    congrArg (q s y t x) (hGval s (hSub (Ioo_subset_Ioc_self hs)) y)

end BackgroundDifference

end YangMillsGlobal
