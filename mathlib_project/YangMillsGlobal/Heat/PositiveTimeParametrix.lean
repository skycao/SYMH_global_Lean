/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Analysis.TorusC1
public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
public import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Analysis.VolterraWeight
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Contracting

/-! # The positive-time flat heat derivative and its Volterra integral -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

local instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem contDiff_torusHeatKernel_comp_torusProj {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (torusHeatKernel t ∘ torusProj) := by
  have h : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (t, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp
    ((contDiffOn_torusHeatKernel_lift.of_le (by simp)).comp h.contDiffOn fun _ _ =>
      ⟨ht, mem_univ _⟩)

private noncomputable def torusHeatKernelGradient (t : ℝ) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 2, torusPartial j (torusHeatKernel t) x • ContinuousLinearMap.proj j

private theorem torusHeatKernelGradient_apply (t : ℝ) (x : Torus2) (v : Fin 2 → ℝ) :
    torusHeatKernelGradient t x v = ∑ j : Fin 2, v j * torusPartial j (torusHeatKernel t) x := by
  simp only [torusHeatKernelGradient, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private theorem torusHeatKernelGradient_apply_single (t : ℝ) (x : Torus2) (j : Fin 2) :
    torusHeatKernelGradient t x (Pi.single j 1) = torusPartial j (torusHeatKernel t) x := by
  rw [torusHeatKernelGradient_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private theorem hasFDerivAt_torusHeatKernel {t : ℝ} (ht : 0 < t) (x : Fin 2 → ℝ) :
    HasFDerivAt (torusHeatKernel t ∘ torusProj) (torusHeatKernelGradient t (torusProj x)) x := by
  have h := (contDiff_torusHeatKernel_comp_torusProj ht).differentiable (by simp) x
  apply h.hasFDerivAt.congr_fderiv
  ext v
  simp only [torusHeatKernelGradient_apply, torusPartial_torusProj h, ← smul_eq_mul,
    ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem continuous_torusHeatKernelGradient {t : ℝ} (ht : 0 < t) :
    Continuous (torusHeatKernelGradient t) := by
  unfold torusHeatKernelGradient
  exact continuous_finsetSum _ fun j _ =>
    (continuous_torusPartial (contDiff_torusHeatKernel_comp_torusProj ht) j).smul continuous_const

private theorem continuous_torusPartial_torusHeatKernel_pos (j : Fin 2) :
    Continuous (fun q : Ioi (0 : ℝ) × Torus2 => torusPartial j (torusHeatKernel q.1) q.2) := by
  apply continuous_torusLift_slab (f := fun t x => torusPartial j (torusHeatKernel t) x)
  let v : ℝ × (Fin 2 → ℝ) := (0, Pi.single j 1)
  have hOpen := (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).prod
    (isOpen_univ : IsOpen (univ : Set (Fin 2 → ℝ)))
  have hD := contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen hOpen (by simp)
  refine (hD.clm_apply (continuousOn_const (c := v))).congr ?_
  rintro ⟨s, x⟩ hs
  have hWithin := contDiffOn_torusHeatKernel_lift.differentiableOn (by simp) (s, x) hs
  have h := hWithin.differentiableAt (hOpen.mem_nhds hs)
  have hslice : HasFDerivAt (fun z : Fin 2 → ℝ => (s, z))
      (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)) x := by
    have hinr := (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt (x := x)
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      hinr.const_add (s, 0)
  have hcomp := h.hasFDerivAt.comp x hslice
  change HasFDerivAt (torusHeatKernel s ∘ torusProj) _ x at hcomp
  dsimp only
  rw [torusPartial_torusProj hcomp.differentiableAt, hcomp.fderiv]
  rfl

private theorem integral_torus_eq_period_cell (g : Torus2 → ℝ) (hg : Continuous g) :
    (∫ x, g x) = ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      g (torusProj ![x, y]) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e (volume : Measure Torus2) (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let G : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℝ :=
    fun z => g ![z.1, z.2]
  have hG : Continuous G := by
    apply hg.comp
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have hIG : Integrable G (volume.prod volume) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : g = G ∘ e := by
    funext x
    congr 1
    ext j
    fin_cases j <;> rfl
  conv_lhs => rw [hcomp, Function.comp_def, he.integral_comp' G, integral_prod G hIG]
  simp_rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  apply congrArg g
  ext j
  fin_cases j <;> rfl

private theorem torusPartial_torusHeatKernel_cell_first {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    torusPartial 0 (torusHeatKernel t) (torusProj ![x, y]) =
      iteratedDeriv 1 (fun u => iteratedDeriv 0
        (fun v => torusHeatKernel t (torusProj ![u, v])) y) x := by
  have hcurve : HasDerivAt (fun u : ℝ => ![u, y])
      (Pi.single (0 : Fin 2) (1 : ℝ)) x := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y
  have h := (hasFDerivAt_torusHeatKernel ht ![x, y]).comp_hasDerivAt x hcurve
  rw [torusHeatKernelGradient_apply_single] at h
  simpa only [iteratedDeriv_one, iteratedDeriv_zero, Function.comp_def] using h.deriv.symm

private theorem torusPartial_torusHeatKernel_cell_second {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    torusPartial 1 (torusHeatKernel t) (torusProj ![x, y]) =
      iteratedDeriv 0 (fun u => iteratedDeriv 1
        (fun v => torusHeatKernel t (torusProj ![u, v])) y) x := by
  have hcurve : HasDerivAt (fun v : ℝ => ![x, v])
      (Pi.single (1 : Fin 2) (1 : ℝ)) y := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  have h := (hasFDerivAt_torusHeatKernel ht ![x, y]).comp_hasDerivAt y hcurve
  rw [torusHeatKernelGradient_apply_single] at h
  simpa only [iteratedDeriv_one, iteratedDeriv_zero, Function.comp_def] using h.deriv.symm

/-- The torus first derivative has the inverse square-root scaling in the
unnormalized torus volume, for each coordinate and every positive delay. -/
theorem exists_integral_norm_torusPartial_torusHeatKernel_le (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t →
      (∫ x : Torus2, ‖torusPartial j (torusHeatKernel t) x‖) ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  fin_cases j
  · obtain ⟨C, hC, hb⟩ := exists_integral_norm_iteratedDeriv_torusHeatKernel_le 1 0
    refine ⟨C, hC, fun t ht => ?_⟩
    change (∫ x : Torus2, ‖torusPartial 0 (torusHeatKernel t) x‖) ≤ _
    rw [integral_torus_eq_period_cell _ (continuous_torusPartial
      (contDiff_torusHeatKernel_comp_torusProj ht) 0).norm]
    simp_rw [torusPartial_torusHeatKernel_cell_first ht]
    simpa only [Nat.cast_one, Nat.cast_zero, add_zero, neg_div] using hb t ht
  · obtain ⟨C, hC, hb⟩ := exists_integral_norm_iteratedDeriv_torusHeatKernel_le 0 1
    refine ⟨C, hC, fun t ht => ?_⟩
    change (∫ x : Torus2, ‖torusPartial 1 (torusHeatKernel t) x‖) ≤ _
    rw [integral_torus_eq_period_cell _ (continuous_torusPartial
      (contDiff_torusHeatKernel_comp_torusProj ht) 1).norm]
    simp_rw [torusPartial_torusHeatKernel_cell_second ht]
    simpa only [Nat.cast_one, Nat.cast_zero, zero_add, neg_div] using hb t ht

private theorem norm_torusHeatKernelGradient_le (t : ℝ) (x : Torus2) :
    ‖torusHeatKernelGradient t x‖ ≤ ∑ j : Fin 2, ‖torusPartial j (torusHeatKernel t) x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => norm_nonneg _)
  intro v
  rw [torusHeatKernelGradient_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private theorem exists_integral_norm_torusHeatKernelGradient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t →
      (∫ x : Torus2, ‖torusHeatKernelGradient t x‖) ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  choose C hC hbound using exists_integral_norm_torusPartial_torusHeatKernel_le
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun t ht => ?_⟩
  have hI (j : Fin 2) : Integrable (fun x => ‖torusPartial j (torusHeatKernel t) x‖) := by
    have h := continuous_torusPartial (contDiff_torusHeatKernel_comp_torusProj ht) j
    exact h.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x : Torus2, ∑ j : Fin 2, ‖torusPartial j (torusHeatKernel t) x‖ :=
      integral_mono ((continuous_torusHeatKernelGradient ht).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ fun j _ => hI j)
        (norm_torusHeatKernelGradient_le t)
    _ = ∑ j : Fin 2, ∫ x : Torus2, ‖torusPartial j (torusHeatKernel t) x‖ :=
      integral_finsetSum _ fun j _ => hI j
    _ ≤ (∑ j : Fin 2, C j) * t ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hbound j t ht

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integrated first derivative of the flat kernel, in the output variable. -/
noncomputable def flatHeatSpatialGradient (t : ℝ) (f : C(Torus2, E)) (x : Torus2) :
    (Fin 2 → ℝ) →L[ℝ] E :=
  ∫ y : Torus2, (torusHeatKernelGradient t (x - y)).smulRight (f y)

omit [CompleteSpace E] in
private theorem continuous_flatHeatSpatialGradient_slice {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) :
    Continuous (flatHeatSpatialGradient t f) := by
  have hK : Continuous (fun q : Torus2 × Torus2 => torusHeatKernelGradient t (q.1 - q.2)) :=
    (continuous_torusHeatKernelGradient ht).comp (continuous_fst.sub continuous_snd)
  have hf : Continuous (fun q : Torus2 × Torus2 => f q.2) := f.continuous.comp continuous_snd
  have hG : Continuous (fun q : Torus2 × Torus2 =>
      (torusHeatKernelGradient t (q.1 - q.2)).smulRight (f q.2)) :=
    (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E).continuous₂.comp (hK.prodMk hf)
  unfold flatHeatSpatialGradient
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
      (f := fun x y => (torusHeatKernelGradient t (x - y)).smulRight (f y))
      hG (isCompact_univ : IsCompact (univ : Set Torus2)))

private theorem torusProj_sub (x y : Fin 2 → ℝ) :
    torusProj (x - y) = torusProj x - torusProj y := by
  ext j
  exact AddCircle.coe_sub (2 * Real.pi) (x j) (y j)

omit [CompleteSpace E] in
private theorem continuous_flatHeatGradientIntegrand {t : ℝ} (ht : 0 < t) (f : C(Torus2, E))
    (x : Torus2) :
    Continuous (fun y : Torus2 => (torusHeatKernelGradient t (x - y)).smulRight (f y)) :=
  (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) E).continuous₂.comp
      (((continuous_torusHeatKernelGradient ht).comp
        (continuous_const.sub continuous_id)).prodMk f.continuous)

/-- Differentiating the flat evolution at positive time places the spatial derivative on
the kernel. The datum only needs to be continuous. -/
theorem hasFDerivAt_flatHeatEvolution_space {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) (x : Fin 2 → ℝ) :
    HasFDerivAt (flatHeatEvolution t f ∘ torusProj)
      (flatHeatSpatialGradient t f (torusProj x)) x := by
  let F (z : Fin 2 → ℝ) (y : Torus2) := torusHeatKernel t (torusProj z - y) • f y
  let F' (z : Fin 2 → ℝ) (y : Torus2) :=
    (torusHeatKernelGradient t (torusProj z - y)).smulRight (f y)
  have hF (z : Fin 2 → ℝ) : Continuous (F z) :=
    ((continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)).smul f.continuous
  have hD (z : Fin 2 → ℝ) (y : Torus2) : HasFDerivAt (F · y) (F' z y) z := by
    obtain ⟨w, rfl⟩ := torusProj_surjective y
    have hshift : HasFDerivAt (fun p : Fin 2 → ℝ => p - w)
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) z := (hasFDerivAt_id z).sub_const w
    have h := ((hasFDerivAt_torusHeatKernel ht (z - w)).comp z hshift).smul_const (f (torusProj w))
    simpa only [F, F', Function.comp_def, torusProj_sub, ContinuousLinearMap.comp_id] using h
  obtain ⟨M, hM⟩ :=
    (isCompact_univ : IsCompact (univ : Set Torus2)).exists_bound_of_continuousOn
      (continuous_torusHeatKernelGradient ht).continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg (torusHeatKernelGradient t 0)).trans (hM 0 (mem_univ _))
  have hbound (z : Fin 2 → ℝ) (y : Torus2) : ‖F' z y‖ ≤ M * ‖f‖ := by
    rw [show F' z y = (torusHeatKernelGradient t (torusProj z - y)).smulRight (f y) from rfl,
      ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hM _ (mem_univ _)) (f.norm_coe_le_norm y) (norm_nonneg _) hM₀
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Torus2)) (s := Set.univ) (x₀ := x) (F := F) (F' := F')
    (bound := fun _ => M * ‖f‖)
    univ_mem (Eventually.of_forall fun z => (hF z).aestronglyMeasurable)
    ((hF x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (continuous_flatHeatGradientIntegrand ht f (torusProj x)).aestronglyMeasurable
    (Eventually.of_forall fun y z _ => hbound z y) (integrable_const _)
    (Eventually.of_forall fun y z _ => hD z y)
  change HasFDerivAt (fun z => flatHeatEvolution t f (torusProj z)) _ x
  simp_rw [flatHeatEvolution_apply_pos_kernel_sub ht]
  exact h

/-- Convolution with a differentiated flat kernel, with zero used for nonpositive
delay. This choice of value at delay zero is immaterial to the time integral. -/
noncomputable def flatHeatEvolutionPartial (j : Fin 2) (t : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  if ht : 0 < t then
    torusConvolutionCLM
      ⟨torusPartial j (torusHeatKernel t),
        continuous_torusPartial (contDiff_torusHeatKernel_comp_torusProj ht) j⟩
  else 0

theorem flatHeatEvolutionPartial_apply_pos (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (f : C(Torus2, E)) (x : Torus2) :
    flatHeatEvolutionPartial j t f x =
      ∫ y : Torus2, torusPartial j (torusHeatKernel t) (x - y) • f y := by
  rw [flatHeatEvolutionPartial, dite_eq_left ht, torusConvolutionCLM_apply]
  change (∫ y : Torus2, torusPartial j (torusHeatKernel t) y • f (x - y)) = _
  rw [← integral_sub_left_eq_self
    (fun y : Torus2 => torusPartial j (torusHeatKernel t) y • f (x - y)) volume x]
  simp only [sub_sub_cancel]

private theorem flatHeatSpatialGradient_single (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (f : C(Torus2, E)) (x : Torus2) :
    flatHeatSpatialGradient t f x (Pi.single j 1) = flatHeatEvolutionPartial j t f x := by
  have hI := (continuous_flatHeatGradientIntegrand ht f x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [flatHeatSpatialGradient, ContinuousLinearMap.integral_apply hI,
    flatHeatEvolutionPartial_apply_pos j ht]
  simp only [ContinuousLinearMap.smulRight_apply, torusHeatKernelGradient_apply_single]

theorem flatHeatEvolutionPartial_eq_torusPartial (j : Fin 2) {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) (x : Torus2) :
    flatHeatEvolutionPartial j t f x = torusPartial j (flatHeatEvolution t f) x := by
  obtain ⟨z, rfl⟩ := torusProj_surjective x
  have h := hasFDerivAt_flatHeatEvolution_space ht f z
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, flatHeatSpatialGradient_single j ht]

/-- For a continuously differentiable datum, moving its partial derivative onto the
flat heat kernel gives the same differentiated convolution. This is the spatial
integration-by-parts step from the classical Duhamel formula to divergence form. -/
theorem flatHeatEvolution_torusPartial_eq (j : Fin 2) {t : ℝ≥0} (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    flatHeatEvolution t ⟨torusPartial j f, continuous_torusPartial hf j⟩ =
      flatHeatEvolutionPartial j t f := by
  ext x
  obtain ⟨a, rfl⟩ := torusProj_surjective x
  let K (y : Torus2) := torusHeatKernel t (torusProj a - y)
  have hK : ContDiff ℝ 1 (K ∘ torusProj) := by
    have hShift : ContDiff ℝ 1 (fun y : Fin 2 → ℝ => a - y) := contDiff_const.sub contDiff_id
    simpa only [K, Function.comp_def, torusProj_sub] using
      (contDiff_torusHeatKernel_comp_torusProj ht).comp hShift
  have hPartial (y : Torus2) :
      torusPartial j K y = -torusPartial j (torusHeatKernel t) (torusProj a - y) := by
    obtain ⟨b, rfl⟩ := torusProj_surjective y
    have hShift : HasFDerivAt (fun q : Fin 2 → ℝ => a - q)
        (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) b := (hasFDerivAt_id b).const_sub a
    have h := (hasFDerivAt_torusHeatKernel ht (a - b)).comp b hShift
    have hD : HasFDerivAt (K ∘ torusProj)
        ((torusHeatKernelGradient t (torusProj (a - b))).comp
          (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) b := by
      simpa only [K, Function.comp_def, torusProj_sub] using h
    rw [torusPartial_torusProj hD.differentiableAt, hD.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg,
      torusHeatKernelGradient_apply_single, torusProj_sub]
  have hParts := integral_torusPartial_smul_eq_neg hK hf j
  simp_rw [hPartial, neg_smul, integral_neg] at hParts
  rw [flatHeatEvolution_apply_pos_kernel_sub ht, flatHeatEvolutionPartial_apply_pos j ht]
  exact (neg_injective hParts).symm

/-- The \(L^1\) kernel estimate yields the operator-norm bound in the continuous norm. -/
theorem exists_norm_flatHeatEvolutionPartial_le (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖flatHeatEvolutionPartial (E := E) j t‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_norm_torusPartial_torusHeatKernel_le j
  refine ⟨C, hC, fun t ht => ?_⟩
  unfold flatHeatEvolutionPartial
  rw [dite_eq_left ht]
  exact (norm_torusConvolutionCLM_le _).trans (hbound t ht)

private noncomputable def torusConvolutionKernelCLM :
    C(Torus2, ℝ) →L[ℝ] C(Torus2, E) →L[ℝ] C(Torus2, E) := by
  let L : C(Torus2, ℝ) →ₗ[ℝ] C(Torus2, E) →L[ℝ] C(Torus2, E) :=
    { toFun := torusConvolutionCLM
      map_add' := by
        intro k l
        ext f x
        change torusConvolutionCLM (k + l) f x =
          torusConvolutionCLM k f x + torusConvolutionCLM l f x
        simp only [torusConvolutionCLM_apply, torusConvolution, ContinuousMap.add_apply, add_smul]
        have hf : Continuous (fun y : Torus2 => f (x - y)) :=
          f.continuous.comp (continuous_const.sub continuous_id)
        have hI (k : C(Torus2, ℝ)) : Integrable (fun y => k y • f (x - y)) :=
          (k.continuous.smul hf).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact integral_add (hI k) (hI l)
      map_smul' := by
        intro c k
        ext f x
        change torusConvolutionCLM (c • k) f x = c • torusConvolutionCLM k f x
        simp only [torusConvolutionCLM_apply, torusConvolution, ContinuousMap.smul_apply,
          smul_eq_mul, mul_smul, integral_smul] }
  refine L.mkContinuous ((volume : Measure Torus2).real univ) fun k => ?_
  change ‖torusConvolutionCLM (E := E) k‖ ≤ _
  refine (norm_torusConvolutionCLM_le k).trans ?_
  calc
    _ ≤ ∫ _ : Torus2, ‖k‖ :=
      integral_mono (k.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) k.norm_coe_le_norm
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- The differentiated flat convolution depends continuously on the positive delay in
operator norm. -/
theorem continuous_flatHeatEvolutionPartial (j : Fin 2) :
    Continuous (fun t : Ioi (0 : ℝ) => flatHeatEvolutionPartial (E := E) j t) := by
  let K (t : Ioi (0 : ℝ)) : C(Torus2, ℝ) :=
    ⟨torusPartial j (torusHeatKernel t),
      continuous_torusPartial (contDiff_torusHeatKernel_comp_torusProj t.property) j⟩
  have hK : Continuous K :=
    ContinuousMap.continuous_of_continuous_uncurry K (continuous_torusPartial_torusHeatKernel_pos j)
  apply (torusConvolutionKernelCLM.continuous.comp hK).congr
  intro t
  change torusConvolutionKernelCLM (K t) = flatHeatEvolutionPartial j t
  have ht : 0 < (t : ℝ) := t.property
  rw [flatHeatEvolutionPartial, dite_eq_left ht, torusConvolutionKernelCLM]
  rfl

/-- Strong continuity of the differentiated heat operator jointly in the positive delay
and the continuous input field. -/
theorem continuous_flatHeatEvolutionPartial_apply (j : Fin 2) :
    Continuous (fun q : Ioi (0 : ℝ) × C(Torus2, E) => flatHeatEvolutionPartial j q.1 q.2) :=
  ((continuous_flatHeatEvolutionPartial j).comp continuous_fst).clm_apply continuous_snd

/-- Positive-time flat evolution as an element of the complete periodic \(C^1\) space. -/
noncomputable def flatHeatEvolutionC1 (t : ℝ≥0) (ht : (0 : ℝ) < t)
    (f : C(Torus2, E)) : torusC1Submodule E :=
  ⟨(flatHeatEvolution t f,
      ⟨flatHeatSpatialGradient t f, continuous_flatHeatSpatialGradient_slice ht f⟩),
    hasFDerivAt_flatHeatEvolution_space ht f⟩

@[simp]
theorem flatHeatEvolutionC1_fst (t : ℝ≥0) (ht : (0 : ℝ) < t) (f : C(Torus2, E)) :
    (flatHeatEvolutionC1 t ht f).1.1 = flatHeatEvolution t f := by unfold flatHeatEvolutionC1; rfl

theorem flatHeatEvolutionC1_snd_apply (t : ℝ≥0) (ht : (0 : ℝ) < t) (f : C(Torus2, E))
    (x : Torus2) : (flatHeatEvolutionC1 t ht f).1.2 x = flatHeatSpatialGradient t f x := by
  unfold flatHeatEvolutionC1
  rfl

omit [CompleteSpace E] in
private theorem norm_flatHeatSpatialGradient_le {t : ℝ} (ht : 0 < t) (f : C(Torus2, E))
    (x : Torus2) :
    ‖flatHeatSpatialGradient t f x‖ ≤ (∫ y : Torus2, ‖torusHeatKernelGradient t y‖) * ‖f‖ := by
  have hI := (continuous_flatHeatGradientIntegrand ht f x).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hG : Integrable (fun y => ‖torusHeatKernelGradient t (x - y)‖) :=
    (((continuous_torusHeatKernelGradient ht).comp
      (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold flatHeatSpatialGradient
  calc
    _ ≤ ∫ y : Torus2, ‖(torusHeatKernelGradient t (x - y)).smulRight (f y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : Torus2, ‖torusHeatKernelGradient t (x - y)‖ * ‖f‖ :=
      integral_mono hI.norm (hG.mul_const _) fun y => by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (norm_nonneg _)
    _ = _ := by
      rw [integral_mul_const, integral_sub_left_eq_self
        (fun y : Torus2 => ‖torusHeatKernelGradient t y‖) volume x]

/-- Quantitative \(C^0\)-to-\(C^1\) smoothing in the complete periodic space. -/
theorem exists_norm_flatHeatEvolutionC1_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0) (ht : (0 : ℝ) < t) (f : C(Torus2, E)),
      ‖flatHeatEvolutionC1 t ht f‖ ≤ (1 + C * (t : ℝ) ^ (-(1 / 2 : ℝ))) * ‖f‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_norm_torusHeatKernelGradient_le
  refine ⟨C, hC, fun t ht f => ?_⟩
  have hWt : 0 ≤ C * (t : ℝ) ^ (-(1 / 2 : ℝ)) := mul_nonneg hC (Real.rpow_nonneg t.2 _)
  have h0 : ‖flatHeatEvolution t f‖ ≤ ‖f‖ := by
    calc
      _ ≤ ‖flatHeatEvolution (E := E) t‖ * ‖f‖ := (flatHeatEvolution t).le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (norm_flatHeatEvolution_le_one t) (norm_nonneg _)
      _ = _ := one_mul _
  have h1 : ‖(flatHeatEvolutionC1 t ht f).1.2‖ ≤ (C * (t : ℝ) ^ (-(1 / 2 : ℝ))) * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hWt (norm_nonneg _))).mpr
    intro x
    rw [flatHeatEvolutionC1_snd_apply]
    exact (norm_flatHeatSpatialGradient_le ht f x).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))
  change max ‖flatHeatEvolution t f‖ ‖(flatHeatEvolutionC1 t ht f).1.2‖ ≤ _
  apply max_le
  · exact h0.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Smoothing

section Volterra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- One weighted heat contribution to the mild equation. Its argument is the already weighted
coefficient product at the integration time. -/
@[expose] noncomputable def weightedHeatVolterraIntegral (K : ℝ → V →L[ℝ] V)
    (rate a : ℝ) (f : ℝ → V) (t : ℝ) : V :=
  ∫ s in a..t, Real.exp (-(rate * (t - s))) • K (t - s) (f s)

omit [CompleteSpace V] in
@[simp]
theorem weightedHeatVolterraIntegral_initial (K : ℝ → V →L[ℝ] V)
    (rate a : ℝ) (f : ℝ → V) : weightedHeatVolterraIntegral K rate a f a = 0 := by
  simp [weightedHeatVolterraIntegral]

omit [CompleteSpace V] in
/-- A weakly singular heat contribution is continuous up to both ends of the slab.
Changing to the delay variable fixes the location of the singularity at zero. -/
theorem continuousOn_weightedHeatVolterraIntegral {K : ℝ → V →L[ℝ] V}
    (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ r : ℝ, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    {rate a b : ℝ} (hRate : 0 ≤ rate) (hab : a ≤ b) {f : ℝ → V} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hfBound : ∀ t, ‖f t‖ ≤ M) :
    ContinuousOn (weightedHeatVolterraIntegral K rate a f) (Icc a b) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (b - a))
  let B (r : ℝ) := C * (1 + r ^ (-(1 / 2 : ℝ))) * M
  let G (t r : ℝ) := Real.exp (-(rate * r)) • K r (f (t - r))
  let F (t : ℝ) := (Iic (t - a)).indicator (G t)
  have hB : Integrable B μ := by
    have hp : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (b - a) :=
      intervalIntegrable_const
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hab)).mp
      (((h1.add hp).const_mul C).mul_const M)
  have hPos (t : ℝ) : ContinuousOn (G t) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hr : Continuous (fun r : Ioi (0 : ℝ) => (r : ℝ)) := continuous_subtype_val
    have hg := hK.comp (continuous_id.prodMk (hf.comp ((continuous_const (y := t)).sub hr)))
    have he := Real.continuous_exp.comp (((continuous_const (y := rate)).mul hr).neg)
    change Continuous (fun r : Ioi (0 : ℝ) => G t r)
    simpa only [G, Function.comp_def, Function.comp_apply, id_eq, Pi.smul_def',
      Pi.sub_def, Pi.neg_def, Pi.mul_def] using
      he.smul hg
  have hμ : μ ≤ (volume : Measure ℝ).restrict (Ioi 0) :=
    Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  have hMeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    ((hPos t).aestronglyMeasurable measurableSet_Ioi).mono_measure hμ
      |>.indicator measurableSet_Iic
  have hGbound (t : ℝ) {r : ℝ} (hr : 0 < r) : ‖G t r‖ ≤ B r := by
    have he : ‖Real.exp (-(rate * r))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hRate hr.le))
    unfold G
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ((K r).le_opNorm _ |>.trans ?_)
    exact mul_le_mul (hbound r hr) (hfBound (t - r)) (norm_nonneg _)
      (mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _)))
  have hFbound (t : ℝ) : ∀ᵐ r ∂μ, ‖F t r‖ ≤ B r := by
    filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioc (a := 0) (b := b - a))]
      with r hr
    by_cases hm : r ∈ Iic (t - a)
    · simpa only [F, indicator_of_mem hm] using hGbound t hr.1
    · change ‖(Iic (t - a)).indicator (G t) r‖ ≤ B r
      rw [indicator_of_notMem hm, norm_zero]
      exact mul_nonneg (mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg hr.1.le _))) hM
  have hI : Continuous (fun t : ℝ => ∫ r, F t r ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_dominated
      (Eventually.of_forall hMeas) (Eventually.of_forall hFbound) hB
    have hneVol : ∀ᵐ r : ℝ ∂volume, r ≠ t - a := by simp [ae_iff]
    have hne : ∀ᵐ r ∂μ, r ≠ t - a := ae_mono Measure.restrict_le_self hneVol
    filter_upwards [hne] with r hr
    have hG : Continuous (fun u : ℝ => G u r) :=
      continuous_const.smul ((K r).continuous.comp (hf.comp (continuous_id.sub continuous_const)))
    have htime : Continuous (fun u : ℝ => u - a) := continuous_id.sub continuous_const
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hnear : ∀ᶠ u in 𝓝 t, r < u - a := htime.continuousAt.tendsto (Ioi_mem_nhds hlt)
      apply hG.continuousAt.congr_of_eventuallyEq
      filter_upwards [hnear] with u hu
      exact indicator_of_mem (show r ∈ Iic (u - a) from hu.le) _
    · have hnear : ∀ᶠ u in 𝓝 t, u - a < r := htime.continuousAt.tendsto (Iio_mem_nhds hgt)
      apply (continuousAt_const (y := (0 : V))).congr_of_eventuallyEq
      filter_upwards [hnear] with u hu
      exact indicator_of_notMem (show r ∉ Iic (u - a) from not_le.mpr hu) _
  refine hI.continuousOn.congr ?_
  intro t ht
  have hset : Iic (t - a) ∩ Ioc 0 (b - a) = Ioc 0 (t - a) := by
    ext r
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h =>
      ⟨h.2, h.1, h.2.trans (sub_le_sub_right ht.2 a)⟩⟩
  calc
    weightedHeatVolterraIntegral K rate a f t = ∫ s in a..t, G t (t - s) := by
      unfold weightedHeatVolterraIntegral G
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [show t - (t - s) = s by ring]
    _ = ∫ r in 0..(t - a), G t r := by rw [intervalIntegral.integral_comp_sub_left, sub_self]
    _ = ∫ r, F t r ∂μ := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr ht.1)]
      change (∫ r in Ioc 0 (t - a), G t r) = ∫ r, (Iic (t - a)).indicator (G t) r
        ∂((volume : Measure ℝ).restrict (Ioc 0 (b - a)))
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset]

omit [CompleteSpace V] in
private theorem aestronglyMeasurable_weightedHeatVolterraIntegrand
    {K : ℝ → V →L[ℝ] V} (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {rate a t : ℝ} {f : ℝ → V} (hf : Continuous f) :
    AEStronglyMeasurable (fun s => Real.exp (-(rate * (t - s))) • K (t - s) (f s))
      (volume.restrict (Ioc a t)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  rw [continuousOn_iff_continuous_domRestrict]
  have hlag : Continuous (fun s : Ioo a t => t - (s : ℝ)) :=
    continuous_const.sub continuous_subtype_val
  have hpos (s : Ioo a t) : 0 < t - (s : ℝ) := sub_pos.mpr s.property.2
  have hPair := (hlag.subtype_mk hpos).prodMk (hf.comp continuous_subtype_val)
  have hExp := Real.continuous_exp.comp (((continuous_const (y := rate)).mul hlag).neg)
  have hEval := hK.comp hPair
  change Continuous (fun s : Ioo a t => K (t - (s : ℝ)) (f s)) at hEval
  change Continuous (fun s : Ioo a t =>
    Real.exp (-(rate * (t - (s : ℝ)))) • K (t - (s : ℝ)) (f s))
  simpa only [Function.comp_def, Function.comp_apply, Pi.smul_def', Pi.neg_def, Pi.mul_def] using
    hExp.smul hEval

/-- A single exponential rate makes any such heat contribution arbitrarily small
in the supremum norm, uniformly for all forward intervals. The time integral exists
even when the kernel diverges at zero delay. -/
theorem exists_rate_weightedHeatVolterraIntegral_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ {K : ℝ → V →L[ℝ] V},
      Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2) →
      (∀ r : ℝ, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ)))) →
      ∀ {a t M : ℝ}, a ≤ t → 0 ≤ M →
      ∀ {f : ℝ → V}, Continuous f → (∀ s ∈ Ioo a t, ‖f s‖ ≤ M) →
      (IntervalIntegrable (fun s => Real.exp (-(rate * (t - s))) • K (t - s) (f s)) volume a t) ∧
        ‖weightedHeatVolterraIntegral K rate a f t‖ ≤ M * ε := by
  obtain ⟨rate, hRate, hest⟩ := exists_norm_intervalIntegral_le_of_weakly_singular (E := V) hC hε
  refine ⟨rate, hRate, ?_⟩
  intro K hK hbound a t M hat hM f hf hfBound
  apply hest a t hat M hM _ (aestronglyMeasurable_weightedHeatVolterraIntegrand hK hf)
  intro s hs
  have hr := sub_pos.mpr hs.2
  have hE := (Real.exp_pos (-(rate * (t - s)))).le
  have hCr : 0 ≤ C * (1 + (t - s) ^ (-(1 / 2 : ℝ))) :=
    mul_nonneg hC (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _))
  rw [norm_smul, Real.norm_of_nonneg hE]
  calc
    _ ≤ Real.exp (-(rate * (t - s))) * (‖K (t - s)‖ * ‖f s‖) :=
      mul_le_mul_of_nonneg_left ((K (t - s)).le_opNorm _) hE
    _ ≤ Real.exp (-(rate * (t - s))) * ((C * (1 + (t - s) ^ (-(1 / 2 : ℝ)))) * M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hbound (t - s) hr) (hfBound s hs) (norm_nonneg _) hCr) hE
    _ = _ := by ring

/-- Weighted Volterra integration on continuous paths is a bounded linear operator.
The weight can be chosen uniformly across all kernels with the same majorant. -/
theorem exists_weightedHeatVolterraCLM {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ {K : ℝ → V →L[ℝ] V},
      Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2) →
      (∀ r : ℝ, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ)))) →
      ∀ {a b : ℝ} (hab : a ≤ b),
      ∃ Q : C(Icc a b, V) →L[ℝ] C(Icc a b, V), ‖Q‖ ≤ ε ∧
        ∀ (f : C(Icc a b, V)) (t : Icc a b),
          Q f t = weightedHeatVolterraIntegral K rate a (IccExtend hab f) t := by
  obtain ⟨rate, hRate, hest⟩ := exists_rate_weightedHeatVolterraIntegral_le (V := V) hC hε
  refine ⟨rate, hRate, ?_⟩
  intro K hK hbound a b hab
  have hCont (f : C(Icc a b, V)) : Continuous (IccExtend hab f) := f.continuous.Icc_extend'
  have hNorm (f : C(Icc a b, V)) (t : ℝ) : ‖IccExtend hab f t‖ ≤ ‖f‖ :=
    f.norm_coe_le_norm (projIcc a b hab t)
  have hPoint (f : C(Icc a b, V)) (t : Icc a b) :=
    hest hK hbound t.property.1 (norm_nonneg f) (hCont f) (fun s _ => hNorm f s)
  let W (f : C(Icc a b, V)) : C(Icc a b, V) :=
    ⟨fun t : Icc a b => weightedHeatVolterraIntegral K rate a (IccExtend hab f) t,
      (continuousOn_weightedHeatVolterraIntegral hK hC hbound hRate.le hab
        (hCont f) (norm_nonneg f) (hNorm f)).comp_continuous continuous_subtype_val
          (fun t => t.property)⟩
  let L : C(Icc a b, V) →ₗ[ℝ] C(Icc a b, V) :=
    { toFun := W
      map_add' := by
        intro f g
        ext t
        change weightedHeatVolterraIntegral K rate a (IccExtend hab (f + g : C(Icc a b, V))) t =
          weightedHeatVolterraIntegral K rate a (IccExtend hab f) t +
            weightedHeatVolterraIntegral K rate a (IccExtend hab g) t
        simp only [weightedHeatVolterraIntegral, IccExtend, Function.comp_apply,
          ContinuousMap.add_apply, map_add, smul_add]
        exact intervalIntegral.integral_add (hPoint f t).1 (hPoint g t).1
      map_smul' := by
        intro r f
        ext t
        change weightedHeatVolterraIntegral K rate a (IccExtend hab (r • f : C(Icc a b, V))) t =
          r • weightedHeatVolterraIntegral K rate a (IccExtend hab f) t
        simp only [weightedHeatVolterraIntegral, IccExtend, Function.comp_apply,
          ContinuousMap.smul_apply, map_smul, smul_comm (Real.exp _) r,
          intervalIntegral.integral_smul] }
  have hL (f : C(Icc a b, V)) : ‖L f‖ ≤ ε * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg f))).mpr
    intro t
    change ‖weightedHeatVolterraIntegral K rate a (IccExtend hab f) t‖ ≤ _
    exact (hPoint f t).2.trans_eq (mul_comm ..)
  exact ⟨L.mkContinuous ε hL, L.mkContinuous_norm_le hε.le hL, fun _ _ => rfl⟩

end Volterra

section MildEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Multiplication by a continuous coefficient on a compact time slab, in the continuous
time and space supremum norm. -/
noncomputable def heatSlabCoefficientCLM {a b : ℝ}
    (B : C(Icc a b × Torus2, E →L[ℝ] E)) :
    C(Icc a b, C(Torus2, E)) →L[ℝ] C(Icc a b, C(Torus2, E)) := by
  let W (u : C(Icc a b, C(Torus2, E))) : C(Icc a b, C(Torus2, E)) :=
    (⟨fun p : Icc a b × Torus2 => B p (u p.1 p.2), by
      have hX : Continuous (fun p : C(Torus2, E) × Torus2 => p.1 p.2) := continuous_eval
      have h := hX.comp ((u.continuous.comp continuous_fst).prodMk continuous_snd)
      exact B.continuous.clm_apply h⟩ : C(Icc a b × Torus2, E)).curry
  let L : C(Icc a b, C(Torus2, E)) →ₗ[ℝ] C(Icc a b, C(Torus2, E)) :=
    { toFun := W
      map_add' := by
        intro u v
        ext t x
        change B (t, x) ((u + v) t x) = B (t, x) (u t x) + B (t, x) (v t x)
        simp only [ContinuousMap.add_apply, map_add]
      map_smul' := by
        intro r u
        ext t x
        change B (t, x) ((r • u : C(Icc a b, C(Torus2, E))) t x) = r • B (t, x) (u t x)
        simp only [ContinuousMap.smul_apply, map_smul] }
  refine L.mkContinuous ‖B‖ fun u => ?_
  have hR : 0 ≤ ‖B‖ * ‖u‖ := mul_nonneg (norm_nonneg B) (norm_nonneg u)
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  apply (ContinuousMap.norm_le _ hR).mpr
  intro x
  change ‖B (t, x) (u t x)‖ ≤ ‖B‖ * ‖u‖
  exact ((B (t, x)).le_opNorm _).trans
    (mul_le_mul (B.norm_coe_le_norm (t, x))
      (((u t).norm_coe_le_norm x).trans (u.norm_coe_le_norm t)) (norm_nonneg _) (norm_nonneg B))

omit [CompleteSpace E] in
theorem heatSlabCoefficientCLM_apply {a b : ℝ} (B : C(Icc a b × Torus2, E →L[ℝ] E))
    (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) (x : Torus2) :
    heatSlabCoefficientCLM B u t x = B (t, x) (u t x) := by
  unfold heatSlabCoefficientCLM
  rfl

omit [CompleteSpace E] in
theorem norm_heatSlabCoefficientCLM_le {a b : ℝ} (B : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ‖heatSlabCoefficientCLM B‖ ≤ ‖B‖ := by
  unfold heatSlabCoefficientCLM
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

/-- Right-hand side of the exponentially weighted divergence-form heat equation on a slab.
Here the zeroth-order coefficient is the corrected coefficient after moving the
first derivatives onto the heat kernel. -/
@[expose] noncomputable def weightedHeatSlabRhs {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (rate : ℝ) (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    C(Torus2, E) :=
  Real.exp (-(rate * ((t : ℝ) - a))) • flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f +
    weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r)) rate a
      (IccExtend hab (heatSlabCoefficientCLM c u)) t +
    ∑ j : Fin 2, weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) rate a
      (IccExtend hab (heatSlabCoefficientCLM (B j) u)) t

private theorem norm_weightedHeatSlabOperator_le {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q₀ P₀ : W →L[ℝ] W) (Q P : Fin 2 → W →L[ℝ] W) {ε M₀ : ℝ} {M : Fin 2 → ℝ}
    (hε : 0 ≤ ε) (hQ₀ : ‖Q₀‖ ≤ ε) (hQ : ∀ j, ‖Q j‖ ≤ ε)
    (hP₀ : ‖P₀‖ ≤ M₀) (hP : ∀ j, ‖P j‖ ≤ M j) :
    ‖Q₀.comp P₀ + ∑ j : Fin 2, (Q j).comp (P j)‖ ≤ ε * (M₀ + ∑ j : Fin 2, M j) := by
  have h₀ : ‖Q₀.comp P₀‖ ≤ ε * M₀ :=
    (Q₀.opNorm_comp_le _).trans (mul_le_mul hQ₀ hP₀ (norm_nonneg P₀) hε)
  have hj (j : Fin 2) : ‖(Q j).comp (P j)‖ ≤ ε * M j :=
    ((Q j).opNorm_comp_le _).trans (mul_le_mul (hQ j) (hP j) (norm_nonneg (P j)) hε)
  have hsum : ‖∑ j : Fin 2, (Q j).comp (P j)‖ ≤ ∑ j : Fin 2, ε * M j :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j)
  calc
    _ ≤ ‖Q₀.comp P₀‖ + ‖∑ j : Fin 2, (Q j).comp (P j)‖ := norm_add_le _ _
    _ ≤ ε * M₀ + ∑ j : Fin 2, ε * M j := add_le_add h₀ hsum
    _ = _ := by rw [mul_add, Finset.mul_sum]

private theorem exists_weightedHeatSlabOperator {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ rate : ℝ, 0 < rate ∧
      ∃ A : C(Icc a b, C(Torus2, E)) →L[ℝ] C(Icc a b, C(Torus2, E)), ‖A‖ ≤ (1 / 2 : ℝ) ∧
        ∀ (u : C(Icc a b, C(Torus2, E))) (t : Icc a b),
          A u t = weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
              rate a (IccExtend hab (heatSlabCoefficientCLM c u)) t +
            ∑ j : Fin 2, weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) rate a
              (IccExtend hab (heatSlabCoefficientCLM (B j) u)) t := by
  choose κ hκ hDeriv using exists_norm_flatHeatEvolutionPartial_le (E := E)
  let C₀ := 1 + ∑ j : Fin 2, κ j
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hκ j)
  have hκle (j : Fin 2) : κ j ≤ C₀ :=
    (Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  let N := ‖c‖ + ∑ j : Fin 2, ‖B j‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg c) (Finset.sum_nonneg fun j _ => norm_nonneg (B j))
  let ε := (1 / 2 : ℝ) / (1 + N)
  have hε : 0 < ε := div_pos (by norm_num) (by linarith)
  have hSmall : ε * N ≤ 1 / 2 := by
    have hden : 0 < 1 + N := by linarith
    calc
      ε * N ≤ ε * (1 + N) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = 1 / 2 := div_mul_cancel₀ _ hden.ne'
  let K₀ (r : ℝ) := flatHeatEvolution (E := E) (Real.toNNReal r)
  have hK₀ : Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => K₀ z.1 z.2) := by
    have ht : Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => Real.toNNReal (z.1 : ℝ)) :=
      continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_flatHeatEvolution_apply.comp (ht.prodMk continuous_snd)
  have hK₀b (r : ℝ) (hr : 0 < r) : ‖K₀ r‖ ≤ C₀ * (1 + r ^ (-(1 / 2 : ℝ))) := by
    refine (norm_flatHeatEvolution_le_one (E := E) _).trans ?_
    have hpow := Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))
    simpa only [one_mul] using mul_le_mul hC₀ (le_add_of_nonneg_right hpow)
      zero_le_one (zero_le_one.trans hC₀)
  have hKb (j : Fin 2) (r : ℝ) (hr : 0 < r) :
      ‖flatHeatEvolutionPartial (E := E) j r‖ ≤ C₀ * (1 + r ^ (-(1 / 2 : ℝ))) := by
    have hpow := Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))
    exact (hDeriv j r hr).trans
      (mul_le_mul (hκle j) (le_add_of_nonneg_left zero_le_one) hpow (zero_le_one.trans hC₀))
  obtain ⟨rate, hRate, hQ⟩ :=
    exists_weightedHeatVolterraCLM (V := C(Torus2, E)) (zero_le_one.trans hC₀) hε
  obtain ⟨Q₀, hQ₀, eQ₀⟩ := hQ (K := K₀) hK₀ hK₀b hab
  choose Q hQj eQj using fun j : Fin 2 =>
    hQ (K := flatHeatEvolutionPartial j) (continuous_flatHeatEvolutionPartial_apply (E := E) j)
      (hKb j) hab
  let A := Q₀.comp (heatSlabCoefficientCLM c) +
    ∑ j : Fin 2, (Q j).comp (heatSlabCoefficientCLM (B j))
  have hA : ‖A‖ ≤ (1 / 2 : ℝ) := by
    have h₀ := norm_heatSlabCoefficientCLM_le c
    have hj (j : Fin 2) := norm_heatSlabCoefficientCLM_le (B j)
    exact (norm_weightedHeatSlabOperator_le Q₀ (heatSlabCoefficientCLM c) Q
      (fun j => heatSlabCoefficientCLM (B j)) hε.le hQ₀ hQj h₀ hj).trans hSmall
  refine ⟨rate, hRate, A, hA, fun u t => ?_⟩
  have hQ₀_eval := eQ₀ (heatSlabCoefficientCLM c u) t
  have hQ_eval (j : Fin 2) := eQj j (heatSlabCoefficientCLM (B j) u) t
  simp only [A, add_apply, sum_apply, ContinuousMap.add_apply, ContinuousMap.sum_apply,
    ContinuousLinearMap.comp_apply, hQ₀_eval, hQ_eval, K₀]

/-- The weighted divergence-form equation with continuous coefficients has a bounded
continuous mild evolution through both slab endpoints, with the prescribed initial trace.
The rate can be chosen independently of the initial datum. -/
theorem existsUnique_weightedHeatSlab {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ f : C(Torus2, E),
      ∃! u : C(Icc a b, C(Torus2, E)),
        ‖u‖ ≤ 2 * ‖f‖ ∧ u ⟨a, le_rfl, hab⟩ = f ∧
          ∀ t : Icc a b, u t = weightedHeatSlabRhs hab B c rate f u t := by
  obtain ⟨rate, hRate, A, hA, eA⟩ := exists_weightedHeatSlabOperator hab B c
  refine ⟨rate, hRate, fun f => ?_⟩
  have ht : Continuous (fun t : Icc a b => (t : ℝ) - a) :=
    continuous_subtype_val.sub continuous_const
  let F₀ : C(Icc a b, C(Torus2, E)) :=
    ⟨fun t =>
      Real.exp (-(rate * ((t : ℝ) - a))) • flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f, by
      have hd := continuous_real_toNNReal.comp ht
      have hflat := continuous_flatHeatEvolution_apply.comp (hd.prodMk (continuous_const (y := f)))
      have hw := Real.continuous_exp.comp (((continuous_const (y := rate)).mul ht).neg)
      change Continuous (fun t : Icc a b => Real.exp (-(rate * ((t : ℝ) - a))) •
        flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f)
      simpa only [Pi.smul_def', Pi.mul_def, Pi.neg_def, Function.comp_def, Function.comp_apply]
        using hw.smul hflat⟩
  let Φ (u : C(Icc a b, C(Torus2, E))) := F₀ + A u
  have hΦ : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ u - Φ v = A (u - v) := by
      dsimp [Φ]
      rw [map_sub]
      abel
    rw [hdiff]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  let u := hΦ.fixedPoint Φ
  have hfixed : Φ u = u := hΦ.fixedPoint_isFixedPt
  have hEval (v : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
      Φ v t = weightedHeatSlabRhs hab B c rate f v t := by
    change F₀ t + A v t = _
    rw [eA]
    unfold weightedHeatSlabRhs
    rw [add_assoc]
    rfl
  have hEq (t : Icc a b) : u t = weightedHeatSlabRhs hab B c rate f u t := by
    rw [← hEval, hfixed]
  have hInit : u ⟨a, le_rfl, hab⟩ = f := by
    rw [hEq]
    simp [weightedHeatSlabRhs]
  have hF : ‖F₀‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro t
    change ‖Real.exp (-(rate * ((t : ℝ) - a))) •
      flatHeatEvolution (Real.toNNReal ((t : ℝ) - a)) f‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hw : Real.exp (-(rate * ((t : ℝ) - a))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hRate.le (sub_nonneg.mpr t.property.1)))
    refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
    have hop := norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal ((t : ℝ) - a))
    exact ((flatHeatEvolution _).le_opNorm f).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hop (norm_nonneg f))
  have hSize : ‖u‖ ≤ 2 * ‖f‖ := by
    have h := calc
      ‖u‖ = ‖F₀ + A u‖ := congrArg norm hfixed.symm
      _ ≤ ‖F₀‖ + ‖A u‖ := norm_add_le _ _
      _ ≤ ‖f‖ + (1 / 2 : ℝ) * ‖u‖ :=
        add_le_add hF ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u)))
    linarith only [h]
  refine ⟨u, ⟨hSize, hInit, hEq⟩, fun v hv => hΦ.fixedPoint_unique ?_⟩
  change Φ v = v
  ext t
  rw [hEval, ← hv.2.2 t]

private theorem weightedHeatVolterraIntegral_remove_weight
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℝ → V →L[ℝ] V) {rate a t : ℝ} {f g : ℝ → V}
    (hfg : ∀ s ∈ uIcc a t, g s = Real.exp (rate * (s - a)) • f s) :
    Real.exp (rate * (t - a)) • weightedHeatVolterraIntegral K rate a f t =
      weightedHeatVolterraIntegral K 0 a g t := by
  simp only [weightedHeatVolterraIntegral, ← intervalIntegral.integral_smul, zero_mul, neg_zero,
    Real.exp_zero, one_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [hfg s hs, map_smul, smul_smul, ← Real.exp_add]
  rw [show rate * (t - a) + -(rate * (t - s)) = rate * (s - a) by ring]

/-- Removing the exponential weight gives a continuous solution of the ordinary
divergence-form mild equation, with its initial trace and a uniform growth bound.
The zero in the right-hand side selects the ordinary time integral. -/
theorem exists_heatSlabMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ f : C(Torus2, E),
      ∃ u : C(Icc a b, C(Torus2, E)), u ⟨a, le_rfl, hab⟩ = f ∧
        ∀ t : Icc a b, ‖u t‖ ≤ Real.exp (rate * ((t : ℝ) - a)) * (2 * ‖f‖) ∧
          u t = weightedHeatSlabRhs hab B c 0 f u t := by
  obtain ⟨rate, hRate, h⟩ := existsUnique_weightedHeatSlab hab B c
  refine ⟨rate, hRate, fun f => ?_⟩
  obtain ⟨w, ⟨hSize, hInit, hEq⟩, _⟩ := h f
  have ht : Continuous (fun t : Icc a b => (t : ℝ) - a) :=
    continuous_subtype_val.sub continuous_const
  have hW : Continuous (fun t : Icc a b => Real.exp (rate * ((t : ℝ) - a))) :=
    Real.continuous_exp.comp ((continuous_const (y := rate)).mul ht)
  let u : C(Icc a b, C(Torus2, E)) :=
    ⟨fun t => Real.exp (rate * ((t : ℝ) - a)) • w t, hW.smul w.continuous⟩
  have hu (t : Icc a b) : u t = Real.exp (rate * ((t : ℝ) - a)) • w t := rfl
  refine ⟨u, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [hu, hInit]
    simp
  · rw [hu, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((w.norm_coe_le_norm t).trans hSize) (Real.exp_pos _).le
  · have hCoeff (P : C(Icc a b × Torus2, E →L[ℝ] E)) :
        ∀ s ∈ uIcc a (t : ℝ), IccExtend hab (heatSlabCoefficientCLM P u) s =
          Real.exp (rate * (s - a)) • IccExtend hab (heatSlabCoefficientCLM P w) s := by
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
      rw [IccExtend_of_mem hab _ hs', IccExtend_of_mem hab _ hs']
      ext x
      simp only [heatSlabCoefficientCLM_apply, ContinuousMap.smul_apply, hu, map_smul]
    have hTerm (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
        (P : C(Icc a b × Torus2, E →L[ℝ] E)) :
        Real.exp (rate * ((t : ℝ) - a)) •
            weightedHeatVolterraIntegral K rate a (IccExtend hab (heatSlabCoefficientCLM P w)) t =
          weightedHeatVolterraIntegral K 0 a (IccExtend hab (heatSlabCoefficientCLM P u)) t :=
      weightedHeatVolterraIntegral_remove_weight K (hCoeff P)
    rw [hu, hEq]
    simp only [weightedHeatSlabRhs, smul_add, Finset.smul_sum, smul_smul, ← Real.exp_add,
      add_neg_cancel, zero_mul, neg_zero, Real.exp_zero, one_smul, hTerm]

end MildEvolution

end YangMillsGlobal

end
