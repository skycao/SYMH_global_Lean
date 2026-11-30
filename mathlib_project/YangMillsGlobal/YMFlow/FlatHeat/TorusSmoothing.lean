/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel
public import YangMillsGlobal.YMFlow.FlatHeat.ConvolutionC1
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positive-time heat smoothing on the two-torus -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace YangMillsGlobal

private theorem smooth_heatKernel_slice (t : Ioi (0 : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (torusHeatKernel t.val ∘ torusProj) := by
  apply contDiffOn_univ.mp
  exact contDiffOn_torusHeatKernel_lift.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨t.property, mem_univ _⟩)

noncomputable def torusHeatJet (t : Ioi (0 : ℝ)) : torusC1Submodule ℝ :=
  torusFirstJet (torusHeatKernel t.val) ((smooth_heatKernel_slice t).of_le (by simp))

theorem torusHeatJet_value (t : Ioi (0 : ℝ)) (x : Torus2) :
    (torusHeatJet t).1.1 x = torusHeatKernel t x := by unfold torusHeatJet torusFirstJet; rfl

private abbrev Space := Fin 2 → ℝ

private noncomputable def kernelLift (q : ℝ × Space) := torusHeatKernel q.1 (torusProj q.2)

private theorem continuous_heatJet_derivative :
    Continuous fun p : Ioi (0 : ℝ) × Torus2 => (torusHeatJet p.1).1.2 p.2 := by
  apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  let i := (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)
  have heq (p : Ioi (0 : ℝ) × Space) :
      (torusHeatJet p.1).1.2 (torusProj p.2) = (fderiv ℝ kernelLift (p.1.val, p.2)).comp i := by
    change torusSpatialDerivative _ _ = _
    rw [torusSpatialDerivative_proj ((smooth_heatKernel_slice p.1).differentiable (by simp) _)]
    have hcd := contDiffOn_torusHeatKernel_lift.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨p.1.property, mem_univ p.2⟩ :
        (p.1.val,p.2) ∈ Ioi (0:ℝ) ×ˢ (univ : Set Space)))
    have hd : HasFDerivAt (fun z : Space => (p.1.val,z)) i p.2 := by
      simpa [i] using (hasFDerivAt_const p.1.val p.2).prodMk (hasFDerivAt_id p.2)
    exact ((hcd.differentiableAt (by simp)).hasFDerivAt.comp p.2 hd).fderiv
  change Continuous (fun p : Ioi (0 : ℝ) × Space => (torusHeatJet p.1).1.2 (torusProj p.2))
  simp_rw [heq]
  have hd : ContinuousOn (fderiv ℝ kernelLift) (Ioi (0:ℝ) ×ˢ (univ : Set Space)) := by
    intro q hq
    have hcd := contDiffOn_torusHeatKernel_lift.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hq)
    exact ((hcd.of_le (m := 1) (by simp)).fderiv_right_succ (n := 0)).continuousAt
      |>.continuousWithinAt
  have hcont := hd.comp_continuous
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
    (fun (p : Ioi (0:ℝ) × Space) => ⟨p.1.property, mem_univ _⟩)
  exact ((ContinuousLinearMap.compL ℝ Space (ℝ × Space) ℝ).flip i).continuous.comp hcont

theorem continuous_torusHeatJet : Continuous torusHeatJet := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact contDiffOn_torusHeatKernel_lift.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun (p : Ioi (0:ℝ) × Space) => ⟨p.1.property, mem_univ _⟩)
  · exact ContinuousMap.continuous_of_continuous_uncurry _ continuous_heatJet_derivative

private theorem integral_torus_eq_cell (g : Torus2 → ℝ) (hg : Continuous g) :
    (∫ x, g x) = ∫ u in (0:ℝ)..(2 * Real.pi), ∫ v in (0:ℝ)..(2 * Real.pi),
      g (torusProj ![u,v]) := by
  let e := MeasurableEquiv.piFinTwo (fun _ => AddCircle (2 * Real.pi))
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinTwo (fun _ => AddCircle (2 * Real.pi))
  let G (p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) := g (e.symm p)
  have hG : Continuous G := hg.comp (Homeomorph.piFinTwo _).symm.continuous
  have hswap : (∫ x, g x) = ∫ p, G p ∂(volume.prod volume) := by
    simpa only [G, MeasurableEquiv.symm_apply_apply] using he.integral_comp' G
  rw [hswap, integral_prod _ (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [← AddCircle.intervalIntegral_preimage _ 0, zero_add]
  apply intervalIntegral.integral_congr
  intro u _
  change (∫ y, G ((u : AddCircle (2 * Real.pi)), y)) = _
  rw [← AddCircle.intervalIntegral_preimage _ 0, zero_add]
  apply intervalIntegral.integral_congr
  intro v _
  apply congrArg g
  ext j
  fin_cases j <;> simp [e, MeasurableEquiv.piFinTwo, piFinTwoEquiv, torusProj]

private theorem norm_spatialDerivative_le (f : Torus2 → ℝ) (x : Torus2) :
    ‖torusSpatialDerivative f x‖ ≤ ∑ j : Fin 2, ‖torusPartial j f x‖ := by
  unfold torusSpatialDerivative
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [ContinuousLinearMap.norm_smulRight_apply]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_le_pi_norm v j

private theorem partial_line (f : Torus2 → ℝ) (x y : ℝ) (j : Fin 2) :
    torusPartial j f (torusProj ![x,y]) =
      deriv (fun s => f (torusProj (Function.update ![x,y] j s))) (![x,y] j) := by
  unfold torusPartial
  let a := ![x,y]
  have hcurve (s : ℝ) : torusProj a + Pi.single j (s : AddCircle (2 * Real.pi)) =
      torusProj (Function.update a j (a j + s)) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [torusProj]
    · simp [torusProj, hij]
  change deriv (fun s : ℝ => f (torusProj a + Pi.single j (s : AddCircle (2 * Real.pi)))) 0 = _
  simp_rw [hcurve]
  simpa using deriv_comp_const_add (f := fun s => f (torusProj (Function.update a j s))) (a j) 0

private theorem partial_zero_eq (t x y : ℝ) :
    torusPartial 0 (torusHeatKernel t) (torusProj ![x,y]) =
      deriv (fun u => torusHeatKernel t (torusProj ![u,y])) x := by
  rw [partial_line]
  congr 1

private theorem partial_one_eq (t x y : ℝ) :
    torusPartial 1 (torusHeatKernel t) (torusProj ![x,y]) =
      deriv (fun v => torusHeatKernel t (torusProj ![x,v])) y := by
  rw [partial_line]
  congr 1

theorem exists_torusHeatJet_integral_derivative_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Ioi (0 : ℝ),
      (∫ y, ‖(torusHeatJet t).1.2 y‖) ≤ C * t.val ^ (-(1:ℝ)/2) := by
  obtain ⟨C₀, hc₀, h₀⟩ := exists_integral_norm_iteratedDeriv_torusHeatKernel_le 1 0
  obtain ⟨C₁, hc₁, h₁⟩ := exists_integral_norm_iteratedDeriv_torusHeatKernel_le 0 1
  refine ⟨C₀+C₁, add_nonneg hc₀ hc₁, fun t => ?_⟩
  have hs := (smooth_heatKernel_slice t).of_le (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hj (j : Fin 2) := (continuous_torusPartial hs j).norm
  have hzero := integral_torus_eq_cell _ (hj 0)
  have hone := integral_torus_eq_cell _ (hj 1)
  have hbound₀ : (∫ y, ‖torusPartial 0 (torusHeatKernel t) y‖) ≤ C₀ * t.val ^ (-(1:ℝ)/2) := by
    rw [hzero]
    simpa [partial_zero_eq, iteratedDeriv_one] using h₀ t.val t.property
  have hbound₁ : (∫ y, ‖torusPartial 1 (torusHeatKernel t) y‖) ≤ C₁ * t.val ^ (-(1:ℝ)/2) := by
    rw [hone]
    simpa [partial_one_eq, iteratedDeriv_one] using h₁ t.val t.property
  rw [add_mul]
  apply le_trans _ (add_le_add hbound₀ hbound₁)
  rw [← integral_add ((hj 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hj 1).integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_mono
  · exact (torusHeatJet t).1.2.continuous.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ((hj 0).add (hj 1)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro y
    change ‖torusSpatialDerivative (torusHeatKernel t) y‖ ≤
      ‖torusPartial 0 (torusHeatKernel t) y‖ + ‖torusPartial 1 (torusHeatKernel t) y‖
    simpa only [Fin.sum_univ_two] using norm_spatialDerivative_le (torusHeatKernel t) y

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance heatSmoothMapGroup : NormedAddCommGroup C(Torus2, E) := inferInstance
noncomputable local instance heatSmoothMapSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance heatSmoothJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance
noncomputable local instance heatSmoothJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

/-- The smoothing kernel for the mild equation, extended by zero outside positive lags. -/
@[expose] noncomputable def flatHeatSmoothing (t : ℝ) : C(Torus2, E) →L[ℝ] torusC1Submodule E :=
  if ht : 0 < t then torusConvolutionToC1CLM (torusHeatJet ⟨t,ht⟩) else 0

theorem flatHeatSmoothing_pos {t : ℝ} (ht : 0 < t) :
    flatHeatSmoothing E t = torusConvolutionToC1CLM (torusHeatJet ⟨t,ht⟩) := by
  simp only [flatHeatSmoothing, ht, dite_true]

theorem flatHeatSmoothing_nonpos {t : ℝ} (ht : t ≤ 0) : flatHeatSmoothing E t = 0 := by
  have h : ¬ 0 < t := ht.not_gt
  simp only [flatHeatSmoothing, h, dite_false]

theorem continuousOn_flatHeatSmoothing : ContinuousOn (flatHeatSmoothing E) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (continuous_torusConvolutionToC1CLM (E := E)).comp continuous_torusHeatJet
  exact h.congr (fun t => by
    change torusConvolutionToC1CLM (torusHeatJet t) = flatHeatSmoothing E t
    rw [flatHeatSmoothing, dite_eq_left (show 0 < t.val from t.property)])

/-- Smoothing from continuous data to the first jet loses at most one inverse square root
of time. The constant is obtained from the spatial kernel and is independent of the datum. -/
theorem exists_norm_flatHeatSmoothing_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖flatHeatSmoothing E t‖ ≤ 1 + C * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_torusHeatJet_integral_derivative_le
  refine ⟨C, hC, fun t ht => ?_⟩
  rw [flatHeatSmoothing_pos E ht]
  apply (norm_torusConvolutionToC1CLM_le _).trans
  apply max_le
  · change (∫ y, ‖torusHeatKernel t y‖) ≤ _
    simp only [Real.norm_of_nonneg (torusHeatKernel_pos ht _).le, integral_torusHeatKernel ht]
    exact le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg ht.le _))
  · exact (hb ⟨t, ht⟩).trans (le_add_of_nonneg_left zero_le_one)

theorem integrableOn_flatHeatSmoothing (T : ℝ) :
    IntegrableOn (flatHeatSmoothing E) (Ioc 0 T) := by
  obtain ⟨C, _, hb⟩ := exists_norm_flatHeatSmoothing_le E
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2)) (Ioc 0 T) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (by norm_num : -1 < -(1:ℝ)/2)).1
  have hi : IntegrableOn (fun t : ℝ => 1 + C*t ^ (-(1:ℝ)/2)) (Ioc 0 T) :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).add (hpow.const_mul _)
  refine hi.mono' ((continuousOn_flatHeatSmoothing E).mono Ioc_subset_Ioi_self
    |>.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with t ht
  exact hb t ht.1

theorem tendsto_integral_flatHeatSmoothing_norm :
    Tendsto (fun δ : ℝ => ∫ s in Ioc 0 δ, ‖flatHeatSmoothing E s‖) (𝓝[>] 0) (𝓝 0) := by
  let g (s : ℝ) := ‖flatHeatSmoothing E s‖
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_flatHeatSmoothing E 1).norm
  have hc := intervalIntegral.continuousOn_primitive_interval' (a := 0) hi left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one, intervalIntegral.integral_same] at h0
  refine (h0.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using intervalIntegral.integral_of_le (le_of_lt hδ)

end YangMillsGlobal

end
