module

public import YangMillsGlobal.Frozen.Analysis.LittleHolderSpaceLtOne
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
public import YangMillsGlobal.Heat.PositiveTimeParametrix
import YangMillsGlobal.Gauge.TorusPartialNegHolder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Heat evolution of a little Hölder initial chart log -/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance relativeGaugeChartInitialDerivativeNorm : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance relativeGaugeChartInitialDerivativeNormedSpace : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)


omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem chartInitial_holderWith_of_holderNormLtOne_le {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) {L : ℝ≥0} {f : Torus2 → E} (hf : holderNormLtOne α f ≤ (L : ℝ≥0∞)) :
    HolderWith L α.toNNReal f := by
  rw [holderNormLtOne, ite_eq_left ⟨hα₀, hα₁⟩] at hf
  have hseminorm : eHolderNorm α.toNNReal f ≤ (L : ℝ≥0∞) :=
    (le_add_of_nonneg_left zero_le).trans hf
  have hH : MemHolder α.toNNReal f :=
    eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hseminorm)
  apply hH.holderWith.mono
  rw [← ENNReal.coe_le_coe, hH.coe_nnHolderNorm_eq_eHolderNorm]
  exact hseminorm

omit [CompleteSpace E] in
private theorem chartInitial_norm_le_sum_single (A : (Fin 2 → ℝ) →L[ℝ] E) :
    ‖A‖ ≤ ∑ j : Fin 2, ‖A (Pi.single j 1)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
    ext j
    fin_cases j <;> simp
  have hAv : A v = v 0 • A (Pi.single 0 1) + v 1 • A (Pi.single 1 1) := by
    rw [← map_smul, ← map_smul, ← map_add, ← hv]
  rw [hAv, Fin.sum_univ_two]
  calc
    ‖v 0 • A (Pi.single 0 1) + v 1 • A (Pi.single 1 1)‖
        ≤ ‖v 0‖ * ‖A (Pi.single 0 1)‖ + ‖v 1‖ * ‖A (Pi.single 1 1)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * ‖A (Pi.single 0 1)‖ + ‖v‖ * ‖A (Pi.single 1 1)‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 0) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm v 1) (norm_nonneg _))
    _ = _ := by ring

/-- The derivative of the heat-smoothed jet in a coordinate direction is the
heat-evolved coordinate derivative. -/
theorem flatHeatSmoothing_derivative_single {t : ℝ} (ht : 0 < t) (z₀ : C(Torus2, E))
    (j : Fin 2) (x : Torus2) :
    (flatHeatSmoothing E t z₀).1.2 x (Pi.single j 1) = flatHeatEvolutionPartial j t z₀ x := by
  have ht' : (0 : ℝ) < (t.toNNReal : ℝ) := by rwa [Real.coe_toNNReal t ht.le]
  have h := flatHeatEvolutionPartial_eq_torusPartial j ht' z₀ x
  rw [Real.coe_toNNReal t ht.le] at h
  rw [h, ← torusPartial_eq_torusC1Submodule_snd, flatHeatSmoothing_value ht]
  rfl

/-- Value continuity: the heat-evolved initial log returns uniformly to the log. -/
theorem tendsto_flatHeatSmoothing_value_initialLog (z₀ : C(Torus2, E)) :
    Tendsto (fun t : ℝ => (flatHeatSmoothing E t z₀).1.1) (𝓝[>] 0) (𝓝 z₀) := by
  have hcont : Continuous (fun t : ℝ => flatHeatOperator t z₀) :=
    (continuous_flatHeatEvolution z₀).comp continuous_real_toNNReal
  have h := hcont.tendsto 0
  rw [flatHeatOperator_zero, ContinuousLinearMap.id_apply] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (flatHeatSmoothing_value ht z₀).symm

/-- The new lemma: for a little `(1-κ)`-Hölder datum, the bounded weighted heat-gradient
estimate improves to decay, `t^{κ/2}‖∂ⱼ e^{tΔ} z₀‖ → 0` as `t → 0⁺`. -/
theorem tendsto_rpow_mul_norm_flatHeatEvolutionPartial_of_littleHolder (j : Fin 2) {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z₀ : C(Torus2, E))
    (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ)) :
    Tendsto (fun t : ℝ => t ^ (κ / 2) * ‖flatHeatEvolutionPartial j t z₀‖)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hScaled⟩ :=
    exists_scaled_norm_flatHeatEvolutionPartial_le_of_holderWith (E := E) j hκ₀ hκ₁
  obtain ⟨-, fseq, hsmooth, hlim⟩ := hz₀
  have hκ₂ : 0 < κ / 2 := half_pos hκ₀
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ^ (κ / 2) * ‖flatHeatEvolutionPartial j t z₀‖ ≤ ε := by
    have hA : 0 < 2 * (C + 1) := by positivity
    let L : ℝ≥0 := ⟨ε / (2 * (C + 1)), div_nonneg hε.le hA.le⟩
    have hL : 0 < (L : ℝ≥0∞) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (div_pos hε hA))
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hlim _ hL).exists
    let g : C(Torus2, E) :=
      ⟨fseq k, torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hsmooth k).continuous⟩
    have hg₁ : ContDiff ℝ 1 (g ∘ torusProj) := (hsmooth k).of_le (by simp)
    have hk' : holderNormLtOne (1 - κ) (⇑(z₀ - g)) ≤ (L : ℝ≥0∞) := by
      rw [ContinuousMap.coe_sub]
      exact hk
    have hHolder : HolderWith L (1 - κ).toNNReal (⇑(z₀ - g)) :=
      chartInitial_holderWith_of_holderNormLtOne_le (by linarith) (by linarith) hk'
    let D := ‖(⟨torusPartial j g, continuous_torusPartial hg₁ j⟩ : C(Torus2, E))‖
    have hpow : Tendsto (fun t : ℝ => t ^ (κ / 2) * D) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hκ₂.le).tendsto 0).mul_const D
      rw [Real.zero_rpow hκ₂.ne', zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hCL : C * (L : ℝ) ≤ ε / 2 := by
      change C * (ε / (2 * (C + 1))) ≤ ε / 2
      rw [← mul_div_assoc, div_le_iff₀ hA]
      nlinarith
    filter_upwards [hpow.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with t htD ht
    have ht0 : (0 : ℝ) < t := ht
    let t' : ℝ≥0 := t.toNNReal
    have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht0.le
    have htp : (0 : ℝ) < t' := by rw [ht']; exact ht0
    have hrough : t ^ (κ / 2) * ‖flatHeatEvolutionPartial j t (z₀ - g)‖ ≤ C * (L : ℝ) := by
      have h := hScaled (z₀ - g) hHolder t' htp
      rwa [ht'] at h
    have hsmoothPart : ‖flatHeatEvolutionPartial j t g‖ ≤ D := by
      have h := flatHeatEvolution_torusPartial_eq j htp g hg₁
      rw [ht'] at h
      rw [← h]
      let g' : C(Torus2, E) := ⟨torusPartial j g, continuous_torusPartial hg₁ j⟩
      have hNorm : ‖flatHeatEvolution (E := E) t'‖ ≤ 1 :=
        norm_flatHeatEvolution_le_one (E := E) t'
      exact ((flatHeatEvolution t').le_opNorm g').trans
        (mul_le_of_le_one_left (norm_nonneg g') hNorm)
    have hsplit : ‖flatHeatEvolutionPartial j t z₀‖ ≤
        ‖flatHeatEvolutionPartial j t (z₀ - g)‖ + ‖flatHeatEvolutionPartial j t g‖ := by
      have heq : flatHeatEvolutionPartial j t (z₀ - g) + flatHeatEvolutionPartial j t g =
          flatHeatEvolutionPartial j t z₀ := by rw [← map_add, sub_add_cancel]
      exact heq ▸ norm_add_le _ _
    calc
      t ^ (κ / 2) * ‖flatHeatEvolutionPartial j t z₀‖
          ≤ t ^ (κ / 2) * ‖flatHeatEvolutionPartial j t (z₀ - g)‖ + t ^ (κ / 2) * D :=
            (mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add le_rfl hsmoothPart))
              (Real.rpow_nonneg ht0.le _)).trans_eq (mul_add _ _ _)
      _ ≤ C * (L : ℝ) + ε / 2 := add_le_add hrough htD.le
      _ ≤ ε := by linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hsmall (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t h ht
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.dist_0_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))]
  linarith

/-- Little weighted `C¹` trace of the heat-smoothed initial jet. -/
theorem tendsto_rpow_mul_norm_flatHeatSmoothing_derivative_of_littleHolder {κ : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z₀ : C(Torus2, E))
    (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ)) :
    Tendsto (fun t : ℝ => t ^ (κ / 2) * ‖(flatHeatSmoothing E t z₀).1.2‖)
      (𝓝[>] 0) (𝓝 0) := by
  have h0 := tendsto_rpow_mul_norm_flatHeatEvolutionPartial_of_littleHolder 0 hκ₀ hκ₁ z₀ hz₀
  have h1 := tendsto_rpow_mul_norm_flatHeatEvolutionPartial_of_littleHolder 1 hκ₀ hκ₁ z₀ hz₀
  have hsum := h0.add h1
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg (flatHeatSmoothing E t z₀).1.2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    refine (chartInitial_norm_le_sum_single _).trans ?_
    rw [Fin.sum_univ_two, flatHeatSmoothing_derivative_single ht0 z₀ 0 x,
      flatHeatSmoothing_derivative_single ht0 z₀ 1 x]
    exact add_le_add ((flatHeatEvolutionPartial 0 t z₀).norm_coe_le_norm x)
      ((flatHeatEvolutionPartial 1 t z₀).norm_coe_le_norm x)

/-- The mild iterate `z(t) = e^{tΔ} z₀ + J(t)`, for any continuous jet path `J` vanishing at
time zero (in particular a `roughFlatJetDuhamel` path), has value trace `z₀` and little
`t^{κ/2}`-weighted derivative trace. -/
theorem tendsto_initialLogMildIterate {κ τ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hτ : 0 < τ)
    (z₀ : C(Torus2, E)) (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ))
    (J : C(Icc (0 : ℝ) τ, torusC1Submodule E)) (hJ₀ : J ⟨0, le_rfl, hτ.le⟩ = 0) :
    Tendsto (fun t : ℝ => (flatHeatSmoothing E t z₀ + IccExtend hτ.le J t).1.1)
        (𝓝[>] 0) (𝓝 z₀) ∧
      Tendsto (fun t : ℝ => t ^ (κ / 2) * ‖(flatHeatSmoothing E t z₀ + IccExtend hτ.le J t).1.2‖)
        (𝓝[>] 0) (𝓝 0) := by
  have hadd₁ (a b : torusC1Submodule E) : (a + b).1.1 = a.1.1 + b.1.1 := rfl
  have hadd₂ (a b : torusC1Submodule E) : (a + b).1.2 = a.1.2 + b.1.2 := rfl
  have hder (z : torusC1Submodule E) : ‖z.1.2‖ ≤ ‖z‖ := le_max_right _ _
  have hJc : Continuous (IccExtend hτ.le J) := J.continuous.Icc_extend'
  have hJlim : Tendsto (IccExtend hτ.le J) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hJc.tendsto 0
    rw [IccExtend_of_mem hτ.le J ⟨le_rfl, hτ.le⟩, hJ₀] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hJval : Tendsto (fun t => (IccExtend hτ.le J t).1.1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto (0 : torusC1Submodule E)).comp hJlim
  have hκ₂ : 0 < κ / 2 := half_pos hκ₀
  have hp0 : Tendsto (fun t : ℝ => t ^ (κ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const hκ₂.le).tendsto 0
    rw [Real.zero_rpow hκ₂.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hJder : Tendsto (fun t : ℝ => t ^ (κ / 2) * ‖IccExtend hτ.le J t‖) (𝓝[>] 0) (𝓝 0) := by
    have hNorm : Continuous (fun z : torusC1Submodule E => ‖z‖) := by
      change Continuous (fun z : torusC1Submodule E => max ‖z.1.1‖ ‖z.1.2‖)
      exact ((continuous_fst.comp continuous_subtype_val).norm).max
        ((continuous_snd.comp continuous_subtype_val).norm)
    have hJN := (hNorm.tendsto (0 : torusC1Submodule E)).comp hJlim
    simpa only [zero_mul, norm_zero, Function.comp_apply] using hp0.mul hJN
  refine ⟨?_, ?_⟩
  · have h := (tendsto_flatHeatSmoothing_value_initialLog z₀).add hJval
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    exact (hadd₁ _ _).symm
  · have hF := tendsto_rpow_mul_norm_flatHeatSmoothing_derivative_of_littleHolder hκ₀ hκ₁ z₀ hz₀
    have hsum := hF.add hJder
    rw [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      exact mul_nonneg (Real.rpow_nonneg ht0.le _)
        (norm_nonneg (flatHeatSmoothing E t z₀ + IccExtend hτ.le J t).1.2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0 ≤ t ^ (κ / 2) := Real.rpow_nonneg (le_of_lt ht) _
      rw [← mul_add, hadd₂]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add le_rfl (hder _))) hp

end YangMillsGlobal

end
