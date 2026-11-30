/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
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
public import YangMillsGlobal.InvNorm.GaugeLocalLog
public import YangMillsGlobal.InvNorm.HolderGaugeOperations
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! # Heat evolution of a little Hölder initial chart log -/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance relativeGaugeChartInitialDerivativeNorm : NormedAddCommGroup ((Fin 2 →
  ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance relativeGaugeChartInitialDerivativeNormedSpace : NormedSpace ℝ
  ((Fin 2 → ℝ) →L[ℝ] E) :=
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


namespace YangMillsGlobal

open Filter Set
open scoped ENNReal NNReal Topology

/-- A continuously differentiable periodic lift is Lipschitz for the torus metric.
Lift one point to a period cell and use a shortest displacement to the other. -/
theorem exists_lipschitzWith_of_contDiff_torusProj {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus2 → F} (hf : ContDiff ℝ 1 (f ∘ torusProj)) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let : Fact (0 < p) := ⟨hp⟩
  let B := Metric.closedBall (0 : Fin 2 → ℝ) (2 * p)
  have hB : Convex ℝ B := convex_closedBall _ _
  have hCompact : IsCompact B := isCompact_closedBall _ _
  have hF : ContDiffOn ℝ 1 (f ∘ torusProj) B := hf.contDiffOn
  obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith (by norm_num) hB hCompact
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let z (i : Fin 2) : ℝ := AddCircle.equivIco p 0 (x i)
  let δ (i : Fin 2) : ℝ := AddCircle.equivIco p (-p / 2) (y i - x i)
  have hz (i : Fin 2) : z i ∈ Ico 0 p := by
    simpa only [z, zero_add] using (AddCircle.equivIco p 0 (x i)).property
  have hδ (i : Fin 2) : |δ i| ≤ p / 2 := by
    obtain ⟨hl, hu⟩ := (AddCircle.equivIco p (-p / 2) (y i - x i)).property
    exact abs_le.mpr ⟨by change -(p / 2) ≤ δ i; dsimp only [δ]; linarith,
      by dsimp only [δ]; linarith⟩
  have hzx (i : Fin 2) : (z i : AddCircle p) = x i := AddCircle.coe_equivIco
  have hδxy (i : Fin 2) : (δ i : AddCircle p) = y i - x i := AddCircle.coe_equivIco
  have htx : torusProj z = x := funext hzx
  have hty : torusProj (z + δ) = y := by
    funext i
    change ((z i + δ i : ℝ) : AddCircle p) = y i
    rw [AddCircle.coe_add, hzx, hδxy]
    abel
  have hzNorm : ‖z‖ ≤ p := (pi_norm_le_iff_of_nonneg hp.le).mpr fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hz i).1]
    exact (hz i).2.le
  have hδNorm : ‖δ‖ ≤ p / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hδ i
  have hzB : z ∈ B := by
    change dist z 0 ≤ 2 * p
    rw [dist_zero_right]
    linarith
  have hyB : z + δ ∈ B := by
    change dist (z + δ) 0 ≤ 2 * p
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  have hδdist : ‖δ‖ ≤ dist x y := (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => by
    have hn : ‖(δ i : AddCircle p)‖ = |δ i| :=
      (AddCircle.norm_coe_eq_abs_iff p hp.ne').mpr (by
        rw [abs_of_pos hp]
        exact hδ i)
    rw [Real.norm_eq_abs, ← hn, hδxy i, ← dist_eq_norm]
    exact (dist_le_pi_dist y x i).trans_eq (dist_comm y x)
  have h := hK.dist_le_mul z hzB (z + δ) hyB
  change dist (f (torusProj z)) (f (torusProj (z + δ))) ≤ K * dist z (z + δ) at h
  rw [htx, hty, dist_comm z (z + δ), dist_eq_norm (z + δ) z, add_sub_cancel_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left hδdist K.coe_nonneg)


private theorem exists_holderWith_of_lipschitzWith_torus {F : Type*} [PseudoMetricSpace F]
    {f : Torus2 → F} {K β : ℝ≥0} (hK : LipschitzWith K f) (hβ : β ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C β f := by
  let D : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩
  have hDiam : ∀ x ∈ (univ : Set Torus2), ∀ y ∈ (univ : Set Torus2), edist x y ≤ D := by
    intro x _ y _
    have hπ : 0 < 2 * Real.pi := by positivity
    have hd : dist x y ≤ Real.pi := by
      refine (dist_pi_le_iff Real.pi_pos.le).2 fun j => ?_
      rw [dist_eq_norm]
      have h := AddCircle.norm_le_half_period (2 * Real.pi) (x := x j - y j) hπ.ne'
      rw [abs_of_pos hπ] at h
      linarith
    rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hd).trans_eq (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le)
  have hKL : HolderOnWith K 1 f (univ : Set Torus2) :=
    (holderWith_one.2 hK).holderOnWith univ
  have hH := HolderOnWith.of_le hDiam hKL hβ
  exact ⟨K * D ^ (1 - β : ℝ), holderOnWith_univ.mp hH⟩

section SmoothGaugeHolder

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- A smooth group-valued gauge belongs to the little Hölder gauge group
at each allowed exponent, using its constant sequence of smooth approximants. -/
theorem YMHSetting.isHolderGauge_of_isSmoothGauge {α : ℝ} (hα : 1 / 2 < α) (hα' : α < 1)
    {g : Torus2 → S.G} (hg : IsSmoothGauge S g) : IsHolderGauge S α g := by
  have hα₀ : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans hα
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_torusProj
    (f := gaugeMatrix S g) (hg.of_le (by simp))
  let β := α.toNNReal
  have hβ : β ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal _ hα₀.le]
    exact hα'.le
  obtain ⟨C, hH⟩ := exists_holderWith_of_lipschitzWith_torus hK hβ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuous.continuousOn
  have hsup : (⨆ x, ‖gaugeMatrix S g x‖ₑ) < ⊤ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) (iSup_le fun x => ?_) ENNReal.ofReal_lt_top
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x (mem_univ x))
  have hfin : holderNormLtOne α (gaugeMatrix S g) < ⊤ := by
    rw [holderNormLtOne, ite_eq_left ⟨hα₀, hα'⟩]
    exact ENNReal.add_lt_top.2 ⟨hsup, hH.eHolderNorm_le.trans_lt ENNReal.coe_lt_top⟩
  refine ⟨hα, hα', hfin, fun _ => g, fun _ => hg, ?_⟩
  simp [holderNormLtOne, hα₀, hα']

end SmoothGaugeHolder


end YangMillsGlobal


namespace YangMillsGlobal

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

/-- Difference estimate for composition on a convex chart with bounded Lipschitz derivative. -/
theorem norm_comp_sub_comp_sub_le_of_lipschitzOnWith_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} (hU : Convex ℝ U)
    (hd : ∀ p ∈ U, DifferentiableAt ℝ f p) {L K : ℝ≥0}
    (hL : ∀ p ∈ U, ‖fderiv ℝ f p‖ ≤ L)
    (hK : LipschitzOnWith K (fderiv ℝ f) U)
    {a₁ a₂ b₁ b₂ : E} (ha₁ : a₁ ∈ U) (ha₂ : a₂ ∈ U)
    (hb₁ : b₁ ∈ U) (hb₂ : b₂ ∈ U) :
    ‖(f a₁ - f b₁) - (f a₂ - f b₂)‖ ≤
      L * ‖(a₁ - b₁) - (a₂ - b₂)‖ +
        K * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) * ‖a₂ - b₂‖ := by
  let path (a b : E) (t : ℝ) := b + t • (a - b)
  have hpath (a b : E) (t : ℝ) :
      path a b t = (1 - t) • b + t • a := by
    dsimp only [path]
    module
  have hmem {a b : E} (ha : a ∈ U) (hb : b ∈ U) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) : path a b t ∈ U := by
    rw [hpath]
    exact hU hb ha (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let c (t : ℝ) := f (path a₁ b₁ t) - f (path a₂ b₂ t)
  let c' (t : ℝ) := fderiv ℝ f (path a₁ b₁ t) (a₁ - b₁) -
    fderiv ℝ f (path a₂ b₂ t) (a₂ - b₂)
  have hderiv {a b : E} (ha : a ∈ U) (hb : b ∈ U) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => f (path a b r)) (fderiv ℝ f (path a b t) (a - b)) t := by
    have hp : HasDerivAt (path a b) (a - b) t := by
      simpa only [path, id_eq, one_smul] using (((hasDerivAt_id t).smul_const (a - b)).const_add b)
    exact (hd _ (hmem ha hb ht)).hasFDerivAt.comp_hasDerivAt t hp
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt c (c' t) (Icc (0 : ℝ) 1) t :=
    ((hderiv ha₁ hb₁ ht).sub (hderiv ha₂ hb₂ ht)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖c' t‖ ≤ L * ‖(a₁ - b₁) - (a₂ - b₂)‖ +
        K * (‖a₁ - a₂‖ + ‖b₁ - b₂‖) * ‖a₂ - b₂‖ := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    let A := fderiv ℝ f (path a₁ b₁ t)
    let B := fderiv ℝ f (path a₂ b₂ t)
    have he : c' t = A ((a₁ - b₁) - (a₂ - b₂)) + (A - B) (a₂ - b₂) := by
      change A (a₁ - b₁) - B (a₂ - b₂) = _
      change _ = _ + (A (a₂ - b₂) - B (a₂ - b₂))
      rw [map_sub A (a₁ - b₁) (a₂ - b₂)]
      abel
    have hAB : ‖A - B‖ ≤ K * ‖path a₁ b₁ t - path a₂ b₂ t‖ := by
      simpa only [dist_eq_norm, A, B] using
        hK.dist_le_mul (path a₁ b₁ t) (hmem ha₁ hb₁ ht')
          (path a₂ b₂ t) (hmem ha₂ hb₂ ht')
    have hpath' : path a₁ b₁ t - path a₂ b₂ t =
        (1 - t) • (b₁ - b₂) + t • (a₁ - a₂) := by
      rw [hpath, hpath]
      module
    have hbnd : ‖path a₁ b₁ t - path a₂ b₂ t‖ ≤ ‖a₁ - a₂‖ + ‖b₁ - b₂‖ := by
      rw [hpath']
      calc
        _ ≤ ‖(1 - t) • (b₁ - b₂)‖ + ‖t • (a₁ - a₂)‖ := norm_add_le _ _
        _ = (1 - t) * ‖b₁ - b₂‖ + t * ‖a₁ - a₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht'.2),
            Real.norm_of_nonneg ht'.1]
        _ ≤ 1 * ‖a₁ - a₂‖ + 1 * ‖b₁ - b₂‖ := by
          rw [add_comm ((1 - t) * _)]
          exact add_le_add (mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (sub_le_self 1 ht'.1) (norm_nonneg _))
        _ = _ := by rw [one_mul, one_mul]
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hL _ (hmem ha₁ hb₁ ht')) (norm_nonneg _)))
        (((A - B).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hAB.trans (mul_le_mul_of_nonneg_left hbnd K.coe_nonneg)) (norm_nonneg _))))
  have hFinal := norm_image_sub_le_of_norm_deriv_le_segment_01' hDiff hbound
  have hEnd : c 1 - c 0 = (f a₁ - f b₁) - (f a₂ - f b₂) := by
    simp only [c, path, one_smul, zero_smul, add_zero]
    abel
  rw [hEnd] at hFinal
  exact hFinal

theorem holderNormLtOne_comp_sub_comp_le_of_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 < α ∧ α < 1)
    {f : E → F} {U : Set E} (hU : Convex ℝ U)
    (hd : ∀ p ∈ U, DifferentiableAt ℝ f p) {L K : ℝ≥0}
    (hL : ∀ p ∈ U, ‖fderiv ℝ f p‖ ≤ L)
    (hK : LipschitzOnWith K (fderiv ℝ f) U)
    {a b : Torus2 → E} (haU : MapsTo a univ U) (hbU : MapsTo b univ U)
    (ha : MemHolder (Real.toNNReal α) a) (hb : MemHolder (Real.toNNReal α) b)
    (hD : holderNormLtOne α (fun x => a x - b x) < ⊤) :
    holderNormLtOne α (fun x => f (a x) - f (b x)) ≤
      ((L : ℝ≥0∞) + K * (eHolderNorm (Real.toNNReal α) a + eHolderNorm (Real.toNNReal α) b)) *
        holderNormLtOne α (fun x => a x - b x) := by
  set D : Torus2 → E := fun x => a x - b x with hDdef
  set β := Real.toNNReal α
  have hLip : LipschitzOnWith L f U :=
    hU.lipschitzOnWith_of_nnnorm_fderiv_le hd (fun p hp => by exact_mod_cast hL p hp)
  simp only [holderNormLtOne, ite_eq_left hα] at hD ⊢
  set SD := ⨆ x : Torus2, ‖D x‖ₑ
  set MD := eHolderNorm β D
  set Ma := eHolderNorm β a
  set Mb := eHolderNorm β b
  have hSD : (SD.toNNReal : ℝ≥0∞) = SD := ENNReal.coe_toNNReal (ENNReal.add_ne_top.mp hD.ne).1
  have hMD : MemHolder β D := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hD.ne).2
  -- Hölder increments as enorm bounds
  have hinc {h : Torus2 → E} (hh : MemHolder β h)
      (x y : Torus2) :
      ‖h x - h y‖ₑ ≤ eHolderNorm β h * edist x y ^ (β : ℝ) := by
    have := hh.holderWith x y
    rw [edist_eq_enorm_sub] at this
    rwa [← hh.coe_nnHolderNorm_eq_eHolderNorm]
  -- pointwise difference estimate
  have hpt (x y : Torus2) :
      ‖(f (a x) - f (b x)) - (f (a y) - f (b y))‖ₑ ≤
        L * ‖D x - D y‖ₑ + K * (‖a x - a y‖ₑ + ‖b x - b y‖ₑ) * ‖D y‖ₑ := by
    have h := norm_comp_sub_comp_sub_le_of_lipschitzOnWith_fderiv hU hd hL hK
      (haU (mem_univ x)) (haU (mem_univ y)) (hbU (mem_univ x)) (hbU (mem_univ y))
    have hNN : ‖(f (a x) - f (b x)) - (f (a y) - f (b y))‖₊ ≤
        L * ‖D x - D y‖₊ + K * (‖a x - a y‖₊ + ‖b x - b y‖₊) * ‖D y‖₊ := by
      rw [← NNReal.coe_le_coe]
      simpa only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, hDdef] using h
    have := ENNReal.coe_le_coe.mpr hNN
    push_cast at this
    exact this
  have hDy (y : Torus2) : ‖D y‖ₑ ≤ SD := le_iSup (fun z : Torus2 => ‖D z‖ₑ) y
  have hHold : HolderWith
      (L * nnHolderNorm β D +
        K * (nnHolderNorm β a + nnHolderNorm β b) * SD.toNNReal) β
      (fun x => f (a x) - f (b x)) := by
    intro x y
    rw [edist_eq_enorm_sub]
    have e1 := hinc hMD x y
    have e2 := hinc ha x y
    have e3 := hinc hb x y
    calc _ ≤ _ := hpt x y
      _ ≤ L * (MD * edist x y ^ (β : ℝ)) +
          K * (Ma * edist x y ^ (β : ℝ) + Mb * edist x y ^ (β : ℝ)) * SD :=
        add_le_add (mul_le_mul_right e1 _)
          (mul_le_mul' (mul_le_mul_right (add_le_add e2 e3) _) (hDy y))
      _ = _ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
          ENNReal.coe_add, hSD, ha.coe_nnHolderNorm_eq_eHolderNorm,
          hb.coe_nnHolderNorm_eq_eHolderNorm, hMD.coe_nnHolderNorm_eq_eHolderNorm]
        let d := edist x y ^ (β : ℝ)
        change (L : ℝ≥0∞) * (MD * d) + K * (Ma * d + Mb * d) * SD =
          (L * MD + K * (Ma + Mb) * SD) * d
        rw [← add_mul Ma Mb d, add_mul (L * MD) (K * (Ma + Mb) * SD) d]
        ac_rfl
  have hSemi : eHolderNorm β (fun x => f (a x) - f (b x)) ≤
      L * MD + K * (Ma + Mb) * SD := by
    have := hHold.eHolderNorm_le
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, hSD, ha.coe_nnHolderNorm_eq_eHolderNorm,
      hb.coe_nnHolderNorm_eq_eHolderNorm, hMD.coe_nnHolderNorm_eq_eHolderNorm] using this
  have hSup : (⨆ x : Torus2, ‖f (a x) - f (b x)‖ₑ) ≤ L * SD := by
    refine iSup_le fun x => ?_
    have h := hLip (haU (mem_univ x)) (hbU (mem_univ x))
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub] at h
    exact h.trans (mul_le_mul_right (hDy x) _)
  calc _ ≤ L * SD + (L * MD + K * (Ma + Mb) * SD) := add_le_add hSup hSemi
    _ = (L * SD + L * MD) + K * (Ma + Mb) * SD := (add_assoc _ _ _).symm
    _ = L * (SD + MD) + K * (Ma + Mb) * SD := by rw [mul_add (L : ℝ≥0∞) SD MD]
    _ ≤ L * (SD + MD) + K * (Ma + Mb) * (SD + MD) := by
      gcongr
      exact le_self_add
    _ = ((L : ℝ≥0∞) + K * (Ma + Mb)) * (SD + MD) := by rw [add_mul]

/-- Composition with an analytic chart preserves little Hölder regularity when the
field's range lies in a smaller concentric ball. -/
theorem comp_mem_littleHolderSpaceLtOne_of_contDiffOn_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α r : ℝ} (hα : 0 < α ∧ α < 1) (hr : 0 < r) {c : E} {a : Torus2 → E}
    (ha : a ∈ littleHolderSpaceLtOne α) (haBall : ∀ x, ‖a x - c‖ ≤ r / 4)
    {f : E → F} (hf : ContDiffOn ℝ ω f (Metric.ball c r)) :
    f ∘ a ∈ littleHolderSpaceLtOne α := by
  classical
  obtain ⟨haFin, aSeq, haSmooth, haLim⟩ := ha
  let D := Metric.closedBall c (r / 2)
  have hDOpen : D ⊆ Metric.ball c r :=
    Metric.closedBall_subset_ball (by linarith)
  have hDConv : Convex ℝ D := convex_closedBall _ _
  have hDCompact : IsCompact D := isCompact_closedBall _ _
  have hfD : ContDiffOn ℝ 1 (fderiv ℝ f) D :=
    (hf.fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hDOpen
  obtain ⟨L₀, hL₀⟩ := hDCompact.exists_bound_of_continuousOn hfD.continuousOn
  let L := L₀.toNNReal
  have hL (p : E) (hp : p ∈ D) : ‖fderiv ℝ f p‖ ≤ L :=
    (hL₀ p hp).trans (Real.le_coe_toNNReal L₀)
  obtain ⟨K, hK⟩ := hfD.exists_lipschitzOnWith (by norm_num) hDConv hDCompact
  have hd (p : E) (hp : p ∈ D) : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hDOpen hp))).differentiableAt (by simp)
  have hfLip : LipschitzOnWith L f D :=
    hDConv.lipschitzOnWith_of_nnnorm_fderiv_le hd (fun p hp => by exact_mod_cast hL p hp)
  let β := α.toNNReal
  have hSemi (b : Torus2 → E) : eHolderNorm β b ≤ holderNormLtOne α b := by
    rw [holderNormLtOne, ite_eq_left hα]
    exact le_add_of_nonneg_left zero_le
  have hSup (b : Torus2 → E) (x : Torus2) : ‖b x‖ₑ ≤ holderNormLtOne α b := by
    rw [holderNormLtOne, ite_eq_left hα]
    exact (le_iSup (fun y : Torus2 => ‖b y‖ₑ) x).trans (le_add_of_nonneg_right zero_le)
  have hMem (b : Torus2 → E) (hb : holderNormLtOne α b < ⊤) : MemHolder β b :=
    eHolderNorm_ne_top.mp ((hSemi b).trans_lt hb).ne
  have hA (x : Torus2) : a x ∈ D := by
    change dist (a x) c ≤ r / 2
    rw [dist_eq_norm]
    exact (haBall x).trans (by linarith)
  have hHolder : HolderWith (L * nnHolderNorm β a) β (f ∘ a) := by
    intro x y
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hfLip (hA x) (hA y)).trans
      (mul_le_mul_right ((hMem a haFin).holderWith x y) _)
  have hFfin : holderNormLtOne α (f ∘ a) < ⊤ := by
    obtain ⟨B, hB⟩ := hDCompact.exists_bound_of_continuousOn (hf.continuousOn.mono hDOpen)
    rw [holderNormLtOne, ite_eq_left hα]
    apply ENNReal.add_lt_top.mpr
    refine ⟨?_, hHolder.eHolderNorm_le.trans_lt ENNReal.coe_lt_top⟩
    refine (show (⨆ x, ‖(f ∘ a) x‖ₑ) ≤ ENNReal.ofReal B from iSup_le fun x => ?_).trans_lt
      ENNReal.ofReal_lt_top
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB (a x) (hA x))
  let seq (n : ℕ) : Torus2 → F :=
    if ∀ x, aSeq n x ∈ D then f ∘ aSeq n else fun _ => f c
  have hSeqSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (seq n ∘ torusProj) := by
    by_cases hn : ∀ x, aSeq n x ∈ D
    · simp only [seq, ite_eq_left hn, Function.comp_assoc]
      exact (hf.of_le (by simp)).comp_contDiff (haSmooth n)
        (fun x => hDOpen (hn (torusProj x)))
    · simp only [seq, ite_eq_right hn, Function.comp_def]
      exact contDiff_const
  refine ⟨hFfin, seq, hSeqSmooth, ?_⟩
  let A := holderNormLtOne α a
  let B := (L : ℝ≥0∞) + K * (A + (A + 1))
  have hAfin : A ≠ ⊤ := haFin.ne
  have hBfin : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨hAfin,
      ENNReal.add_ne_top.mpr ⟨hAfin, ENNReal.one_ne_top⟩⟩)⟩
  have hLim : Tendsto (fun n => B * holderNormLtOne α (a - aSeq n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul haLim (Or.inr hBfin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp haLim _ (ENNReal.ofReal_pos.2
    (by positivity : 0 < r / 4)),
    ENNReal.tendsto_nhds_zero.mp haLim 1 one_pos] with n hn hn₁
  have hBall (x : Torus2) : aSeq n x ∈ D := by
    have hh := (hSup (a - aSeq n) x).trans hn
    rw [← ofReal_norm] at hh
    have hNorm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)] at hNorm
    change dist (aSeq n x) c ≤ r / 2
    rw [dist_eq_norm, ← sub_add_sub_cancel (aSeq n x) (a x) c]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev (aSeq n x)]
    exact (add_le_add hNorm (haBall x)).trans (by linarith)
  have hBn : holderNormLtOne α (aSeq n) ≤ A + 1 := by
    have he : aSeq n = a + -(a - aSeq n) := by abel
    rw [he]
    refine (holderNormLtOne_add_le hα _ _).trans ?_
    rw [holderNormLtOne_neg hα]
    exact add_le_add le_rfl hn₁
  have hBnFin : holderNormLtOne α (aSeq n) < ⊤ :=
    hBn.trans_lt (ENNReal.add_lt_top.mpr ⟨haFin, ENNReal.one_lt_top⟩)
  have hDfin : holderNormLtOne α (a - aSeq n) < ⊤ := hn₁.trans_lt ENNReal.one_lt_top
  have hEst := holderNormLtOne_comp_sub_comp_le_of_chart hα hDConv hd hL hK
      (fun x _ => hA x) (fun x _ => hBall x) (hMem a haFin) (hMem (aSeq n) hBnFin) hDfin
  have hEst' : holderNormLtOne α (f ∘ a - seq n) ≤
      ((L : ℝ≥0∞) + K * (eHolderNorm β a + eHolderNorm β (aSeq n))) *
        holderNormLtOne α (a - aSeq n) := by
    simpa only [seq, ite_eq_left hBall, Function.comp_def, Pi.sub_def, β] using hEst
  exact hEst'.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hSemi a) ((hSemi (aSeq n)).trans hBn)) zero_le)) zero_le)


end YangMillsGlobal


namespace YangMillsGlobal.YMHSetting

open Filter Set
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- A little Hölder gauge has a smooth reference for which the actual relative
gauge is the exponential of an arbitrarily small little Hölder logarithm. -/
theorem exists_small_relativeGauge_initialLog
    {α η : ℝ} (hη : 0 < η) {g : Torus2 → S.G} (hg : IsHolderGauge S α g) :
    ∃ h : Torus2 → S.G, IsSmoothGauge S h ∧
      ∃ z₀ : C(Torus2, 𝔤), ‖z₀‖ < η ∧ (⇑z₀) ∈ littleHolderSpaceLtOne α ∧
        ∀ x, S.gaugeExpElement (z₀ x) = (g * h⁻¹) x := by
  have hα : 0 < α ∧ α < 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hg.1, hg.2.1⟩
  obtain ⟨r, hr, L, log, hDiff, hLip, hOne, hExp⟩ := S.exists_analytic_gaugeLocalLog_entrywise
  let δ := min (r / 4) (η / (2 * ((L : ℝ) + 1)))
  have hDen : 0 < (L : ℝ) + 1 := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hη (by positivity))
  obtain ⟨h, hhSmooth, hh⟩ := S.exists_smoothGauge_reference_ball hδ hg
  have hhHolder := S.isHolderGauge_of_isSmoothGauge hg.1 hg.2.1 hhSmooth
  have hRel : IsHolderGauge S α (g * h⁻¹) :=
    S.isHolderGauge_mul hg (S.isHolderGauge_inv hhHolder)
  let A : Torus2 → GaugeMatrixSpace n := gaugeMatrix S (g * h⁻¹)
  have hAFin : holderNormLtOne α A < ⊤ := hRel.2.2.1
  have hALittle : A ∈ littleHolderSpaceLtOne α := by
    obtain ⟨_, _, hfin, seq, hseq, hlim⟩ := hRel
    exact ⟨hfin, fun k => gaugeMatrix S (seq k), hseq, hlim⟩
  have hSmall (x : Torus2) : ‖A x - 1‖ ≤ r / 4 :=
    (hh x).le.trans (min_le_left _ _)
  have hABall (x : Torus2) : A x ∈ Metric.ball (1 : GaugeMatrixSpace n) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hSmall x).trans_lt (by linarith)
  have hASemi : eHolderNorm α.toNNReal A < ⊤ := by
    rw [holderNormLtOne, ite_eq_left hα] at hAFin
    exact (ENNReal.add_lt_top.mp hAFin).2
  have hACont : Continuous A :=
    (eHolderNorm_ne_top.mp hASemi.ne).holderWith.continuous (Real.toNNReal_pos.2 hα.1)
  let z₀ : C(Torus2, 𝔤) := ⟨log ∘ A, hDiff.continuousOn.comp_continuous hACont hABall⟩
  have hzLittle : (⇑z₀) ∈ littleHolderSpaceLtOne α :=
    comp_mem_littleHolderSpaceLtOne_of_contDiffOn_ball hα hr hALittle hSmall hDiff
  have hSize : ‖z₀‖ ≤ η / 2 := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have hl := hLip.dist_le_mul (A x) (hABall x) 1 (Metric.mem_ball_self hr)
    rw [dist_eq_norm (log (A x)) (log 1), hOne, sub_zero, dist_eq_norm (A x) 1] at hl
    have hδcap : δ * ((L : ℝ) + 1) ≤ η / 2 := by
      calc
        _ ≤ (η / (2 * ((L : ℝ) + 1))) * ((L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hDen.le
        _ = η / 2 := by field_simp
    change ‖log (A x)‖ ≤ η / 2
    refine hl.trans ((mul_le_mul_of_nonneg_left (hh x).le L.coe_nonneg).trans ?_)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans hδcap
  refine ⟨h, hhSmooth, z₀, hSize.trans_lt (half_lt_self hη), hzLittle, fun x => ?_⟩
  apply S.matrixOf_injective
  change ((S.gaugeExpElement (z₀ x)).1 : GaugeMatrixSpace n) = S.matrixOf ((g * h⁻¹) x)
  rw [S.coe_gaugeExpElement]
  exact hExp ((g * h⁻¹) x) (hABall x)

end YangMillsGlobal.YMHSetting

end
