/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundMild
public import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Relative gauge heat seed and Duhamel jet with separate time weights -/

public section

open MeasureTheory Set
open scoped Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance splitJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance
noncomputable local instance splitJetSpace : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1
noncomputable local instance splitValueSpace : NormedSpace ℝ C(Torus2, E) := inferInstance
noncomputable local instance splitDirectionGroup : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
noncomputable local instance splitDirectionSpace : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
noncomputable local instance splitDerivativeGroup :
    NormedAddCommGroup C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
noncomputable local instance splitDerivativeSpace :
    NormedSpace ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) := inferInstance
local instance splitDerivativeNormSMul : NormSMulClass ℝ C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  @NormedSpace.toNormSMulClass ℝ (C(Torus2, (Fin 2 → ℝ) →L[ℝ] E)) _ _ splitDerivativeSpace
noncomputable local instance splitFieldsGroup :
    NormedAddCommGroup (TorusJetFields E) := inferInstance
noncomputable local instance splitFieldsSpace : NormedSpace ℝ (TorusJetFields E) := inferInstance
noncomputable local instance splitInputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance
noncomputable local instance splitOutputGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance
noncomputable local instance splitOutputSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, TorusJetFields E) := inferInstance

/-- Unweighted value and `t^c`-weighted spatial derivative of a first jet. -/
@[expose] noncomputable def roughJetSplitWeight (c t : ℝ) (z : torusC1Submodule E) :
    TorusJetFields E :=
  (z.1.1, t ^ c • z.1.2)

omit [CompleteSpace E] in
private theorem roughJetSplitWeight_add (c t : ℝ) (z w : torusC1Submodule E) :
    roughJetSplitWeight c t (z + w) = roughJetSplitWeight c t z + roughJetSplitWeight c t w := by
  apply Prod.ext
  · rfl
  · change t ^ c • (z.1.2 + w.1.2) = t ^ c • z.1.2 + t ^ c • w.1.2
    rw [smul_add]

omit [CompleteSpace E] in
private theorem roughJetSplitWeight_smul (c t m : ℝ) (z : torusC1Submodule E) :
    roughJetSplitWeight c t (m • z) = m • roughJetSplitWeight c t z := by
  apply Prod.ext
  · rfl
  · change t ^ c • m • z.1.2 = m • t ^ c • z.1.2
    rw [smul_comm]

private noncomputable def splitJetDerivativeCLM :
    torusC1Submodule E →L[ℝ] C(Torus2, (Fin 2 → ℝ) →L[ℝ] E) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (torusC1Submodule E).subtypeL

omit [CompleteSpace E] in
private theorem splitJetDerivativeCLM_apply (z : torusC1Submodule E) :
    splitJetDerivativeCLM z = z.1.2 := rfl

/-- The flat Duhamel operator into an unweighted value and a `t^c`-weighted derivative.
It needs `c ≤ 1/2` and `b < 1/2 + c`; the norm carries the small factor `T^(1/2+c-b)`. -/
theorem exists_roughFlatJetDuhamelCLM_splitWeight (c b : ℝ) (hc₁ : c ≤ 1 / 2)
    (hb : b < 1 / 2 + c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
      ∃ Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E),
        ‖Q‖ ≤ C * T ^ (1 / 2 + c - b) ∧
        ∀ f (t : Icc (0 : ℝ) T),
          Q f t = roughJetSplitWeight c t (roughFlatJetDuhamel hT b f t) := by
  have hb₁ : b < 1 := by linarith
  obtain ⟨A, hA, hK⟩ := exists_norm_flatHeatSmoothing_le E
  obtain ⟨C₀, hC₀, hI₀⟩ := exists_norm_volterraIntegral_le (a := 0) (b := b) zero_lt_one hb₁
  obtain ⟨C₁, hC₁, hI₁⟩ := exists_norm_volterraIntegral_le
    (a := (1 : ℝ) / 2) (b := b) (by norm_num) hb₁
  let C := max C₀ ((1 + A) * C₁)
  let α := 1 / 2 + c - b
  have hα : 0 < α := by dsimp only [α]; linarith
  have hC : 0 ≤ C := hC₀.trans (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁
  let X := C(Icc (0 : ℝ) T, C(Torus2, E))
  let fJet (f : X) (q : ℝ × ℝ) :=
    flatHeatSmoothing E (q.1 - q.2) (q.2 ^ (-b) • IccExtend hT f q.2)
  let j₀ := torusC1ValueCLM (E := E)
  let j₁ := splitJetDerivativeCLM (E := E)
  let W (f : X) (t : ℝ) := roughJetSplitWeight c t (roughFlatJetDuhamel hT b f t)
  have hP (f : X) : ContinuousOn (fun q : ℝ × ℝ => flatHeatSmoothing E (q.1 - q.2)
      (q.2 ^ (-b) • IccExtend hT f q.2)) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} := by
    apply ContinuousOn.clm_apply
    · exact (continuousOn_flatHeatSmoothing E).comp
        (continuous_fst.sub continuous_snd).continuousOn (fun q hq => sub_pos.mpr hq.2.1)
    · have hPow : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (-b))
          {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} :=
        continuous_snd.continuousOn.rpow_const fun q hq => Or.inl (ne_of_gt hq.1)
      exact hPow.smul (((f.continuous.Icc_extend' (h := hT)).comp continuous_snd).continuousOn)
  have hR (f : X) (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
      ‖fJet f (t, s)‖ ≤ ((1 + A) * ‖f‖) * (s ^ (-b) * (t - s) ^ (-(1 / 2 : ℝ))) ∧
      ‖(fJet f (t, s)).1.1‖ ≤ ‖f‖ * (s ^ (-b) * (t - s) ^ (-(0 : ℝ))) := by
    have hδ : 0 < t - s := sub_pos.mpr hst
    have hδ₁ : t - s ≤ 1 := (sub_le_self t hs.le).trans (ht.trans hT₁)
    have hτ : 0 ≤ s ^ (-b) := Real.rpow_nonneg hs.le _
    have hF : ‖s ^ (-b) • IccExtend hT f s‖ ≤ s ^ (-b) * ‖f‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hτ
    have hOp : ‖flatHeatSmoothing E (t - s)‖ ≤ (1 + A) * (t - s) ^ (-(1 : ℝ) / 2) := by
      have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ₁
        (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
      rw [add_mul, one_mul]
      exact (hK _ hδ).trans (add_le_add_left hp _)
    constructor
    · calc
        _ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖s ^ (-b) • IccExtend hT f s‖ :=
          (flatHeatSmoothing E (t - s)).le_opNorm _
        _ ≤ ((1 + A) * (t - s) ^ (-(1 : ℝ) / 2)) * (s ^ (-b) * ‖f‖) :=
          mul_le_mul hOp hF (norm_nonneg _)
            (mul_nonneg (add_nonneg zero_le_one hA) (Real.rpow_nonneg hδ.le _))
        _ = _ := by rw [neg_div]; ring
    · rw [neg_zero, Real.rpow_zero, mul_one, mul_comm ‖f‖]
      change ‖(flatHeatSmoothing E (t - s) (s ^ (-b) • IccExtend hT f s)).1.1‖ ≤ _
      rw [flatHeatSmoothing_value hδ]
      exact (((flatHeatOperator (E := E) (t - s)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (norm_flatHeatOperator_le_one (E := E) (t - s)))).trans hF
  have hcontSlice (f : X) (t : ℝ) (ht : t ≤ T) :
      ContinuousOn (fun s => fJet f (t, s)) (Ioo 0 t) :=
    (hP f).comp (continuousOn_const.prodMk continuousOn_id)
      (show MapsTo (fun s => (t, s)) (Ioo 0 t) _ from fun s hs => ⟨hs.1, hs.2, ht⟩)
  have hInt (f : X) (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => fJet f (t, s)) volume 0 t := by
    rcases ht.1.eq_or_lt with h₀ | hpos
    · rw [← h₀]
    · exact (hI₁ hpos (hcontSlice f t ht.2) fun s hs => (hR f t s hs.1 hs.2 ht.2).1).1
  have hNorm₁ (f : X) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖roughFlatJetDuhamel hT b f t‖ ≤ ((1 + A) * ‖f‖) * C₁ * t ^ (1 - 1 / 2 - b) :=
    (hI₁ ht.1 (hcontSlice f t ht.2) fun s hs => (hR f t s hs.1 hs.2 ht.2).1).2
  have hNorm₀ (f : X) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ‖j₀ (roughFlatJetDuhamel hT b f t)‖ ≤ ‖f‖ * C₀ * t ^ (1 - 0 - b) := by
    change ‖j₀ (∫ s in 0..t, fJet f (t, s))‖ ≤ _
    rw [← j₀.intervalIntegral_comp_comm (hInt f t ⟨ht.1.le, ht.2⟩)]
    refine (hI₀ ht.1 (j₀.continuous.comp_continuousOn (hcontSlice f t ht.2)) ?_).2
    intro s hs
    change ‖j₀ (fJet f (t, s))‖ ≤ _
    rw [show j₀ (fJet f (t, s)) = (fJet f (t, s)).1.1 from torusC1ValueCLM_apply _]
    exact (hR f t s hs.1 hs.2 ht.2).2
  have hZero (f : X) : W f 0 = 0 := by
    simp only [W, roughFlatJetDuhamel, intervalIntegral.integral_same, roughJetSplitWeight]
    exact Prod.ext rfl (smul_zero _)
  have hCont (f : X) : ContinuousOn (W f) (Icc 0 T) := by
    have hb₀ (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
        ‖j₀ (fJet f (t, s))‖ ≤ ‖f‖ * (s ^ (-b) * (t - s) ^ (-(0 : ℝ))) := by
      rw [show j₀ (fJet f (t, s)) = (fJet f (t, s)).1.1 from torusC1ValueCLM_apply _]
      exact (hR f t s hs hst ht).2
    have hbd (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
        ‖j₁ (fJet f (t, s))‖ ≤ ((1 + A) * ‖f‖) * (s ^ (-b) * (t - s) ^ (-(1 / 2 : ℝ))) := by
      rw [show j₁ (fJet f (t, s)) = (fJet f (t, s)).1.2 from splitJetDerivativeCLM_apply _]
      have hP' : ‖(fJet f (t, s)).1.2‖ ≤ ‖fJet f (t, s)‖ := le_max_right ..
      exact hP'.trans (hR f t s hs hst ht).1
    have hVal := continuousOn_weightedVolterraIntegral_of_norm_le (a := 0) (b := b) (c := 0)
      zero_lt_one hb₁ (by linarith) (norm_nonneg f)
      (j₀.continuous.comp_continuousOn (hP f)) hb₀
    have hDer := continuousOn_weightedVolterraIntegral_of_norm_le
      (a := (1 : ℝ) / 2) (b := b) (c := c) (F := fun q => j₁ (fJet f q)) (T := T)
      (by norm_num) hb₁ (by linarith)
      (mul_nonneg (add_nonneg zero_le_one hA) (norm_nonneg f))
      (j₁.continuous.comp_continuousOn (hP f)) hbd
    apply (hVal.prodMk hDer).congr
    intro t ht
    rcases ht.1.eq_or_lt with h₀ | hpos
    · rw [← h₀, hZero]
      simp only [lt_irrefl, ite_false]
      rfl
    · simp only [ite_eq_left hpos]
      change roughJetSplitWeight c t _ =
        (t ^ (0 : ℝ) • ∫ s in 0..t, j₀ (fJet f (t, s)), t ^ c • ∫ s in 0..t, j₁ (fJet f (t, s)))
      rw [j₀.intervalIntegral_comp_comm (hInt f t ht),
        j₁.intervalIntegral_comp_comm (hInt f t ht), Real.rpow_zero, one_smul]
      simp only [roughJetSplitWeight, roughFlatJetDuhamel, fJet, j₀, j₁,
        torusC1ValueCLM_apply, splitJetDerivativeCLM_apply]
  let L : X →ₗ[ℝ] C(Icc (0 : ℝ) T, TorusJetFields E) :=
    { toFun := fun f => ⟨fun t => W f t, (hCont f).domRestrict⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        change W (f + g) t = W f t + W g t
        have hEq : (fun s => fJet (f + g) (t, s)) =
            (fun s => fJet f (t, s) + fJet g (t, s)) := by
          funext s
          change (flatHeatSmoothing E (t - s)) (s ^ (-b) •
              (f (projIcc 0 T hT s) + g (projIcc 0 T hT s))) = _
          rw [smul_add, map_add]
          rfl
        change roughJetSplitWeight c t (∫ s in 0..(t : ℝ), fJet (f + g) (t, s)) = _
        rw [hEq, intervalIntegral.integral_add (hInt f t t.property) (hInt g t t.property)]
        exact roughJetSplitWeight_add c t _ _
      map_smul' := by
        intro m f
        apply ContinuousMap.ext
        intro t
        change W (m • f) t = m • W f t
        have hEq : (fun s => fJet (m • f) (t, s)) = (fun s => m • fJet f (t, s)) := by
          funext s
          change flatHeatSmoothing E (t - s) (s ^ (-b) • m • f (projIcc 0 T hT s)) = _
          rw [smul_comm (s ^ (-b)) m, map_smul]
          rfl
        change roughJetSplitWeight c t (∫ s in 0..(t : ℝ), fJet (m • f) (t, s)) = _
        let P := m • ContinuousLinearMap.id ℝ (torusC1Submodule E)
        have hS := P.intervalIntegral_comp_comm (hInt f t t.property)
        change (∫ s in 0..(t : ℝ), m • fJet f (t, s)) =
          m • ∫ s in 0..(t : ℝ), fJet f (t, s) at hS
        rw [hEq, hS]
        exact roughJetSplitWeight_smul c t m _ }
  have hL : ∀ f, ‖L f‖ ≤ (C * T ^ α) * ‖f‖ := by
    intro f
    have hNC : 0 ≤ (C * T ^ α) * ‖f‖ :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hT _)) (norm_nonneg f)
    refine (ContinuousMap.norm_le _ hNC).mpr fun t => ?_
    change ‖W f t‖ ≤ _
    rcases t.property.1.eq_or_lt with h₀ | ht
    · rw [← h₀, hZero, norm_zero]
      exact hNC
    · have hpos (r : ℝ) := Real.rpow_nonneg ht.le r
      have hScale : (t : ℝ) ^ α ≤ T ^ α := Real.rpow_le_rpow ht.le t.property.2 hα.le
      have ht₁ : (t : ℝ) ≤ 1 := t.property.2.trans hT₁
      change max ‖(roughFlatJetDuhamel hT b f t).1.1‖
        ‖(t : ℝ) ^ c • (roughFlatJetDuhamel hT b f t).1.2‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (hpos c)]
      apply max_le
      · calc
          _ ≤ ‖f‖ * C₀ * (t : ℝ) ^ (1 - 0 - b) := by
            simpa only [j₀, torusC1ValueCLM_apply] using hNorm₀ f t ⟨ht, t.property.2⟩
          _ ≤ ‖f‖ * C₀ * (t : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁
              (by dsimp only [α]; linarith)) (mul_nonneg (norm_nonneg f) hC₀)
          _ ≤ C * T ^ α * ‖f‖ := by
            rw [mul_comm ‖f‖ C₀, mul_right_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left ..) hScale (hpos α) hC) (norm_nonneg _)
      · calc
          _ ≤ (t : ℝ) ^ c * (((1 + A) * ‖f‖) * C₁ * (t : ℝ) ^ (1 - 1 / 2 - b)) :=
            mul_le_mul_of_nonneg_left
              ((le_max_right ..).trans (hNorm₁ f t ⟨ht, t.property.2⟩)) (hpos _)
          _ = ((1 + A) * C₁) * (t : ℝ) ^ α * ‖f‖ := by
            rw [show α = c + (1 - 1 / 2 - b) by dsimp only [α]; ring,
              Real.rpow_add ht c (1 - 1 / 2 - b)]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right ..) hScale (hpos α) hC) (norm_nonneg _)
  let Q := L.mkContinuous (C * T ^ α) hL
  exact ⟨Q, L.mkContinuous_norm_le (mul_nonneg hC (Real.rpow_nonneg hT _)) hL, fun _ _ => rfl⟩


open Filter in
/-- The split-weighted heat seed preserves the small initial value and the
vanishing derivative trace of the little Hölder logarithm. -/
theorem exists_initialLogSeed_splitWeightPath {κ T : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hT : 0 ≤ T) (z₀ : C(Torus2, E))
    (hz₀ : (z₀ : Torus2 → E) ∈ littleHolderSpaceLtOne (1 - κ)) :
    ∃ A : C(Icc (0 : ℝ) T, TorusJetFields E), A ⟨0, le_rfl, hT⟩ = (z₀, 0) ∧
      ∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) →
        A t = roughJetSplitWeight (κ / 2) t (flatHeatSmoothing E t z₀) := by
  let g (t : ℝ) : TorusJetFields E :=
    if 0 < t then roughJetSplitWeight (κ / 2) t (flatHeatSmoothing E t z₀) else (z₀, 0)
  have hS : ContinuousOn (fun t : ℝ => flatHeatSmoothing E t z₀) (Ioi 0) :=
    (continuousOn_flatHeatSmoothing E).clm_apply continuousOn_const
  have hPos : ContinuousOn
      (fun t : ℝ => roughJetSplitWeight (κ / 2) t (flatHeatSmoothing E t z₀)) (Ioi 0) := by
    have hV := (continuous_fst.comp continuous_subtype_val).comp_continuousOn hS
    have hD := (continuous_snd.comp continuous_subtype_val).comp_continuousOn hS
    have hW : ContinuousOn (fun t : ℝ => t ^ (κ / 2)) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ _ => Or.inr (half_pos hκ₀).le
    exact (hV.prodMk (hW.smul hD)).congr fun t _ => rfl
  have hZero : Tendsto g (𝓝[>] 0) (𝓝 (z₀, 0)) := by
    have hVal := tendsto_flatHeatSmoothing_value_initialLog z₀
    have hDer := tendsto_rpow_mul_norm_flatHeatSmoothing_derivative_of_littleHolder
      hκ₀ hκ₁ z₀ hz₀
    have hW : Tendsto (fun t : ℝ => t ^ (κ / 2) • (flatHeatSmoothing E t z₀).1.2)
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hDer.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    refine (hVal.prodMk_nhds hW).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [g, ite_eq_left ht0, roughJetSplitWeight]
  have hg0 : g 0 = (z₀, 0) := by simp only [g, lt_irrefl, ite_false]
  have hCont : ContinuousOn g (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with h₀ | hpos
    · subst h₀
      have hSub : Icc (0 : ℝ) T ⊆ insert 0 (Ioi 0) := fun s hs =>
        hs.1.eq_or_lt.elim (fun h => Or.inl h.symm) (fun h => Or.inr h)
      change Tendsto g (𝓝[Icc 0 T] 0) (𝓝 (g 0))
      refine tendsto_nhdsWithin_mono_left hSub ?_
      rw [nhdsWithin_insert]
      refine tendsto_sup.2 ⟨tendsto_pure_nhds g 0, ?_⟩
      rw [hg0]
      exact hZero
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hPos t hpos).continuousAt (Ioi_mem_nhds hpos)).congr ?_
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      simp only [g, ite_eq_left (show (0 : ℝ) < s from hs)]
  refine ⟨⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hCont⟩, hg0, fun t ht => ?_⟩
  change g t = _
  simp only [g, ite_eq_left ht]


end YangMillsGlobal

end
