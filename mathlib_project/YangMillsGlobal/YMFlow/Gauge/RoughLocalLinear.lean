/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundMild
import YangMillsGlobal.YMFlow.AdmissibleTimeScale
import YangMillsGlobal.Heat.PositiveTimeKernel

/-! # The flat Duhamel first jet for zero data and integrable forcing -/

public section

open Set MeasureTheory

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance unweightedJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance unweightedJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance valuePathSpace : NormedSpace ℝ C(Torus2, E) := inferInstance

noncomputable local instance timeValuePathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, C(Torus2, E)) := inferInstance

noncomputable local instance timeJetPathGroup (T : ℝ) :
    NormedAddCommGroup C(Icc (0 : ℝ) T, torusC1Submodule E) := inferInstance

noncomputable local instance timeJetPathSpace (T : ℝ) :
    NormedSpace ℝ C(Icc (0 : ℝ) T, torusC1Submodule E) := inferInstance

/-- The flat Duhamel operator applied to a forcing with the time factor `s ^ (-b)`
gives a continuous unweighted spatial jet down to zero when `b < 1/2`. -/
theorem exists_roughFlatJetDuhamelCLM_unweighted (b : ℝ) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
      ∃ Q : C(Icc (0 : ℝ) T, C(Torus2, E)) →L[ℝ]
          C(Icc (0 : ℝ) T, torusC1Submodule E),
        ‖Q‖ ≤ C * T ^ (1 / 2 - b) ∧
        ∀ f (t : Icc (0 : ℝ) T), Q f t = roughFlatJetDuhamel hT b f t := by
  obtain ⟨A, hA, hSmooth⟩ := exists_norm_flatHeatSmoothing_le E
  have hb₁ : b < 1 := hb.trans (by norm_num)
  obtain ⟨B, hB, hVolterra⟩ := exists_norm_volterraIntegral_le
    (a := (1 : ℝ) / 2) (b := b) (by norm_num) hb₁
  let C := (1 + A) * B
  have hC : 0 ≤ C := mul_nonneg (add_nonneg zero_le_one hA) hB
  refine ⟨C, hC, ?_⟩
  intro T hT hT₁
  let X := C(Icc (0 : ℝ) T, C(Torus2, E))
  let F (f : X) (q : ℝ × ℝ) :=
    flatHeatSmoothing E (q.1 - q.2) (q.2 ^ (-b) • IccExtend hT f q.2)
  have hCont (f : X) : ContinuousOn (F f) {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} := by
    apply ContinuousOn.clm_apply
    · exact (continuousOn_flatHeatSmoothing E).comp
        (continuous_fst.sub continuous_snd).continuousOn (fun q hq => sub_pos.mpr hq.2.1)
    · have hPow : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (-b))
          {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} :=
        continuous_snd.continuousOn.rpow_const fun q hq => Or.inl (ne_of_gt hq.1)
      exact hPow.smul (((f.continuous.Icc_extend' (h := hT)).comp continuous_snd).continuousOn)
  have hBound (f : X) (t s : ℝ) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
      ‖F f (t, s)‖ ≤ ((1 + A) * ‖f‖) * (s ^ (-b) * (t - s) ^ (-(1 / 2 : ℝ))) := by
    have hδ : 0 < t - s := sub_pos.mpr hst
    have hδ₁ : t - s ≤ 1 := (sub_le_self t hs.le).trans (ht.trans hT₁)
    have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ₁
      (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
    have hK : ‖flatHeatSmoothing E (t - s)‖ ≤ (1 + A) * (t - s) ^ (-(1 : ℝ) / 2) := by
      rw [add_mul, one_mul]
      exact (hSmooth _ hδ).trans (add_le_add_left hp _)
    have hsPow : 0 ≤ s ^ (-b) := Real.rpow_nonneg hs.le _
    have hF : ‖s ^ (-b) • IccExtend hT f s‖ ≤ s ^ (-b) * ‖f‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsPow]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hsPow
    dsimp only [F]
    calc
      _ ≤ ‖flatHeatSmoothing E (t - s)‖ * ‖s ^ (-b) • IccExtend hT f s‖ :=
        (flatHeatSmoothing E (t - s)).le_opNorm _
      _ ≤ ((1 + A) * (t - s) ^ (-(1 : ℝ) / 2)) * (s ^ (-b) * ‖f‖) :=
        mul_le_mul hK hF (norm_nonneg _)
          (mul_nonneg (add_nonneg zero_le_one hA) (Real.rpow_nonneg hδ.le _))
      _ = _ := by rw [neg_div]; ring
  have hSlice (f : X) (t : ℝ) (ht : t ≤ T) :
      ContinuousOn (fun s => F f (t, s)) (Ioo 0 t) :=
    (hCont f).comp (continuousOn_const.prodMk continuousOn_id)
      (show MapsTo (fun s => (t, s)) (Ioo 0 t) _ from fun s hs => ⟨hs.1, hs.2, ht⟩)
  have hInt (f : X) (t : Icc (0 : ℝ) T) :
      IntervalIntegrable (fun s => F f (t, s)) volume 0 t := by
    rcases t.property.1.eq_or_lt with h₀ | hp
    · rw [← h₀]
    · exact (hVolterra hp (hSlice f t t.property.2)
        fun s hs => hBound f t s hs.1 hs.2 t.property.2).1
  have hPath (f : X) : ContinuousOn (roughFlatJetDuhamel hT b f) (Icc 0 T) := by
    have hγ : 0 < 1 + 0 - (1 / 2 : ℝ) - b := by linarith only [hb]
    apply (continuousOn_weightedVolterraIntegral_of_norm_le
      (a := (1 : ℝ) / 2) (b := b) (c := 0)
      (by norm_num) hb₁ hγ (mul_nonneg (add_nonneg zero_le_one hA) (norm_nonneg f))
      (hCont f) (hBound f)).congr
    intro t ht
    by_cases hp : 0 < t
    · simp only [ite_eq_left hp, Real.rpow_zero, one_smul, roughFlatJetDuhamel, F]
    · have h₀ : t = 0 := le_antisymm (not_lt.mp hp) ht.1
      simp [h₀, roughFlatJetDuhamel]
  let L : X →ₗ[ℝ] C(Icc (0 : ℝ) T, torusC1Submodule E) :=
    { toFun := fun f => ⟨fun t => roughFlatJetDuhamel hT b f t,
          continuousOn_iff_continuous_domRestrict.mp (hPath f)⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        change (∫ s in 0..(t : ℝ), F (f + g) (t, s)) =
          (∫ s in 0..(t : ℝ), F f (t, s)) + ∫ s in 0..(t : ℝ), F g (t, s)
        rw [← intervalIntegral.integral_add (hInt f t) (hInt g t)]
        apply intervalIntegral.integral_congr
        intro s _
        change (flatHeatSmoothing E (t - s)) (s ^ (-b) •
            (f (projIcc 0 T hT s) + g (projIcc 0 T hT s))) = _
        rw [smul_add, map_add]
        rfl
      map_smul' := by
        intro m f
        apply ContinuousMap.ext
        intro t
        change (∫ s in 0..(t : ℝ), F (m • f) (t, s)) =
          m • ∫ s in 0..(t : ℝ), F f (t, s)
        let P := m • ContinuousLinearMap.id ℝ (torusC1Submodule E)
        have hS := P.intervalIntegral_comp_comm (hInt f t)
        change (∫ s in 0..(t : ℝ), m • F f (t, s)) =
          m • ∫ s in 0..(t : ℝ), F f (t, s) at hS
        rw [← hS]
        apply intervalIntegral.integral_congr
        intro s _
        change (flatHeatSmoothing E (t - s)) (s ^ (-b) • m • f (projIcc 0 T hT s)) = _
        rw [smul_comm (s ^ (-b)) m, map_smul]
        rfl }
  have hL (f : X) : ‖L f‖ ≤ (C * T ^ (1 / 2 - b)) * ‖f‖ := by
    have hPos := mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hT (1 / 2 - b))) (norm_nonneg f)
    refine (ContinuousMap.norm_le _ hPos).mpr fun t => ?_
    change ‖roughFlatJetDuhamel hT b f t‖ ≤ _
    rcases t.property.1.eq_or_lt with h₀ | hp
    · rw [← h₀, roughFlatJetDuhamel, intervalIntegral.integral_same]
      change ‖(0 : torusC1Submodule E)‖ ≤ _
      simpa using hPos
    · have hs := (hVolterra hp (hSlice f t t.property.2)
        fun s hs => hBound f t s hs.1 hs.2 t.property.2).2
      have hScale : (t : ℝ) ^ (1 / 2 - b) ≤ T ^ (1 / 2 - b) :=
        Real.rpow_le_rpow hp.le t.property.2 (sub_nonneg.mpr hb.le)
      calc
        _ ≤ ((1 + A) * ‖f‖) * B * (t : ℝ) ^ (1 - 1 / 2 - b) := hs
        _ = (C * (t : ℝ) ^ (1 / 2 - b)) * ‖f‖ := by
          rw [show (1 : ℝ) - 1 / 2 - b = 1 / 2 - b by ring]
          dsimp only [C]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hC) (norm_nonneg f)
  exact ⟨L.mkContinuous _ hL, L.mkContinuous_norm_le (mul_nonneg hC (Real.rpow_nonneg hT _)) hL,
    fun f t => rfl⟩

end YangMillsGlobal
