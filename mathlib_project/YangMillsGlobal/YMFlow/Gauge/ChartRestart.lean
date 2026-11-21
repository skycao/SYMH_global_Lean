module

public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import YangMillsGlobal.YMFlow.FlatHeat.FirstJet
import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Restarting a zero-datum rough Duhamel jet at a positive time -/

public section

open MeasureTheory Set

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance roughRestartJetGroup :
    NormedAddCommGroup (torusC1Submodule E) := inferInstance

noncomputable local instance roughRestartJetSpace :
    NormedSpace ℝ (torusC1Submodule E) := instNormedSpaceTorusC1

noncomputable local instance roughRestartValueSpace :
    NormedSpace ℝ C(Torus2, E) := inferInstance

/-- The zero-datum rough Duhamel jet restarts at any strictly positive time `m`.
On the shifted closed slab, including its right face `m + ℓ = T`, it is the free
graph evolution of its value at `m` plus the unweighted Duhamel jet of the
shifted unweighted forcing. The equality holds in the spatial \(C^1\) graph. -/
theorem exists_roughFlatJetDuhamel_restart_shift {T b m ℓ : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E))) (hm : 0 < m) (hℓ : 0 ≤ ℓ)
    (hmℓ : m + ℓ ≤ T) :
    ∃ g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)),
      (∀ s : Icc (0 : ℝ) ℓ, g s = roughHeatUnweight hT b f (m + (s : ℝ))) ∧
      ∀ t : Icc (0 : ℝ) ℓ, roughFlatJetDuhamel hT b f (m + (t : ℝ)) =
        flatHeatC1 (t : ℝ) (roughFlatJetDuhamel hT b f m) +
          roughFlatJetDuhamel hℓ 0 g (t : ℝ) := by
  have hP : ContinuousOn (roughHeatUnweight hT b f) (Ioc 0 T) := by
    have hp : ContinuousOn (fun s : ℝ => s ^ (-b)) (Ioc 0 T) :=
      continuousOn_id.rpow_const fun _ hs => Or.inl hs.1.ne'
    exact hp.smul (f.continuous.Icc_extend' (h := hT)).continuousOn
  have hMem (s : Icc (0 : ℝ) ℓ) : m + (s : ℝ) ∈ Ioc 0 T :=
    ⟨add_pos_of_pos_of_nonneg hm s.property.1, (add_le_add (le_refl m) s.property.2).trans hmℓ⟩
  let g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)) :=
    ⟨fun s => roughHeatUnweight hT b f (m + (s : ℝ)),
      hP.comp_continuous (continuous_const.add continuous_subtype_val) hMem⟩
  refine ⟨g, fun s => rfl, fun t => ?_⟩
  rcases t.property.1.eq_or_lt with h₀ | ht
  · have hz : roughFlatJetDuhamel hℓ 0 g 0 = 0 := by
      simp only [roughFlatJetDuhamel, intervalIntegral.integral_same]
    rw [← h₀, add_zero, flatHeatC1_zero, hz, add_zero]
  have hℓ₁ : ℓ ≤ 1 := by linarith only [hm, hmℓ, hT₁]
  have hR := roughFlatJetDuhamel_value_restart hT hT₁ hb f hm
    (le_add_of_nonneg_right t.property.1) (hMem t).2
  have hS := roughFlatJetDuhamel_value_eq_integral hℓ hℓ₁ (by norm_num : (0 : ℝ) < 1) g
    ⟨ht, t.property.2⟩
  have hShift := intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ))
    (f := fun s => flatHeatOperator (m + (t : ℝ) - s) (roughHeatUnweight hT b f s)) m
  simp only [add_zero] at hShift
  apply torusC1ValueCLM_injective (E := E)
  rw [map_add]
  simp only [torusC1ValueCLM_apply, flatHeatC1_value]
  rw [hR, hS, add_sub_cancel_left, ← hShift]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) ℓ := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  have hU : roughHeatUnweight hℓ 0 g s = roughHeatUnweight hT b f (m + s) := by
    change s ^ (-(0 : ℝ)) • IccExtend hℓ g s = _
    rw [neg_zero, Real.rpow_zero, one_smul, IccExtend_of_mem hℓ g hs']
    rfl
  change flatHeatOperator (m + (t : ℝ) - (m + s)) (roughHeatUnweight hT b f (m + s)) =
    flatHeatOperator ((t : ℝ) - s) (roughHeatUnweight hℓ 0 g s)
  rw [hU, add_sub_add_left_eq_sub]

/-- The same restart for any path agreeing with the zero-datum rough Duhamel jet,
such as the exponential-chart path exported by `exists_gaugeExpChartMild`. -/
theorem exists_roughFlatJet_path_restart_shift {T b m ℓ : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hb : b < 1) (f : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (J : Icc (0 : ℝ) T → torusC1Submodule E)
    (hJ : ∀ t, J t = roughFlatJetDuhamel hT b f t)
    (hm : 0 < m) (hℓ : 0 ≤ ℓ) (hmℓ : m + ℓ ≤ T) :
    ∃ g : C(Icc (0 : ℝ) ℓ, C(Torus2, E)),
      (∀ s : Icc (0 : ℝ) ℓ, g s = roughHeatUnweight hT b f (m + (s : ℝ))) ∧
      ∀ t : Icc (0 : ℝ) ℓ,
        J ⟨m + (t : ℝ), add_nonneg hm.le t.property.1,
            (add_le_add (le_refl m) t.property.2).trans hmℓ⟩ =
          flatHeatC1 (t : ℝ) (J ⟨m, hm.le, (le_add_of_nonneg_right hℓ).trans hmℓ⟩) +
            roughFlatJetDuhamel hℓ 0 g (t : ℝ) := by
  obtain ⟨g, hg, hEq⟩ := exists_roughFlatJetDuhamel_restart_shift hT hT₁ hb f hm hℓ hmℓ
  exact ⟨g, hg, fun t => by rw [hJ, hJ]; exact hEq t⟩

end YangMillsGlobal

end
