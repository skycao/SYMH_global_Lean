/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicDuhamel
public import YangMillsGlobal.Frozen.Local.IsParabolicC10On
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.LocalTheory.DuhamelCommutator
import YangMillsGlobal.LocalTheory.WeightedSchauder

/-!
# Provider for the derivative commutator

Provider for `kernel:lem-commutator-derivative`, TeX L8793–8798.
The lead orchestrator freezes the anchor at this type.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- TeX L8793–8798 (kernel:lem-commutator-derivative). -/
theorem weighted_dyadicDuhamel_covD_commutator_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ in atTop, ∀ ϰ : ℝ, 0 ≤ roughDataWeightOf ϰ → roughDataWeightOf ϰ ≤ 1 →
      ∀ χ ∈ dyadicCutoffClass, ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
          {G : ℝ → Torus2 → E} {j : ℕ} (i : Fin 2),
          0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B p →
          lowDyadicScale T ≤ (2 : ℝ) ^ j →
          IsParabolicC10On act B T G →
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖covD act (B t) i (G t) x‖ₑ) < ⊤ →
          let M : ℝ := (2 : ℝ) ^ j
          (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2,
            ‖covD act (B t) i (dyadicDuhamel p χ M G t) x -
              dyadicDuhamel p χ M (fun s => covD act (B s) i (G s)) t x‖ₑ) ≤
            ENNReal.ofReal C * lossFactor S C₀ ϰ T B *
              ENNReal.ofReal (T ^ (-(1 - roughDataWeightOf ϰ) / 2)) *
              ENNReal.ofReal (M ^ (-(2 - roughDataWeightOf ϰ))) *
              (⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  intro ϰ hw hw₁ χ hχ
  obtain ⟨C, hC, hbound⟩ := exists_weighted_dyadicDuhamel_covD_commutator_le S act hLie hSkew χ hχ
  refine ⟨C, hC, ?_⟩
  intro T B p G j i hT hT₁ hB hp hj hG hV M
  let U : ℝ≥0∞ := ⨆ t ∈ Ioc (0 : ℝ) T, ⨆ x : Torus2, ‖G t x‖ₑ
  change _ ≤ _ * U
  by_cases hU₀ : U = 0
  · have hG₀ (s : ℝ) (hs : s ∈ Ioc 0 T) : G s = 0 := by
      funext y
      have hle : ‖G s y‖ₑ ≤ U :=
        le_iSup_of_le s (le_iSup_of_le hs (le_iSup (fun x : Torus2 => ‖G s x‖ₑ) y))
      rw [hU₀] at hle
      exact enorm_eq_zero.mp (le_zero_iff.mp hle)
    have hDG₀ (s : ℝ) (hs : s ∈ Ioc 0 T) : covD act (B s) i (G s) = 0 := by
      rw [hG₀ s hs]
      funext y
      simp [covD, torusPartial]
    have hDuh (F : ℝ → Torus2 → E) (hF : ∀ s ∈ Ioc 0 T, F s = 0)
        {t : ℝ} (ht : t ∈ Ioc 0 T) : dyadicDuhamel p χ M F t = 0 := by
      funext x
      unfold dyadicDuhamel
      calc
        _ = ∫ _ in Ioo (0 : ℝ) t ×ˢ (univ : Set Torus2), (0 : E) := by
          refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) ?_
          intro z hz
          simp only [hF z.1 ⟨hz.1.1, hz.1.2.le.trans ht.2⟩, Pi.zero_apply, map_zero]
        _ = 0 := by simp
    refine le_trans (iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_) zero_le
    simp [hDuh G hG₀ ht, hDuh _ hDG₀ ht, covD, torusPartial]
  have hM : 0 < M := pow_pos zero_lt_two j
  have hCne := (ENNReal.ofReal_pos.mpr hC).ne'
  have hTne := (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos hT (-(1 - roughDataWeightOf ϰ) / 2))).ne'
  have hMne := (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos hM (-(2 - roughDataWeightOf ϰ)))).ne'
  by_cases hΛ : lossFactor S C₀ ϰ T B = ⊤
  · rw [hΛ, ENNReal.mul_top hCne, ENNReal.top_mul hTne, ENNReal.top_mul hMne,
      ENNReal.top_mul hU₀]
    exact le_top
  by_cases hU : U = ⊤
  · have hΛne := (zero_lt_one.trans_le (one_le_lossFactor S hC₀ ϰ T B)).ne'
    rw [hU, ENNReal.mul_top (mul_ne_zero (mul_ne_zero (mul_ne_zero hCne hΛne) hTne) hMne)]
    exact le_top
  exact hbound i hC₀ hw hw₁ hT hT₁ hB hp (lt_top_iff_ne_top.mpr hΛ) hj hG
    (lt_top_iff_ne_top.mpr hU) hV

end YangMillsGlobal.Proofs.Section7

end
