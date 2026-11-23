module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureHeatEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Rough-start: terminal curvature against the earlier spatial suprema -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Terminal curvature is below the earlier spatial supremum (diamagnetic domination of the
actual adjoint scalar kernel). -/
private theorem ofReal_norm_curvature01_le_iSup_of_flow
    (S : YMHSetting n 𝔤 V) {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    ENNReal.ofReal ‖curvature S (B t) x 0 1‖ ≤
      ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖ := by
  obtain ⟨⟨p, hp⟩, -⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hB
  have hSub : Icc s t ⊆ Ioc 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hBc : IsYMFlowOn S (Icc s t) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun r hr z => hB.2 r (interior_mono hSub hr) z⟩
  have hrep := curvature_eq_integral_isCovHeatKernel_bracket S hs hst ht hBc hp
    (t := t) ⟨hst, le_rfl⟩ x
  have hB₁ : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj) := fun r hr =>
    contDiff_torusLift_slice (hB.1.of_le (by simp)) ⟨hs.trans hr.1, hr.2.le.trans ht⟩
  set M : ENNReal := ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖
  rcases eq_top_or_lt_top M with hM | hM
  · rw [hM]; exact le_top
  have hz : ∀ z, ‖curvature S (B s) z 0 1‖ ≤ M.toReal := fun z =>
    (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp
      (le_iSup (fun z => ENNReal.ofReal ‖curvature S (B s) z 0 1‖) z)
  have hlag : 0 < t - s := sub_pos.mpr hst
  have hKrow : Continuous (fun y => torusHeatKernel (t - s) (x - y)) :=
    (continuous_torusHeatKernel hlag).comp (continuous_const.sub continuous_id)
  have hrow : ∫ y, torusHeatKernel (t - s) (x - y) = 1 := by
    rw [integral_sub_left_eq_self (torusHeatKernel (t - s)) volume x,
      integral_torusHeatKernel hlag]
  have hnorm : ‖curvature S (B t) x 0 1‖ ≤ M.toReal := by
    rw [hrep]
    calc _ ≤ ∫ y, torusHeatKernel (t - s) (x - y) * M.toReal :=
          norm_integral_le_of_norm_le
            ((hKrow.mul continuous_const).integrable_of_hasCompactSupport
              (.of_compactSpace _))
            (Filter.Eventually.of_forall fun y =>
              ((p s y t x).le_opNorm _).trans
                (mul_le_mul
                  (Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew S.bracket
                    S.inner_bracket_left hp hs hst ht hB₁ y x)
                  (hz y) (norm_nonneg _) (torusHeatKernel_pos hlag _).le))
      _ = M.toReal := by rw [integral_mul_const, hrow, one_mul]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans ENNReal.ofReal_toReal_le

/-- The terminal curvature is controlled by the zeroth-order time integral on the
last half of the positive slab. -/
theorem ofReal_mul_norm_curvature_le_two_mul_curvNorm_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (ht : t ∈ Ioc 0 T) (x : Torus2) :
    ENNReal.ofReal (t * ‖curvature S (B t) x 0 1‖) ≤
      2 * curvNorm S B (fun r => curvature S (B r)) (t / 2) t 0 := by
  have ht0 : 0 < t := ht.1
  have hpt : ∀ r ∈ Ico (t / 2) t, ENNReal.ofReal ‖curvature S (B t) x 0 1‖ ≤
      ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z)) := fun r hr => by
    simp_rw [twoFormNorm_curvature_eq_norm]
    exact ofReal_norm_curvature01_le_iSup_of_flow S hB (by linarith [hr.1]) hr.2 ht.2 x
  have hlow : ENNReal.ofReal ‖curvature S (B t) x 0 1‖ * ENNReal.ofReal (t / 2) ≤
      twoFormL1LinfNorm (fun r => curvature S (B r)) (t / 2) t := by
    calc ENNReal.ofReal ‖curvature S (B t) x 0 1‖ * ENNReal.ofReal (t / 2)
        = ∫⁻ _ in Ico (t / 2) t, ENNReal.ofReal ‖curvature S (B t) x 0 1‖ := by
          rw [setLIntegral_const, Real.volume_Ico, show t - t / 2 = t / 2 by ring, mul_comm]
      _ ≤ ∫⁻ r in Ico (t / 2) t,
            ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z)) :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ ≤ twoFormL1LinfNorm (fun r => curvature S (B r)) (t / 2) t :=
          lintegral_mono_set Ico_subset_Icc_self
  have h0 := twoFormL1LinfNorm_le_curvNorm S B (fun r => curvature S (B r)) (t / 2) t 0
  have heq : t * ‖curvature S (B t) x 0 1‖ = 2 * (‖curvature S (B t) x 0 1‖ * (t / 2)) := by
    ring
  rw [heq, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_left (hlow.trans h0) zero_le
end YangMillsGlobal
end
