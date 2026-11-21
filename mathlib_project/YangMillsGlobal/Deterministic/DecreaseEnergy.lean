module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Squared curvature energy under a perturbation

Internal helpers for `e:F_BS_expansion` in `Yang-Mills_Global.tex` L7352–7355.
The pointwise split is `curvature_add_connection` at `(0, 1)`.
-/

public section

open MeasureTheory

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal squared-norm expansion for continuous fields on the two-torus. -/
private theorem integral_norm_add_add_sq_of_continuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g h : Torus2 → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    (∫ x, ‖f x + (g x + h x)‖ ^ 2) =
      (∫ x, ‖f x‖ ^ 2) + 2 * (∫ x, inner ℝ (f x) (g x))
        + 2 * (∫ x, inner ℝ (f x) (h x)) + (∫ x, ‖g x + h x‖ ^ 2) := by
  have hbase : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcross {u : Torus2 → E} (hu : Continuous u) :
      Integrable (fun x => 2 * inner ℝ (f x) (u x)) volume :=
    (continuous_const.mul (hf.inner hu)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrest : Integrable (fun x => ‖g x + h x‖ ^ 2) volume :=
    ((hg.add hh).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ x, ‖f x‖ ^ 2 + 2 * inner ℝ (f x) (g x) + 2 * inner ℝ (f x) (h x)
          + ‖g x + h x‖ ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [norm_add_sq_real, inner_add_right]
        ring
    _ = _ := by
      have hsum := integral_add ((hbase.add (hcross hg)).add (hcross hh)) hrest
      have hcrossSum := integral_add (hbase.add (hcross hg)) (hcross hh)
      simp only [Pi.add_apply] at hsum hcrossSum
      rw [hsum, hcrossSum, integral_add hbase (hcross hg),
        integral_const_mul, integral_const_mul]

/-- Internal squared `L²` curvature expansion from `Yang-Mills_Global.tex` L7352–7355. -/
theorem integral_norm_curvature_add_sq (S : YMHSetting n 𝔤 V) {B C : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hC : ContDiff ℝ 1 (C ∘ torusProj)) :
    (∫ x, ‖curvature S (fun y => B y + C y) x 0 1‖ ^ 2) =
      (∫ x, ‖curvature S B x 0 1‖ ^ 2)
        + 2 * (∫ x, inner ℝ (curvature S B x 0 1)
            (covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x))
        + 2 * (∫ x, inner ℝ (curvature S B x 0 1) (S.bracket (C x 0) (C x 1)))
        + (∫ x, ‖(covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x)
            + S.bracket (C x 0) (C x 1)‖ ^ 2) := by
  let curl (x : Torus2) :=
    covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x
  let commutator (x : Torus2) := S.bracket (C x 0) (C x 1)
  have hcomponent {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
      (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hcurl : Continuous curl :=
    (continuous_covD_bracket S hB (hcomponent hC 1) 0).sub
      (continuous_covD_bracket S hB (hcomponent hC 0) 1)
  have hCcontinuous (j : Fin 2) : Continuous (fun y => C y j) :=
    continuous_of_continuous_comp_torusProj (hcomponent hC j).continuous
  have hcommutator : Continuous commutator :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hCcontinuous 0)).clm_apply
      (hCcontinuous 1)
  calc
    _ = ∫ x, ‖curvature S B x 0 1 + (curl x + commutator x)‖ ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        have hsplit := curvature_add_connection S
          (fun j => (hcomponent hB j).differentiable one_ne_zero)
          (fun j => (hcomponent hC j).differentiable one_ne_zero) x 0 1
        change curvature S (fun y => B y + C y) x 0 1 =
          curvature S B x 0 1 + curl x + commutator x at hsplit
        dsimp only
        rw [hsplit, add_assoc]
    _ = _ := integral_norm_add_add_sq_of_continuous
      (continuous_curvature_zero_one S hB) hcurl hcommutator

end YangMillsGlobal

end
