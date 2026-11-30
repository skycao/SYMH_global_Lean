/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.Setting.YMHSetting

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Covariant integration by parts on the two-torus
-/

public section

open MeasureTheory Set

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continuous first derivatives of the lifts suffice for continuity of the covariant derivative. -/
theorem continuous_covD_bracket (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {u : Torus2 → 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j : Fin 2) :
    Continuous (covD S.bracket A j u) := by
  have hAc := continuous_of_continuous_comp_torusProj hA.continuous
  have hAj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp hAc
  apply (continuous_torusPartial hu j).add
  exact (S.bracket.toContinuousBilinearMap.continuous.comp hAj).clm_apply
    (continuous_of_continuous_comp_torusProj hu.continuous)

theorem integral_inner_covD_eq_neg (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    {u v : Torus2 → 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hv : ContDiff ℝ 1 (v ∘ torusProj)) (j : Fin 2) :
    ∫ x, inner ℝ (covD S.bracket A j u x) (v x) =
      -∫ x, inner ℝ (u x) (covD S.bracket A j v x) := by
  let f : Torus2 → ℝ := fun x => inner ℝ (u x) (v x)
  have hf : ContDiff ℝ 1 (f ∘ torusProj) := hu.inner ℝ hv
  have hpartial (x : Torus2) :
      torusPartial j f x = inner ℝ (covD S.bracket A j u x) (v x) +
        inner ℝ (u x) (covD S.bracket A j v x) := by
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    have hu' := hu.differentiable (by simp) y
    have hv' := hv.differentiable (by simp) y
    rw [torusPartial_torusProj (hf.differentiable (by simp) y), covD, covD,
      torusPartial_torusProj hu', torusPartial_torusProj hv']
    have hp := fderiv_inner_apply ℝ hu' hv' (Pi.single j 1)
    change fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) = _ at hp
    rw [hp, inner_add_left, inner_add_right, S.inner_bracket_left]
    simp only [Function.comp_apply]
    abel
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  have hvc := continuous_of_continuous_comp_torusProj hv.continuous
  have hlc : Continuous (fun x => inner ℝ (covD S.bracket A j u x) (v x)) :=
    (continuous_covD_bracket S hA hu j).inner hvc
  have hrc : Continuous (fun x => inner ℝ (u x) (covD S.bracket A j v x)) :=
    huc.inner (continuous_covD_bracket S hA hv j)
  have hleft := hlc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hright := hrc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hz := integral_torusPartial_eq_zero hf j
  rw [show torusPartial j f = _ from funext hpartial, integral_add hleft hright] at hz
  exact eq_neg_of_add_eq_zero_left hz

end YangMillsGlobal

end
