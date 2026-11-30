/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Estimates for the time scales T^{(1)}, T^{(2)}

Internal lemmas for `main:def-time-scales` (`Yang-Mills_Global.tex` L1986–1998): the uniform
dissipation bound over every witness of `timeScale2` (from the energy identity and nonnegative
energy; no existence of the flow is assumed), finiteness of the curvature energy of a smooth
connection, and explicit positive lower bounds for both time scales.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every smooth Yang–Mills flow from `A` dissipates at most the initial curvature energy:
2 ∫_0^t ‖∇_B^* F_B‖² ≤ ‖F_A‖² for all `t`. -/
theorem IsSmoothYMFlowFrom.two_mul_dissipation_le (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) (t : ℝ) :
    2 * ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 ≤
      eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 := by
  by_cases ht : 0 ≤ t
  · rw [← IsSmoothYMFlowFrom.energy_identity S hB ht]
    exact le_add_self
  · rw [Icc_eq_empty ht, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
    exact zero_le

/-- The curvature component F_{01} of a C¹ connection is continuous. -/
theorem continuous_curvature_zero_one (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) : Continuous (fun x => curvature S A x 0 1) := by
  let p (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have ha (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    ((p j).contDiff (n := 1)).comp hA
  have hc (j : Fin 2) : Continuous (fun y => A y j) :=
    continuous_of_continuous_comp_torusProj (ha j).continuous
  exact ((continuous_torusPartial (ha 1) 0).sub (continuous_torusPartial (ha 0) 1)).add
    ((S.bracket.toContinuousBilinearMap.continuous.comp (hc 0)).clm_apply (hc 1))

/-- A C¹ connection has finite `L²` curvature energy (frozen `covEnergy` normalization). -/
theorem eLpNorm_twoFormNorm_curvature_lt_top (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj)) :
    eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume < ⊤ := by
  have hc := continuous_curvature_zero_one S hA
  have hsq := eLpNorm_twoFormNorm_curvature_sq S (hc.norm.pow 2)
  have hne : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 ≠ ⊤ := by
    rw [hsq]
    exact ENNReal.ofReal_ne_top
  exact lt_top_iff_ne_top.mpr fun h => hne (by rw [h]; simp)

/-- T^{(1)}(A, 0) > 0 when ε₀, δ > 0 and the curvature energy is finite. -/
theorem timeScale1_zero_pos (S : YMHSetting n 𝔤 V) {ε₀ δ : ℝ} (r γ₀ : ℝ) (hε₀ : 0 < ε₀)
    (hδ : 0 < δ) {A : Torus2 → OneFormVal 𝔤}
    (hfin : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ≠ ⊤) :
    0 < timeScale1 S ε₀ δ r γ₀ A 0 := by
  unfold timeScale1
  refine lt_min ?_ (lt_min ?_ (lt_min (ENNReal.ofReal_pos.mpr hδ) (ENNReal.ofReal_pos.mpr hε₀)))
  · split_ifs with h0
    · simp
    · apply ENNReal.ofReal_pos.mpr
      have hN := ENNReal.toReal_pos h0 hfin
      have hlog : 0 < Real.log (max (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2
          volume).toReal 2) :=
        Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))
      exact mul_pos (mul_pos hε₀ (inv_pos.mpr hN)) hlog
  · rw [ite_eq_left eLpNorm_zero]
    simp

/-- Uniform lower bound for T^{(2)}: if ‖F_A‖²_{L²} ≤ C, then every witness flow and every
admissible time `t` satisfy t ≥ min(1/2, ε₀ / (2 (C + 1))). -/
theorem le_timeScale2_of_energy_le (S : YMHSetting n 𝔤 V) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {A : Torus2 → OneFormVal 𝔤} {C : ℝ} (hC : 0 ≤ C)
    (hE : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 ≤ ENNReal.ofReal C) :
    ENNReal.ofReal (min (1 / 2) (ε₀ / (2 * (C + 1)))) ≤ timeScale2 S ε₀ A := by
  unfold timeScale2
  refine le_iInf fun B => le_iInf fun hB => le_iInf fun t => le_iInf fun ht => ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
  have ht2 : t < ε₀ / (2 * (C + 1)) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hC1 : 0 < 2 * (C + 1) := by linarith
  have hlog : 1 - t ≤ Real.log t⁻¹ := by
    have h := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr ht0)
    rwa [inv_inv] at h
  have hεt : 2 * (C + 1) < ε₀ * t⁻¹ := by
    rw [lt_div_iff₀ hC1] at ht2
    rw [← div_eq_mul_inv, lt_div_iff₀ ht0]
    linarith
  have hpos : 0 < ε₀ * t⁻¹ := mul_pos hε₀ (inv_pos.mpr ht0)
  have hX : C < ε₀ * t⁻¹ * Real.log t⁻¹ := by
    have h1 : (1 : ℝ) / 2 < Real.log t⁻¹ := by linarith
    nlinarith [mul_pos hpos (sub_pos.mpr h1), hεt]
  have hle : ENNReal.ofReal (ε₀ * t⁻¹ * Real.log t⁻¹) ≤ ENNReal.ofReal C :=
    ht.2.trans ((IsSmoothYMFlowFrom.two_mul_dissipation_le S hB t).trans hE)
  rw [ENNReal.ofReal_le_ofReal_iff hC] at hle
  linarith

end YangMillsGlobal

end
