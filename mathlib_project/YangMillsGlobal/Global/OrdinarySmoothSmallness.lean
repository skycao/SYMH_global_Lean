/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.SmoothData.TimeScale1
public import YangMillsGlobal.Frozen.SmoothData.TimeScale2

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Global.Admissibility
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlowCalculus

/-! # Smooth curvature smallness at the admissible horizon -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; TeX L13302–13311). Smooth curvature smallness and the loss factor
bound at the minimum of the two time scales. -/
@[expose] def tau_smallness_internal (S : YMHSetting n 𝔤 V) : Prop :=
  (∃ C > (0 : ℝ),
    ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
      0 < ε → ε ≤ 10 ^ (-10 : ℤ) → 0 < δ → IsSmoothYMFlowFrom S A B →
      let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
      Real.sqrt T * Real.sqrt
        (∫ t in (0 : ℝ)..T, (⨆ x, twoFormNorm (curvature S (B t) x)) ^ 2) ≤
        C * Real.sqrt ε * |Real.log T|) ∧
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ᶠ ϰ : ℝ in 𝓝[>] 0,
    ∃ ε₁ > (0 : ℝ), ∀ {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn},
      ε ∈ Ioc 0 ε₁ → 0 < δ → IsSmoothYMFlowFrom S A B →
      let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
      lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ))

/-- Internal (#100; TeX L13304–13311). The smooth flow has a positive real horizon
at the minimum of the two time scales. -/
private theorem smooth_min_timeScale_toReal_pos (S : YMHSetting n 𝔤 V)
    {ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hε : 0 < ε) (hδ : 0 < δ) (hB : IsSmoothYMFlowFrom S A B) :
    0 < (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal := by
  have hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := by
    rw [← hB.2]
    exact contDiff_torus_slice hB.1.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  exact ENNReal.toReal_pos (timeScale_pos S r γ₀ hε hδ hA).ne'
    (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ A 0)

/-- Internal (#100; TeX L13302–13311). The smooth admissible horizon satisfies
the curvature smallness and loss factor bounds. -/
theorem tau_smallness_internal_thm (S : YMHSetting n 𝔤 V) : tau_smallness_internal S := by
  constructor
  · let K : ℝ := 3 / (2 * Real.pi) ^ 2 * 106
    have hK : 0 < K := by dsimp only [K]; positivity
    refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
    intro ε δ r γ₀ A B hε hεsmall hδ hB T
    have hεhalf : ε ≤ 1 / 2 := hεsmall.trans (by norm_num)
    have hT : 0 < T := smooth_min_timeScale_toReal_pos S hε hδ hB
    have hSquared := hB.mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale
      S δ r γ₀ hε hεhalf hT (show T ≤ T from le_rfl)
    simp_rw [twoFormNorm_curvature_eq_norm]
    rw [← Real.sqrt_mul hT.le]
    calc
      _ ≤ Real.sqrt (K * ε * |Real.log T| ^ 2) :=
        Real.sqrt_le_sqrt (by simpa only [K, mul_assoc] using hSquared)
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg hK.le hε.le), Real.sqrt_mul hK.le,
          Real.sqrt_sq (abs_nonneg _)]
  · intro C₀ hC₀
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hϰ
    obtain ⟨ε₁, hε₁, hLoss⟩ := IsSmoothYMFlowFrom.exists_lossFactor_le_rpow_neg S hC₀ hϰ
      (show 0 < deltaLossOf ϰ from pow_pos hϰ 256)
    refine ⟨min ε₁ (1 / 2), lt_min hε₁ one_half_pos, ?_⟩
    intro ε δ r γ₀ A B hε hδ hB T
    have hT : 0 < T := smooth_min_timeScale_toReal_pos S hε.1 hδ hB
    exact hLoss hB hε.1 (hε.2.trans (min_le_left _ _)) (hε.2.trans (min_le_right _ _)) hT
      (show T ≤ T from le_rfl)

end YangMillsGlobal

end
