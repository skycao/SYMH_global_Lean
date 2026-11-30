/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Frozen.Local.DyadicCutoffN
public import YangMillsGlobal.Frozen.Local.LowDyadicScale
public import YangMillsGlobal.Frozen.Local.SpaceTimeWords
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Local.SolBlockNorm
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Frozen.Local.LossFactor

import YangMillsGlobal.LocalTheory.WeightedSpaces

/-!
# Provider for the frozen Section 7 anchor `solution_spaces_hoelder_v1`

The source is `Yang-Mills_Global.tex` revision `54eeb35`, L8298–8314.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs.Section7

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Candidate for `local:lem-solution-spaces-hoelder` (L8298–8314, display L8303–8306). For
`α ∈ ℝ`, `η ∈ (−2, 0]`, `0 ≤ β ≤ 2`, `0 ≤ m ≤ 8`, `M = 2^j ≥ N_lo` and `φ_M` vanishing at the
times `t ∈ [0, T]` with `t < c M⁻²` (the reading of "`φ_M(t) = 0` for all `t ≪ M⁻²`", S7-1, `C`
depending on `c`):
`‖t^{−η/2} ∇^{(m)}_{t,x} φ_M‖_{C_t^{β/2} L_x^∞} ≤ C M^{−α+β+m} ‖φ_M‖_{S_M^{α,η}}`.
`∇^{(m)}_{t,x}` is the sum over the words of parabolic order `m` (ruling 5), so the left side is
the sum over `spaceTimeWords m` of the frozen `timeRegLrENorm T (β/2) ⊤` (`C^{β/2}_t L^∞_x` on
`[0, T]`; at `β = 0` the supremum norm, ruling 15). Value space and action generic (S7-3), the
background `B` arbitrary (S7-2); `0 < T ≤ 1/128` and `M ≥ N_lo` as in the source (L8207, L8300).
Helper: `exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm` (`LocalTheory/WeightedSpaces.lean`),
one word at a time, plus `timeRegLrENorm ≤ timeHolderLrENorm` for `β ≥ 0` and the finite sum over
`spaceTimeWords m` (constant `C · length`). Missing: nothing (assembled in `Assembly7.lean`). -/
theorem solution_spaces_hoelder {α η β c : ℝ} {m : ℕ} (hη : -2 < η) (hη' : η ≤ 0)
    (hβ : 0 ≤ β) (hβ' : β ≤ 2) (hm : m ≤ 8) (hc : 0 < c) :
    ∃ C : ℝ, ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤) (T : ℝ) (j : ℕ)
      (φ : ℝ → Torus2 → E),
      0 < T → T ≤ 1 / 128 → lowDyadicScale T ≤ (2 : ℝ) ^ j →
      (∀ t ∈ Icc (0 : ℝ) T, t < c / ((2 : ℝ) ^ j) ^ 2 → φ t = 0) →
      ((spaceTimeWords m).map fun w =>
          timeRegLrENorm T (β / 2) ⊤
            (fun t x => t ^ (-η / 2) • spaceTimeDerivativeWord act B T φ w t x)).sum ≤
        ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-α + β + m)) *
          solBlockNorm act B T α η ((2 : ℝ) ^ j) φ := by
  -- The per-word estimate holds for every real weight.
  have _ := And.intro hη hη'
  obtain ⟨C, hC, hHolder⟩ :=
    exists_timeHolderLrENorm_le_rpow_mul_solBlockNorm (𝔤 := 𝔤) (E := E)
      (α := α) (η := η) hβ hβ' hc
  refine ⟨(spaceTimeWords m).length * C, ?_⟩
  intro act B T j φ _hT _hsmall _hscale hφ
  let M : ℝ := 2 ^ j
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  let K := ENNReal.ofReal C * ENNReal.ofReal (M ^ (-α + β + m)) *
    solBlockNorm act B T α η M φ
  calc
    _ ≤ ((spaceTimeWords m).map fun _ => K).sum := by
      refine List.sum_le_sum fun w hw => ?_
      have hOrder := (mem_spaceTimeWords_iff m w).1 hw
      let g (t : ℝ) (x : Torus2) := t ^ (-η / 2) • spaceTimeDerivativeWord act B T φ w t x
      change timeRegLrENorm T (β / 2) ⊤ g ≤ K
      have hReg : timeRegLrENorm T (β / 2) ⊤ g ≤ timeHolderLrENorm T (β / 2) ⊤ g := by
        have hHalf : 0 ≤ β / 2 := div_nonneg hβ (by norm_num)
        rw [timeRegLrENorm, ite_eq_right (not_lt.mpr hHalf)]
        by_cases hZero : β / 2 = 0
        · rw [ite_eq_left hZero, timeHolderLrENorm]
          exact le_self_add
        · simp only [ite_eq_right hZero, le_refl]
      have hWord := hHolder w (hOrder ▸ hm) act B T M φ hM hφ
      exact hReg.trans (by simpa only [hOrder, ENNReal.ofReal_mul hC.le, K] using hWord)
    _ = _ := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [K, M, mul_assoc]

end YangMillsGlobal.Proofs.Section7

end
