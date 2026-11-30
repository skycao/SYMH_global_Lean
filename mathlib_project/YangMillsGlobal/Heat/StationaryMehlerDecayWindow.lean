/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSourceWindow

import Mathlib.Tactic.GCongr

/-! # The near–Yang–Mills estimate with the enclosing slab's smallness bound -/

public section

open Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Mehler operator error in the quadratic term of TeX 12736–12743,
with the smallness and exponential factor measured on the enclosing slab. -/
theorem exists_norm_stationaryMehler_rayRemainder_le_enclosingSourceNorm
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S U B).toReal
          let Υ := (nearYangMillsFlowNorm S U B).toReal
          (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5 ≤ c₀ →
          ∀ {a : ℝ} (ha : 0 < a) {b : ℝ≥0} (_hb : 0 < (b : ℝ)) (hab : a + b ≤ (U : ℝ)),
            ∀ (y : Fin 2 → ℝ) (x : Torus2),
              let _ : CompleteSpace (OneFormVal 𝔤) :=
                FiniteDimensional.complete ℝ (OneFormVal 𝔤)
              let z := centredCellLift y x - y
              let X := curvature S (B a) (torusProj y) 0 1
              let D := oneFormDiagonalAction S.bracket
              let hShift : IsYMFlowOn S (Icc 0 (b : ℝ)) (fun r => B (a + r)) :=
                (hB.comp_const_add a).mono fun _r hr =>
                  ⟨add_nonneg ha.le hr.1, (add_le_add le_rfl hr.2).trans hab⟩
              let P := transportAlongRay D
                (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
                (B := fun r => B (a + r)) (s := 0) (T := (b : ℝ))
                hShift.1.continuousOn y b z 1
              ‖χ z • (P.adjoint.comp (q a (torusProj y) (a + b) x) -
                stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z)‖ ≤
                  C * (c₀ + (b : ℝ) ^ (10 : ℕ)) * Real.exp (C₀ * U * Φ) *
                    (b : ℝ) ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
  obtain ⟨C₀, C, hC₀, hC, hWin⟩ :=
    exists_norm_stationaryMehler_rayRemainder_le_sourceNorm_on_window S hχ hχs hχ₁
  refine ⟨C₀, C, hC₀, hC, ?_⟩
  intro U B hB q hq hU₁ c₀ Φ Υ hSmall a ha b hb hab y x _ z X D hShift P
  have hbU : (b : ℝ) ≤ U := (le_add_of_nonneg_left ha.le).trans hab
  obtain ⟨hΦTop, hΥTop⟩ := nearYangMills_sourceNorms_ne_top_of_isYMFlowOn S (hb.trans_le hbU) hB
  obtain ⟨hΦ, hΥ⟩ := nearYangMills_sourceNorms_comp_const_add_le S ha.le hab B
  let Φₐ := (nearYangMillsCurvatureSize S b (fun r => B (a + r))).toReal
  let Υₐ := (nearYangMillsFlowNorm S b (fun r => B (a + r))).toReal
  have hΦLe : Φₐ ≤ Φ := ENNReal.toReal_mono hΦTop hΦ
  have hΥLe : Υₐ ≤ Υ := ENNReal.toReal_mono hΥTop hΥ
  have hΦₐ : 0 ≤ Φₐ := ENNReal.toReal_nonneg
  have hΥₐ : 0 ≤ Υₐ := ENNReal.toReal_nonneg
  have hLocal : (b : ℝ) * (1 + b * Φₐ) ^ 5 * Υₐ * (1 + b * Υₐ) ^ 5 ≤ c₀ := by
    refine le_trans ?_ hSmall
    gcongr
  have hc₀ : 0 ≤ c₀ := (show 0 ≤ (b : ℝ) * (1 + b * Φₐ) ^ 5 * Υₐ *
    (1 + b * Υₐ) ^ 5 by positivity).trans hLocal
  have hB₀ : IsYMFlowOn S (Icc a (a + b)) B :=
    hB.mono fun r hr => ⟨ha.le.trans hr.1, hr.2.trans hab⟩
  have h := hWin ha hab hB₀ hq (hbU.trans hU₁) hLocal b ⟨hb, le_rfl⟩ y x
  refine h.trans ?_
  have hExp : Real.exp (C₀ * b * Φₐ) ≤ Real.exp (C₀ * U * Φ) := by
    apply Real.exp_le_exp.mpr
    gcongr
  gcongr

end YangMillsGlobal.Proofs
