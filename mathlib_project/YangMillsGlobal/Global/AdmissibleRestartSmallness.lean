/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CurvatureNormTransfer

/-! # The deterministic Higgs smallness bound at restart -/

public section

open scoped ENNReal

namespace YangMillsGlobal.AdmissibleRestart

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The order-ten Gronwall factor is bounded by the local background loss. -/
theorem gronwallPertLoss_ten_le_lossFactor (S : YMHSetting n 𝔤 V) (C₀ ϰ T : ℝ)
    (B : ℝ → Torus2 → OneFormVal 𝔤) :
    gronwallPertLoss S C₀ T B 10 ≤ lossFactor S C₀ ϰ T B := by
  let F (t : ℝ) := curvature S (B t)
  let w := (1 - roughDataWeightOf ϰ) / 2
  let X := 1 + curvNorm S B F 0 T 100 + ENNReal.ofReal (T ^ w) *
    curvNorm S B (fun t x i k => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) • F t x i k) 0 T 1
  have hX : 1 ≤ X := le_self_add.trans le_self_add
  have hCurv : curvNorm S B F 0 T 2 ≤ curvNorm S B F 0 T 100 :=
    curvNorm_mono_k S B F 0 T (by decide)
  have hBase : 1 + curvNorm S B F 0 T 2 ≤ X := (add_le_add le_rfl hCurv).trans le_self_add
  exact mul_le_mul' le_rfl ((pow_le_pow_left' hBase 10).trans
    (pow_le_pow_right₀ hX (by decide : (10 : ℕ) ≤ 100)))

/-- The background loss and the two Higgs size bounds give the smallness
condition at a uniformly small horizon (TeX L9204–9209). -/
theorem exists_higgs_smallness_threshold {κ r γ₀ δ η : ℝ}
    (hη : 0 < η) (hs : 0 < 1 / 2 - r⁻¹ - γ₀⁻¹ - δ)
    (hh : 0 < (1 - κ) / 2 - γ₀⁻¹ - δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {T : ℝ}, 0 < T → T ≤ ε →
      ∀ {M Hₛ Hᵣ : ℝ≥0∞}, M ≤ ENNReal.ofReal (T ^ (-δ)) →
        Hₛ ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) → Hᵣ ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
        M * (ENNReal.ofReal (T ^ (1 / 2 - r⁻¹)) * Hₛ +
          ENNReal.ofReal (T ^ ((1 - κ) / 2)) * Hᵣ) ≤ ENNReal.ofReal η := by
  let eₛ := 1 / 2 - r⁻¹ - γ₀⁻¹ - δ
  let eᵣ := (1 - κ) / 2 - γ₀⁻¹ - δ
  let aₛ := (η / 2) ^ eₛ⁻¹
  let aᵣ := (η / 2) ^ eᵣ⁻¹
  have hhalf : 0 < η / 2 := half_pos hη
  refine ⟨min aₛ aᵣ, lt_min (Real.rpow_pos_of_pos hhalf _) (Real.rpow_pos_of_pos hhalf _), ?_⟩
  intro T hT hTε M Hₛ Hᵣ hM hHₛ hHᵣ
  have hSub {e : ℝ} (he : 0 < e) (h : T ≤ (η / 2) ^ e⁻¹) : T ^ e ≤ η / 2 := by
    refine (Real.rpow_le_rpow hT.le h he.le).trans_eq ?_
    rw [← Real.rpow_mul hhalf.le, inv_mul_cancel₀ he.ne', Real.rpow_one]
  let A := T ^ (1 / 2 - r⁻¹)
  let B := T ^ ((1 - κ) / 2)
  let H := T ^ (-γ₀⁻¹)
  let P := T ^ (-δ)
  have hA : 0 ≤ A := Real.rpow_nonneg hT.le _
  have hB : 0 ≤ B := Real.rpow_nonneg hT.le _
  have hH : 0 ≤ H := Real.rpow_nonneg hT.le _
  have hP : 0 ≤ P := Real.rpow_nonneg hT.le _
  have hPower (e : ℝ) : P * (T ^ e * H) = T ^ (e - γ₀⁻¹ - δ) := by
    dsimp only [P, H]
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 1
    ring
  calc
    _ ≤ ENNReal.ofReal P * (ENNReal.ofReal A * ENNReal.ofReal H +
        ENNReal.ofReal B * ENNReal.ofReal H) :=
      mul_le_mul' hM (add_le_add (mul_le_mul' le_rfl hHₛ) (mul_le_mul' le_rfl hHᵣ))
    _ = ENNReal.ofReal (T ^ eₛ + T ^ eᵣ) := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add (mul_nonneg hA hH) (mul_nonneg hB hH), ← ENNReal.ofReal_mul hP]
      congr 1
      rw [mul_add, hPower (1 / 2 - r⁻¹), hPower ((1 - κ) / 2)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal
      ((add_le_add (hSub hs (hTε.trans (min_le_left _ _)))
        (hSub hh (hTε.trans (min_le_right _ _)))).trans_eq (by ring))

end YangMillsGlobal.AdmissibleRestart

end
