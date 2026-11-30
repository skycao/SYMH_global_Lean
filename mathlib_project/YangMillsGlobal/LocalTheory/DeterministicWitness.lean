/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.LocalTheory.NonlinearEstimates

/-!
# The deterministic witness under the §8.2 assumptions

The background loss and Higgs data bounds imply the §5 smallness condition on a background
of weight `2κ` (TeX L9201–9211). The resulting solution of the deterministic system
(L6704–6712) satisfies the continuity norm bounds for the connection and Higgs field
(L6828–6835).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_deterministicWitness_weights :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ roughDataWeightOf ϰ < 1 / 2 ∧ 2 / rOf ϰ ≤ kappaOf ϰ := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκCap : kappaOf ϰ < 1 / 4 :=
    (pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num))
      (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hInv : (rOf ϰ)⁻¹ = kappaOf ϰ ^ 2 := by
    rw [rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  refine ⟨hκ, ?_, ?_⟩
  · rw [roughDataWeightOf]
    linarith only [hκCap]
  · rw [div_eq_mul_inv, hInv, pow_two, ← mul_assoc]
    exact mul_le_of_le_one_left hκ.le (by linarith only [hκCap])

private theorem deterministicWitness_curvature_bound (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} (hC₀ : 0 ≤ C₀) (B : ℝ → Torus2 → OneFormVal 𝔤) :
    (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1) ^ 2 ≤ lossFactor S C₀ ϰ T B := by
  let F (t : ℝ) := curvature S (B t)
  let w := (1 - roughDataWeightOf ϰ) / 2
  let X := 1 + curvNorm S B F 0 T 100 +
    ENNReal.ofReal (T ^ w) *
      curvNorm S B (fun t x i k => (t ^ (-(1 - roughDataWeightOf ϰ) / 2)) • F t x i k) 0 T 1
  have hX : 1 ≤ X := le_self_add.trans le_self_add
  have hCurv : curvNorm S B F 0 T 1 ≤ curvNorm S B F 0 T 100 :=
    curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 100)
  have hBase : 1 + curvNorm S B F 0 T 1 ≤ X :=
    (add_le_add le_rfl hCurv).trans le_self_add
  change (1 + curvNorm S B F 0 T 1) ^ 2 ≤ gronwallFactor C₀ F 0 T * X ^ (100 : ℕ)
  exact ((pow_le_pow_left' hBase 2).trans (pow_le_pow_right₀ hX (by decide : (2 : ℕ) ≤ 100))).trans
    (le_mul_of_one_le_left bot_le (one_le_gronwallFactor hC₀ F 0 T))

/-- Internal (L9201–9211 with L6704–6712 on the `2κ` background; R-043 item 3). Under
Assumption B as printed and Assumption higgs-initial, the §5 pair exists with
`N_S ≲ T^{−δ} T^{1/2−κ} (A + R)²` and `N_h ≲ T^{−δ} (A + R)`. Route: N1, A2 at the threshold
`c₁` of the weighted existence at `σ = 2κ`, the weighted existence, `M_T(B,10) ≤ Λ_T`
(`gronwallPertLoss_ten_le_lossFactor`), `(1 + 𝓕_{T,1})² ≤ Λ_T`, `2/r ≤ κ`, `T ≤ 1`. -/
theorem exists_deterministicSystemSol_norms_le_of_assumptions (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          0 < T → T ≤ T₀ → IsYMFlowFrom S (kappaOf ϰ) T A₀ B →
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) →
          IsHiggsDataSplit (rOf ϰ) H₀ h₀ Hrough₀ →
          let κ := kappaOf ϰ
          let A := eLpNorm h₀ (ENNReal.ofReal (rOf ϰ)) volume
          let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          max A R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
              ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) *
                ENNReal.ofReal (T ^ (1 / 2 - κ)) * (A + R) ^ 2 ∧
            deterministicContinuityNorm (higgsAct S) B T κ H ≤
              ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) * (A + R) := by
  filter_upwards [exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hExist hC₀
  filter_upwards [self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)] with γ₀ hγ₀
  filter_upwards [hExist, eventually_deterministicSmallness_le_of_assumptions S hγ₀,
    eventually_deterministicWitness_weights] with ϰ hExist hSmallness hWeights
  obtain ⟨hκ, hσ, hr⟩ := hWeights
  have hκσ : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    rw [roughDataWeightOf]
    linarith only [hκ]
  obtain ⟨c₁, hc₁, K, hK, hSolve⟩ := hExist (roughDataWeightOf ϰ) hκσ hσ
  obtain ⟨T₀, hT₀, hThreshold⟩ := hSmallness c₁ hc₁.1
  refine ⟨T₀, hT₀, K, hK, ?_⟩
  intro T A₀ B H₀ Hrough₀ h₀ hT hTT₀ hB hLoss hSplit κ A R hData
  have hT₁ : T ≤ 1 := hTT₀.trans (hT₀.2.trans (by norm_num))
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  have hSmall := hThreshold hT hTT₀ hLoss hData
  obtain ⟨C, H, hSol, -, -, hConn, hHiggs, -⟩ := hSolve hT hT₁ hBg hSplit hSmall
  have hGronwall := (AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ T B).trans hLoss
  have hCurv := (deterministicWitness_curvature_bound S hC₀ B).trans hLoss
  refine ⟨C, H, hSol, ?_, hHiggs.trans (mul_le_mul' (mul_le_mul' le_rfl hCurv) ?_)⟩
  · rw [mul_assoc (ENNReal.ofReal K * ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))]
    refine hConn.trans (mul_le_mul' (mul_le_mul' le_rfl hGronwall) ?_)
    have hPower : ENNReal.ofReal (T ^ (1 / 2 - 2 / rOf ϰ)) ≤
        ENNReal.ofReal (T ^ (1 / 2 - κ)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (sub_le_sub_left hr _))
    have hSq : A ^ 2 + R ^ 2 ≤ (A + R) ^ 2 := by
      rw [add_sq]
      exact add_le_add le_self_add le_rfl
    calc
      _ ≤ ENNReal.ofReal (T ^ (1 / 2 - κ)) * A ^ 2 +
          ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2 :=
        add_le_add (mul_le_mul' hPower le_rfl) le_rfl
      _ = ENNReal.ofReal (T ^ (1 / 2 - κ)) * (A ^ 2 + R ^ 2) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul' le_rfl hSq
  · have hHalfR : 1 / rOf ϰ ≤ κ / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      rw [div_mul_eq_mul_div, one_mul]
      exact hr
    have hPower : ENNReal.ofReal (T ^ (κ / 2 - 1 / rOf ϰ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hT.le hT₁ (sub_nonneg.mpr hHalfR))
    simpa only [one_mul] using add_le_add (mul_le_mul' hPower (le_refl A)) (le_refl R)

end YangMillsGlobal.Proofs

end
