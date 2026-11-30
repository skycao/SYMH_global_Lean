/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.WeightedBackground
import YangMillsGlobal.Deterministic.WeightedBackgroundExistence
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.LocalTheory.NonlinearEstimates
import YangMillsGlobal.LocalTheory.WeightedSchauder

/-! # Deterministic data for covariant local well-posedness

The initial-data conditions of L1796–1801 give the doubled-weight background and the
strong-trace §5 witness used in the proof at L10668–10669 of `Yang-Mills_Global.tex`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. The local curvature smallness premise gives a class-`2κ` deterministic
background and the Assumption B loss bound. -/
theorem isDeterministicBackground_of_local_loss_smallness (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
        0 < T → IsInitialClassFlow S (kappaOf ϰ) T A₀ B →
        ENNReal.ofReal (T ^ (deltaLossOf ϰ)) * lossFactor S C₀ ϰ T B ≤ 1 →
        IsDeterministicBackground S (roughDataWeightOf ϰ) T A₀ B ∧
          lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ϰ hϰ
  intro T A₀ B hT hB hLoss
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ _
  obtain ⟨hBound, hFinite⟩ := lossFactor_le_rpow_neg_of_smallness S hT hLoss
  exact ⟨isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB.1 hFinite,
    hBound⟩

/-- Internal. The local data conditions give the all-rough Higgs split and its size bound,
a finite-norm §5 pair with a strong `𝒞^{−κ}` Higgs trace, and a class-`2κ` linear propagation. -/
theorem exists_deterministicSystemSol_with_strong_trace_of_local_data
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ in 𝓝[>] (2 : ℝ), ∀ᶠ ϰ in 𝓝[>] (0 : ℝ),
      ∃ c₀ ∈ Ioc (0 : ℝ) (1 / 128),
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {H₀ : TestDual V}
          {B : ℝ → Torus2 → OneFormVal 𝔤},
          0 < T → T ≤ c₀ → InitialClass S (kappaOf ϰ) T A₀ H₀ →
          IsInitialClassFlow S (kappaOf ϰ) T A₀ B →
          let κ := kappaOf ϰ
          ENNReal.ofReal (T ^ (deltaLossOf ϰ)) * lossFactor S C₀ ϰ T B ≤ 1 →
          ENNReal.ofReal T * (covHolderNorm (higgsAct S) κ (-κ) T B H₀) ^ γ₀ ≤ 1 →
          IsHiggsDataSplit (rOf ϰ) H₀ 0 H₀ ∧
          max (eLpNorm (0 : Torus2 → V) (ENNReal.ofReal (rOf ϰ)) volume)
            (covHolderNorm (higgsAct S) κ (-κ) T B H₀) ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) ∧
          (∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            ∃ h : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) h ∧
              h 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (h t) (H t)) ∧
          ∃ v : ℝ → Torus2 → V,
            IsCovHeatPropagation (higgsAct S) (roughDataWeightOf ϰ) T B H₀ v := by
  filter_upwards [exists_deterministicSystemSol_with_estimates_of_weightedBackground S,
    isDeterministicBackground_of_local_loss_smallness S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hExist hBackground hC₀
  filter_upwards [self_mem_nhdsWithin (a := (2 : ℝ)) (s := Ioi 2)] with γ₀ hγ₀
  filter_upwards [hExist, hBackground, eventually_deterministicSmallness_le_of_assumptions S hγ₀,
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ϰ hExist hBackground hThreshold hϰ
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκσ : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    rw [roughDataWeightOf]
    linarith
  have hσ : roughDataWeightOf ϰ < 1 / 2 := by
    have hκle : kappaOf ϰ ≤ ϰ :=
      pow_le_of_le_one hϰ.1.le (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)
    rw [roughDataWeightOf]
    linarith [hϰ.2]
  obtain ⟨c₁, hc₁, K, _, hSolve⟩ := hExist (roughDataWeightOf ϰ) hκσ hσ
  obtain ⟨c₀, hc₀, hSmallness⟩ := hThreshold c₁ hc₁.1
  refine ⟨c₀, hc₀, ?_⟩
  intro T A₀ H₀ B hT hTc₀ hInitial hFlow κ hLoss hSize
  have hT₁ : T ≤ 1 := hTc₀.trans (hc₀.2.trans (by norm_num))
  obtain ⟨hBg, hLossBound⟩ := hBackground hT hFlow hLoss
  have hSplit : IsHiggsDataSplit (rOf ϰ) H₀ 0 H₀ := by
    refine ⟨MemLp.zero, ?_, hInitial.2.1.1⟩
    intro φ
    simp
  let R := covHolderNorm (higgsAct S) κ (-κ) T B H₀
  have hRpow : R ^ γ₀ ≤ ENNReal.ofReal T⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hT, ← one_div]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa only [mul_comm] using hSize)
  have hR : R ≤ ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    rw [Real.rpow_neg hT.le, ← Real.inv_rpow hT.le,
      ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hT)]
    have hγ : 0 < γ₀ := (by norm_num : (0 : ℝ) < 2).trans hγ₀
    exact (ENNReal.le_rpow_inv_iff hγ).mpr hRpow
  have hData : max (eLpNorm (0 : Torus2 → V) (ENNReal.ofReal (rOf ϰ)) volume) R ≤
      ENNReal.ofReal (T ^ (-γ₀⁻¹)) := by
    simpa only [eLpNorm_zero, zero_le, max_eq_right] using hR
  have hSmall := hSmallness hT hTc₀ hLossBound hData
  obtain ⟨C, H, hSol, _, hTrace, hConn, hHiggs, _⟩ := hSolve hT hT₁ hBg hSplit hSmall
  have hFinite := deterministicSystem_estimate_rhs_lt_top (K := K) hC₀ hT hSmall
  refine ⟨hSplit, hData, ⟨C, H, hSol, hConn.trans_lt hFinite.1,
    hHiggs.trans_lt hFinite.2, hTrace⟩, ?_⟩
  have hRfinite : R < ⊤ := hR.trans_lt ENNReal.ofReal_lt_top
  unfold R covHolderNorm at hRfinite
  obtain ⟨v, hv⟩ := iInf_lt_top.mp hRfinite
  obtain ⟨hProp, _⟩ := iInf_lt_top.mp hv
  exact ⟨v, isCovHeatPropagation_mono_class hκ hκσ hProp⟩

end YangMillsGlobal.Proofs

end
