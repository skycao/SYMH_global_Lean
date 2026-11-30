/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit

import Mathlib.Tactic.Ring
import YangMillsGlobal.Deterministic.RestartComparisonInputs
import YangMillsGlobal.Deterministic.RestartHorizonExtension
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Frozen.Section5.DeterministicSystemExistence

/-!
# Deterministic restart comparison assembly

TeX L7180–7228. The main theorem extends the three short restart comparisons along
the smooth restart flow. It is conditional on the short comparison and is never
reported as the source result. Deterministic existence with finite continuity norms
follows separately from the same data premises.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. S6 without its long-horizon conjunct (the existence part, the finiteness facts and
the short comparison clause), TeX L7180–7200. -/
@[expose] def restartShortComparison (S : YMHSetting n 𝔤 V) : Prop :=
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            ∀ t ∈ Ioc 0 T, ∀ {A : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S (B t + C t) A →
            ∀ (u₀ : TestDual (OneFormVal 𝔤)) (v₀ : TestDual V),
            let Bshift := fun s : ℝ => B (t + s)
            let NF := fun U X => covHolderNormCurv S S.bracket κ (-κ) U X u₀
            let N := fun U X => covHolderNorm (oneFormAct S.bracket) κ (-κ) U X u₀
            let NV := fun U X => covHolderNorm (higgsAct S) κ (-κ) U X v₀
            (∀ t₀ ∈ Ioc 0 T, NF t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NF t₀ Bshift ∧
              N t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * N t₀ Bshift ∧
              NV t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NV t₀ Bshift)

/-- Internal conditional assembly of the three short and long comparisons in S6. -/
theorem covHolderNorm_add_deterministicConnection_le_of_short (S : YMHSetting n 𝔤 V)
    (h : restartShortComparison S) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ ∧
            ∀ t ∈ Ioc 0 T, ∀ {A : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S (B t + C t) A →
            ∀ (u₀ : TestDual (OneFormVal 𝔤)) (v₀ : TestDual V),
            let Bshift := fun s : ℝ => B (t + s)
            let Fc := fun s => curvature S (A s)
            let NF := fun U X => covHolderNormCurv S S.bracket κ (-κ) U X u₀
            let N := fun U X => covHolderNorm (oneFormAct S.bracket) κ (-κ) U X u₀
            let NV := fun U X => covHolderNorm (higgsAct S) κ (-κ) U X v₀
            (∀ t₀ ∈ Ioc 0 T, NF t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NF t₀ Bshift ∧
              N t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * N t₀ Bshift ∧
              NV t₀ A ≤ ENNReal.ofReal (K * T ^ (-δ)) * NV t₀ Bshift) ∧
            (∀ T' ∈ Ioc (0 : ℝ) 1,
              gronwallFactor C₀ Fc 0 T' * (1 + curvNorm S A Fc 0 T' 1) ≤
                ENNReal.ofReal (T' ^ (-δ)) →
              NF T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * NF T Bshift ∧
                N T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * N T Bshift ∧
                NV T' A ≤ ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) * NV T Bshift) := by
  unfold restartShortComparison at h
  filter_upwards [h, eventually_restartHorizon_covHolderNorms_le_without_additional_loss S]
    with C₀ hShortC hLongC
  filter_upwards [hShortC] with γ₀ hShortγ
  filter_upwards [hShortγ] with a hShorta
  filter_upwards [hShorta, hLongC] with ϰ hShortϰ hLongϰ
  obtain ⟨T₀, hT₀, K, hK, hSolve⟩ := hShortϰ
  obtain ⟨K₁, hK₁, hExtend⟩ := hLongϰ
  refine ⟨T₀, hT₀, max K (K₁ * K), hK.trans_le (le_max_left _ _), ?_⟩
  intro T hT hTT₀ B₀ B H₀ Hrough₀ h₀ hB hLoss hSplit hReg hRough
  obtain ⟨C, H, hSol, hC, hH, hShort⟩ := hSolve hT hTT₀ hB hLoss hSplit hReg hRough
  refine ⟨C, H, hSol, hC, hH, ?_⟩
  intro t ht A hA u₀ v₀
  dsimp only
  have hShort := hShort t ht hA u₀ v₀
  have hWeight {c d : ℝ} (hcd : c ≤ d) (p : ℝ) :
      ENNReal.ofReal (c * T ^ p) ≤ ENNReal.ofReal (d * T ^ p) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hT.le p))
  have hShortWeight := hWeight (le_max_left K (K₁ * K)) (-deltaLossOf ϰ)
  constructor
  · intro t₀ ht₀
    obtain ⟨hF, hN, hV⟩ := hShort t₀ ht₀
    exact ⟨hF.trans (mul_le_mul' hShortWeight le_rfl),
      hN.trans (mul_le_mul' hShortWeight le_rfl), hV.trans (mul_le_mul' hShortWeight le_rfl)⟩
  · intro T' hT' hP
    obtain ⟨hF, hN, hV⟩ := hExtend hT (hTT₀.trans hT₀.2) hT' hA hP u₀ v₀
    obtain ⟨sF, sN, sV⟩ := hShort T ⟨hT, le_rfl⟩
    have hProduct : ENNReal.ofReal (K₁ * T ^ (-kappaOf ϰ / 2)) *
        ENNReal.ofReal (K * T ^ (-deltaLossOf ϰ)) =
        ENNReal.ofReal (K₁ * K * T ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hK₁) (Real.rpow_nonneg hT.le _)),
        sub_eq_add_neg, Real.rpow_add hT]
      congr 1
      ring
    have hCompose {x y z : ℝ≥0∞}
        (hLong : x ≤ ENNReal.ofReal (K₁ * T ^ (-kappaOf ϰ / 2)) * y)
        (hShortEnd : y ≤ ENNReal.ofReal (K * T ^ (-deltaLossOf ϰ)) * z) :
        x ≤ ENNReal.ofReal (max K (K₁ * K) * T ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) * z := by
      refine (hLong.trans (mul_le_mul' le_rfl hShortEnd)).trans ?_
      rw [← mul_assoc, hProduct]
      exact mul_le_mul' (hWeight (le_max_right K (K₁ * K)) _) le_rfl
    exact ⟨hCompose hF sF, hCompose hN sN, hCompose hV sV⟩

/-- Internal deterministic solution and finite continuity norms under the S6 data premises. -/
theorem exists_deterministicSystemSol_of_restartPremises (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ γ₀ : ℝ in 𝓝[>] (2 : ℝ),
    ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      let δ := deltaLossOf ϰ
      ∃ T₀ ∈ Ioc (0 : ℝ) 1,
        ∀ {T : ℝ}, 0 < T → T ≤ T₀ →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
          {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ (2 * T) B₀ B →
          gronwallPertLoss S C₀ (2 * T) B 100 ≤ ENNReal.ofReal (T ^ (-δ)) →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ →
          eLpNorm h₀ (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (T ^ (-1 / γ₀)) →
          covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ≤ ENNReal.ofReal (T ^ (-2 * a)) →
          ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
            IsDeterministicSystemSol S T B C H H₀ ∧
            deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ ∧
            deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ := by
  filter_upwards [eventually_exists_deterministicSmallness_restart_cutoff S,
    exists_deterministicSystemSol_with_estimates S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hCutoffC hExistC hC₀
  filter_upwards [hCutoffC] with γ₀ hCutoffγ
  filter_upwards [hCutoffγ] with a hCutoffa
  filter_upwards [hCutoffa, hExistC] with ϰ hCutoff hExist
  obtain ⟨c₁, hc₁, K, _, hSolve⟩ := hExist
  obtain ⟨T₀, hT₀, hSmall⟩ := hCutoff c₁ hc₁
  refine ⟨T₀, hT₀, ?_⟩
  intro T hT hTT₀ B₀ B H₀ Hrough₀ h₀ hB hLoss hSplit hReg hRough
  obtain ⟨hBT, hSmallT⟩ := hSmall hT hTT₀ hB hLoss hSplit hReg hRough
  obtain ⟨C, H, hSol, _, _, hC, hH, _⟩ :=
    hSolve hT (hTT₀.trans hT₀.2) hBT hSplit hSmallT
  obtain ⟨hCfin, hHfin⟩ := deterministicSystem_estimate_rhs_lt_top (K := K) hC₀ hT hSmallT
  exact ⟨C, H, hSol, hC.trans_lt hCfin, hH.trans_lt hHfin⟩

end YangMillsGlobal.Proofs

end
