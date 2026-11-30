/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Section5.ConnectionEnergyNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.DeterministicSmallness
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.HiggsCurrentForceNorm
public import YangMillsGlobal.Frozen.Section5.IsDeterministicBackground
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol
public import YangMillsGlobal.Frozen.Section5.IsHiggsDataSplit
public import YangMillsGlobal.Frozen.Setting.Curvature

import YangMillsGlobal.Deterministic.RegularLinearHiggs
import YangMillsGlobal.Deterministic.SystemBootstrap
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemExistence
import YangMillsGlobal.Deterministic.SystemInitialTrace
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Deterministic.SystemShortTimeForcing
import YangMillsGlobal.Heat.CurvatureNormTransfer

/-!
# Provider for the frozen anchor `exists_deterministicSystemSol_with_estimates_v1`

This module proves
`YangMillsGlobal.Proofs.Section5.exists_deterministicSystemSol_with_estimates`,
the exact statement of the frozen anchor
`YangMillsGlobal.exists_deterministicSystemSol_with_estimates`
(`YangMillsGlobal/Frozen/Section5/DeterministicSystemExistence.lean`; A-026, R-041).
The short-time solution, prefix bounds, continuation, energy estimate and Higgs trace give the
existence and estimates of `prop:Sdet-higgsdet-estimates` in `Yang-Mills_Global.tex` L6726–6739.

Registered provider of the SEALED anchor: the frozen anchor's proof is this theorem. As for
every provider, no module other than the frozen anchor imports this module; consumers use the
sealed export `YangMillsGlobal.exists_deterministicSystemSol_with_estimates`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L2491–2509, L6726–6729). The approved parameters are in the range used by
the linear theory and the prefix bootstrap, eventually in the prescribed right neighborhood. -/
private theorem eventually_deterministicSystem_parameter_range :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧ 1 ≤ rOf ϰ ∧ 1 / rOf ϰ < kappaOf ϰ / 2 := by
  have hPos : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < ϰ := self_mem_nhdsWithin
  have hCap : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hPos, hCap] with ϰ hϰ hCap
  have hϰ₁ : ϰ ≤ 1 := by linarith
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ _
  have hκ : kappaOf ϰ < 1 / 2 :=
    (pow_le_of_le_one hϰ.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hCap
  have hr : 1 ≤ rOf ϰ := by
    unfold rOf
    rw [zpow_neg]
    change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
    exact (one_le_inv₀ (pow_pos hϰ _)).2 (pow_le_one₀ hϰ.le hϰ₁)
  have hInv : 1 / rOf ϰ = kappaOf ϰ ^ 2 := by
    rw [one_div, rOf, zpow_neg, inv_inv, kappaOf, ← pow_mul]
    rfl
  refine ⟨hκ₀, hκ, hr, ?_⟩
  rw [hInv, pow_two]
  calc
    _ < kappaOf ϰ * (1 / 2) := mul_lt_mul_of_pos_left hκ hκ₀
    _ = _ := by ring

/-- Internal (L6253–6255, L6715, L6729, L6837–6839). A finite budget supplies the rough
propagation on the original background and the original horizon. -/
private theorem exists_deterministicRoughPropagation_of_smallness (S : YMHSetting n 𝔤 V)
    {C₀ κ r T c₁ : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    (hs : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁) :
    covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ < ⊤ ∧
      ∃ L : ℝ → Torus2 → V, IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L := by
  let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
  let w := ENNReal.ofReal (T ^ ((1 - κ) / 2))
  let loss := gronwallPertLoss S C₀ T B 10
  have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hLoss : 1 ≤ loss := (one_le_gronwallFactor hC₀
    (fun s => curvature S (B s)) 0 T).trans (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
  have hPart : w * R ≤ ENNReal.ofReal c₁ :=
    (le_add_self.trans (le_mul_of_one_le_left zero_le hLoss)).trans hs
  have hR := ENNReal.lt_top_of_mul_ne_top_right (hPart.trans_lt ENNReal.ofReal_lt_top).ne hw
  refine ⟨hR, ?_⟩
  have hInf := hR
  change (⨅ (L : ℝ → Torus2 → V) (_ : IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L),
    covHolderNormOf (fun s i => covD (higgsAct S) (B s) i) (-κ) T L) < ⊤ at hInf
  obtain ⟨L, hL⟩ := iInf_lt_top.mp hInf
  obtain ⟨hProp, _⟩ := iInf_lt_top.mp hL
  exact ⟨L, hProp⟩

/-- Internal (L6733–6734, L6921, L6934–6965). The endpoint bounds provide a single finite
upper bound for the sum of the right-hand sides at every positive prefix. -/
private theorem exists_deterministicSystem_uniform_prefix_budget (S : YMHSetting n 𝔤 V)
    {C₀ κ r T c₁ K : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T)
    (hκ : κ < 1 / 2) (hκr : 1 / r ≤ κ / 2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    (hs : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁) :
    let F := fun s => curvature S (B s)
    let A := eLpNorm h₀ (ENNReal.ofReal r) volume
    let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
    let fC (t : ℝ) := ENNReal.ofReal K * gronwallPertLoss S C₀ T B 10 *
      (ENNReal.ofReal (t ^ (1 / 2 - 2 / r)) * A ^ 2 +
        ENNReal.ofReal (t ^ (1 / 2 - κ)) * R ^ 2)
    let fH (t : ℝ) := ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
      (ENNReal.ofReal (t ^ (κ / 2 - 1 / r)) * A + R)
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ t ∈ Ioc 0 T, fC t + fH t ≤ M := by
  intro F A R fC fH
  have hEnd := deterministicSystem_estimate_rhs_lt_top (K := K) hC₀ hT hs
  refine ⟨fC T + fH T, ENNReal.add_lt_top.mpr hEnd, ?_⟩
  intro t ht
  have hPow (e : ℝ) (he : 0 ≤ e) :
      ENNReal.ofReal (t ^ e) ≤ ENNReal.ofReal (T ^ e) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2 he)
  have hExp : 0 ≤ 1 / 2 - 2 / r := by
    rw [show (2 : ℝ) / r = 2 * (1 / r) by ring]
    linarith
  refine add_le_add ?_ ?_
  · dsimp only [fC]
    exact mul_le_mul' le_rfl (add_le_add
      (mul_le_mul' (hPow _ hExp) le_rfl)
      (mul_le_mul' (hPow _ (by linarith)) le_rfl))
  · dsimp only [fH]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hPow _ (by linarith)) le_rfl) le_rfl)

theorem exists_deterministicSystemSol_with_estimates (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsDeterministicBackground S κ T B₀ B →
        ∀ {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
        ∃ (C : ℝ → Torus2 → OneFormVal 𝔤) (H : ℝ → Torus2 → V),
          IsDeterministicSystemSol S T B C H H₀ ∧ C 0 = 0 ∧
          (∃ Hdist : ℝ → TestDual V, IsContNegHolderOn (-κ) (Icc 0 T) Hdist ∧
            Hdist 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (Hdist t) (H t)) ∧
          let F := fun t => curvature S (B t)
          let A := eLpNorm h₀ (ENNReal.ofReal r) volume
          let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C ≤
            ENNReal.ofReal K * gronwallPertLoss S C₀ T B 10 *
              (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * A ^ 2 +
                ENNReal.ofReal (T ^ (1 / 2 - κ)) * R ^ 2) ∧
          deterministicContinuityNorm (higgsAct S) B T κ H ≤
            ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
              (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * A + R) ∧
          connectionEnergyNorm S T B C ≤
            ENNReal.ofReal K * gronwallFactor C₀ F 0 T *
              (1 + curvNorm S B F 0 T 0) * higgsCurrentForceNorm S T B C H := by
  filter_upwards [eventually_exists_deterministicSystem_bootstrap_prefix S,
    eventually_exists_deterministicSystem_energy_le_of_small S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hBoot hEnergy hC₀
  obtain ⟨E, Ken, hE, hKen, hEn⟩ := hEnergy
  filter_upwards [eventually_deterministicSystem_parameter_range] with ϰ hPar
  obtain ⟨hκ, hκ', hr, hκr⟩ := hPar
  intro κ r
  obtain ⟨c₁, hc₁, Kb, hKb, hBt⟩ := hBoot hκ hκ' hr hκr E hE
  obtain ⟨Krough, -, hRoughNorm⟩ := exists_roughLinearHiggsContinuityNorm_le S
  obtain ⟨Kreg, -, hRegNorm⟩ := exists_regularLinearHiggsContinuityNorm_le S
  refine ⟨c₁, hc₁, max Kb Ken, lt_max_of_lt_left hKb, ?_⟩
  intro T hT hT₁ B₀ B hBg H₀ Hrough₀ h₀ hSplit hSmall
  obtain ⟨hR, L, hL⟩ := exists_deterministicRoughPropagation_of_smallness S hC₀ hT hSmall
  obtain ⟨-, Lreg, hLreg, -⟩ :=
    exists_regularLinearHiggs_with_covHeatPropagation S hκ hκ' hr hκr hT hT₁ hBg hSplit.1 hSplit.2.1
  have hLoss := deterministicBackground_losses_lt_top S (C₀ := C₀) hκ hκ' hT hT₁ hBg
  have hLfin : deterministicContinuityNorm (higgsAct S) B T κ L < ⊤ :=
    (hRoughNorm hκ hκ' hT hT₁ hBg hL).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
        ENNReal.pow_lt_top (hLoss.1 1)⟩)) hR)
  have hLregfin : deterministicContinuityNorm (higgsAct S) B T κ Lreg < ⊤ :=
    (hRegNorm hκ hκ' hr hκr.le hT hT₁ hBg hSplit.1 hSplit.2.1 hLreg).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hLoss.1 1⟩)))
        ENNReal.ofReal_lt_top) hSplit.1.eLpNorm_lt_top)
  have hstart := exists_deterministicSystemSol_short_of_linearHiggs_finite S
    hκ hκ' hT hT₁ hBg hL hLreg hLfin hLregfin
  obtain ⟨Mb, hMb, hBudget⟩ :=
    exists_deterministicSystem_uniform_prefix_budget S (K := Kb) hC₀ hT hκ' hκr.le hSmall
  have hbound : ∀ U ∈ Ioc 0 T,
      ∀ {C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V},
      IsDeterministicSystemSol S U B C H H₀ →
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ →
      deterministicContinuityNorm (higgsAct S) B U κ H < ⊤ →
      deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C +
        deterministicContinuityNorm (higgsAct S) B U κ H ≤ Mb := by
    intro U hU C H hSol hM hP
    obtain ⟨h1, h2, -⟩ := hBt hU.1 hU.2 hT₁ hBg hSol hSplit hL hLreg hSmall hM hP U
      ⟨hU.1, le_rfl⟩
    exact (add_le_add h1 h2).trans (hBudget U hU)
  obtain ⟨C, H, hSol, hC0, hSum⟩ :=
    exists_deterministicSystemSol_of_prefix_jet_bound S hκ hκ' hT hT₁ hBg hstart hMb hbound
  have hM : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤ :=
    (le_self_add.trans hSum).trans_lt hMb
  have hP : deterministicContinuityNorm (higgsAct S) B T κ H < ⊤ :=
    (le_add_self.trans hSum).trans_lt hMb
  obtain ⟨h1, h2, h3⟩ :=
    hBt hT le_rfl hT₁ hBg hSol hSplit hL hLreg hSmall hM hP T ⟨hT, le_rfl⟩
  obtain ⟨-, hEnergyT⟩ := hEn hκ hκ' hT hT₁ hBg hSol hC0 hM hP h3
  have hRem := deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S
    hκ hκ' hT hT₁ hBg hSol hL hLreg hM hP
  have hTrace := exists_deterministicHiggs_contNegHolderOn_of_linearTraces S hκ hSol hSplit
    hSplit.2.1 hL hLreg hRem
  have hKb : ENNReal.ofReal Kb ≤ ENNReal.ofReal (max Kb Ken) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hKen : ENNReal.ofReal Ken ≤ ENNReal.ofReal (max Kb Ken) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨C, H, hSol, hC0, hTrace, ?_⟩
  intro F A R
  refine ⟨h1.trans ?_, h2.trans ?_, hEnergyT.trans ?_⟩ <;> gcongr

end YangMillsGlobal.Proofs.Section5

end
