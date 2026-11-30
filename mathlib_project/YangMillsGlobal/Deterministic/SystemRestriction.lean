/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.LocalTheory.HorizonRestriction

/-! # Restriction of the deterministic system to a shorter horizon

These internal lemmas support reapplying the §5 estimates on a shorter interval
for the same solution (L7210, L7324).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal restriction of the §5 background and its curvature bounds
(L6704–6706, L7210, L7324). -/
theorem isDeterministicBackground_mono_horizon {S : YMHSetting n 𝔤 V} {κ T t : ℝ}
    {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) (ht : 0 < t) (htT : t ≤ T) :
    IsDeterministicBackground S κ t B₀ B := by
  obtain ⟨hFlow, hCurv, hDeriv⟩ := hB
  have restrictSup (f : ℝ → ℝ≥0∞) : (⨆ s ∈ Ioc 0 t, f s) ≤ ⨆ s ∈ Ioc 0 T, f s :=
    iSup_le fun s => iSup_le fun hs =>
      le_iSup_of_le s (le_iSup_of_le (Ioc_subset_Ioc_right htT hs) le_rfl)
  exact ⟨isYMFlowFrom_mono_horizon S ht htT hFlow, (restrictSup _).trans_lt hCurv,
    (Finset.sum_le_sum fun _ _ => restrictSup _).trans_lt hDeriv⟩

/-- Internal restriction of the classical equations and their initial traces
(L6706–6711, L7210, L7324). -/
theorem isDeterministicSystemSol_mono_horizon {S : YMHSetting n 𝔤 V} {T t : ℝ}
    {B C : ℝ → Torus2 → OneFormVal 𝔤}
    {H : ℝ → Torus2 → V} {H₀ : TestDual V}
    (h : IsDeterministicSystemSol S T B C H H₀) (ht : 0 < t) (htT : t ≤ T) :
    IsDeterministicSystemSol S t B C H H₀ := by
  obtain ⟨_, hC, hH, hC₀, hH₀⟩ := h
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right htT
  have hprod := prod_mono hsub (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  refine ⟨ht, ⟨hC.1.mono hprod, ?_⟩, ⟨hH.1.mono hprod, ?_⟩,
    hC₀.mono_left (nhdsWithin_mono 0 hsub), ?_⟩
  · exact fun s hs => hC.2 s (interior_mono hsub hs)
  · exact fun s hs => hH.2 s (interior_mono hsub hs)
  · exact fun φ => (hH₀ φ).mono_left (nhdsWithin_mono 0 hsub)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal monotonicity of the continuity norm under time restriction
(L6925, L7210, L7324). -/
theorem deterministicContinuityNorm_mono_horizon [FiniteDimensional ℝ 𝔤]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {t T : ℝ} (a : ℝ) (u : ℝ → Torus2 → E) (htT : t ≤ T) :
    deterministicContinuityNorm act B t a u ≤ deterministicContinuityNorm act B T a u := by
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm
  refine iSup_mono fun j => List.sum_le_sum fun w _ => ?_
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc_right htT) le_rfl)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal transfer of the continuity norm between solutions that agree at positive times
(L6925, L7210, L7324). -/
theorem deterministicContinuityNorm_congr_of_eqOn [FiniteDimensional ℝ 𝔤]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    {t : ℝ} (a : ℝ) {u u' : ℝ → Torus2 → E} (h : ∀ s ∈ Ioc 0 t, u s = u' s) :
    deterministicContinuityNorm act B t a u = deterministicContinuityNorm act B t a u' := by
  unfold deterministicContinuityNorm weightedDerivativeMixedNorm
  refine iSup_congr fun j => congrArg List.sum (List.map_congr_left fun w _ => ?_)
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [h s hs]

/-- Internal restriction of the smallness condition (L6729, L7210, L7324). -/
theorem deterministicSmallness_mono_horizon {S : YMHSetting n 𝔤 V} {C₀ κ r t T : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hr : 0 < 1 / 2 - 1 / r) (hκ : κ < 1) (ht : 0 < t) (htT : t ≤ T)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (h₀ : Torus2 → V) (Hrough₀ : TestDual V) :
    deterministicSmallness S C₀ κ r t B h₀ Hrough₀ ≤
      deterministicSmallness S C₀ κ r T B h₀ Hrough₀ := by
  unfold deterministicSmallness
  refine mul_le_mul' (gronwallPertLoss_mono_horizon S hC₀ B 10 htT) (add_le_add ?_ ?_)
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le htT hr.le)) le_rfl
  · have hExp : 0 ≤ (1 - κ) / 2 := div_nonneg (sub_nonneg.mpr hκ.le) (by norm_num)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le htT hExp))
      (covHolderNorm_le_of_horizon_le (higgsAct S) htT B Hrough₀)

/-- Internal finiteness of the two continuity-norm estimate right-hand sides
(L6729, L6733–6734, L7210, L7324). -/
theorem deterministicSystem_estimate_rhs_lt_top {S : YMHSetting n 𝔤 V} {C₀ κ r T c₁ K : ℝ}
    (hC₀ : 0 ≤ C₀) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V} {Hrough₀ : TestDual V}
    (hs : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁) :
    (ENNReal.ofReal K * gronwallPertLoss S C₀ T B 10 *
      (ENNReal.ofReal (T ^ (1 / 2 - 2 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume ^ 2 +
        ENNReal.ofReal (T ^ (1 / 2 - κ)) * covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀ ^ 2)) <
      ⊤ ∧
    (ENNReal.ofReal K * (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1) ^ 2 *
      (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
        covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀)) < ⊤ := by
  unfold deterministicSmallness at hs
  set M := gronwallPertLoss S C₀ T B 10
  set A := eLpNorm h₀ (ENNReal.ofReal r) volume
  set R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
  set wA := ENNReal.ofReal (T ^ (1 / 2 - 1 / r))
  set wR := ENNReal.ofReal (T ^ ((1 - κ) / 2))
  have hwA : wA ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hwR : wR ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have hSmall : M * (wA * A + wR * R) < ⊤ := hs.trans_lt ENNReal.ofReal_lt_top
  by_cases hZero : wA * A + wR * R = 0
  · obtain ⟨hA, hR⟩ := add_eq_zero.mp hZero
    have hA₀ := (mul_eq_zero.mp hA).resolve_left hwA
    have hR₀ := (mul_eq_zero.mp hR).resolve_left hwR
    simp [hA₀, hR₀]
  · have hM := ENNReal.lt_top_of_mul_ne_top_left hSmall.ne hZero
    let F := fun t => curvature S (B t)
    have hGr : 1 ≤ gronwallFactor C₀ F 0 T := one_le_gronwallFactor hC₀ F 0 T
    have hM₁ : 1 ≤ M := hGr.trans (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
    have hData := (le_mul_of_one_le_left zero_le hM₁).trans_lt hSmall
    obtain ⟨hA, hR⟩ := ENNReal.add_lt_top.mp hData
    have hA' := ENNReal.lt_top_of_mul_ne_top_right hA.ne hwA
    have hR' := ENNReal.lt_top_of_mul_ne_top_right hR.ne hwR
    have hCF : (1 + curvNorm S B F 0 T 1) ^ (2 : ℕ) < ⊤ := by
      refine lt_of_le_of_lt ?_ hM
      calc
        _ ≤ (1 + curvNorm S B F 0 T 2) ^ (2 : ℕ) :=
          pow_le_pow_left' (add_le_add_right
            (curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 2)) 1) 2
        _ ≤ (1 + curvNorm S B F 0 T 2) ^ (10 : ℕ) :=
          pow_le_pow_right₀ le_self_add (by decide : (2 : ℕ) ≤ 10)
        _ ≤ M := le_mul_of_one_le_left zero_le hGr
    refine ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM) ?_,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCF) ?_⟩
    · exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA'),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hR')⟩
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA', hR'⟩

omit [FiniteDimensional ℝ 𝔤] in
/-- NEW (gap G2, prefix API for the bootstrap, L6837–6844 and L6923–6965). A propagation on the
full horizon restricts to every shorter horizon. -/
theorem isCovHeatPropagation_mono_horizon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E} {κ t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v₀ : TestDual E} {v : ℝ → Torus2 → E} (ht : 0 < t) (htT : t ≤ T)
    (hv : IsCovHeatPropagation act κ T B v₀ v) :
    IsCovHeatPropagation act κ t B v₀ v := by
  let _ := ht
  exact isPropagationFrom_of_horizon_le htT hv

/-- NEW (gap G2). The rough Hölder norm on a prefix is bounded by the full-horizon norm. -/
theorem covHolderNorm_mono_horizon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {κ α t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v₀ : TestDual E} (ht : 0 < t) (htT : t ≤ T) :
    covHolderNorm act κ α t B v₀ ≤ covHolderNorm act κ α T B v₀ := by
  let _ := ht
  exact covHolderNorm_le_of_horizon_le act htT B v₀

end YangMillsGlobal.Proofs

end
