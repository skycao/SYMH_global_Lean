/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Section5.DeterministicContinuityNorm
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section5.IsDeterministicSystemSol

import Mathlib.Tactic.Linarith
import YangMillsGlobal.Deterministic.System
import YangMillsGlobal.Deterministic.SystemPositiveSlab
import YangMillsGlobal.Deterministic.SystemUniqueness
import YangMillsGlobal.Deterministic.WeightedBackground

/-! # Deterministic uniqueness at the doubled Higgs weight

Internal uniqueness for the §5 system under Assumption B in the wider class of R-044 (3).
The connection continuity norms are finite at weight `0` and the Higgs continuity norms
are finite at weight `2κ`. Short-prefix uniqueness extends to `(0, T]` on a positive slab.
-/

public section

open Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (R-044 (3)). Under Assumption B, solutions with common initial data and
finite continuity norms at weights `0` and `2κ` agree through `T`. The short-prefix
argument uses the doubled background weight, and positive-slab uniqueness extends it. -/
theorem deterministicSystemSol_eqOn_of_lossBound_wide (S : YMHSetting n 𝔤 V)
    {C₀ ϰ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B C C' : ℝ → Torus2 → OneFormVal 𝔤}
    {H H' : ℝ → Torus2 → V} {H₀ : TestDual V}
    (hC₀ : 0 ≤ C₀) (hκ : 0 < kappaOf ϰ) (hσ : roughDataWeightOf ϰ < 1 / 2)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hB : IsYMFlowFrom S (kappaOf ϰ) T A₀ B)
    (hLoss : lossFactor S C₀ ϰ T B ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hSol : IsDeterministicSystemSol S T B C H H₀)
    (hSol' : IsDeterministicSystemSol S T B C' H' H₀)
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C < ⊤)
    (hC' : deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C' < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) B T (roughDataWeightOf ϰ) H < ⊤)
    (hH' : deterministicContinuityNorm (higgsAct S) B T (roughDataWeightOf ϰ) H' < ⊤) :
    ∀ t ∈ Ioc 0 T, C t = C' t ∧ H t = H' t := by
  have hBg := isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top S hC₀ hκ hB
    (hLoss.trans_lt ENNReal.ofReal_lt_top)
  have hκσ : kappaOf ϰ ≤ roughDataWeightOf ϰ := by
    rw [roughDataWeightOf]
    linarith
  obtain ⟨t₀, ht₀, hPrefix⟩ := exists_deterministicSystem_eqOn_short_prefix S
    (hκ.trans_le hκσ) hσ hT hT₁ hBg hSol hSol' hC hC' hH hH'
  have hFlow := hB.2.1
  obtain ⟨_, hCe, hHe, _, _⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  obtain ⟨_, hCe', hHe', _, _⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol'
  have hslab : Icc t₀ T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨ht₀.1.trans_le ht.1, ht.2⟩) Subset.rfl
  have hsub : Ioc t₀ T ⊆ Ioc 0 T := Ioc_subset_Ioc_left ht₀.1.le
  have hprod := prod_mono hsub (Subset.rfl : (univ : Set (Fin 2 → ℝ)) ⊆ univ)
  have hInterior := interior_mono hsub
  obtain ⟨JC, hJC⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hCe.1.mono hslab)
  obtain ⟨JC', hJC'⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hCe'.1.mono hslab)
  obtain ⟨JH, hJH⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hHe.1.mono hslab)
  obtain ⟨JH', hJH'⟩ := exists_torusC1Path_of_contDiffOn ht₀.2 (hHe'.1.mono hslab)
  have hSlab := deterministicSystem_eqOn_of_eq_left S ht₀.2 (hFlow.1.mono hslab)
    ⟨hCe.1.mono hprod, fun t ht => hCe.2 t (hInterior ht)⟩
    ⟨hHe.1.mono hprod, fun t ht => hHe.2 t (hInterior ht)⟩
    ⟨hCe'.1.mono hprod, fun t ht => hCe'.2 t (hInterior ht)⟩
    ⟨hHe'.1.mono hprod, fun t ht => hHe'.2 t (hInterior ht)⟩
    ⟨JC, JC', JH, JH', fun t => ⟨hJC t, hJC' t, hJH t, hJH' t⟩⟩
    (hPrefix t₀ ⟨ht₀.1, le_rfl⟩)
  intro t ht
  by_cases h : t ≤ t₀
  · exact hPrefix t ⟨ht.1, h⟩
  · exact hSlab t ⟨(lt_of_not_ge h).le, ht.2⟩

end YangMillsGlobal.Proofs
