/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness

/-!
# Provider for the frozen anchor `isInitialClassFlow_unique_v1`

This module proves the approved initial-class uniqueness theorem. It
compares the two flows after converting them to DeTurck gauge near time
zero, then extends the equality by smooth uniqueness (TeX L6600–6617).

QUARANTINED while the anchor is `DRAFT_SORRY`: no module other than the frozen
anchor may import this module or mention its export.
-/

public section

open Set


namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem isInitialClassFlow_unique (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B B' : ℝ → Torus2 → OneFormVal 𝔤} (hκ : 0 < κ)
    (hκ' : κ < 1 / 2) (hB : IsInitialClassFlow S κ T A₀ B)
    (hB' : IsInitialClassFlow S κ T A₀ B') :
    ∀ t ∈ Set.Ioc 0 T, B t = B' t := by
  obtain ⟨⟨hT, hBf, A, hA, hA0, hRep⟩, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := hB
  obtain ⟨⟨-, hBf', A', hA', hA0', hRep'⟩, ⟨C₁', hC₁'⟩, ⟨C₂', hC₂'⟩⟩ := hB'
  have hT₁ : 0 < min T 1 := lt_min hT one_pos
  have hT₁T : min T 1 ≤ T := min_le_left _ _
  have hT₁1 : min T 1 ≤ 1 := min_le_right _ _
  have hsub : Ioc 0 (min T 1) ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT₁T
  have hsubI : Icc 0 (min T 1) ⊆ Icc 0 T := Icc_subset_Icc_right hT₁T
  have hR : IsInitialClassFlow S κ (min T 1) A₀ B :=
    ⟨⟨hT₁, S.isYMFlowOn_mono_chart hBf hsub, A, isContNegHolderOn_mono_chart hA hsubI, hA0,
        fun t ht => hRep t (hsub ht)⟩,
      ⟨C₁, fun t ht x => hC₁ t (hsub ht) x⟩, ⟨C₂, fun t ht x => hC₂ t (hsub ht) x⟩⟩
  have hR' : IsInitialClassFlow S κ (min T 1) A₀ B' :=
    ⟨⟨hT₁, S.isYMFlowOn_mono_chart hBf' hsub, A', isContNegHolderOn_mono_chart hA' hsubI, hA0',
        fun t ht => hRep' t (hsub ht)⟩,
      ⟨C₁', fun t ht x => hC₁' t (hsub ht) x⟩, ⟨C₂', fun t ht x => hC₂' t (hsub ht) x⟩⟩
  obtain ⟨τ, hτ, hEq⟩ := S.exists_eqOn_short_of_isInitialClassFlow_chart hκ hκ' hT₁1 hR hR'
  exact S.eqOn_Ioc_of_isYMFlowOn_of_eqOn_short hBf hBf' hτ.1 (hτ.2.trans hT₁T) hEq

end YangMillsGlobal.Proofs

end
