/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBounds
public import YangMillsGlobal.Frozen.Section5.RoughSameGaugeHeatBoundsRepresentation
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import Mathlib.Tactic.GCongr
import YangMillsGlobal.YMFlow.RoughBackgroundHeatComparisonInternal
import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationComparison
import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationCurvedComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparisonTwo

/-!
# Provider for the frozen anchor `roughBackground_heat_comparison_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.roughBackground_heat_comparison`
(`YangMillsGlobal/Frozen/Section5/RoughBackgroundHeatComparison.lean`; A-033, R-050).
One admissible construction from
`YangMillsGlobal.Proofs.admissible_timescale_general_internal_thm` serves the Higgs, adjoint
one-form and curved adjoint comparisons and both comparisons for the given orthogonal
representation, with the constants chosen before the data.
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_kappaOf_mem_Ioo :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  exact ⟨pow_pos hϰ.1 _,
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2⟩

theorem roughBackground_heat_comparison
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (S : YMHSetting n 𝔤 V)
    (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
    (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
    (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
    (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
      ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        NormedSpace.exp (t • S.ι X) →
      ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X)) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
  let κ := kappaOf ϰ
  ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ), T ∈ Ioc 0 1 →
    ∀ (Bs : ℝ → Torus2 → OneFormVal 𝔤), IsYMFlowOn S (Icc 0 T) Bs →
    ∀ (u₀ : TestDual (OneFormVal 𝔤)), u₀ ∈ negHolderSpace (-κ) →
    ∀ K : ℝ, 1 ≤ K →
    gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
    ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ ∧
      RoughSameGaugeHeatBounds S κ C₀ T K C Bs B g g₀ ∧
      RoughSameGaugeHeatBoundsRepresentation S ρW hρW dρW hExp κ C₀ T K C Bs B g g₀ := by
  filter_upwards [admissible_timescale_general_internal_thm S,
    eventually_exists_roughCurvedSameGaugeComparison S,
    eventually_exists_roughAdjointSameGaugeComparison S,
    eventually_exists_roughHiggsSameGaugeComparison S,
    eventually_exists_roughRepresentationSameGaugeComparison S ρW hρW dρW hExp,
    eventually_exists_roughRepresentationCurvedSameGaugeComparison S ρW hρW dρW hExp]
    with C₀ hAdmissible hCurved hAdjoint hHiggs hFreeRep hCurvedRep
  filter_upwards [eventually_kappaOf_mem_Ioo] with ϰ hϰ
  let κ := kappaOf ϰ
  obtain ⟨hκ, hκ'⟩ := hϰ
  obtain ⟨cAdmissible, hcAdmissible, CAdmissible, hCAdmissible, hSolve⟩ := hAdmissible κ hκ hκ'
  obtain ⟨cCurved, hcCurved, CCurved, _, hCompareCurved⟩ := hCurved hκ hκ' hCAdmissible.le
  obtain ⟨cAdjoint, hcAdjoint, CAdjoint, _, hCompareAdjoint⟩ := hAdjoint hκ hκ' hCAdmissible.le
  obtain ⟨cHiggs, hcHiggs, CHiggs, _, hCompareHiggs⟩ := hHiggs hκ hκ' hCAdmissible.le
  obtain ⟨cFreeRep, hcFreeRep, CFreeRep, _, hCompareFreeRep⟩ := hFreeRep hκ hκ' hCAdmissible.le
  obtain ⟨cCurvedRep, hcCurvedRep, CCurvedRep, _, hCompareCurvedRep⟩ :=
    hCurvedRep hκ hκ' hCAdmissible.le
  let c₀ := min cAdmissible (min cCurved (min cAdjoint (min cHiggs (min cFreeRep cCurvedRep))))
  let C := max CAdmissible (max CCurved (max CAdjoint (max CHiggs (max CFreeRep CCurvedRep))))
  have hcToAdmissible : c₀ ≤ cAdmissible := min_le_left _ _
  have hcToCurved : c₀ ≤ cCurved := by simp [c₀, min_le_iff]
  have hcToAdjoint : c₀ ≤ cAdjoint := by simp [c₀, min_le_iff]
  have hcToHiggs : c₀ ≤ cHiggs := by simp [c₀, min_le_iff]
  have hcToFreeRep : c₀ ≤ cFreeRep := by simp [c₀, min_le_iff]
  have hcToCurvedRep : c₀ ≤ cCurvedRep := by simp [c₀, min_le_iff]
  have hCToAdmissible : CAdmissible ≤ C := le_max_left _ _
  have hCToCurved : ENNReal.ofReal CCurved ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simp [C])
  have hCToAdjoint : ENNReal.ofReal CAdjoint ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simp [C])
  have hCToHiggs : ENNReal.ofReal CHiggs ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simp [C])
  have hCToFreeRep : ENNReal.ofReal CFreeRep ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simp [C])
  have hCToCurvedRep : ENNReal.ofReal CCurvedRep ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (by simp [C])
  have hc₀ : 0 < c₀ := by
    simp [c₀, hcAdmissible.1, hcCurved.1, hcAdjoint.1, hcHiggs.1, hcFreeRep.1, hcCurvedRep.1]
  refine ⟨c₀, ⟨hc₀, hcToAdmissible.trans hcAdmissible.2⟩, C,
    hCAdmissible.trans_le hCToAdmissible, ?_⟩
  intro T hT Bs hBs u₀ hu₀ K hK hSmall hDatum
  obtain ⟨B, U, L, g, g₀, hWitness⟩ := hSolve T hT Bs hBs u₀ hu₀ K hK
    (hSmall.trans (ENNReal.ofReal_le_ofReal hcToAdmissible)) hDatum
  refine ⟨B, U, L, g, g₀,
    roughAdmissibleWitness_mono_const S (zero_le_one.trans hK) hCToAdmissible hWitness, ?_, ?_⟩
  · intro t₀ ht₀ α hα p hp
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro v₀ w₀ v w hAct hv hw
      obtain ⟨hDifference, hSize⟩ := hCompareHiggs hT hBs hK
        (hSmall.trans (ENNReal.ofReal_le_ofReal hcToHiggs)) hDatum hWitness
        t₀ ht₀ α hα p hp hAct hv hw
      exact ⟨hDifference.trans (by gcongr), hSize.trans (by gcongr)⟩
    · intro v₀ w₀ v w hAct hv hw
      obtain ⟨hDifference, hSize⟩ := hCompareAdjoint hT hBs hK
        (hSmall.trans (ENNReal.ofReal_le_ofReal hcToAdjoint)) hDatum hWitness
        t₀ ht₀ α hα p hp hAct hv hw
      exact ⟨hDifference.trans (by gcongr), hSize.trans (by gcongr)⟩
    · intro v₀ w₀ v w hAct hv hw
      have hDifference := hCompareCurved hT hBs hK
        (hSmall.trans (ENNReal.ofReal_le_ofReal hcToCurved)) hDatum hWitness
        t₀ ht₀ α hα p hp hAct hv hw
      exact hDifference.trans (by gcongr)
  · intro t₀ ht₀ α hα p hp
    dsimp only
    refine ⟨?_, ?_⟩
    · intro v₀ w₀ v w hAct hv hw
      obtain ⟨hDifference, hSize⟩ := hCompareFreeRep hT hBs hK
        (hSmall.trans (ENNReal.ofReal_le_ofReal hcToFreeRep)) hDatum hWitness
        t₀ ht₀ α hα p hp hAct hv hw
      exact ⟨hDifference.trans (by gcongr), hSize.trans (by gcongr)⟩
    · intro v₀ w₀ v w hAct hv hw
      have hDifference := hCompareCurvedRep hT hBs hK
        (hSmall.trans (ENNReal.ofReal_le_ofReal hcToCurvedRep)) hDatum hWitness
        t₀ ht₀ α hα p hp hAct hv hw
      exact hDifference.trans (by gcongr)

end YangMillsGlobal.Proofs.Section5

end
