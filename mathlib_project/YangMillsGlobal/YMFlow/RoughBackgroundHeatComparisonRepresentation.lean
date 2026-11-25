module

public import YangMillsGlobal.YMFlow.RoughBackgroundComponentRepresentation
public import YangMillsGlobal.YMFlow.RoughBackgroundHeatComparisonInternal

import YangMillsGlobal.YMFlow.RoughBackgroundRepresentationCurvedComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparisonTwo

/-!
# Rough background heat comparison for orthogonal representations

Internal assembly in the construction gauge for the Higgs, adjoint, and fixed
orthogonal representation clauses of `le:B-YMHFsmooth-heat-comparison`.
-/

public section

open Filter Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V W : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (S : YMHSetting n 𝔤 V)
  (ρW : S.G →* (W ≃ₗᵢ[ℝ] W))
  (hρW : Continuous fun g : S.G => ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W))
  (dρW : 𝔤 →ₗ[ℝ] W →L[ℝ] W)
  (hExp : ∀ (X : 𝔤) (t : ℝ) (g : S.G),
    ((g : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • S.ι X) →
    ((ρW g : W ≃ₗᵢ[ℝ] W) : W →L[ℝ] W) = NormedSpace.exp (t • dρW X))

/-- Internal. The curvature-free bounds on `W` and the curved bound on `W`-valued one-forms
in the construction gauge on every positive prefix (TeX L6343–6365). -/
@[expose] def RoughSameGaugeHeatBoundsRepresentation (κ C₀ T K C : ℝ)
    (Bs B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
    (g₀ : Torus2 → S.G) : Prop :=
  let S' := S.withRepresentation ρW hρW dρW hExp
  let S₂ := componentSetting S'
  ∀ t₀ ∈ Ioc 0 T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
    let act := higgsAct S'
    let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
    let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
    (∀ (v₀ w₀ : TestDual W) (v w : ℝ → Torus2 → W),
      IsGaugeActionHiggs S' κ g₀ v₀ w₀ →
      IsCovHeatPropagation act κ t₀ Bs v₀ v →
      IsCovHeatPropagation act κ t₀ B w₀ w →
      RoughDeltaBoundsInternal act B t₀ α p (ENNReal.ofReal C) Q z
        (fun t x => S'.ρ (g t x)⁻¹ (w t x)) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal W)) (v w : ℝ → Torus2 → OneFormVal W),
      IsGaugeActionHiggs S₂ κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S' act κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S' act κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm (oneFormAct act) B t₀ ⊤ p
        (fun s => s ^ (α / 2)) f 0
      let pull := fun t x => S₂.ρ (g t x)⁻¹ (w t x)
      N (pull - v) ≤ ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 1 * z * N v)

/-- Internal. One admissible construction witness serves the landed heat bounds and both
heat comparisons for a fixed orthogonal representation. -/
theorem roughBackground_heat_comparison_representation_thm :
  ∀ κ : ℝ, 0 < κ → κ < 1 / 2 →
  ∀ᶠ C₀ : ℝ in atTop, ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ), T ∈ Ioc 0 1 →
    ∀ (Bs : ℝ → Torus2 → OneFormVal 𝔤), IsYMFlowOn S (Icc 0 T) Bs →
    ∀ (u₀ : TestDual (OneFormVal 𝔤)), u₀ ∈ negHolderSpace (-κ) →
    ∀ K : ℝ, 1 ≤ K →
    gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
    ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ ∧
      RoughSameGaugeHeatBoundsInternal S κ C₀ T K C Bs B g g₀ ∧
      RoughSameGaugeHeatBoundsRepresentation S ρW hρW dρW hExp κ C₀ T K C Bs B g g₀ := by
  intro κ hκ hκ'
  filter_upwards [admissible_timescale_general_internal_thm S,
    eventually_exists_roughCurvedSameGaugeComparison S,
    eventually_exists_roughAdjointSameGaugeComparison S,
    eventually_exists_roughHiggsSameGaugeComparison S,
    eventually_exists_roughRepresentationSameGaugeComparison S ρW hρW dρW hExp,
    eventually_exists_roughRepresentationCurvedSameGaugeComparison S ρW hρW dρW hExp]
    with C₀ hAdmissible hCurved hAdjoint hHiggs hFreeRep hCurvedRep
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

end YangMillsGlobal.Proofs
