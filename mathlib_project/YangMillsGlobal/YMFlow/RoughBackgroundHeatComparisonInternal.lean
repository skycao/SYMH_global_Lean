module

public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral
public import YangMillsGlobal.YMFlow.RoughBackgroundAdjointCovariance

import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSameGaugeComparisonTwo

/-!
# Rough admissible horizons and heat comparison in the construction gauge

These are the internal forms of the two #102 source statements in
`Yang-Mills_Global.tex` L6286–6312 and L6343–6365. The admissible-horizon
construction supplies one witness for all three heat comparisons. The exact
frozen text of both statements awaits author approval.
-/

public section

open Filter Set
open scoped ENNReal

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal. Both estimates for a curvature-free representation, L6351–6355. -/
@[expose] def RoughDeltaBoundsInternal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : ℝ → Torus2 → OneFormVal 𝔤)
    (t₀ α : ℝ) (p : ℝ≥0∞) (C Q z : ℝ≥0∞) (pull w v : ℝ → Torus2 → E) : Prop :=
  let N := fun (u : ℝ → Torus2 → E) (j : ℕ) => weightedDerivativeMixedNorm act B t₀ ⊤ p
    (fun s => s ^ (((j : ℝ) + α) / 2)) u j
  N (pull - v) 0 ≤ C * Q * z * N v 0 ∧
  N w 0 + N w 1 ≤ C * Q ^ 2 * (1 + z) * N v 0

/-- Internal. L6343–6365, including the Ad-valued curvature-free case for S6. -/
@[expose] def RoughSameGaugeHeatBoundsInternal (S : YMHSetting n 𝔤 V) (κ C₀ T K C : ℝ)
    (Bs B : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G)
    (g₀ : Torus2 → S.G) : Prop :=
  ∀ t₀ ∈ Ioc 0 T, ∀ α ∈ Icc (0 : ℝ) (1 / 2), ∀ p : ℝ≥0∞, 1 ≤ p →
    let act := oneFormAct S.bracket
    let z := ENNReal.ofReal (t₀ ^ ((1 - κ) / 2) * K)
    let Q := 1 + curvNorm S Bs (fun t => curvature S (Bs t)) 0 t₀ 1
    let pull := fun (u : ℝ → Torus2 → OneFormVal 𝔤) t x =>
      WithLp.toLp 2 (fun i => S.matrixAdjointOperator (g t x)⁻¹ (u t x i))
    (∀ (v₀ w₀ : TestDual V) (v w : ℝ → Torus2 → V),
      IsGaugeActionHiggs S κ g₀ v₀ w₀ →
      IsCovHeatPropagation (higgsAct S) κ t₀ Bs v₀ v →
      IsCovHeatPropagation (higgsAct S) κ t₀ B w₀ w →
      RoughDeltaBoundsInternal (higgsAct S) B t₀ α p (ENNReal.ofReal C) Q z
        (fun t x => S.ρ (g t x)⁻¹ (w t x)) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal 𝔤)) (v w : ℝ → Torus2 → OneFormVal 𝔤),
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagation act κ t₀ Bs v₀ v →
      IsCovHeatPropagation act κ t₀ B w₀ w →
      RoughDeltaBoundsInternal act B t₀ α p (ENNReal.ofReal C) Q z (pull w) w v) ∧
    (∀ (v₀ w₀ : TestDual (OneFormVal 𝔤)) (v w : ℝ → Torus2 → OneFormVal 𝔤),
      IsRoughAdjointOneFormAction S κ g₀ v₀ w₀ →
      IsCovHeatPropagationCurv S S.bracket κ t₀ Bs v₀ v →
      IsCovHeatPropagationCurv S S.bracket κ t₀ B w₀ w →
      let N := fun f => weightedDerivativeMixedNorm act B t₀ ⊤ p (fun s => s ^ (α / 2)) f 0
      N (pull w - v) ≤ ENNReal.ofReal C * gronwallPertLoss S C₀ T Bs 1 * z * N v)

/-- Internal. Increasing the bound constant preserves the same admissible witness. -/
theorem roughAdmissibleWitness_mono_const (S : YMHSetting n 𝔤 V) {κ C₀ T K C C' : ℝ}
    {Bs : ℝ → Torus2 → OneFormVal 𝔤} {u₀ : TestDual (OneFormVal 𝔤)}
    {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G} {g₀ : Torus2 → S.G}
    (hK : 0 ≤ K) (hC : C ≤ C')
    (hWitness : RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀) :
    RoughAdmissibleWitness S κ C₀ T K C' Bs u₀ B U L g g₀ := by
  rcases hWitness with
    ⟨hg₀, hg, hgLim, hgSmooth, hODE, hFlow, hU, hGauge, hLinear, hRem, hCurv, hEnergy⟩
  refine ⟨hg₀, hg, hgLim, hgSmooth, hODE, hFlow, hU, hGauge, hLinear, ?_, ?_, ?_⟩
  · intro t ht
    exact (hRem t ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg K))
        (Real.rpow_nonneg ht.1.le _))) _)
  · intro t ht p hp
    obtain ⟨hValue, hDeriv⟩ := hCurv t ht p hp
    have hWeighted : C * K * t ^ (-(κ / 2)) ≤ C' * K * t ^ (-(κ / 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hK) (Real.rpow_nonneg ht.1.le _)
    exact ⟨hValue.trans (add_le_add_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hWeighted (add_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)))
      _), hDeriv.trans (add_le_add_right
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hWeighted) _) _)⟩
  · intro t ht
    exact (hEnergy t ht).trans
      (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _) _)

/-- Internal. L6343–6365 together with the construction selecting its gauge. -/
theorem roughBackground_heat_comparison_internal_thm (S : YMHSetting n 𝔤 V) :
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
      RoughSameGaugeHeatBoundsInternal S κ C₀ T K C Bs B g g₀ := by
  intro κ hκ hκ'
  filter_upwards [admissible_timescale_general_internal_thm S,
    eventually_exists_roughCurvedSameGaugeComparison S,
    eventually_exists_roughAdjointSameGaugeComparison S,
    eventually_exists_roughHiggsSameGaugeComparison S] with C₀ hAdmissible hCurved hAdjoint hHiggs
  obtain ⟨cAdmissible, hcAdmissible, CAdmissible, hCAdmissible, hSolve⟩ := hAdmissible κ hκ hκ'
  obtain ⟨cCurved, hcCurved, CCurved, _, hCompareCurved⟩ := hCurved hκ hκ' hCAdmissible.le
  obtain ⟨cAdjoint, hcAdjoint, CAdjoint, _, hCompareAdjoint⟩ := hAdjoint hκ hκ' hCAdmissible.le
  obtain ⟨cHiggs, hcHiggs, CHiggs, _, hCompareHiggs⟩ := hHiggs hκ hκ' hCAdmissible.le
  let c₀ := min cAdmissible (min cCurved (min cAdjoint cHiggs))
  let C := max CAdmissible (max CCurved (max CAdjoint CHiggs))
  have hcToAdmissible : c₀ ≤ cAdmissible := min_le_left _ _
  have hcToCurved : c₀ ≤ cCurved :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcToAdjoint : c₀ ≤ cAdjoint :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcToHiggs : c₀ ≤ cHiggs :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCToAdmissible : CAdmissible ≤ C := le_max_left _ _
  have hCToCurved : ENNReal.ofReal CCurved ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_left _ _))
  have hCToAdjoint : ENNReal.ofReal CAdjoint ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hCToHiggs : ENNReal.ofReal CHiggs ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  refine ⟨c₀, ⟨lt_min hcAdmissible.1 (lt_min hcCurved.1 (lt_min hcAdjoint.1 hcHiggs.1)),
    hcToAdmissible.trans hcAdmissible.2⟩, C, hCAdmissible.trans_le hCToAdmissible, ?_⟩
  intro T hT Bs hBs u₀ hu₀ K hK hSmall hDatum
  obtain ⟨B, U, L, g, g₀, hWitness⟩ := hSolve T hT Bs hBs u₀ hu₀ K hK
    (hSmall.trans (ENNReal.ofReal_le_ofReal hcToAdmissible)) hDatum
  refine ⟨B, U, L, g, g₀,
    roughAdmissibleWitness_mono_const S (zero_le_one.trans hK) hCToAdmissible hWitness, ?_⟩
  intro t₀ ht₀ α hα p hp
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

end YangMillsGlobal.Proofs
