/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffTestedRows
public import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandCutoffConvergence
public import YangMillsGlobal.Stochastic.TestedFieldIdentification

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Identification of the uniform Higgs cutoff limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The almost-sure uniform Higgs cutoff limit is the actual uncut
tested Wiener response at each positive terminal time. Tests are taken
against arbitrary vector coefficients on the original noise space. -/
theorem IsInitialClassFlow.exists_continuousHiggsCutoffLimit_with_uncutTestedResponse
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hT₀ : 0 < T) (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : χ ∈ dyadicCutoffClass)
    (hW : IsCylindricalWiener 𝓕 P w) :
    let I := Icc (0 : ℝ) T
    let Q := I × Torus2
    ∃ (U Y : ℕ → Q × Ω → V) (u : Ω → ℝ → TestDual V)
      (hUc : ∀ k ω, Continuous fun p => U k (p, ω)),
      (∀ k, Measurable (U k)) ∧
      (∀ j, Measurable (Y j) ∧ ∀ ω, Continuous fun p => Y j (p, ω)) ∧
      (∀ k (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => noiseHiggs (w ω s))
          (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) ((p.1 : ℝ) - s) • K s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U k (p, ω)))) ∧
      (∀ j (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => noiseHiggs (w ω s))
          (fun s y => χ (((2 : ℝ) ^ j) ^ 2 * ((p.1 : ℝ) - s)) • K s y p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (Y j (p, ω)))) ∧
      (∀ᵐ ω ∂P,
        (∀ k (p : Q), (p.1 : ℝ) = 0 → U k (p, ω) = 0) ∧
        (∀ j (p : Q), (p.1 : ℝ) < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 → Y j (p, ω) = 0) ∧
        (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
        IsContNegHolderOn (-κ) I (u ω) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => if ht : t ∈ I then torusContinuousTestDual
            ⟨fun x => U k ((⟨t, ht⟩, x), ω),
              (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop) ∧
      ∀ (b : ℝ≥0), 0 < b → (b : ℝ) ≤ T → ∀ (ψ : testFunctions) (v : V),
        let φ := testComponentEmbedding v ψ
        ∃ J : cylindricalIntervalClosure V,
          (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            covariantSpatialTestedRow K b ⇑φ ∧
          (fun ω => inner ℝ v (u ω b ψ)) =ᵐ[P]
            (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) := by
  classical
  intro I Q
  obtain ⟨U, Y, u, hUc, hUm, hYm, hPath, hYPath, hLimit⟩ :=
    hI.exists_ae_dyadicCutoffHiggsResponse_negHolderUniformLimit hκ hκ₁ hT₀ hT hK hρ hχ hW
  refine ⟨U, Y, u, hUc, hUm, hYm, hPath, hYPath, hLimit, ?_⟩
  intro b hb hbT ψ v φ
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨G, J, hG, hJ, _, hGI⟩ :=
    hI.exists_testedCutoffHiggsResponse_uniform_tendsto hbT hK hρ hW φ
  refine ⟨J, hJ, ?_⟩
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall hε⟩
  have hb₀ : 0 < (b : ℝ) := NNReal.coe_pos.mpr hb
  have hbI : (b : ℝ) ∈ I := ⟨hb₀.le, hbT⟩
  have hbI' : (b : ℝ) ∈ Icc (0 : ℝ) T := hbI
  let t : I := ⟨b, hbI⟩
  let F (k : ℕ) (ω : Ω) : C(Torus2, V) :=
    ⟨fun x => U k ((t, x), ω), (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩
  let eval (k : ℕ) (ω : Ω) : ℝ := inner ℝ v (torusContinuousTestDual (F k ω) ψ)
  obtain ⟨hχsmooth, hχ01, hSupp, hPart⟩ := hχ
  have hCut (k : ℕ) : eval k =ᵐ[P]
      (hW.noiseHiggs.cylindricalIntegration (G (ε k)) : Ω → ℝ) := by
    let UAt (z : Torus2 × Ω) := U k ((t, z.1), z.2)
    have hUM : Measurable UAt :=
      (hUm k).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    obtain ⟨G', hEval, hG'⟩ := hI.exists_test_row_of_dyadicCutoffHiggs_version hT hb hbT
      hK hρ hχsmooth hχ01 hSupp hPart k hW hUM (fun x => hPath k (t, x) hb₀) φ
    have hEq : G' = G (ε k) := Subtype.ext (Lp.ext (hG'.trans (hG (ε k) (hε k)).symm))
    rw [hEq] at hEval
    filter_upwards [hEval] with ω hω
    have hInt : Integrable (fun x : Torus2 => (ψ : Torus2 → ℝ) x • F k ω x) :=
      ((continuous_testFunction ψ).smul (F k ω).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (innerSL ℝ v) (∫ x, (ψ : Torus2 → ℝ) x • F k ω x) = _
    rw [← (innerSL ℝ v).integral_comp_comm hInt, ← hω]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change inner ℝ v ((ψ : Torus2 → ℝ) x • F k ω x) =
      inner ℝ (testComponentEmbedding v ψ x) (F k ω x)
    rw [testComponentEmbedding_apply, real_inner_smul_left, real_inner_smul_right]
  have hEvalLim : ∀ᵐ ω ∂P, Tendsto (fun k => eval k ω) atTop (𝓝 (inner ℝ v (u ω b ψ))) := by
    filter_upwards [hLimit] with ω hω
    have h := tendsto_apply_of_negHolderUniformLimit hκ (hκ₁.le.trans (by norm_num))
      hbI hω.2.2.2.2 ψ
    have hm := ((innerSL ℝ v).continuous.tendsto _).comp h
    simpa only [eval, F, t, Function.comp_def, dite_eq_left hbI', innerSL_apply_apply] using hm
  have hMeas (k : ℕ) : AEStronglyMeasurable (eval k) P :=
    (Lp.aestronglyMeasurable _).congr (hCut k).symm
  have hWlim := tendstoInMeasure_of_tendsto_Lp (hGI.comp hεlim)
  have hSame : TendstoInMeasure P eval atTop
      (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) :=
    hWlim.congr (fun k => (hCut k).symm) EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hMeas hEvalLim) hSame

end YangMillsGlobal

end
