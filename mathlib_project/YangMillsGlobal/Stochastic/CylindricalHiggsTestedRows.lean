/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalTestedKernelRows
public import YangMillsGlobal.Stochastic.HiggsDuhamelClosedRows

/-! # Spatial tests of the actual Higgs lag-band response -/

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

/-- A spatial test of the actual regulated Higgs band is the scalar Wiener
integral of its spatially tested adjoint row (TeX L11564–11571). -/
theorem IsInitialClassFlow.exists_test_row_of_lagLocalizedHiggs_version
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hT : T ≤ 1) {b : ℝ≥0} (hb : 0 < b) (hbT : (b : ℝ) ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hN : 0 < N) (hW : IsCylindricalWiener 𝓕 P w)
    {U : Torus2 × Ω → V} (hU : Measurable U)
    (hLim : ∀ x : Torus2, ∀ᵐ ω ∂P, Tendsto
      (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r))
        (lagLocalizedCovariantHeatKernel K ρ χ ε N b x) s b)
      (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) (φ : C(Torus2, V)) :
    ∃ G : cylindricalIntervalClosure V,
      Integrable (fun p : Torus2 × Ω => inner ℝ (φ p.1) (U p)) (volume.prod P) ∧
      (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration G : Ω → ℝ) ∧
      (G : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow b (fun z => ∫ x : Torus2,
          (lagLocalizedCovariantHeatKernel K ρ χ ε N b x z.1 z.2).adjoint (φ x)) ∧
      ∀ p : ℝ, 2 ≤ p →
        eLpNorm (fun ω => ∫ x, inner ℝ (φ x) (U (x, ω))) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Real.sqrt (p + 2) * ‖G‖) := by
  let t : Icc (0 : ℝ) T := ⟨b, b.coe_nonneg, hbT⟩
  let J (x : Torus2) := lagLocalizedCovariantHeatKernel K ρ χ ε N b x
  obtain ⟨F, hFc, hF, hPath⟩ := hI.exists_continuous_lagLocalizedHiggs_timeSpace_inputs
    hW hT hK hρ hχsmooth hχ hSupp ε hN
  have hVersion (x : Torus2) :
      (fun ω => U (x, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalVectorIntegral (F (t, x)) := by
    filter_upwards [hLim x, hPath (t, x) (NNReal.coe_pos.mpr hb)] with ω hx hFx
    exact tendsto_nhds_unique hx hFx
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedHiggs_le hI hT hK hρ hχ hSupp ε N
  have hCont := continuousOn_lagLocalizedKernel_source_pos
    (show IsFundamentalSolOn (fun s =>
      covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s)) T K from hK)
    hρ.1.continuous hχsmooth.continuous hSupp ε hN
  have hJ : ContinuousOn (fun p : Torus2 × (ℝ × Torus2) => J p.1 p.2.1 p.2.2)
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ))) := by
    apply hCont.comp (((continuous_const (y := t)).prodMk continuous_fst).prodMk
      continuous_snd).continuousOn
    intro p hp
    exact (show p.2.1 ∈ Ioc (0 : ℝ) (b : ℝ) from hp).1
  exact hW.noiseHiggs.exists_test_row_of_continuous_closedKernelRows J hJ M (hM b t.property)
    (fun x => F (t, x)) (fun j => (hFc j).comp (continuous_const.prodMk continuous_id))
    (fun x j => hF (t, x) j) hU hVersion φ

end YangMillsGlobal
