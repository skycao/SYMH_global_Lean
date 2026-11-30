/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral

import YangMillsGlobal.Stochastic.HiggsDuhamelClosedRows
import YangMillsGlobal.Stochastic.CylindricalKernelInitialContinuity
import YangMillsGlobal.Stochastic.CylindricalKernelMovingTerminalTorus

import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.CylindricalLagBandClosedSlab

/-! # The actual Higgs lag-band response on the closed terminal slab -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

private theorem contDiff_higgsBackground_slice
    {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : YMHSetting n 𝔤 V} {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) :
    ContDiff ℝ 1 (B s ∘ torusProj) := by
  have hFlow : IsYMFlowOn S (Ioc (0 : ℝ) T) B := hI.1.2.1
  have hf : ContDiff ℝ 1 (fun x : Fin 2 → ℝ => (s, x)) :=
    contDiff_const.prodMk contDiff_id
  exact contDiffOn_univ.mp ((hFlow.1.of_le (by simp)).comp hf.contDiffOn
    (fun _ _ => ⟨hs, mem_univ _⟩))

private theorem higgs_lagBand_control
    {n : ℕ} {𝔤 V : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {S : YMHSetting n 𝔤 V} {κ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hI : IsInitialClassFlow S κ T A₀ B)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    {ε N : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => rhoEps ρ ε s * χ (N ^ 2 * s)) ∧
      (∀ s ∈ Icc (0 : ℝ) (ε ^ 2), rhoEps ρ ε s * χ (N ^ 2 * s) = 0) ∧
      (∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y t z, ε ^ 2 / 4 < t → t ≤ T →
        K r y t z = ∫ v, (K (ε ^ 2 / 4) v t z).comp (K r y (ε ^ 2 / 4) v)) ∧
      (ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
        ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) *
          torusHeatKernel (ε ^ 2 / 4 - r) (z - y)) := by
  let weight (s : ℝ) := rhoEps ρ ε s * χ (N ^ 2 * s)
  have hweight : ContDiff ℝ (⊤ : ℕ∞) weight :=
    (hρ.1.comp (contDiff_const.mul contDiff_id)).mul
      (hχsmooth.comp (contDiff_const.mul contDiff_id))
  have hweight0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (ε ^ 2)) : weight s = 0 := by
    simp only [weight, rhoEps_eq_zero_of_mem_Icc_lag hρ hε hs, zero_mul]
  have hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y t z, ε ^ 2 / 4 < t → t ≤ T →
      K r y t z = ∫ v, (K (ε ^ 2 / 4) v t z).comp (K r y (ε ^ 2 / 4) v) := by
    intro r hr hrm y t z hmt ht
    have hFlow : IsYMFlowOn S (Ioc (0 : ℝ) T) B := hI.1.2.1
    have hm0 : 0 < ε ^ 2 / 4 := by positivity
    have hB : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
        (Icc (ε ^ 2 / 4) T ×ˢ univ) := by
      apply hFlow.1.mono
      intro q hq
      exact ⟨⟨lt_of_lt_of_le hm0 hq.1.1, hq.1.2⟩, hq.2⟩
    exact Proofs.isCovHeatKernel_comp ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
      S.inner_rhoStar_left hK hr (by linarith) hmt ht hB y z
  have hDom : ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) *
        torusHeatKernel (ε ^ 2 / 4 - r) (z - y) := by
    intro hεT
    refine ⟨1, fun r hr hrm y z => ?_⟩
    have hmT : ε ^ 2 / 4 ≤ T := by nlinarith
    have hB : ∀ s ∈ Ioo r (ε ^ 2 / 4), ContDiff ℝ 1 (B s ∘ torusProj) := by
      intro s hs
      exact contDiff_higgsBackground_slice hI
        ⟨lt_of_lt_of_le hr hs.1.le, hs.2.le.trans hmT⟩
    have hbound := Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.inner_rhoStar_left hK
      hr (show r < ε ^ 2 / 4 by linarith) hmT hB y z
    simpa only [NNReal.coe_one, one_mul] using hbound
  exact ⟨hweight, hweight0, hComp, hDom⟩

private theorem exists_higgs_lagBand_face_rows
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hW : IsCylindricalWiener 𝓕 P w)
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ F : (Icc (0 : ℝ) T × Torus2) → Fin (Module.finrank ℝ V) →
        cylindricalIntervalClosure V,
      (∀ a j, (F a j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2)
          j 0 a.1) ∧
      ∀ a, 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral
          (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2) r a.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral (F a) ω)) := by
  obtain ⟨F, _, hF, hPath⟩ := hI.exists_continuous_lagLocalizedHiggs_timeSpace_inputs
    hW hT hK hρ hχsmooth hχ hSupp ε hN
  exact ⟨F, hF, hPath⟩

private theorem exists_higgs_lagBand_unitBox_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {S : YMHSetting n 𝔤 V} {T a b : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hW : IsCylindricalWiener 𝓕 P w)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} {ε N : ℝ} (hε : 0 < ε)
    (weight : ℝ → ℝ) (hweight : ContDiff ℝ (⊤ : ℕ∞) weight)
    (hweight0 : ∀ s ∈ Icc (0 : ℝ) (ε ^ 2), weight s = 0)
    (hweightEq : ∀ s, weight s = rhoEps ρ ε s * χ (N ^ 2 * s))
    (hComp : ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y t z, ε ^ 2 / 4 < t → t ≤ T →
      K r y t z = ∫ v, (K (ε ^ 2 / 4) v t z).comp (K r y (ε ^ 2 / 4) v))
    (hDom : ε ^ 2 ≤ T → ∃ G : ℝ≥0, ∀ r, 0 < r → r < ε ^ 2 / 4 → ∀ y z,
      ‖K r y (ε ^ 2 / 4) z‖ ≤ (G : ℝ) *
        torusHeatKernel (ε ^ 2 / 4 - r) (z - y))
    (F : (Icc (0 : ℝ) T × Torus2) → Fin (Module.finrank ℝ V) →
      cylindricalIntervalClosure V)
    (hF : ∀ a j, (F a j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
      cylindricalKernelRowOn (lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2)
        j 0 a.1)
    (hPath : ∀ a, 0 < (a.1 : ℝ) → ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral
        (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (lagLocalizedCovariantHeatKernel K ρ χ ε N a.1 a.2) r a.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral (F a) ω))) :
    ∃ V₀ : (Fin 3 → unitInterval) × Ω → V, Measurable V₀ ∧
      (∀ ω, Continuous fun θ => V₀ (θ, ω)) ∧
      ∀ θ, ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral
        (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (fun s y => weight ((boxTerminalTime a b θ) - s) •
          K s y (boxTerminalTime a b θ) (torusProj (boxCellPoint θ)))
        r (boxTerminalTime a b θ)) (𝓝[>] (0 : ℝ)) (𝓝 (V₀ (θ, ω))) := by
  let Phi : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V := fun t x s y =>
    weight (t - s) • K s y t x
  have hKernel (t : ℝ) (x : Torus2) : (fun s y => Phi t x s y) =
      lagLocalizedCovariantHeatKernel K ρ χ ε N t x := by
    funext s y
    change weight (t - s) • K s y t x = _
    rw [hweightEq]
    rfl
  let bb (θ : Fin 3 → unitInterval) : Ioc (0 : ℝ) T :=
    ⟨boxTerminalTime a b θ, lt_of_lt_of_le ha (boxTerminalTime_mem_Icc hab θ).1,
      (boxTerminalTime_mem_Icc hab θ).2.trans hbT⟩
  have hFace : ∀ θ : Fin 3 → unitInterval,
      ∃ G : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V,
        (∀ j, (G j : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn
            (fun s y => Phi (bb θ) (torusProj (boxCellPoint θ)) s y) j 0 (bb θ)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral
          (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (fun s y => Phi (bb θ) (torusProj (boxCellPoint θ)) s y) r (bb θ))
          (𝓝[>] (0 : ℝ))
          (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral G ω)) := by
    intro θ
    let t : Icc (0 : ℝ) T := ⟨bb θ, (bb θ).2.1.le, (bb θ).2.2⟩
    let x : Torus2 := torusProj (boxCellPoint θ)
    refine ⟨F (t, x), fun j => ?_, ?_⟩
    · simpa only [hKernel] using hF (t, x) j
    · have hp := hPath (t, x) (bb θ).2.1
      simpa only [hKernel] using hp
  obtain ⟨V₀, hV₀, hVcont, hVlim⟩ :=
    hW.noiseHiggs.exists_continuous_unitBox_weightedInitialNoise_of_split
      3 hK hweight hε hweight0 bb boxCellPoint boxCellPoint_mem_cell
      (b - a).toNNReal (2 * Real.pi).toNNReal
      (lipschitzWith_boxTerminalTime hab) lipschitzWith_boxCellPoint hComp hDom hFace
  exact ⟨V₀, hV₀, hVcont, fun θ => by simpa only [Phi, bb] using hVlim θ⟩

/-- The actual regulated Higgs band has a jointly measurable, sample-continuous
version on a positive terminal slab, agreeing with each lower-cutoff limit. -/
theorem IsInitialClassFlow.exists_sampleContinuous_slab_lagLocalizedHiggs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {S : YMHSetting n 𝔤 V} {κ T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hT : T ≤ 1) (ha : 0 < a) (hab : a ≤ b) (hbT : b ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hW : IsCylindricalWiener 𝓕 P w) :
    ∃ U : (Icc a b × Torus2) × Ω → V, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      ∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral
          (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) r p.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  obtain ⟨hweight, hweight0, hComp, hDom⟩ :=
    higgs_lagBand_control hI hK hρ hχsmooth hε
  let weight (s : ℝ) := rhoEps ρ ε s * χ (N ^ 2 * s)
  obtain ⟨F, hF, hPath⟩ := exists_higgs_lagBand_face_rows hW hI hT hK hρ hχsmooth hχ hSupp ε hN
  obtain ⟨V₀, hV₀, hVcont, hVlim⟩ := exists_higgs_lagBand_unitBox_limit hW ha hab hbT hK
    hε weight hweight hweight0 (fun _ => rfl)
    hComp hDom F hF hPath
  let Phi : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V := fun t x s y =>
    weight (t - s) • K s y t x
  have hlim : ∀ θ, ∀ᵐ ω ∂P, Tendsto
      (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (Phi (boxTerminalTime a b θ) (torusProj (boxCellPoint θ))) r
        (boxTerminalTime a b θ)) (𝓝[>] (0 : ℝ)) (𝓝 (V₀ (θ, ω))) := by
    intro θ
    simpa only [Phi] using hVlim θ
  obtain ⟨U, hU, hUcont, hUlim, _⟩ :=
    exists_continuous_slab_noisePathIntegral_of_unitBox (P := P)
      (W := fun ω s => YangMillsGlobal.noiseHiggs (w ω s)) hab hV₀ hVcont hlim
  refine ⟨U, hU, hUcont, ?_⟩
  intro p
  change ∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral
    (fun s => YangMillsGlobal.noiseHiggs (w ω s)) (Phi p.1 p.2) r p.1)
    (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))
  exact hUlim p

/-- The actual regulated Higgs band extends to terminal time zero by clamping
at a positive slice before the lag cutoff becomes active. -/
theorem IsInitialClassFlow.exists_sampleContinuous_closedSlab_lagLocalizedHiggs
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    {S : YMHSetting n 𝔤 V} {κ T b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hT : T ≤ 1) (hb : 0 < b) (hbT : b ≤ T)
    {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hW : IsCylindricalWiener 𝓕 P w) :
    let a := min b (1 / (32 * N ^ 2))
    let clamp (p : Icc (0 : ℝ) b × Torus2) : Icc a b × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 (min_le_left _ _)⟩, p.2)
    ∃ U : (Icc a b × Torus2) × Ω → V, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ p : Icc a b × Torus2, ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
      let U' (p : (Icc (0 : ℝ) b × Torus2) × Ω) := U (clamp p.1, p.2)
      Measurable U' ∧ (∀ ω, Continuous fun p => U' (p, ω)) ∧
        (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2,
          (p.1 : ℝ) ≤ a → U' (p, ω) = 0) ∧
        ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
            (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) r p.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (U' (p, ω))) := by
  intro a clamp
  have hN₂ : 0 < N ^ 2 := sq_pos_of_pos hN
  have ha : 0 < a := lt_min hb (by positivity)
  have hab : a ≤ b := min_le_left _ _
  have haN : N ^ 2 * a ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right b (1 / (32 * N ^ 2))) hN₂.le
    exact h.trans_eq (by field_simp)
  obtain ⟨U, hU, hCont, hLim⟩ :=
    hI.exists_sampleContinuous_slab_lagLocalizedHiggs hT ha hab hbT hK hρ
      hχsmooth hχ hSupp hε hN hW
  have hKzero {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hta : t ≤ a)
      (x y : Torus2) : lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y = 0 := by
    apply lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y
    intro hm
    have hlag := (mul_le_mul_of_nonneg_left ((sub_le_self t hs).trans hta) hN₂.le).trans haN
    linarith only [hm.1, hlag]
  refine ⟨U, hU, hCont, hLim, ?_⟩
  exact sampleContinuous_closedSlab_clamp_of_zero_initial ha hab (K := fun t x =>
    lagLocalizedCovariantHeatKernel K ρ χ ε N t x) hKzero hU hCont hLim
end YangMillsGlobal
