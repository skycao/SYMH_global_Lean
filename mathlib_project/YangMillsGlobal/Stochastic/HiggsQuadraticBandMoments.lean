/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral
public import YangMillsGlobal.Stochastic.QuadraticBandAssembly

/-!
# Quadratic moments of order-zero Higgs bands

The scalar covariant kernel acts on the Higgs projection of the original
cylindrical Wiener process. The tested Wick products retain the narrower
lag bandwidth in their time-integrated moments.
-/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V Ω : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
  {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
  {B : ℝ → Torus2 → OneFormVal 𝔤}
  {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}

/-- Tested Higgs Wick products have the order-zero quadratic moment bounds.
The same projected Wiener process determines both bands, with lower-cutoff
path limits at each fixed positive terminal time. -/
theorem IsInitialClassFlow.exists_measurable_lagLocalizedHiggs_quadraticBand_le
    [MeasurableSpace V] [BorelSpace V] (hW : IsCylindricalWiener 𝓕 P w)
    (hI : IsInitialClassFlow S κ T A₀ B) (hT : T ≤ 1)
    (hK : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ (ε : ℝ), 0 < ε → ∀ (N : Fin 2 → ℝ), (∀ i, 0 < N i) →
      ∀ (x : Fin 2 → Torus2) (v : Fin 2 → V),
      let R := 16 * min ((N 0 ^ 2)⁻¹) ((N 1 ^ 2)⁻¹)
      let M := 2 * (‖v 0‖ ^ 2 * C) * (‖v 1‖ ^ 2 * C)
      ∃ (X : Fin 2 → ℝ × Ω → V) (Q : ℝ × Ω → ℝ),
        (∀ i, Measurable (X i)) ∧ Measurable Q ∧
        (∀ i, ∀ t ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P,
          Tendsto (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
            (lagLocalizedCovariantHeatKernel K ρ χ ε (N i) t (x i)) r t)
            (𝓝[>] (0 : ℝ)) (𝓝 (X i (t, ω)))) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          (∀ ω, Q (t, ω) =
            inner ℝ (v 0) (X 0 (t, ω)) * inner ℝ (v 1) (X 1 (t, ω)) -
            ∫ ξ, inner ℝ (v 0) (X 0 (t, ξ)) * inner ℝ (v 1) (X 1 (t, ξ)) ∂P) ∧
          (∫ ω, Q (t, ω) ^ 2 ∂P) ≤ M ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (24 * p * Real.sqrt M)) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, R < |t - s| →
          (∫ ω, Q (s, ω) * Q (t, ω) ∂P) = 0) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
          (∀ᵐ ω ∂P, IntervalIntegrable (fun t => Q (t, ω)) volume a b) ∧
          (∫ ω, (∫ t in a..b, Q (t, ω)) ^ 2 ∂P) ≤ (b - a) * min (b - a) (2 * R) * M ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => ∫ t in a..b, Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (24 * p * Real.sqrt ((b - a) * min (b - a) (2 * R) * M)) := by
  obtain ⟨C, hC, hVar⟩ := hI.exists_lintegral_sq_lagLocalizedHiggs_le hT hK
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp ε hε N hN x v R M
  choose F hCont hRows hPath using fun i : Fin 2 =>
    hI.exists_lagLocalizedHiggs_closedRows hW hT hK hρ hχsmooth hχ hSupp ε (hN i) (x i)
  choose X hX hFixed _hTime using fun i : Fin 2 =>
    hW.noiseHiggs.exists_measurable_cylindricalVectorIntegral_timeIntegral
      hI.1.1.le (F i) (hCont i)
  obtain ⟨Q, hQ, hPoint, hCov, hInt⟩ :=
    hW.noiseHiggs.exists_measurable_lagLocalized_quadraticBandMoments
      hI.1.1.le hC.le K ρ hSupp ε hN x v F X hX hCont hRows hFixed
      (fun i t ht => hVar hρ hχ hSupp hε (hN i) t ht (x i))
  refine ⟨X, Q, hX, hQ, ?_, hPoint, hCov, hInt⟩
  intro i t ht
  filter_upwards [hPath i t ht, hFixed i t ⟨ht.1.le, ht.2⟩] with ω hlim hω
  rw [hω]
  exact hlim

end YangMillsGlobal
