/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.HiggsDerivativeWickTime
public import YangMillsGlobal.Stochastic.CurvatureTensorWick

/-! # Tensor Wick bounds for the differentiated Higgs bands -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

section HiggsTensor

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

noncomputable local instance : MeasurableSpace (V ⊗[ℝ] V) := borel _
local instance : BorelSpace (V ⊗[ℝ] V) := ⟨rfl⟩

/-- The actual pure Higgs tensor has the fixed-time and ordinary interval moment bounds. -/
theorem exists_derivativeDuhamelHiggsWick_tensor_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p₀ →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let L := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2),
        let I := Icc (0 : ℝ) T
        let ι := Fin (Module.finrank ℝ V)
        let e := stdOrthonormalBasis ℝ V
        let K₁ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelHiggsKernel S B p₀ k ρ χ ε M N₁ s y t x
        let K₂ (t : I) :=
          lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p₀ j) ρ χ ε N₂ t x
        ∃ (F G : I → ι → cylindricalIntervalClosure V)
          (X Z : I × Ω → V) (Q : I × Ω → V ⊗[ℝ] V),
          (∀ i, Continuous (fun t => F t i)) ∧ (∀ i, Continuous (fun t => G t i)) ∧
          (∀ t i, (F t i : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₁ t z.1 z.2).adjoint (e i))) ∧
          (∀ t i, (G t i : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
              (fun z => (K₂ t z.1 z.2).adjoint (e i))) ∧
          Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalVectorIntegral (F t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalVectorIntegral (G t)) ∧
          (∀ t, Integrable (fun ω => X (t, ω) ⊗ₜ[ℝ] Z (t, ω)) P) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) ⊗ₜ[ℝ] Z (t, ω) -
            ∫ ξ, X (t, ξ) ⊗ₜ[ℝ] Z (t, ξ) ∂P) ∧
          (∀ t ij, (fun ω => (e.tensorProduct e).repr (Q (t, ω)) ij) =ᵐ[P]
            hW.noiseHiggs.centeredPairLp (F t ij.1) (G t ij.2)) ∧
          (∀ t {p : ℝ}, 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              (Module.finrank ℝ V ^ 2 : ℕ) *
                ENNReal.ofReal (C * p * (1 + L * W) ^ 2 *
                  (N₂ / max M N₁))) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  (Module.finrank ℝ V ^ 2 : ℕ) *
                    ENNReal.ofReal (C * p * (1 + L * W) ^ 2 *
                      (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                      (N₂ / max M N₁)) := by
  obtain ⟨C, hC, hScalar⟩ := exists_derivativeDuhamelHiggsWick_eLpNorm_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (𝓕 := 𝓕) (w := w)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ hp₀ hW L W
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j I ι e K₁ K₂
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hRows₁ (i : ι) : ∃ a : I → cylindricalIntervalClosure V, Continuous a ∧
      ∀ t, (a t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun z => (K₁ t z.1 z.2).adjoint (e i)) := by
    obtain ⟨a, _, ha, _, hr, _⟩ := hI.exists_continuous_derivativeDuhamelHiggsWick_inputs
      hW hκ hT hp₀ hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (e i) 0
    exact ⟨a, ha, hr⟩
  have hRows₂ (i : ι) : ∃ b : I → cylindricalIntervalClosure V, Continuous b ∧
      ∀ t, (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun z => (K₂ t z.1 z.2).adjoint (e i)) := by
    obtain ⟨_, b, _, hb, _, hr⟩ := hI.exists_continuous_derivativeDuhamelHiggsWick_inputs
      hW hκ hT hp₀ hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j 0 (e i)
    exact ⟨b, hb, hr⟩
  choose a ha haRow using hRows₁
  choose b hb hbRow using hRows₂
  let F (t : I) (i : ι) := a i t
  let G (t : I) (i : ι) := b i t
  obtain ⟨X, Z, Q, hX, hZ, hQ, hXAe, hZAe, hProdInt, hCenter, hCoords⟩ :=
    hW.noiseHiggs.exists_measurable_tensorWick_family_of_continuous F G ha hb
  let Bpoint (p : ℝ) := ENNReal.ofReal (C * p * (1 + L * W) ^ 2 * (N₂ / max M N₁))
  let Btime (δ p : ℝ) := ENNReal.ofReal (C * p * (1 + L * W) ^ 2 *
    (Real.sqrt δ * min (Real.sqrt δ) (max (min M N₁) N₂)⁻¹) * (N₂ / max M N₁))
  let c (ij : ι × ι) (z : I × Ω) := (e.tensorProduct e).repr (Q z) ij
  have hc (ij : ι × ι) : Measurable (c ij) := by
    simp only [c, OrthonormalBasis.repr_apply_apply]
    exact ((innerSL ℝ ((e.tensorProduct e) ij)).continuous.measurable.comp hQ)
  have hScalarVersion (ij : ι × ι) : ∃ q : I × Ω → ℝ, Measurable q ∧
      (∀ t, (fun ω => c ij (t, ω)) =ᵐ[P] fun ω => q (t, ω)) ∧
      (∀ (t : I) (p : ℝ), 1 ≤ p →
        MemLp (fun ω => q (t, ω)) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => q (t, ω)) (ENNReal.ofReal p) P ≤ Bpoint p) ∧
      ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
        let f (t : ℝ) (ω : Ω) := q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
        (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
          ∀ p : ℝ, 1 ≤ p →
            MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤ Btime (r - l) p := by
    obtain ⟨a', b', _, _, q, _, _, _, _, hq, ha', hb', _, _, _, hqAe, hpnt, hInt⟩ :=
      hScalar S hI hκ hT hp₀ hW hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (e ij.1) (e ij.2)
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · intro t
      have haEq : a' t = F t ij.1 := Subtype.ext (Lp.ext ((ha' t).trans (haRow ij.1 t).symm))
      have hbEq : b' t = G t ij.2 := Subtype.ext (Lp.ext ((hb' t).trans (hbRow ij.2 t).symm))
      exact (hCoords t ij).trans (by rw [← haEq, ← hbEq]; exact (hqAe t).symm)
    · intro t p hp
      simpa only [Bpoint, e.norm_eq_one, mul_one] using hpnt t p hp
    · intro l r hl hlr hr
      simpa only [Btime, e.norm_eq_one, mul_one] using hInt hl hlr hr
  choose q hq hcq hcPoint hcTime using hScalarVersion
  have hReconstruct (z : I × Ω) :
      orthonormalTensorOfCoeffs e e (fun ij => c ij z) = Q z := by
    change (e.tensorProduct e).repr.symm
      (WithLp.toLp 2 (fun ij => (e.tensorProduct e).repr (Q z) ij)) = Q z
    exact (e.tensorProduct e).repr.symm_apply_apply (Q z)
  refine ⟨F, G, X, Z, Q, ha, hb, fun t i => haRow i t, fun t i => hbRow i t, hX, hZ, hQ,
    hXAe, hZAe, hProdInt, hCenter, hCoords, ?_, ?_⟩
  · intro t p hp
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    have hCoord (ij : ι × ι) : MemLp (fun ω => c ij (t, ω)) (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => c ij (t, ω)) (ENNReal.ofReal p) P ≤ Bpoint p := by
      obtain ⟨hMem, hBound⟩ := hcPoint ij t p hp
      exact ⟨MemLp.ae_eq (hcq ij t).symm hMem, (eLpNorm_congr_ae (hcq ij t)).le.trans hBound⟩
    have hSum := memLp_eLpNorm_orthonormalTensorOfCoeffs_le hp' e e (fun ij ω => c ij (t, ω))
      (fun ij => (hCoord ij).1) (fun ij => (hCoord ij).2)
    simpa only [hReconstruct, ι, Fintype.card_fin, pow_two, Bpoint] using hSum
  · intro l r hl hlr hr f
    let zmap (z : ℝ × Ω) : I × Ω := (projIcc (0 : ℝ) T hI.1.1.le z.1, z.2)
    have hzmap : Measurable zmap :=
      (continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd
    obtain ⟨hIntTensor, hMomTensor⟩ := intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
      e e hlr (fun ij => c ij ∘ zmap) (fun ij => q ij ∘ zmap)
      (fun ij => (hc ij).comp hzmap) (fun ij => (hq ij).comp hzmap)
      (fun ij t _ => hcq ij (projIcc (0 : ℝ) T hI.1.1.le t))
      (fun ij => (hcTime ij hl hlr hr).1)
    refine ⟨by simpa only [Function.comp_apply, hReconstruct] using hIntTensor, fun p hp => ?_⟩
    have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
    simpa only [Function.comp_apply, hReconstruct, ι, Fintype.card_fin, pow_two, Btime] using
      hMomTensor hp' (fun ij => ((hcTime ij hl hlr hr).2 p hp).1)
        (fun ij => ((hcTime ij hl hlr hr).2 p hp).2)

end HiggsTensor

end YangMillsGlobal
