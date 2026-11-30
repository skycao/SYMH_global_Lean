/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
import YangMillsGlobal.Stochastic.CutoffVarianceDefectTwo
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.Stochastic.CutoffLinearModSolNormTwo
import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CurvatureTensorWick
import YangMillsGlobal.Stochastic.CylindricalKernelMeasurability
import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
import YangMillsGlobal.Stochastic.WickBandReconstruction
import YangMillsGlobal.Stochastic.WickBandSum

/-! # The renormalized quadratic cutoff power -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "ιY" => Fin (Module.finrank ℝ Y)
local notation "Row" => cylindricalIntervalClosure Y
local notation "Slab" T => Icc (0 : ℝ) T × Torus2
local notation "basisY" => stdOrthonormalBasis ℝ Y
local notation "basisTensor" => OrthonormalBasis.tensorProduct basisY basisY

/-- Internal. A.e. measurability of the exact negative temporal norm of the
renormalized second power, at each cutoff. -/
theorem cutoffPowerTwo_timeNorm_aemeasurable (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    {a : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤) (m : ℕ) :
    AEMeasurable (fun ω => timeRegLrENorm I.T a r (I.D ϰ ω m).powerTwo) I.P := by
  classical
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.trans (by norm_num : (1 : ℝ) / 128 ≤ 1))
  let J := cappedScales I.T (m + 1)
  choose X hX hc he using
    fun j => exists_joint_cutoffLinearWord I hχ hT₀ hκ hκ₁ hI m j []
  let L : Ω × (Slab I.T) → Y := ∑ j ∈ J, X j
  have hL : StronglyMeasurable L := Finset.stronglyMeasurable_sum J (fun j _ => hX j)
  have hcL (ω : Ω) : Continuous (fun z : Slab I.T => L (ω, z)) := by
    simp only [L, Finset.sum_apply]
    exact continuous_finsetSum _ fun j _ => hc j ω
  let c : Y₂ := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) • noiseCovarianceTensor 𝔤 V
  let Q (t : ℝ) (x : Torus2) (ω : Ω) : Y₂ :=
    let u := L (ω, (projIcc 0 I.T hT.le t, x))
    u ⊗ₜ[ℝ] u - c
  have hmap : Measurable (fun z : (ℝ × Torus2) × Ω =>
      (z.2, (projIcc 0 I.T hT.le z.1.1, z.1.2))) :=
    measurable_snd.prodMk
      ((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) :=
    (TensorProduct.continuous_tmul.measurable.comp
      ((hL.measurable.comp hmap).prodMk (hL.measurable.comp hmap))).sub measurable_const
  have hi (x : Torus2) : ∀ᵐ ω ∂I.P, IntervalIntegrable (fun t => Q t x ω) volume 0 I.T := by
    refine ae_of_all _ fun ω => ?_
    have h : Continuous (fun t => L (ω, (projIcc 0 I.T hT.le t, x))) :=
      (hcL ω).comp (continuous_projIcc.prodMk continuous_const)
    exact ((TensorProduct.continuous_tmul.comp (h.prodMk h)).sub
      continuous_const).intervalIntegrable _ _
  have hMeas := aestronglyMeasurable_timeRegLrENorm_of_joint hT hT₁ ha ha₀ hr hrt hQ hi
  refine hMeas.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 he] with ω hω
  apply timeRegLrENorm_congr_slab_ae ha₀ r
  have hSlab : ∀ᵐ z ∂((volume.restrict (Ioc 0 I.T)).prod (volume : Measure Torus2)),
      z.1 ∈ Ioc (0 : ℝ) I.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hSlab] with z hz
  have hz' : z.1 ∈ Icc (0 : ℝ) I.T := ⟨hz.1.le, hz.2⟩
  have hs : L (ω, (projIcc 0 I.T hT.le z.1, z.2)) = I.L ω m z.1 z.2 := by
    rw [projIcc_of_mem _ hz']
    unfold L Inputs.L cutoffLinearSum linSum
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ =>
      (hω j (⟨z.1, hz'⟩, z.2)).trans (cutoffLinear_eq_raw I hχ hI.2.2.2.1 ϰ ω m j z.1 z.2)
  change Q z.1 z.2 ω = (I.D ϰ ω m).powerTwo z.1 z.2
  rw [cutoffPowerTwo_eq_linearSum I hχ hI.2.2.2.1]
  simp only [Q, hs, c]

section Interval

variable [MeasurableSpace (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V)]
  [BorelSpace (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V)]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  {W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

private theorem powerBand_interval (hW : IsCylindricalWiener 𝓕 P W)
    {T R₁ R₂ A : ℝ} (hT : 0 ≤ T) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hA : 0 ≤ A)
    (F G : Icc (0 : ℝ) T → ιY → Row)
    (hF : ∀ i, Continuous (fun t => F t i)) (hG : ∀ i, Continuous (fun t => G t i))
    (hFn : ∀ t i, ‖F t i‖ ≤ A) (hGn : ∀ t i, ‖G t i‖ ≤ A)
    (hFs : ∀ (t : Icc (0 : ℝ) T) i, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      ((t : ℝ) < z.1 ∨ R₁ < (t : ℝ) - z.1) → (F t i : Lp Y 2 volume) z = 0)
    (hGs : ∀ (t : Icc (0 : ℝ) T) i, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      ((t : ℝ) < z.1 ∨ R₂ < (t : ℝ) - z.1) → (G t i : Lp Y 2 volume) z = 0)
    {Q : ℝ → Ω → Y₂} (hQ : Measurable (Function.uncurry Q))
    (hAe : ∀ t : Icc (0 : ℝ) T, 0 < (t : ℝ) → ∀ ij : ιY × ιY,
      (fun ω => (basisTensor).repr (Q t ω) ij) =ᵐ[P] hW.centeredPairLp (F t ij.1) (G t ij.2))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u => Q u ω) volume s t) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        eLpNorm (fun ω => ∫ u in s..t, Q u ω) (ENNReal.ofReal p) P ≤
          (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
            ENNReal.ofReal (24 * p *
              (Real.sqrt ((t - s) * min (t - s) (2 * min R₁ R₂)) *
                (Real.sqrt 2 * (A * A)))) := by
  let Z (ij : ιY × ιY) (u : Icc (0 : ℝ) T) := hW.centeredPairLp (F u ij.1) (G u ij.2)
  have hZ (ij : ιY × ιY) : Continuous (Z ij) :=
    continuous_centeredPairLp_of_continuous hW (hF ij.1) (hG ij.2)
  let : MeasurableSpace (Lp ℝ 2 P) := borel _
  let : BorelSpace (Lp ℝ 2 P) := ⟨rfl⟩
  choose J hJ hJZ using fun ij =>
    exists_measurable_Lp_two_family (Z ij) (hZ ij).measurable (isCompact_range (hZ ij)).isSeparable
  let c (ij : ιY × ιY) (z : ℝ × Ω) := (basisTensor).repr (Q z.1 z.2) ij
  let d (ij : ιY × ιY) (z : ℝ × Ω) := J ij (projIcc 0 T hT z.1, z.2)
  have hc (ij : ιY × ιY) : Measurable (c ij) := by
    simp only [c, OrthonormalBasis.repr_apply_apply]
    exact (innerSL ℝ (basisTensor ij)).continuous.measurable.comp hQ
  have hd (ij : ιY × ιY) : Measurable (d ij) :=
    (hJ ij).comp ((continuous_projIcc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hcd (ij : ιY × ιY) (u : ℝ) (hu : u ∈ Ioc s t) :
      (fun ω => c ij (u, ω)) =ᵐ[P] fun ω => d ij (u, ω) := by
    let hu' : u ∈ Icc 0 T := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
    have he := hJZ ij (⟨u, hu'⟩ : Icc 0 T)
    simpa only [c, d, projIcc_of_mem hT hu'] using
      (hAe ⟨u, hu'⟩ (hs.trans_lt hu.1) ij).trans he.symm
  have hMom (ij : ιY × ιY) :=
    hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport hT
      (le_min hR₁ hR₂) (by positivity : 0 ≤ Real.sqrt 2 * (A * A))
      (Z ij) (hZ ij) (fun u => hW.centeredPairLp_mem_secondChaos (F u ij.1) (G u ij.2))
      (hJ ij) (hJZ ij)
      (fun u => (norm_centeredPairLp_le_row_norms hW _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (hFn u ij.1) (hGn u ij.2)
          (norm_nonneg _) hA) (Real.sqrt_nonneg _)))
      (inner_centeredPairLp_eq_zero_of_separated hW (fun u => F u ij.1) (fun u => G u ij.2)
        (fun u => hFs u ij.1) (fun u => hGs u ij.2)) hs hst ht
  obtain ⟨hInt, hBound⟩ := intervalIntegral_orthonormalTensorOfCoeffs_eLpNorm_le
    basisY basisY hst c d hc hd hcd (fun ij => (hMom ij).1)
  have hRep (u : ℝ) (ω : Ω) :
      orthonormalTensorOfCoeffs basisY basisY (fun ij => c ij (u, ω)) = Q u ω :=
    (basisTensor).repr.symm_apply_apply (Q u ω)
  refine ⟨by simpa only [hRep] using hInt, fun {p} hp => ?_⟩
  simpa only [hRep, Fintype.card_fin] using
    (hBound (ENNReal.one_le_ofReal.2 hp) (fun ij => ((hMom ij).2 p hp).1)
      (fun ij => ((hMom ij).2 p hp).2)).2

omit [MeasurableSpace (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V)]
  [BorelSpace (NoiseSpace 𝔤 V ⊗[ℝ] NoiseSpace 𝔤 V)] in
private theorem powerBand_coordinate (hW : IsCylindricalWiener 𝓕 P W)
    (F G : ιY → Row) {U V₀ : Ω → Y}
    (hU : U =ᵐ[P] hW.cylindricalVectorIntegral F)
    (hV : V₀ =ᵐ[P] hW.cylindricalVectorIntegral G) (ab : ιY × ιY) :
    (fun ω => (basisTensor).repr (U ω ⊗ₜ[ℝ] V₀ ω -
      ∫ ξ, U ξ ⊗ₜ[ℝ] V₀ ξ ∂P) ab) =ᵐ[P] hW.centeredPairLp (F ab.1) (G ab.2) := by
  have hInt : Integrable (fun ω => U ω ⊗ₜ[ℝ] V₀ ω) P := by
    rw [← memLp_one_iff_integrable]
    exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1
      ((hW.memLp_cylindricalVectorIntegral F).ae_eq hU.symm)
      ((hW.memLp_cylindricalVectorIntegral G).ae_eq hV.symm)
      TensorProduct.continuous_tmul (.of_forall fun ω => by simp)
  have hMean : inner ℝ (basisTensor ab) (∫ ξ, U ξ ⊗ₜ[ℝ] V₀ ξ ∂P) =
      inner ℝ (F ab.1) (G ab.2) := by
    change (innerSL ℝ (basisTensor ab)) (∫ ξ, U ξ ⊗ₜ[ℝ] V₀ ξ ∂P) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hInt, ← hW.integral_mul_cylindricalIntegration]
    apply integral_congr_ae
    filter_upwards [hU, hV] with ω h₁ h₂
    change inner ℝ (basisTensor ab) (U ω ⊗ₜ[ℝ] V₀ ω) = _
    rw [h₁, h₂, OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul,
      hW.inner_basis_cylindricalVectorIntegral, hW.inner_basis_cylindricalVectorIntegral]
  filter_upwards [hU, hV, hW.ae_centeredPairLp (F ab.1) (G ab.2)] with ω h₁ h₂ hω
  rw [OrthonormalBasis.repr_apply_apply, inner_sub_right, hMean, h₁, h₂,
    OrthonormalBasis.tensorProduct_apply', TensorProduct.inner_tmul,
    hW.inner_basis_cylindricalVectorIntegral, hW.inner_basis_cylindricalVectorIntegral, hω]

end Interval

private noncomputable def powerBand (I : Inputs S χ Ω) (ϰ : ℝ) (m : ℕ) (ij : ℕ × ℕ)
    (ω : Ω) (t : ℝ) (x : Torus2) : Y₂ :=
  let U (ξ : Ω) := (I.D ϰ ξ m).ansatz.linear ij.1 t x ⊗ₜ[ℝ]
    (I.D ϰ ξ m).ansatz.linear ij.2 t x
  U ω - ∫ ξ, U ξ ∂I.P

private theorem intervalClosed_powerBand (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (ij : ℕ × ℕ) (x : Torus2)
    {A : ℝ} (hA : 0 ≤ A)
    (F : ℕ → ℝ → ιY → Row)
    (hFc : ∀ j i, ContinuousOn (fun t => F j t i) (Icc 0 I.T))
    (hFn : ∀ j t, t ∈ Icc 0 I.T → ∀ i, ‖F j t i‖ ≤ A)
    (hFs : ∀ j t, t ∈ Icc 0 I.T → ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
      t - z.1 ∉ Icc 0 (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) → (F j t i : Lp Y 2 volume) z = 0)
    (X : ℕ → Ω × (Slab I.T) → Y)
    (hMatch : letI : IsProbabilityMeasure I.P := hI.1
      ∀ j (u : Icc 0 I.T), 0 < (u : ℝ) →
        (fun ω => X j (ω, (u, x))) =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (F j u))
    {Q : ℝ → Ω → Y₂}
    (hQ : StronglyMeasurable (Function.uncurry Q))
    (hDef : ∀ (u : Icc 0 I.T) ω,
      Q u ω = X ij.1 (ω, (u, x)) ⊗ₜ[ℝ] X ij.2 (ω, (u, x)) -
        ∫ ξ, X ij.1 (ξ, (u, x)) ⊗ₜ[ℝ] X ij.2 (ξ, (u, x)) ∂I.P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ I.T) :
    let R (j : ℕ) := 16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)
    (∀ᵐ ω ∂I.P, IntervalIntegrable (fun u => Q u ω) volume s t) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        eLpNorm (fun ω => ∫ u in s..t, Q u ω) (ENNReal.ofReal p) I.P ≤
          (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
            ENNReal.ofReal (24 * p *
              (Real.sqrt ((t - s) * min (t - s) (2 * min (R ij.1) (R ij.2))) *
                (Real.sqrt 2 * (A * A)))) := by
  intro R
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  have hT := hI.2.2.1.1
  let hW := hI.2.1
  have hRowSupp (j : ℕ) (u : Icc 0 I.T) (i : ιY) :
      ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)),
        ((u : ℝ) < z.1 ∨ R j < (u : ℝ) - z.1) → (F j u i : Lp Y 2 volume) z = 0 := by
    filter_upwards [hFs j u u.2 i] with z hz h
    apply hz
    rcases h with h | h
    · exact fun hz' => (sub_neg.mpr h).not_ge hz'.1
    · exact fun hz' => h.not_ge hz'.2
  have hCoord (u : Icc 0 I.T) (hu : 0 < (u : ℝ)) (ab : ιY × ιY) :
      (fun ω => (basisTensor).repr (Q u ω) ab) =ᵐ[I.P]
        hW.centeredPairLp (F ij.1 u ab.1) (F ij.2 u ab.2) := by
    simpa only [hDef] using
      powerBand_coordinate hW (F ij.1 u) (F ij.2 u) (hMatch ij.1 u hu) (hMatch ij.2 u hu) ab
  exact powerBand_interval hW hT.le (by dsimp only [R]; positivity)
    (by dsimp only [R]; positivity) hA (fun u => F ij.1 u) (fun u => F ij.2 u)
    (fun i => continuousOn_iff_continuous_domRestrict.1 (hFc ij.1 i))
    (fun i => continuousOn_iff_continuous_domRestrict.1 (hFc ij.2 i))
    (fun u i => hFn ij.1 u u.2 i) (fun u i => hFn ij.2 u u.2 i)
    (hRowSupp ij.1) (hRowSupp ij.2) hQ.measurable hCoord hs hst ht

private theorem powerBand_realization (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (m : ℕ) (ij : ℕ × ℕ) :
    ∃ (X : ℕ → Ω × (Slab I.T) → Y) (Q : ℝ → Torus2 → Ω → Y₂),
      StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) ∧
      (∀ (z : Slab I.T) ω,
        Q z.1 z.2 ω = X ij.1 (ω, z) ⊗ₜ[ℝ] X ij.2 (ω, z) -
          ∫ ξ, X ij.1 (ξ, z) ⊗ₜ[ℝ] X ij.2 (ξ, z) ∂I.P) ∧
      (∀ j, ∀ᵐ ω ∂I.P, ∀ z : Slab I.T, X j (ω, z) = (I.D ϰ ω m).ansatz.linear j z.1 z.2) ∧
      (∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x, Q t x ω = powerBand I ϰ m ij ω t x) := by
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  have hT := hI.2.2.1.1
  choose X hX _ he using fun j =>
    exists_joint_cutoffLinearWord I hχ hT₀ hκ hκ₁ hI m j []
  let U (t : ℝ) (x : Torus2) (ω : Ω) : Y₂ :=
    X ij.1 (ω, (projIcc 0 I.T hT.le t, x)) ⊗ₜ[ℝ]
      X ij.2 (ω, (projIcc 0 I.T hT.le t, x))
  let Q (t : ℝ) (x : Torus2) (ω : Ω) : Y₂ := U t x ω - ∫ ξ, U t x ξ ∂I.P
  have hmap : Measurable (fun z : (ℝ × Torus2) × Ω =>
      (z.2, (projIcc 0 I.T hT.le z.1.1, z.1.2))) :=
    measurable_snd.prodMk
      ((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst))
  have hU : Measurable (fun z : (ℝ × Torus2) × Ω => U z.1.1 z.1.2 z.2) :=
    TensorProduct.continuous_tmul.measurable.comp
      (((hX ij.1).measurable.comp hmap).prodMk ((hX ij.2).measurable.comp hmap))
  have hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) :=
    hU.sub (hU.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst)
  have hx (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 I.T) (x : Torus2) :
      ∀ᵐ ω ∂I.P, X j (ω, (projIcc 0 I.T hT.le t, x)) = (I.D ϰ ω m).ansatz.linear j t x := by
    rw [projIcc_of_mem _ ht]
    exact (he j).mono fun ω h => h (⟨t, ht⟩, x)
  have hu (t : ℝ) (ht : t ∈ Icc 0 I.T) (x : Torus2) :
      (U t x) =ᵐ[I.P] fun ω => (I.D ϰ ω m).ansatz.linear ij.1 t x ⊗ₜ[ℝ]
        (I.D ϰ ω m).ansatz.linear ij.2 t x := by
    filter_upwards [hx ij.1 t ht x, hx ij.2 t ht x] with ω h₁ h₂
    simp only [U, h₁, h₂]
  refine ⟨X, Q, hQ.stronglyMeasurable, ?_, ?_, ?_⟩
  · intro z ω
    simp only [Q, U, projIcc_of_mem _ z.1.2, Subtype.coe_eta]
  · intro j
    exact he j
  filter_upwards [he ij.1, he ij.2] with ω h₁ h₂
  intro t ht x
  let ht' : t ∈ Icc 0 I.T := ⟨ht.1.le, ht.2⟩
  dsimp only [Q, powerBand]
  rw [integral_congr_ae (hu t ht' x)]
  simp only [U, projIcc_of_mem _ ht', h₁ (⟨t, ht'⟩, x), h₂ (⟨t, ht'⟩, x),
    spaceTimeDerivativeWord]

private theorem exists_powerBand_interval (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ D > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ < 1 → I.Admissible C₀ ϰ T₀ →
        ∀ (m : ℕ) (ij : ℕ × ℕ),
          let R (j : ℕ) := 16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)
          let A := I.T ^ (-deltaLossOf ϰ)
          ∃ Q : ℝ → Torus2 → Ω → Y₂,
            StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2) ∧
            (∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x, Q t x ω = powerBand I ϰ m ij ω t x) ∧
            ∀ (x : Torus2) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ I.T →
              (∀ᵐ ω ∂I.P, IntervalIntegrable (fun u => Q u x ω) volume s t) ∧
              ∀ {p : ℝ}, 1 ≤ p →
                eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) I.P ≤
                  (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
                    ENNReal.ofReal (24 * p *
                      (Real.sqrt ((t - s) * min (t - s) (2 * min (R ij.1) (R ij.2))) *
                        (Real.sqrt 2 * (Real.sqrt D * A * (Real.sqrt D * A))))) := by
  filter_upwards [eventually_exists_cutoffLinearWord_rows_bound S hχ] with C₀ hC₀
  obtain ⟨D, hD, hRows⟩ := hC₀
  refine ⟨D, hD, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hκ hκ₁ hI m ij _ A
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  have hT := hI.2.2.1.1
  obtain ⟨X, Q, hQ, hDef, he, hEq⟩ := powerBand_realization I hχ hT₀ hκ hκ₁ hI m ij
  refine ⟨Q, hQ, hEq, ?_⟩
  intro x s t hs hst ht
  choose F hFc hFn hFs hFa using fun j =>
    hRows I hT₀ hκ hκ₁ hI m j [] (by decide) x
  have hRowNorm (j : ℕ) (u : ℝ) (hu : u ∈ Icc 0 I.T) (i : ιY) :
      ‖F j u i‖ ≤ Real.sqrt D * A := by
    have h := hFn j u hu i
    simp only [parabolicOrder, List.map_nil, List.sum_nil, pow_zero, mul_one] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp only [A]; positivity)).1
    rwa [mul_pow, Real.sq_sqrt hD.le]
  have hMatch (j : ℕ) (u : Icc 0 I.T) (hu : 0 < (u : ℝ)) :
      (fun ω => X j (ω, (u, x))) =ᵐ[I.P] hI.2.1.cylindricalVectorIntegral (F j u) := by
    have h := EventuallyEq.trans ((he j).mono fun _ h => h (u, x))
      (by simpa only [spaceTimeDerivativeWord] using hFa j u ⟨hu, u.2.2⟩)
    exact h
  have hQx : Measurable (Function.uncurry (fun u ω => Q u x ω)) :=
    hQ.measurable.comp ((measurable_fst.prodMk (measurable_const (a := x))).prodMk measurable_snd)
  exact intervalClosed_powerBand I hI ij x (by dsimp only [A]; positivity) F
    hFc hRowNorm hFs X hMatch hQx.stronglyMeasurable (fun u ω => hDef (u, x) ω) hs hst ht

private theorem powerBand_eLpNorm_rpow_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {μ : Measure α} {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp hf, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hp).ne', ENNReal.rpow_one]

private theorem powerBand_spatial {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Torus2 → Ω → E}
    (hF : Measurable (Function.uncurry F)) {r p B : ℝ≥0∞}
    (hr₀ : r ≠ 0) (hrp : r ≤ p) (hp : p ≠ ⊤)
    (hB : ∀ x, eLpNorm (F x) p P ≤ B) :
    eLpNorm (fun ω => eLpNorm (fun x => F x ω) r volume) p P ≤
      B * (volume (univ : Set Torus2)) ^ (1 / r.toReal) := by
  let v := volume (univ : Set Torus2)
  have hp₀ : p ≠ 0 := ((bot_lt_iff_ne_bot.2 hr₀).trans_le hrp).ne'
  have hr := ne_top_of_le_ne_top hp hrp
  have hq := ENNReal.toReal_pos hp₀ hp
  let K := v ^ (1 / r.toReal - 1 / p.toReal)
  have hδ : 0 ≤ 1 / r.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hr₀ hr)
      (ENNReal.toReal_mono hp hrp))
  have hRight (ω : Ω) : AEStronglyMeasurable (fun x => F x ω) volume :=
    hF.of_uncurry_right.aestronglyMeasurable
  let H (ω : Ω) := eLpNorm (fun x => F x ω) p volume
  have hMeas (q : ℝ≥0∞) (hq₀ : q ≠ 0) (hqt : q ≠ ⊤) :
      Measurable (fun ω => eLpNorm (fun x => F x ω) q volume) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq₀ hqt (hRight _)]
    exact (((hF.comp measurable_swap).enorm.pow_const _).lintegral_prod_right').pow_const _
  have hHb : eLpNorm H p P ≤ B * v ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hMeas p hp₀ hp).aestronglyMeasurable]
    simp only [enorm_eq_self]
    have hInt : (∫⁻ ω, H ω ^ p.toReal ∂P) ≤ B ^ p.toReal * v := by
      calc
        _ = ∫⁻ ω, ∫⁻ x, ‖F x ω‖ₑ ^ p.toReal ∂volume ∂P :=
          lintegral_congr fun ω => powerBand_eLpNorm_rpow_eq hp₀ hp (hRight ω)
        _ = ∫⁻ x, ∫⁻ ω, ‖F x ω‖ₑ ^ p.toReal ∂P ∂volume :=
          lintegral_lintegral_swap ((hF.comp measurable_swap).enorm.pow_const _).aemeasurable
        _ ≤ ∫⁻ _x : Torus2, B ^ p.toReal ∂volume := lintegral_mono fun x => by
          rw [← powerBand_eLpNorm_rpow_eq hp₀ hp (μ := P)
            (hF.of_uncurry_left (x := x)).aestronglyMeasurable]
          exact ENNReal.rpow_le_rpow (hB x) hq.le
        _ = _ := lintegral_const _
    refine (ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show p.toReal * (1 / p.toReal) = 1 by field_simp, ENNReal.rpow_one]
  calc
    _ ≤ eLpNorm (fun ω => K * H ω) p P := by
      refine eLpNorm_mono_enorm (hMeas r hr₀ hr).aestronglyMeasurable fun ω => ?_
      simpa only [enorm_eq_self, mul_comm K] using
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp (hRight ω))
    _ = K * eLpNorm H p P := eLpNorm_const_mul_ennreal (hMeas p hp₀ hp).aestronglyMeasurable
    _ ≤ K * (B * v ^ (1 / p.toReal)) := mul_le_mul_right hHb _
    _ = _ := by
      rw [mul_comm K, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hδ,
        show 1 / p.toReal + (1 / r.toReal - 1 / p.toReal) = 1 / r.toReal by ring]

private theorem powerBand_timeNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {T κ σ H R : ℝ} {r : ℝ≥0∞}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1 / 2) (hH : 0 ≤ H) (hR : 0 < R)
    (hr : 1 ≤ r) {p : ℝ} (hp : 1 ≤ p) (hrp : r ≤ ENNReal.ofReal p)
    (hgap : p⁻¹ < κ - σ)
    {Q : ℝ → Torus2 → Ω → E}
    (hQ : Measurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hi : ∀ x, ∀ᵐ ω ∂P, IntervalIntegrable (fun u => Q u x ω) volume 0 T)
    (hm : ∀ x s t, 0 ≤ s → s ≤ t → t ≤ T →
      eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (H * Real.sqrt ((t - s) * min (t - s) R))) :
    let U := fun ω => timeRegLrENorm T (-κ) r (fun t x => Q t x ω)
    AEMeasurable U P ∧ eLpNorm U (ENNReal.ofReal p) P ≤
      12 * (ENNReal.ofReal (H * R ^ σ) * (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ - σ - p⁻¹))⁻¹ := by
  intro U
  have h := eLpNorm_timeRegLrENorm_le_of_interval_moments (P := P)
    (γ := 1 - κ) (β := 1 - σ) (C := ENNReal.ofReal (H * R ^ σ) *
      (volume (univ : Set Torus2)) ^ (1 / r.toReal))
    hT hT₁ (sub_pos.2 hκ₁) (sub_lt_self _ hκ) hp
    (by linarith) hr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrp) hQ hi
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      eLpNorm (fun ω => eLpNorm (fun x => ∫ u in s..t, Q u x ω) r volume)
        (ENNReal.ofReal p) P ≤ (ENNReal.ofReal (H * R ^ σ) *
          (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
            ENNReal.ofReal ((t - s) ^ (1 - σ)) := by
    have hf : Measurable (fun z : Torus2 × Ω => ∫ u in s..t, Q u z.1 z.2) := by
      rw [show (fun z : Torus2 × Ω => ∫ u in s..t, Q u z.1 z.2) =
        fun z => ∫ u in Ioc s t, Q u z.1 z.2 by
          funext z
          exact intervalIntegral.integral_of_le hst]
      exact ((hQ.comp
        ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))).stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ioc s t))).measurable
    refine (powerBand_spatial hf (zero_lt_one.trans_le hr).ne' hrp ENNReal.ofReal_ne_top
      (fun x => hm x s t hs hst ht)).trans ?_
    have hLag := sqrt_lag_window_rpow_le (η := 1) (σ := σ)
      (sub_nonneg.2 hst) hR (by norm_num) hσ hσ₁
    simp only [Real.rpow_one] at hLag
    have hLe : H * Real.sqrt ((t - s) * min (t - s) R) ≤
        (H * R ^ σ) * (t - s) ^ (1 - σ) :=
      (mul_le_mul_of_nonneg_left hLag hH).trans_eq (by ring)
    have hHR : 0 ≤ H * R ^ σ := mul_nonneg hH (Real.rpow_nonneg hR.le _)
    rw [mul_right_comm, ← ENNReal.ofReal_mul hHR]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hLe) _
  have hγ : 1 - κ - 1 = -κ := by ring
  have hβ : 1 - σ - (1 - κ) - p⁻¹ = κ - σ - p⁻¹ := by ring
  have hRes := h hInc
  simpa only [hγ, hβ, U] using And.intro hRes.1.aemeasurable hRes.2

private theorem powerBand_radius (i j : ℕ) :
    2 * min (16 * ((((2 : ℝ) ^ i) ^ 2)⁻¹)) (16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)) =
      32 * (2 : ℝ)⁻¹ ^ (2 * max i j) := by
  have hInv (k : ℕ) : (((2 : ℝ) ^ k) ^ 2)⁻¹ = (2 : ℝ)⁻¹ ^ (2 * k) := by
    rw [← inv_pow, ← inv_pow, ← pow_mul, Nat.mul_comm k 2]
  have hPow {a b : ℕ} (h : a ≤ b) :
      (2 : ℝ)⁻¹ ^ (2 * b) ≤ (2 : ℝ)⁻¹ ^ (2 * a) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [hInv, hInv]
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, min_eq_right (mul_le_mul_of_nonneg_left (hPow hij) (by norm_num))]
    ring
  · rw [max_eq_left hji, min_eq_left (mul_le_mul_of_nonneg_left (hPow hji) (by norm_num))]
    ring

private theorem powerBand_weight (k : ℕ) {σ : ℝ} :
    ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (2 * k)) ^ σ) =
      ((((2 : ℝ≥0∞)⁻¹) ^ σ) ^ 2) ^ k := by
  rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [← pow_mul, ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul_natCast]
  congr 1
  push_cast
  ring

private theorem powerBand_norm_raw (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hT₁ : I.T ≤ 1)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hr : 1 ≤ rOf ϰ)
    {m : ℕ} {ij : ℕ × ℕ} {D : ℝ} (hD : 0 < D)
    {Q : ℝ → Torus2 → Ω → Y₂}
    (hQ : StronglyMeasurable (fun z : (ℝ × Torus2) × Ω => Q z.1.1 z.1.2 z.2))
    (hEq : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x, Q t x ω = powerBand I ϰ m ij ω t x)
    (hInterval : ∀ (x : Torus2) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ I.T →
      (∀ᵐ ω ∂I.P, IntervalIntegrable (fun u => Q u x ω) volume s t) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        let A := I.T ^ (-deltaLossOf ϰ)
        let R (j : ℕ) := 16 * ((((2 : ℝ) ^ j) ^ 2)⁻¹)
        eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal p) I.P ≤
          (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
            ENNReal.ofReal (24 * p *
              (Real.sqrt ((t - s) * min (t - s) (2 * min (R ij.1) (R ij.2))) *
                (Real.sqrt 2 * (Real.sqrt D * A * (Real.sqrt D * A))))))
    {p : ℝ} (hp : 2 ≤ p) :
    let κ := kappaOf ϰ
    let σ := κ / 4
    let ζ := ((2 : ℝ≥0∞)⁻¹) ^ σ
    let p₀ := 2 + rOf ϰ + 4 / κ
    let K := 12 * ENNReal.ofReal
        ((Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) * 24 * p₀ * Real.sqrt 2 * D * 32 ^ σ) *
      (volume (univ : Set Torus2)) ^ (1 / (ENNReal.ofReal (rOf ϰ)).toReal) *
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 2))⁻¹
    let U := fun ω => timeNorm I ϰ (-κ) (powerBand I ϰ m ij ω)
    AEMeasurable U I.P ∧ eLpNorm U (ENNReal.ofReal p) I.P ≤
      (K * ENNReal.ofReal (p * I.T ^ (-2 * deltaLossOf ϰ))) * (ζ ^ 2) ^ max ij.1 ij.2 := by
  intro κ σ ζ p₀ K U
  let : IsProbabilityMeasure I.P := hI.1
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  let : CompleteSpace Y₂ := FiniteDimensional.complete ℝ Y₂
  let P := max p p₀
  have hT := hI.2.2.1.1
  have hP₀ : 0 ≤ 4 / κ := by positivity
  have hP : 1 ≤ P := by dsimp only [P]; exact le_trans (by norm_num) (hp.trans (le_max_left _ _))
  have hPr : rOf ϰ ≤ P := le_trans (by dsimp only [p₀]; linarith) (le_max_right _ _)
  have hPq : 4 / κ ≤ P := le_trans (by dsimp only [p₀]; linarith) (le_max_right _ _)
  have hPi : P⁻¹ ≤ κ / 4 := by
    simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 4 / κ) hPq
  have hPp : P ≤ p₀ * p := by
    have hp₀ : 1 ≤ p₀ := by dsimp only [p₀]; linarith
    exact max_le (le_mul_of_one_le_left (by linarith) hp₀)
      (le_mul_of_one_le_right (by linarith) (by linarith))
  let A := I.T ^ (-deltaLossOf ϰ)
  let H (q : ℝ) := (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) * (24 * q * Real.sqrt 2 * D) *
    I.T ^ (-2 * deltaLossOf ϰ)
  let R := 32 * (2 : ℝ)⁻¹ ^ (2 * max ij.1 ij.2)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hA : A * A = I.T ^ (-2 * deltaLossOf ϰ) := by
    dsimp only [A]
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hH {q : ℝ} (hq : 0 ≤ q) : 0 ≤ H q := by dsimp only [H]; positivity
  have hI' (x : Torus2) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ I.T) :
      eLpNorm (fun ω => ∫ u in s..t, Q u x ω) (ENNReal.ofReal P) I.P ≤
        ENNReal.ofReal (H P * Real.sqrt ((t - s) * min (t - s) R)) := by
    refine ((hInterval x hs hst ht).2 hP).trans_eq ?_
    rw [powerBand_radius, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp only [H, A] at hA ⊢
    rw [show Real.sqrt D * I.T ^ (-deltaLossOf ϰ) *
        (Real.sqrt D * I.T ^ (-deltaLossOf ϰ)) =
        Real.sqrt D ^ 2 * (I.T ^ (-deltaLossOf ϰ) * I.T ^ (-deltaLossOf ϰ)) by ring,
      Real.sq_sqrt hD.le, hA]
    ring
  have hσ₁ : σ ≤ 1 / 2 := by dsimp only [σ, κ]; linarith
  obtain ⟨hm, hb⟩ := powerBand_timeNorm hT hT₁ hκ hκ₁ (by positivity) hσ₁
    (hH (zero_le_one.trans hP)) hR (ENNReal.one_le_ofReal.2 hr) hP
    (ENNReal.ofReal_le_ofReal hPr) (by dsimp only [σ]; linarith only [hκ, hPi])
    hQ.measurable (fun x => (hInterval x le_rfl hT.le le_rfl).1) hI'
  have he : (fun ω => timeRegLrENorm I.T (-κ) (ENNReal.ofReal (rOf ϰ))
      (fun t x => Q t x ω)) =ᵐ[I.P] U :=
    hEq.mono fun _ hω => timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hκ)
      (fun t ht => funext fun x => hω t ht x)
  refine ⟨hm.congr he, (eLpNorm_le_eLpNorm_of_exponent_le
    (ENNReal.ofReal_le_ofReal (le_max_left p p₀))).trans ?_⟩
  rw [← eLpNorm_congr_ae he]
  refine hb.trans ?_
  have hGap : κ / 2 ≤ κ - σ - P⁻¹ := by dsimp only [σ]; linarith
  have hDen : (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ - σ - P⁻¹))⁻¹ ≤
      (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 2))⁻¹ :=
    ENNReal.inv_le_inv.2
      (tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) hGap) _)
  have hHP : H P ≤ H (p₀ * p) := by
    dsimp only [H]
    gcongr
  have hCoeff := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hHP (Real.rpow_nonneg hR.le σ))
  refine (mul_le_mul' (mul_le_mul_right (mul_le_mul_left hCoeff _) 12) hDen).trans ?_
  dsimp only [K, H, R, ζ]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity),
    ← mul_assoc (H (p₀ * p)) ((32 : ℝ) ^ σ), ENNReal.ofReal_mul
      (q := ((2 : ℝ)⁻¹ ^ (2 * max ij.1 ij.2)) ^ σ)
      (by positivity), powerBand_weight]
  rw [show (Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) *
      (24 * (p₀ * p) * Real.sqrt 2 * D) * I.T ^ (-2 * deltaLossOf ϰ) * 32 ^ σ =
      ((Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) * 24 * p₀ * Real.sqrt 2 * D * 32 ^ σ) *
        (p * I.T ^ (-2 * deltaLossOf ϰ)) by ring,
    ENNReal.ofReal_mul (by dsimp only [p₀]; positivity)]
  exact le_of_eq (by ac_rfl)

private theorem cutoffLinear_power_plateau (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) {m j l : ℕ}
    (hm : j + 3 ≤ m) (hl : j + 3 ≤ l) :
    (I.D ϰ ω m).ansatz.linear j = (I.D ϰ ω l).ansatz.linear j := by
  funext t x
  simp only [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hm,
    cutoffLinearBlock_eq_unregulated _ _ hχ hρ hl]

private theorem cutoffLinear_power_dead (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) {m j : ℕ} (hj : m + 2 ≤ j) :
    (I.D ϰ ω m).ansatz.linear j = 0 := by
  funext t x
  simp only [cutoffLinear_eq_raw I hχ hρ, cutoffLinearConn, cutoffLinearHiggs,
    cutoffLinearBlock_eq_zero_above_cap _ _ hχ hρ hj, map_zero, add_zero, Pi.zero_apply]

private theorem powerBand_zero (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) {m : ℕ} {ij : ℕ × ℕ}
    (h : m + 2 ≤ max ij.1 ij.2) : powerBand I ϰ m ij ω = 0 := by
  have h' : m + 2 ≤ ij.1 ∨ m + 2 ≤ ij.2 := by omega
  rcases h' with h' | h'
  · funext t x
    simp only [powerBand, cutoffLinear_power_dead I hχ hρ ϰ _ h', Pi.zero_apply,
      TensorProduct.zero_tmul, integral_zero, sub_zero]
  · funext t x
    simp only [powerBand, cutoffLinear_power_dead I hχ hρ ϰ _ h', Pi.zero_apply,
      TensorProduct.tmul_zero, integral_zero, sub_zero]

private theorem powerBand_plateau (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass)
    (hρ : I.ρ ∈ mollifierClass) (ϰ : ℝ) (ω : Ω) {m l : ℕ} {ij : ℕ × ℕ}
    (hm : max ij.1 ij.2 + 3 ≤ m) (hl : max ij.1 ij.2 + 3 ≤ l) :
    powerBand I ϰ m ij ω = powerBand I ϰ l ij ω := by
  funext t x
  simp only [powerBand,
    cutoffLinear_power_plateau I hχ hρ ϰ _ (m := m) (l := l) (j := ij.1) (by omega) (by omega),
    cutoffLinear_power_plateau I hχ hρ ϰ _ (m := m) (l := l) (j := ij.2) (by omega) (by omega)]

private theorem timeNorm_power_zero (I : Inputs S χ Ω) (ϰ a : ℝ) :
    timeNorm I ϰ a (0 : ℝ → Torus2 → Y₂) = 0 := by
  simpa only [timeNorm, zero_smul, enorm_zero, zero_mul] using
    timeRegLrENorm_smul I.T a (ENNReal.ofReal (rOf ϰ)) 0 (0 : ℝ → Torus2 → Y₂)

private theorem timeNorm_power_sub_le (I : Inputs S χ Ω) {ϰ a : ℝ} (hr : 1 ≤ rOf ϰ)
    (f g : ℝ → Torus2 → Y₂) :
    timeNorm I ϰ a (f - g) ≤ timeNorm I ϰ a f + timeNorm I ϰ a g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  refine (timeRegLrENorm_add_le I.T a (ENNReal.one_le_ofReal.2 hr) _ _).trans_eq ?_
  simp only [timeNorm, timeRegLrENorm_smul, enorm_neg, enorm_one, one_mul]

private theorem powerBand_eq_sum (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (ω : Ω) {m k : ℕ} (hmk : m ≤ k) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let J := cappedScales I.T (k + 1)
    ((I.D ϰ ω m).powerTwo - varianceDefect I ϰ m) t x =
      ∑ ij ∈ J ×ˢ J, powerBand I ϰ m ij ω t x := by
  intro J
  let : IsProbabilityMeasure I.P := hI.1
  have hρ := hI.2.2.2.1
  let J₀ := cappedScales I.T (m + 1)
  let A (j : ℕ) (ξ : Ω) := (I.D ϰ ξ m).ansatz.linear j t x
  have hsum (ξ : Ω) : I.L ξ m t x = ∑ j ∈ J, A j ξ := by
    calc
      _ = ∑ j ∈ J₀, A j ξ := by
        unfold Inputs.L cutoffLinearSum linSum
        exact Finset.sum_congr rfl fun j _ => (cutoffLinear_eq_raw I hχ hρ ϰ ξ m j t x).symm
      _ = _ := by
        apply Finset.sum_subset
        · intro j hj
          simp only [J₀, J, cappedScales, Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact ⟨by omega, hj.2⟩
        · intro j hj hj₀
          simp only [J₀, J, cappedScales, Finset.mem_filter, Finset.mem_range] at hj hj₀
          have hcap : m + 2 ≤ j := le_of_not_gt fun h => hj₀ ⟨h, hj.2⟩
          simp only [A, cutoffLinear_power_dead I hχ hρ ϰ ξ hcap, Pi.zero_apply]
  have hMem (j : ℕ) : MemLp (A j) 2 I.P := by
    obtain ⟨F, _, hF⟩ := exists_ae_cutoffLinearWord_rows I hχ hT₀ hκ hκ₁ hI m j [] ht x
    exact (hI.2.1.memLp_cylindricalVectorIntegral F).ae_eq
      (by simpa only [A, spaceTimeDerivativeWord] using hF.symm)
  have hInt (i j : ℕ) : Integrable (fun ξ => A i ξ ⊗ₜ[ℝ] A j ξ) I.P := by
    rw [← memLp_one_iff_integrable]
    exact MemLp.of_bilin (TensorProduct.tmul ℝ) 1 (hMem i) (hMem j)
      TensorProduct.continuous_tmul (.of_forall fun ξ => by simp)
  change (I.D ϰ ω m).powerTwo t x - varianceDefect I ϰ m t x = _
  rw [cutoffPowerTwo_eq_linearSum I hχ hρ,
    varianceDefect_eq_integral_linearSum I hχ hT₀ hκ hκ₁ hI m ⟨ht.1.le, ht.2⟩ x,
    sub_sub_sub_cancel_right]
  simp only [hsum]
  exact centered_tensor_finset_sum_eq_sum J A (fun i _ j _ => hInt i j) ω

private theorem powerBand_tail_tendsto {b : (ℕ × ℕ) → ℝ≥0∞} (hb : ∑' ij, b ij ≠ ⊤) :
    Tendsto (fun mm : ℕ × ℕ => ∑' ij : ℕ × ℕ,
      if max ij.1 ij.2 + 3 ≤ min mm.1 mm.2 then 0 else 2 * b ij) atTop (𝓝 0) := by
  let F (k : ℕ) (ij : ℕ × ℕ) : ℝ≥0∞ :=
    if max ij.1 ij.2 + 3 ≤ k then 0 else 2 * b ij
  have hdom (k : ℕ) : F k ≤ᵐ[Measure.count] fun ij => 2 * b ij :=
    ae_of_all _ fun ij => by dsimp only [F, Pi.le_def]; split_ifs <;> simp
  have hfin : (∫⁻ ij, 2 * b ij ∂(Measure.count : Measure (ℕ × ℕ))) ≠ ⊤ := by
    rw [lintegral_count, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) hb
  have hlim : ∀ᵐ ij ∂(Measure.count : Measure (ℕ × ℕ)), Tendsto
      (fun k => F k ij) atTop (𝓝 0) :=
    ae_of_all _ fun ij => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max ij.1 ij.2 + 3)] with k hk
      exact (ite_eq_left hk).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := F) (f := fun _ => 0) (fun ij => 2 * b ij) (fun _ => measurable_of_countable _)
    hdom hfin hlim
  have hmin : Tendsto (fun mm : ℕ × ℕ => min mm.1 mm.2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k, k)] with mm hm
    exact le_min hm.1 hm.2
  simpa only [F, lintegral_count, tsum_zero, Function.comp_def] using h.comp hmin

private theorem centeredPower_norm_bound (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (hχ : χ ∈ dyadicCutoffClass)
    (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hr : 1 ≤ rOf ϰ)
    (ω : Ω) :
    let Z (m : ℕ) := (I.D ϰ ω m).powerTwo - varianceDefect I ϰ m
    let N := timeNorm (F := Y₂) I ϰ (-kappaOf ϰ)
    let b (ij : ℕ × ℕ) := ⨆ m, N (powerBand I ϰ m ij ω)
    (⨆ m, N (Z m)) ≤ ∑' ij, b ij ∧
    ∀ m l, N (Z m - Z l) ≤ ∑' ij : ℕ × ℕ,
      if max ij.1 ij.2 + 3 ≤ min m l then 0 else 2 * b ij := by
  intro Z N b
  let J (k : ℕ) := cappedScales I.T (k + 1) ×ˢ cappedScales I.T (k + 1)
  let A (m : ℕ) (ij : ℕ × ℕ) := powerBand I ϰ m ij ω
  have hSum {k m : ℕ} (hm : m ≤ k) :
      ∀ t ∈ Ioc 0 I.T, Z m t = (∑ ij ∈ J k, A m ij) t := by
    intro t ht
    funext x
    simp only [Finset.sum_apply]
    exact powerBand_eq_sum I hχ hT₀ hκ hκ₁ hI ω hm ht x
  have hN (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → ℝ → Torus2 → Y₂) :
      N (∑ ij ∈ s, f ij) ≤ ∑ ij ∈ s, N (f ij) :=
    Finset.le_sum_of_subadditive N (timeNorm_power_zero I _ _).le
      (timeRegLrENorm_add_le I.T _ (ENNReal.one_le_ofReal.2 hr)) s f
  have hU (m : ℕ) (ij : ℕ × ℕ) : N (A m ij) ≤ b ij :=
    le_iSup (fun k => N (A k ij)) m
  refine ⟨iSup_le fun m => ?_, ?_⟩
  · have he : N (Z m) = N (∑ ij ∈ J m, A m ij) :=
      timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hκ) (hSum (le_refl m))
    rw [he]
    exact (hN (J m) (A m)).trans ((Finset.sum_le_sum fun ij _ => hU m ij).trans (sum_le_tsum _))
  intro m l
  have hS (t : ℝ) (ht : t ∈ Ioc 0 I.T) :
      (Z m - Z l) t = (∑ ij ∈ J (max m l), (A m ij - A l ij)) t := by
    rw [Pi.sub_apply, hSum (le_max_left m l) t ht, hSum (le_max_right m l) t ht,
      Finset.sum_sub_distrib, Pi.sub_apply]
  have he : N (Z m - Z l) = N (∑ ij ∈ J (max m l), (A m ij - A l ij)) :=
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.2 hκ) hS
  rw [he]
  refine (hN (J (max m l)) _).trans ((Finset.sum_le_sum fun ij _ => ?_).trans (sum_le_tsum _))
  by_cases h : max ij.1 ij.2 + 3 ≤ min m l
  · have heq : A m ij = A l ij :=
      powerBand_plateau I hχ hI.2.2.2.1 ϰ ω (h.trans (min_le_left _ _))
        (h.trans (min_le_right _ _))
    rw [ite_eq_left h, heq, sub_self]
    exact (timeNorm_power_zero I _ _).le
  · rw [ite_eq_right h, two_mul]
    exact (timeNorm_power_sub_le I hr _ _).trans (add_le_add (hU m ij) (hU l ij))

private theorem centeredPower_majorant (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      let Z (ω : _) (m : ℕ) := (I.D ϰ ω m).powerTwo - varianceDefect I ϰ m
      let N := timeNorm I ϰ (-kappaOf ϰ)
      ∃ W, Moment I.P W 2 (C * I.T ^ (-2 * deltaLossOf ϰ)) ∧
        (∀ ω, (⨆ m, N (Z ω m)) ≤ W ω) ∧
        ∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ => N (Z ω mm.1 - Z ω mm.2)) atTop (𝓝 0)) := by
  unfold UniformBound
  filter_upwards [exists_powerBand_interval S hχ] with C₀ h
  obtain ⟨D, hD, hBand⟩ := h
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₁' : ϰ < 1 := hϰ₁.trans (by norm_num)
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ₀ _
  have hκ₁ : κ < 1 := pow_lt_one₀ hϰ₀.le hϰ₁' (by decide)
  have hr := one_le_rOf hϰ₀ hϰ₁'.le
  let σ := κ / 4
  let ζ := ((2 : ℝ≥0∞)⁻¹) ^ σ
  let p₀ := 2 + rOf ϰ + 4 / κ
  let v := (volume (univ : Set Torus2)) ^ (1 / (ENNReal.ofReal (rOf ϰ)).toReal)
  let d := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (κ / 2))⁻¹
  let K := 12 * ENNReal.ofReal
      ((Module.finrank ℝ Y * Module.finrank ℝ Y : ℕ) * 24 * p₀ * Real.sqrt 2 * D * 32 ^ σ) * v * d
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hd : d ≠ ⊤ := ENNReal.inv_ne_top.2
    (tsub_pos_of_lt (ENNReal.rpow_lt_one (by norm_num) (by positivity))).ne'
  have hK : K ≠ ⊤ := by
    dsimp only [K]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hv) hd
  have hζ : ζ < 1 := ENNReal.rpow_lt_one (by norm_num) (by dsimp only [σ]; positivity)
  let B := 5 * K * ((1 - ζ)⁻¹) ^ 2
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hK)
    (tsum_pow_sq_max_le hζ).2
  let C := B.toReal + 1
  have hC : B ≤ ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal hB).ge.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  refine ⟨1 / 128, by norm_num, C, by dsimp only [C]; positivity, ?_⟩
  intro Ω _ I hI Z N
  let : IsProbabilityMeasure I.P := hI.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (by norm_num)
  let U (ij : ℕ × ℕ) (m : ℕ) (ω : Ω) := N (powerBand I ϰ m ij ω)
  let W (ω : Ω) := ∑' ij, ⨆ m, U ij m ω
  have hU (p : ℝ) (hp : 2 ≤ p) (ij : ℕ × ℕ) (m : ℕ) :
      AEMeasurable (U ij m) I.P ∧ eLpNorm (U ij m) (ENNReal.ofReal p) I.P ≤
        (K * ENNReal.ofReal (p * I.T ^ (-2 * deltaLossOf ϰ))) * (ζ ^ 2) ^ max ij.1 ij.2 := by
    obtain ⟨Q, hQ, hEq, hInt⟩ := hBand I (by norm_num) hκ hκ₁ hI m ij
    exact powerBand_norm_raw I hI hT₁ hκ hκ₁ hr hD hQ hEq hInt hp
  have hW (p : ℝ) (hp : 2 ≤ p) :
      AEMeasurable W I.P ∧ eLpNorm W (ENNReal.ofReal p) I.P ≤
        B * ENNReal.ofReal (p * I.T ^ (-2 * deltaLossOf ϰ)) ∧ ∀ᵐ ω ∂I.P, W ω < ⊤ := by
    have hp₁ : 1 ≤ p := by linarith
    let b := K * ENNReal.ofReal (p * I.T ^ (-2 * deltaLossOf ϰ))
    have hPair (ij : ℕ × ℕ) := eLpNorm_iSup_le_of_dyadic_cutoff_plateau
      (ENNReal.one_le_ofReal.2 hp₁) (max ij.1 ij.2) (U ij)
      (fun m => (hU p hp ij m).1)
      (fun m hm => ae_of_all _ fun ω => by
        change N (powerBand I ϰ m ij ω) = 0
        rw [powerBand_zero I hχ hI.2.2.2.1 ϰ ω hm]
        exact timeNorm_power_zero I _ _)
      (fun m hm => ae_of_all _ fun ω => by
        change N (powerBand I ϰ m ij ω) = N (powerBand I ϰ (max ij.1 ij.2 + 3) ij ω)
        rw [powerBand_plateau I hχ hI.2.2.2.1 ϰ ω hm (le_refl (max ij.1 ij.2 + 3))])
      (fun m => (hU p hp ij m).2)
    obtain ⟨he, hW, hf⟩ := eLpNorm_tsum_dyadic_pair_le hp₁
      (B := 5 * b) (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top))
      hζ (fun ij ω => ⨆ m, U ij m ω) (fun ij => (hPair ij).1)
      (fun ij => ((hPair ij).2).trans_eq (by dsimp only [b]; ac_rfl))
    exact ⟨he, hW.trans_eq (by dsimp only [b, B]; ac_rfl), hf⟩
  refine ⟨W, ⟨(hW 2 le_rfl).1, ?_⟩, fun ω => ?_, ?_⟩
  · intro p hp
    refine (hW p hp).2.1.trans (mul_le_mul_left hC _ |>.trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by dsimp only [C]; positivity)]
    push_cast
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    congr 1
    ring
  · exact (centeredPower_norm_bound I hI hχ (by norm_num) hκ hκ₁ hr ω).1
  · filter_upwards [(hW 2 le_rfl).2.2] with ω hω
    have hb := (centeredPower_norm_bound I hI hχ (by norm_num) hκ hκ₁ hr ω).2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (powerBand_tail_tendsto hω.ne) (fun _ => zero_le) (fun mm => hb mm.1 mm.2)

private theorem timeNorm_power_le_mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T κ q : ℝ} (hT₁ : T ≤ 1) (hκ : 0 < κ) (hκ₁ : κ < 1) (hq : 1 ≤ q)
    (hγ : 1 / q ≤ κ) {r : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ⊤)
    {f : ℝ → Torus2 → E}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Icc 0 T)).prod (volume : Measure Torus2))) :
    let M := eLpNorm (fun t => eLpNorm (f t) ⊤ volume)
      (ENNReal.ofReal q) (volume.restrict (Icc 0 T))
    M < ⊤ →
      timeRegLrENorm T (-κ) r f ≤
        2 * (volume (univ : Set Torus2)) ^ (1 / r.toReal) * M := by
  intro M hM
  let v := (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hq' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  have hSect := ae_memLp_time_sections_of_mixed_eLpNorm hf hM
  have hφ (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ∀ᵐ x ∂(volume : Measure Torus2),
        IntervalIntegrable (fun u => f u x) volume s t ∧
        ‖∫ u in s..t, f u x‖ₑ ≤ M * ENNReal.ofReal (t - s) ^ (1 - 1 / q) := by
    let ν := (volume : Measure ℝ).restrict (Ioc s t)
    have hSub : Ioc s t ⊆ Icc 0 T := fun _ hz => ⟨hs.trans hz.1.le, hz.2.trans ht⟩
    have hν : ν ≤ μ := Measure.restrict_mono hSub le_rfl
    have hνMass : ν univ = ENNReal.ofReal (t - s) := by
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioc]
    filter_upwards [hSect] with x hx
    have hm := hx.1.mono_measure hν
    have hi := hm.integrable hq'
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hi, ?_⟩
    rw [intervalIntegral.integral_of_le hst]
    calc
      _ ≤ ∫⁻ u, ‖f u x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun u => f u x) 1 ν :=
        (eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun u => f u x) (ENNReal.ofReal q) ν * ν univ ^ (1 - 1 / q) := by
        simpa only [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal
          (zero_le_one.trans hq)] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq' hm.aestronglyMeasurable
      _ ≤ _ := by
        rw [hνMass]
        exact mul_le_mul_left ((eLpNorm_mono_measure _ hν).trans hx.2) _
  have hMeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod (volume : Measure Torus2)) :=
    hf.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self) le_rfl) le_rfl)
  have hInt : ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun u => f u x) (Ioc 0 T) := by
    by_cases hT : 0 ≤ T
    · exact (hφ 0 T le_rfl hT le_rfl).mono fun _ h =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 h.1
    · exact ae_of_all _ fun _ => by simp [Ioc_eq_empty (fun h : 0 < T => hT h.le)]
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      eLpNorm (fun x => ∫ u in s..t, f u x) r volume ≤
        (M * ENNReal.ofReal (t - s) ^ (1 - 1 / q)) * v := by
    refine (eLpNorm_mono_enorm_ae
      (f := fun x : Torus2 => ∫ u in s..t, f u x)
      (g := fun _ : Torus2 => M * ENNReal.ofReal (t - s) ^ (1 - 1 / q)) (by
      have hSub : Ioc s t ⊆ Icc 0 T := fun _ hz => ⟨hs.trans hz.1.le, hz.2.trans ht⟩
      have hη : AEStronglyMeasurable (Function.uncurry f)
          ((volume.restrict (Ioc s t)).prod (volume : Measure Torus2)) :=
        hf.mono_measure (Measure.prod_mono
          (Measure.restrict_mono hSub le_rfl) le_rfl)
      rw [show (fun x => ∫ u in s..t, f u x) = fun x => ∫ u in Ioc s t, f u x by
        funext x; exact intervalIntegral.integral_of_le hst]
      exact hη.prod_swap.integral_prod_right') ?_).trans_eq ?_
    · exact (hφ s t hs hst ht).mono fun _ h => by simpa only [enorm_eq_self] using h.2
    · rw [eLpNorm_const' _ hr hrt]
      simp only [v, enorm_eq_self]
  have hPow (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
      ENNReal.ofReal (t - s) ^ (1 - 1 / q) ≤ ENNReal.ofReal ((t - s) ^ (1 - κ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hst) (by linarith)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 hst)
        (by linarith) (by linarith) (by linarith))
  have hSup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (fun x => ∫ u in (0 : ℝ)..t, f u x) r volume) ≤
      M * v := by
    refine iSup₂_le fun t ht => (hInc 0 t le_rfl ht.1 ht.2).trans ?_
    have h : ENNReal.ofReal (t - 0) ^ (1 - 1 / q) ≤ 1 :=
      (hPow 0 t le_rfl ht.1 ht.2).trans (ENNReal.ofReal_le_one.2
        (Real.rpow_le_one (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)))
    exact mul_le_mul_left (mul_le_of_le_one_right bot_le h) _
  have hHolder : (⨆ s ∈ Icc (0 : ℝ) T, ⨆ t ∈ Ioc s T,
      eLpNorm ((fun x => ∫ u in (0 : ℝ)..t, f u x) - (fun x => ∫ u in (0 : ℝ)..s, f u x))
        r volume / ENNReal.ofReal ((t - s) ^ (1 - κ))) ≤ M * v := by
    refine iSup₂_le fun s hs => iSup₂_le fun t ht => ?_
    have hEq : ((fun x => ∫ u in (0 : ℝ)..t, f u x) -
        (fun x => ∫ u in (0 : ℝ)..s, f u x)) =ᵐ[volume] fun x => ∫ u in s..t, f u x := by
      filter_upwards [hφ 0 t le_rfl (hs.1.trans ht.1.le) ht.2, hφ 0 s le_rfl hs.1 hs.2]
        with x hxt hxs
      exact intervalIntegral.integral_interval_sub_left hxt.1 hxs.1
    rw [eLpNorm_congr_ae hEq]
    have hne : ENNReal.ofReal ((t - s) ^ (1 - κ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (sub_pos.2 ht.1) _)).ne'
    apply (ENNReal.div_le_iff_le_mul (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).2
    refine (hInc s t hs.1 ht.1.le ht.2).trans ?_
    rw [mul_right_comm M v]
    exact mul_le_mul_left (mul_le_mul_right (hPow s t hs.1 ht.1.le ht.2) M) v
  rw [timeRegLrENorm, ite_eq_left (neg_lt_zero.2 hκ), ite_eq_left ⟨hMeas, hInt⟩, timeHolderLrENorm,
    show 1 + -κ = 1 - κ by ring]
  refine (add_le_add hSup hHolder).trans_eq ?_
  change M * v + M * v = 2 * v * M
  rw [← two_mul]
  ac_rfl

private theorem varianceDefect_power_timeNorm (I : Inputs S χ Ω) {ϰ C : ℝ}
    (hT₁ : I.T ≤ 1) (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hr : 1 ≤ rOf ϰ)
    (h : MixedNormControl I.T (8 / kappaOf ϰ) (varianceDefect I ϰ)
      (C * I.T ^ (-2 * deltaLossOf ϰ)) (C * I.T⁻¹) (kappaOf ϰ / 16)) :
    let N := timeNorm (F := Y₂) I ϰ (-kappaOf ϰ)
    let r := ENNReal.ofReal (rOf ϰ)
    let v := 2 * (volume (univ : Set Torus2)) ^ (1 / r.toReal)
    (⨆ m, N (varianceDefect I ϰ m)) ≤ v * ENNReal.ofReal (C * I.T ^ (-2 * deltaLossOf ϰ)) ∧
      Tendsto (fun mm : ℕ × ℕ => N (varianceDefect I ϰ mm.1 - varianceDefect I ϰ mm.2))
        atTop (𝓝 0) := by
  intro N r v
  let κ := kappaOf ϰ
  let q := 8 / κ
  have hq : 1 ≤ q := (le_div_iff₀ hκ).2 (by linarith)
  have hqκ : 1 / q ≤ κ := by dsimp only [q]; rw [one_div_div]; linarith
  have hr₀ : r ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hr)).ne'
  have hNorm {f : ℝ → Torus2 → Y₂}
      (hf : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Icc 0 I.T)).prod (volume : Measure Torus2))) {B : ℝ}
      (hB : eLpNorm (fun t => eLpNorm (f t) ⊤ volume)
        (ENNReal.ofReal q) (volume.restrict (Icc 0 I.T)) ≤ ENNReal.ofReal B) :
      N f ≤ v * ENNReal.ofReal B :=
    (timeNorm_power_le_mixed hT₁ hκ hκ₁ hq hqκ hr₀ ENNReal.ofReal_ne_top hf
      (hB.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_right hB _)
  refine ⟨iSup_le fun m => hNorm (h.1 m) ((le_iSup _ m).trans h.2.1), ?_⟩
  have hFinite : v ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top _ _))
  let d := (2 : ℝ)⁻¹ ^ (κ / 16)
  have hd : |d| < 1 := by
    rw [abs_of_nonneg (by dsimp only [d]; positivity)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hmin : Tendsto (fun mm : ℕ × ℕ => min mm.1 mm.2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k, k)] with mm hm
    exact le_min hm.1 hm.2
  have hLim : Tendsto (fun mm : ℕ × ℕ => v *
      ENNReal.ofReal (C * I.T⁻¹ * d ^ min mm.1 mm.2)) atTop (𝓝 0) := by
    have hR : Tendsto (fun k : ℕ => C * I.T⁻¹ * d ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hd)
    have hE := (ENNReal.continuous_ofReal.tendsto 0).comp (hR.comp hmin)
    have hE' : Tendsto (fun mm : ℕ × ℕ => ENNReal.ofReal (C * I.T⁻¹ * d ^ min mm.1 mm.2))
        atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero, Function.comp_def] using hE
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE' (Or.inr hFinite)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun _ => zero_le) (fun mm => ?_)
  have hB := hNorm (f := varianceDefect I ϰ mm.1 - varianceDefect I ϰ mm.2)
    ((h.1 mm.1).sub (h.1 mm.2)) (h.2.2 mm.1 mm.2)
  simpa only [d, inv_pow, Real.rpow_pow_comm (by positivity : 0 ≤ (2 : ℝ)⁻¹)] using hB

/-- Internal (#106; L11468–11474). The renormalized quadratic cutoff power is controlled in the
negative temporal norm at chaos degree 2. -/
theorem cutoffPowerTwo_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) :
    UniformBound S χ (fun I ϰ C =>
      Control I.P (fun ω m => (I.D ϰ ω m).powerTwo)
        (timeNorm I ϰ (-kappaOf ϰ)) 2 (rawScale I.T ϰ C 2)) := by
  unfold UniformBound
  filter_upwards [centeredPower_majorant S _hχ, cutoffVarianceDefect_control S _hχ]
    with C₀ hZ hV
  filter_upwards [hZ, hV, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with ϰ hZ hV hϰ hϰ₁
  obtain ⟨Tz, hTz, Cz, hCz, hZ⟩ := hZ
  obtain ⟨Tv, hTv, Cv, hCv, hV⟩ := hV
  have hϰ₀ : 0 < ϰ := hϰ
  have hϰ₁' : ϰ < 1 := hϰ₁.trans (by norm_num)
  let κ := kappaOf ϰ
  have hκ : 0 < κ := pow_pos hϰ₀ _
  have hκ₁ : κ < 1 := pow_lt_one₀ hϰ₀.le hϰ₁' (by decide)
  have hr := one_le_rOf hϰ₀ hϰ₁'.le
  let r := ENNReal.ofReal (rOf ϰ)
  let v := 2 * (volume (univ : Set Torus2)) ^ (1 / r.toReal)
  have hv : v ≠ ⊤ := ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
  let C := Cz + v.toReal * Cv
  have hC : 0 < C := add_pos_of_pos_of_nonneg hCz (mul_nonneg ENNReal.toReal_nonneg hCv.le)
  refine ⟨min Tz Tv, ⟨lt_min hTz.1 hTv.1, (min_le_left _ _).trans hTz.2⟩, C, hC, ?_⟩
  intro Ω _ I hI
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := (hI.2.2.1.2.trans ((min_le_left _ _).trans hTz.2)).trans (by norm_num)
  have hAdm {T₀ : ℝ} (h₀ : min Tz Tv ≤ T₀) : I.Admissible C₀ ϰ T₀ :=
    ⟨hI.1, hI.2.1, ⟨hT, hI.2.2.1.2.trans h₀⟩, hI.2.2.2⟩
  obtain ⟨W, hW, hMaj, hLimZ⟩ := hZ I (hAdm (min_le_left _ _))
  obtain ⟨hDef, hLimV⟩ := varianceDefect_power_timeNorm I hT₁ hκ hκ₁ hr
    (hV I (hAdm (min_le_right _ _)))
  let N := timeNorm (F := Y₂) I ϰ (-κ)
  let Z (ω : Ω) (m : ℕ) := (I.D ϰ ω m).powerTwo - varianceDefect I ϰ m
  let U (ω : Ω) := ⨆ m, N (I.D ϰ ω m).powerTwo
  let A := I.T ^ (-2 * deltaLossOf ϰ)
  let B := v * ENNReal.ofReal (Cv * A)
  have hMeas (m : ℕ) : AEMeasurable (fun ω => N (I.D ϰ ω m).powerTwo) I.P :=
    cutoffPowerTwo_timeNorm_aemeasurable I _hχ hTz.2 hκ hκ₁
      (hAdm (min_le_left _ _)) (by linarith) (neg_lt_zero.2 hκ)
      (ENNReal.one_le_ofReal.2 hr) ENNReal.ofReal_ne_top m
  have hU : AEMeasurable U I.P := AEMeasurable.iSup hMeas
  have hDom (ω : Ω) : U ω ≤ W ω + B := by
    refine iSup_le fun m => ?_
    have hEq : (I.D ϰ ω m).powerTwo = Z ω m + varianceDefect I ϰ m := (sub_add_cancel _ _).symm
    rw [hEq]
    exact (timeRegLrENorm_add_le I.T (-κ) (ENNReal.one_le_ofReal.2 hr) _ _).trans
      (add_le_add ((le_iSup _ m).trans (hMaj ω)) ((le_iSup _ m).trans hDef))
  refine ⟨⟨hU, ?_⟩, hMeas, ?_⟩
  · intro p hp
    have hp₁ : 1 ≤ p := by linarith
    have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    calc
      eLpNorm U (ENNReal.ofReal p) I.P ≤ eLpNorm (fun ω => W ω + B) (ENNReal.ofReal p) I.P :=
        eLpNorm_mono_enorm hU.aestronglyMeasurable
          (fun ω => by simpa only [enorm_eq_self] using hDom ω)
      _ ≤ eLpNorm W (ENNReal.ofReal p) I.P + B := by
        have h := eLpNorm_add_le (μ := I.P) (f := W) (g := fun _ : Ω => B)
          (ENNReal.one_le_ofReal.2 hp₁)
        rw [eLpNorm_const' _ hp₀ ENNReal.ofReal_ne_top, measure_univ,
          ENNReal.one_rpow, mul_one, enorm_eq_self] at h
        exact h
      _ ≤ ENNReal.ofReal (rawScale I.T ϰ C 2 * p ^ ((2 : ℝ) / 2)) := by
        have hA : A ≤ I.T ^ (-lambda1Of ϰ) := by
          apply Real.rpow_le_rpow_of_exponent_ge hT hT₁
          have hh : ϰ ^ (254 : ℕ) ≤ (1 / 2 : ℝ) := by
            refine (pow_le_pow_of_le_one hϰ₀.le hϰ₁'.le (by decide : 1 ≤ (254 : ℕ))).trans ?_
            simpa only [pow_one] using hϰ₁.le
          unfold lambda1Of deltaLossOf
          rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
          nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ϰ)]
        have hB : B = ENNReal.ofReal (v.toReal * (Cv * A)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv]
        have hζ : ENNReal.ofReal (Cz * A * p) + B ≤ ENNReal.ofReal (C * A * p) := by
          rw [hB, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hh : v.toReal * (Cv * A) ≤ v.toReal * (Cv * A) * p :=
            le_mul_of_one_le_right (by positivity) hp₁
          dsimp only [C]
          linarith only [hh, show (Cz + v.toReal * Cv) * A * p =
            Cz * A * p + v.toReal * (Cv * A) * p by ring]
        simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
        have hW' : eLpNorm W (ENNReal.ofReal p) I.P ≤ ENNReal.ofReal (Cz * A * p) := by
          simpa only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
            using hW.2 p hp
        refine (add_le_add hW' le_rfl).trans (hζ.trans ?_)
        apply ENNReal.ofReal_le_ofReal
        unfold rawScale
        rw [Nat.cast_ofNat]
        rw [show -((2 : ℝ) * lambda1Of ϰ / 2) = -lambda1Of ϰ by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le) (by positivity)
  · filter_upwards [hLimZ] with ω hω
    have hSum := hω.add hLimV
    rw [add_zero] at hSum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) (fun mm => ?_)
    have he : (I.D ϰ ω mm.1).powerTwo - (I.D ϰ ω mm.2).powerTwo =
        (Z ω mm.1 - Z ω mm.2) + (varianceDefect I ϰ mm.1 - varianceDefect I ϰ mm.2) := by
      dsimp only [Z]
      abel
    rw [he]
    exact timeRegLrENorm_add_le I.T (-κ) (ENNReal.one_le_ofReal.2 hr) _ _

end YangMillsGlobal.Proofs.CutoffEnhancement

end
