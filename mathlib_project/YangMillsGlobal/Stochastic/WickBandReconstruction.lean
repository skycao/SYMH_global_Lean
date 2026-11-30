/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import YangMillsGlobal.Frozen.Local.TimeRegLrENorm
public import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
public import YangMillsGlobal.Stochastic.WickBandPrimitiveLimit
import YangMillsGlobal.Stochastic.WickBandSum
import YangMillsGlobal.LocalTheory.SolutionNorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Reconstruction of the regularized curvature Wick field from its dyadic bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

namespace YangMillsGlobal

theorem centered_tensor_finset_sum_eq_sum
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {ι : Type*} (I : Finset ι) (A : ι → Ω → Y)
    (hInt : ∀ i ∈ I, ∀ j ∈ I, Integrable (fun ω => A i ω ⊗ₜ[ℝ] A j ω) P)
    (ω : Ω) :
    (∑ i ∈ I, A i ω) ⊗ₜ[ℝ] (∑ j ∈ I, A j ω) -
        (∫ ξ, (∑ i ∈ I, A i ξ) ⊗ₜ[ℝ] (∑ j ∈ I, A j ξ) ∂P) =
      ∑ ij ∈ I ×ˢ I, (A ij.1 ω ⊗ₜ[ℝ] A ij.2 ω -
        ∫ ξ, A ij.1 ξ ⊗ₜ[ℝ] A ij.2 ξ ∂P) := by
  have hExpand (ξ : Ω) :
      (∑ i ∈ I, A i ξ) ⊗ₜ[ℝ] (∑ j ∈ I, A j ξ) =
        ∑ ij ∈ I ×ˢ I, A ij.1 ξ ⊗ₜ[ℝ] A ij.2 ξ := by
    rw [TensorProduct.sum_tmul, Finset.sum_product]
    simp only [TensorProduct.tmul_sum]
  have hPairs (ij : ι × ι) (hij : ij ∈ I ×ˢ I) :
      Integrable (fun ξ => A ij.1 ξ ⊗ₜ[ℝ] A ij.2 ξ) P := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 hij
    exact hInt ij.1 hi ij.2 hj
  simp_rw [hExpand]
  rw [integral_finsetSum _ hPairs, Finset.sum_sub_distrib]

theorem ae_centered_tensor_congr
    {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {A B A' B' : Ω → Y} (hA : A =ᵐ[P] A') (hB : B =ᵐ[P] B') :
    (fun ω => A ω ⊗ₜ[ℝ] B ω - ∫ ξ, A ξ ⊗ₜ[ℝ] B ξ ∂P) =ᵐ[P]
      fun ω => A' ω ⊗ₜ[ℝ] B' ω - ∫ ξ, A' ξ ⊗ₜ[ℝ] B' ξ ∂P := by
  have hTensor : (fun ω => A ω ⊗ₜ[ℝ] B ω) =ᵐ[P] fun ω => A' ω ⊗ₜ[ℝ] B' ω :=
    (hA.and hB).mono fun _ h => congrArg₂ (fun u v => u ⊗ₜ[ℝ] v) h.1 h.2
  exact hTensor.mono fun _ h => congrArg₂ (· - ·) h (integral_congr_ae hTensor)

variable {Ω Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {w : Ω → ℝ → TestDual Y}

/-- The finite sum of the centered band pairs is the centered tensor square
of the full regularized linear field on the same Wiener space (L11475–11477). -/
theorem IsCylindricalWiener.ae_centered_tensor_dyadic_reconstruction
    (hW : IsCylindricalWiener 𝓕 P w)
    {D : ℝ → (Torus2 → Y) → Torus2 → Y} {T : ℝ} (hT : T ≤ 1)
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn D T K)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2)
    (X : (ℕ × ℕ) → Fin 2 → Ω → Y) (Q : (ℕ × ℕ) → Ω → Y ⊗[ℝ] Y)
    (hInt : ∀ ij, Integrable (fun ω => X ij 0 ω ⊗ₜ[ℝ] X ij 1 ω) P)
    (hCenter : ∀ ij ω, Q ij ω =
      (X ij 0 ω ⊗ₜ[ℝ] X ij 1 ω) - ∫ ξ, X ij 0 ξ ⊗ₜ[ℝ] X ij 1 ξ ∂P)
    (hLink : ∀ (ij : ℕ × ℕ) (i : Fin 2), ∀ᵐ ω ∂P,
      Tendsto (fun r => noisePathIntegral (w ω)
        (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k)
          ((2 : ℝ) ^ ((![ij.1, ij.2] : Fin 2 → ℕ) i)) t x) r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (X ij i ω))) :
    let I := Finset.range (k + 2)
    let U (ω : Ω) := ∑ j ∈ I, X (j, j) 0 ω
    Integrable (fun ω => U ω ⊗ₜ[ℝ] U ω) P ∧
    (∀ᵐ ω ∂P, Tendsto (fun r => noisePathIntegral (w ω)
      (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (t - s) • K s y t x) r t)
      (𝓝[>] (0 : ℝ)) (𝓝 (U ω))) ∧
    (fun ω => (U ω ⊗ₜ[ℝ] U ω) - ∫ ξ, U ξ ⊗ₜ[ℝ] U ξ ∂P) =ᵐ[P]
      fun ω => ∑ ij ∈ I ×ˢ I, Q ij ω := by
  intro I U
  let A (j : ℕ) := X (j, j) 0
  have hLeft (ij : ℕ × ℕ) : X ij 0 =ᵐ[P] A ij.1 := by
    filter_upwards [hLink ij 0, hLink (ij.1, ij.1) 0] with ω hl hr
    exact tendsto_nhds_unique hl hr
  have hRight (ij : ℕ × ℕ) : X ij 1 =ᵐ[P] A ij.2 := by
    filter_upwards [hLink ij 1, hLink (ij.2, ij.2) 0] with ω hl hr
    exact tendsto_nhds_unique hl hr
  have hPair (ij : ℕ × ℕ) :
      (fun ω => X ij 0 ω ⊗ₜ[ℝ] X ij 1 ω) =ᵐ[P] fun ω => A ij.1 ω ⊗ₜ[ℝ] A ij.2 ω :=
    ((hLeft ij).and (hRight ij)).mono fun _ h => congrArg₂ (fun u v => u ⊗ₜ[ℝ] v) h.1 h.2
  have hA (ij : ℕ × ℕ) : Integrable (fun ω => A ij.1 ω ⊗ₜ[ℝ] A ij.2 ω) P :=
    (hInt ij).congr (hPair ij)
  have hExpand (ω : Ω) : U ω ⊗ₜ[ℝ] U ω = ∑ ij ∈ I ×ˢ I, A ij.1 ω ⊗ₜ[ℝ] A ij.2 ω := by
    change (∑ j ∈ I, A j ω) ⊗ₜ[ℝ] (∑ j ∈ I, A j ω) = _
    rw [TensorProduct.sum_tmul, Finset.sum_product]
    simp only [TensorProduct.tmul_sum]
  refine ⟨(integrable_finsetSum _ (fun ij _ => hA ij)).congr
    (ae_of_all _ (fun ω => (hExpand ω).symm)), ?_, ?_⟩
  · exact hW.ae_tendsto_noisePathIntegral_dyadic_reconstruction hT hK hρ hχ hSupp hPart
      k ht x A (fun j _ => hLink (j, j) 0)
  · have hQ (ij : ℕ × ℕ) : Q ij =ᵐ[P]
        fun ω => (A ij.1 ω ⊗ₜ[ℝ] A ij.2 ω) - ∫ ξ, A ij.1 ξ ⊗ₜ[ℝ] A ij.2 ξ ∂P := by
      have he : Q ij =ᵐ[P] fun ω =>
          (X ij 0 ω ⊗ₜ[ℝ] X ij 1 ω) - ∫ ξ, X ij 0 ξ ⊗ₜ[ℝ] X ij 1 ξ ∂P :=
        ae_of_all _ (hCenter ij)
      exact he.trans (ae_centered_tensor_congr (hLeft ij) (hRight ij))
    filter_upwards [ae_all_iff.2 hQ] with ω hω
    rw [show U = (fun ξ => ∑ j ∈ I, A j ξ) from rfl,
      centered_tensor_finset_sum_eq_sum I A (fun i _ j _ => hA (i, j))]
    exact Finset.sum_congr rfl fun ij _ => (hω ij).symm

section Curvature

variable {n : ℕ} {𝔤 E : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [FiniteDimensional ℝ 𝔤] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [IsProbabilityMeasure P]

/-- The assembled order-zero curvature Wick field has a jointly measurable version
at each dyadic cutoff. Its spatial `Lp` primitives converge almost surely in the
time Hölder norm, and a single finite-moment random variable bounds all the cutoff
norms and the limit (L11475–11487, L11540–11555). -/
theorem IsInitialClassFlow.exists_measurable_dyadic_curvature_wick_primitive_limit
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
    [MeasurableSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    [BorelSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)]
    {w : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 E} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q)
    {γ β p : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hgap : p⁻¹ < β - γ)
    (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) (hp : 1 ≤ p)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ ENNReal.ofReal p) :
    let G := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖))
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass →
      ContDiff ℝ (⊤ : ℕ∞) χ → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
      Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      (∀ u ∈ Ioc (0 : ℝ) 1, (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1) →
      let M := 2 * (C * G ^ 2) * (C * G ^ 2)
      let a := ((2 : ℝ≥0∞)⁻¹) ^ (1 - β)
      let D := 5 * (12 * ((Module.finrank ℝ (OneFormVal 𝔤) ^ 2 : ℕ) *
          ENNReal.ofReal (24 * p * Real.sqrt M * (32 : ℝ) ^ (1 - β)) *
          (volume (univ : Set Torus2)) ^ (1 / r.toReal)) *
        (1 - ((2 : ℝ≥0∞)⁻¹) ^ (β - γ - p⁻¹))⁻¹)
      ∃ (U : ℕ → (Icc (0 : ℝ) T × Torus2) × Ω → OneFormVal 𝔤)
        (Z : ℕ → (Icc (0 : ℝ) T × Torus2) × Ω →
          OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)
        (W : Ω → ℝ≥0∞),
        (∀ k, Measurable (U k) ∧ Measurable (Z k)) ∧
        (∀ k (b : Icc (0 : ℝ) T × Torus2), 0 < (b.1 : ℝ) →
          Integrable (fun ω => U k (b, ω) ⊗ₜ[ℝ] U k (b, ω)) P ∧
          (∀ᵐ ω ∂P, Tendsto (fun u => noisePathIntegral (w ω)
            (fun s y => rhoEps ρ ((1 / 2 : ℝ) ^ k) (b.1 - s) • q s y b.1 b.2) u b.1)
            (𝓝[>] (0 : ℝ)) (𝓝 (U k (b, ω)))) ∧
          (fun ω => U k (b, ω) ⊗ₜ[ℝ] U k (b, ω) -
            ∫ ξ, U k (b, ξ) ⊗ₜ[ℝ] U k (b, ξ) ∂P) =ᵐ[P] fun ω => Z k (b, ω)) ∧
        AEMeasurable W P ∧ eLpNorm W (ENNReal.ofReal p) P ≤ D * ((1 - a)⁻¹) ^ 2 ∧
        ∀ᵐ ω ∂P, W ω < ∞ ∧
          (∀ k, timeRegLrENorm T (γ - 1) r
            (fun t x => Z k ((projIcc 0 T hI.1.1.le t, x), ω)) ≤ W ω) ∧
          let _ : Fact (1 ≤ r) := ⟨hr⟩
          let V₀ := Lp (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤) r (volume : Measure Torus2)
          ∃ (Φ : ℕ → ℝ → V₀) (V : ℝ → V₀),
            (∀ k t, t ∈ Icc (0 : ℝ) T →
              (Φ k t : Torus2 → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤) =ᵐ[volume] fun x =>
                ∫ s in (0 : ℝ)..t, Z k ((projIcc 0 T hI.1.1.le s, x), ω)) ∧
            V 0 = 0 ∧ timeHolderENorm T γ V ≤ W ω ∧
            Tendsto (fun k => timeHolderENorm T γ (Φ k - V)) atTop (𝓝 0) := by
  intro G
  obtain ⟨C, hC, hBand⟩ :=
    hI.exists_dyadic_curvature_tensorBand_summable_timeRegLrENorm hW hκ hT hq
  refine ⟨C, hC, ?_⟩
  intro ρ χ hρ hχsmooth hχ hSupp hPart M a D
  obtain ⟨X, Q, hX, hQ, hInt, hCenter, hLink, hZero, hPlateau, hMoment⟩ :=
    hBand hρ hχsmooth hχ hSupp
  let I (k : ℕ) := Finset.range (k + 2)
  let U (k : ℕ) (b : (Icc (0 : ℝ) T × Torus2) × Ω) := ∑ i ∈ I k, X (i, i) k 0 b
  let Z (k : ℕ) (b : (Icc (0 : ℝ) T × Torus2) × Ω) := ∑ ij ∈ I k ×ˢ I k, Q ij k b
  let F (ij : ℕ × ℕ) (k : ℕ) (ω : Ω) (t : ℝ) (x : Torus2) :=
    Q ij k ((projIcc 0 T hI.1.1.le t, x), ω)
  let W (ω : Ω) := ∑' ij, ⨆ k, timeRegLrENorm T (γ - 1) r (F ij k ω)
  obtain ⟨hWMeas, hWBound, hWFin⟩ := hMoment γ β p r hγ₀ hγ₁ hgap hβ₀ hβ₁ hp hr hrp
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  let _ : CompleteSpace (OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤) := FiniteDimensional.complete ℝ _
  let Q' (ij : ℕ × ℕ) (k : ℕ) (t : ℝ) (x : Torus2) (ω : Ω) := F ij k ω t x
  have hQ' (ij : ℕ × ℕ) (k : ℕ) :
      Measurable (fun z : (ℝ × Torus2) × Ω => Q' ij k z.1.1 z.1.2 z.2) :=
    (hQ ij k).comp
      (((continuous_projIcc.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hLimit := ae_exists_Lp_dyadic_cutoff_limit (P := P) (r := r) hI.1.1.le (sub_neg.mpr hγ₁)
    Q' hQ'
    (fun ij k hk t _ x => hZero ij k hk (projIcc 0 T hI.1.1.le t, x))
    (fun ij k hk t _ x => hPlateau ij k hk (projIcc 0 T hI.1.1.le t, x)) hWFin
  refine ⟨U, Z, W, fun k => ⟨(I k).measurable_sum (fun i _ => hX (i, i) k 0),
    (I k ×ˢ I k).measurable_sum (fun ij _ => hQ ij k)⟩, ?_, hWMeas, hWBound, ?_⟩
  · intro k b hb
    exact hW.ae_centered_tensor_dyadic_reconstruction hT hq hρ hχsmooth hSupp hPart
      k ⟨hb, b.1.2.2⟩ b.2 (fun ij i ω => X ij k i (b, ω)) (fun ij ω => Q ij k (b, ω))
      (fun ij => hInt ij k b) (fun ij ω => hCenter ij k b ω) (fun ij i => hLink ij k i b hb)
  · filter_upwards [hWFin, hLimit] with ω hω hlim
    refine ⟨hω, fun k => ?_, ?_⟩
    · have hField : (fun t x => Z k ((projIcc 0 T hI.1.1.le t, x), ω)) =
          ∑ ij ∈ I k ×ˢ I k, F ij k ω := by
        funext t x
        simp only [F, Z, Finset.sum_apply]
      rw [hField]
      have hNormZero : timeRegLrENorm T (γ - 1) r
          (0 : ℝ → Torus2 → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤) = 0 := by
        simpa only [zero_smul, enorm_zero, zero_mul] using
          timeRegLrENorm_smul T (γ - 1) r 0 (0 : ℝ → Torus2 → OneFormVal 𝔤 ⊗[ℝ] OneFormVal 𝔤)
      refine (Finset.le_sum_of_subadditive (timeRegLrENorm T (γ - 1) r) hNormZero.le
        (timeRegLrENorm_add_le T (γ - 1) hr) (I k ×ˢ I k) (fun ij => F ij k ω)).trans ?_
      exact (Finset.sum_le_sum (fun ij _ => le_iSup
        (fun l => timeRegLrENorm T (γ - 1) r (F ij l ω)) k)).trans (sum_le_tsum _)
    · obtain ⟨Φ, V, hΦ, hV₀, hV, _, hConv⟩ := hlim
      have hγ : 1 + (γ - 1) = γ := by ring
      refine ⟨Φ, V, hΦ, hV₀, ?_, ?_⟩
      · simpa only [hγ] using hV
      · simpa only [hγ] using hConv

end Curvature

end YangMillsGlobal

end
