/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandClosedSlab
import YangMillsGlobal.Stochastic.CylindricalDyadicReconstruction
import YangMillsGlobal.Stochastic.CylindricalLagBandClosedSlab
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison

/-! # Closed-slab continuity of the full regulated Higgs response -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

/-- Finite dyadic reconstruction gives the full actual regulated Higgs response
on the closed slab. Its sample-continuous version vanishes on the initial strip. -/
theorem IsInitialClassFlow.exists_sampleContinuous_closedSlab_cutoffHiggsResponse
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
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (hPart : ∀ u ∈ Ioc (0 : ℝ) 1,
      (∑' j : ℕ, χ (((2 : ℝ) ^ j) ^ 2 * u)) = 1)
    {ε : ℝ} (hε : 0 < ε) (hW : IsCylindricalWiener 𝓕 P w) :
    ∃ U : (Icc (0 : ℝ) b × Torus2) × Ω → V, Measurable U ∧
      (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2,
        (p.1 : ℝ) ≤ min b (ε ^ 2) → U (p, ω) = 0) ∧
      ∀ p : Icc (0 : ℝ) b × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral
          (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (fun s y => rhoEps ρ ε ((p.1 : ℝ) - s) • K s y p.1 p.2) r p.1)
          (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
  let a : ℝ := min b (ε ^ 2)
  have ha : 0 < a := lt_min hb (sq_pos_of_pos hε)
  have hab : a ≤ b := min_le_left _ _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (4 / ε) (by norm_num : (1 : ℝ) < 2)
  have hmul : 4 < (2 : ℝ) ^ J * ε := (div_lt_iff₀ hε).1 hJ
  have hsq : 16 < (((2 : ℝ) ^ J) ^ 2) * ε ^ 2 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ J * ε - 4)]
  have hScale : 16 * (((2 : ℝ) ^ J) ^ 2)⁻¹ ≤ ε ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < ((2 : ℝ) ^ J) ^ 2)).2
    nlinarith
  have hBand (i : Fin J) : ∃ U : (Icc (0 : ℝ) b × Torus2) × Ω → V,
      Measurable U ∧ (∀ ω, Continuous fun p => U (p, ω)) ∧
      (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2, (p.1 : ℝ) ≤ a → U (p, ω) = 0) ∧
      ∀ p : Icc (0 : ℝ) b × Torus2, ∀ hp : 0 < (p.1 : ℝ), ∀ᵐ ω ∂P,
        Tendsto (fun r => noisePathIntegral
          (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val) p.1 p.2)
          r p.1) (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω))) := by
    let N := (2 : ℝ) ^ i.val
    have hN : 0 < N := by dsimp only [N]; positivity
    obtain ⟨U₀, hU₀, hCont₀, hLim₀⟩ :=
      hI.exists_sampleContinuous_slab_lagLocalizedHiggs hT ha hab hbT hK hρ
        hχsmooth hχ hSupp hε hN hW
    have hKzero {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hta : t ≤ a)
        (x y : Torus2) :
        lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y = 0 := by
      have hlag : t - s ∈ Icc (0 : ℝ) (ε ^ 2) := by
        refine ⟨sub_nonneg.mpr hst, ?_⟩
        have : t - s ≤ t := sub_le_self _ hs
        exact this.trans (hta.trans (min_le_right _ _))
      simp only [lagLocalizedCovariantHeatKernel,
        rhoEps_eq_zero_of_mem_Icc_lag hρ hε hlag, zero_mul, zero_smul]
    let clamp (p : Icc (0 : ℝ) b × Torus2) : Icc a b × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 hab⟩, p.2)
    let U (p : (Icc (0 : ℝ) b × Torus2) × Ω) := U₀ (clamp p.1, p.2)
    have hclamp := sampleContinuous_closedSlab_clamp_of_zero_initial ha hab
      (K := fun t x => lagLocalizedCovariantHeatKernel K ρ χ ε N t x)
      hKzero hU₀ hCont₀ hLim₀
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · exact hclamp.1
    · exact hclamp.2.1
    · exact hclamp.2.2.1
    · intro p hp
      simpa only [U, clamp, N] using hclamp.2.2.2 p hp
  choose Uband hVmeas hVcont hVzero hVlim using hBand
  let U : (Icc (0 : ℝ) b × Torus2) × Ω → V := fun pω =>
    ∑ i : Fin J, Uband i pω
  have hUMeas : Measurable U := by
    dsimp only [U]
    exact Finset.measurable_sum Finset.univ (fun i _ => hVmeas i)
  have hUcont : ∀ ω, Continuous fun p => U (p, ω) := by
    intro ω
    dsimp only [U]
    exact continuous_finsetSum Finset.univ (fun i _ => hVcont i ω)
  have hUzero : ∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) b × Torus2,
      (p.1 : ℝ) ≤ a → U (p, ω) = 0 := by
    filter_upwards [ae_all_iff.2 hVzero] with ω hω p hp
    change (∑ i : Fin J, Uband i (p, ω)) = 0
    apply Finset.sum_eq_zero
    intro i hi
    exact hω i p hp
  refine ⟨U, hUMeas, hUcont, hUzero, ?_⟩
  intro p hp
  have hAll : ∀ᵐ ω ∂P, ∀ i : Fin J,
      Tendsto (fun r => noisePathIntegral
        (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (Uband i (p, ω))) :=
    ae_all_iff.2 (fun i => hVlim i p hp)
  filter_upwards [hAll] with ω hω
  have hSum := tendsto_finsetSum Finset.univ (fun i hi => hω i)
  have hEq (r : ℝ) (hr : 0 < r) (hrt : r < (p.1 : ℝ)) :
      noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (fun s y => rhoEps ρ ε ((p.1 : ℝ) - s) • K s y p.1 p.2) r p.1 =
      ∑ i : Fin J, noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
        (lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val) p.1 p.2) r p.1 := by
    let t : ℝ := p.1
    let x : Torus2 := p.2
    have ht : t ≤ T := (p.1).2.2.trans hbT
    have hLag (s : ℝ) (hs : s ∈ Icc r t) : t - s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr hs.2, ?_⟩
      have hle : t - s ≤ t := sub_le_self _ (le_trans (le_of_lt hr) hs.1)
      exact hle.trans (ht.trans hT)
    have hEqK (s : ℝ) (hs : s ∈ Icc r t) (y : Torus2) :
        (∑ i : Fin J, lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val)
          t x s y) = rhoEps ρ ε (t - s) • K s y t x := by
      simpa only [← Fin.sum_univ_eq_sum_range] using
        (sum_range_lagLocalizedCovariantHeatKernel K hρ hSupp hPart hε hScale (hLag s hs) x y)
    let r' : ℝ≥0 := ⟨r, hr.le⟩
    let t' : ℝ≥0 := ⟨t, (lt_trans hr hrt).le⟩
    have hpath := hW.noiseHiggs.noisePathIntegral_sum_clm_comp ω
      (fun _ : Fin J => ContinuousLinearMap.id ℝ V)
      (fun i s y => lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val) t x s y)
      isOpen_Ioi (r := r') (t := t') (by exact_mod_cast (le_of_lt hrt))
      (by intro s hs; exact lt_of_lt_of_le hr hs.1)
      (fun i => contDiffOn_lagLocalizedBand
        (show IsFundamentalSolOn _ T K from hK)
        hρ hχsmooth hSupp ε (by positivity) ht x)
    calc
      _ = noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω s))
          (fun s y => ∑ i : Fin J,
            lagLocalizedCovariantHeatKernel K ρ χ ε ((2 : ℝ) ^ i.val) t x s y) r t := by
        apply noisePathIntegral_congr_of_eqOn_Icc _ (le_of_lt hrt)
        intro s hs
        funext y
        exact (hEqK s hs y).symm
      _ = _ := by
        convert hpath using 1 <;> simp [t, x, r', t',
          ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] <;> rfl
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < (p.1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)
  refine hSum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hnear] with r hr hrt
  exact (hEq r hr hrt).symm

end YangMillsGlobal
