/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.DyadicCutoffClass
public import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffClosedSlab
public import YangMillsGlobal.Stochastic.CylindricalLagBandCutoffConvergence

import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandSlabControl
import YangMillsGlobal.Stochastic.CylindricalLagBandInitialSupport

/-! # Uniform convergence of the physical Higgs cutoffs -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The actual dyadic Higgs cutoffs converge almost surely in the uniform
negative Hölder norm on the closed terminal slab. The stabilized bands
retain the unregulated pathwise kernel and their exact A-024 initial support
(TeX L11551–11571). -/
theorem IsInitialClassFlow.exists_ae_dyadicCutoffHiggsResponse_negHolderUniformLimit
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
      ∀ᵐ ω ∂P,
        (∀ k (p : Q), (p.1 : ℝ) = 0 → U k (p, ω) = 0) ∧
        (∀ j (p : Q), (p.1 : ℝ) < (((2 : ℝ) ^ j) ^ 2)⁻¹ / 16 → Y j (p, ω) = 0) ∧
        (∀ t ∈ I, IsDistribution (u ω t) ∧ negHolderNorm (-κ) (u ω t) ≠ ⊤) ∧
        IsContNegHolderOn (-κ) I (u ω) ∧
        TendstoNegHolderUniformlyOn (-κ) I
          (fun k t => if ht : t ∈ I then torusContinuousTestDual
            ⟨fun x => U k ((⟨t, ht⟩, x), ω),
              (hUc k ω).comp (continuous_const.prodMk continuous_id)⟩ else 0) (u ω) atTop := by
  classical
  intro I Q
  obtain ⟨hχsmooth, hχunit, hSupp, hPart⟩ := hχ
  obtain ⟨C₀, hC₀⟩ := (eventually_exists_higgsLagBand_slab_negHolder_majorant
    (𝓕 := 𝓕) (P := P) (w := w) S).exists
  obtain ⟨C, hC, hMajorant⟩ := hC₀ hχsmooth hχunit hSupp hκ hκ₁
  obtain ⟨_, hMajorant⟩ := hMajorant hI hT₀ hT hK
  let M := gronwallPertLoss S C₀ T B 2
  let r₀ := (2 : ℝ) ^ (-κ / 4)
  have hr₀ : 0 ≤ r₀ := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r₀ < 1 := by
    dsimp only [r₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hκ])
  have hN (j : ℕ) : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hPow (j : ℕ) : ((2 : ℝ) ^ j) ^ (-κ / 4) = r₀ ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  choose U hUm hUc hUzero hUL using fun k : ℕ =>
    hI.exists_sampleContinuous_closedSlab_cutoffHiggsResponse hT hT₀ le_rfl hK hρ
      hχsmooth hχunit hSupp hPart (ε := (1 / 2 : ℝ) ^ k) (by positivity) hW
  let c (j : ℕ) := ENNReal.ofReal ((C * M.toReal) * r₀ ^ j)
  have hBand (k j : ℕ) : ∃ (Y : Q × Ω → V) (hYc : ∀ ω, Continuous fun p => Y (p, ω)),
      Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ p : Q, (p.1 : ℝ) = 0 → Y (p, ω) = 0) ∧
      (∀ (p : Q), 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => noiseHiggs (w ω s))
          (lagLocalizedCovariantHeatKernel K ρ χ ((1 / 2 : ℝ) ^ k) ((2 : ℝ) ^ j) p.1 p.2) r p.1)
        (𝓝[>] (0 : ℝ)) (𝓝 (Y (p, ω)))) ∧
      ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
        (∀ ω (t : I), negHolderNorm (-κ) (torusContinuousTestDual
          ⟨fun x => Y ((t, x), ω), (hYc ω).comp (continuous_const.prodMk continuous_id)⟩) ≤ D ω) ∧
        (∫⁻ ω, D ω ∂P) ≤ c j := by
    let N := (2 : ℝ) ^ j
    let ε := (1 / 2 : ℝ) ^ k
    have hN₀ : 0 < N := zero_lt_one.trans_le (hN j)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let a := min T (1 / (32 * N ^ 2))
    let clamp (p : Q) : Icc a T × Torus2 :=
      (⟨max (p.1 : ℝ) a, le_max_right _ _, max_le p.1.2.2 (min_le_left _ _)⟩, p.2)
    obtain ⟨Y, _, _, _, hZm, hZc, hZ0, hZL⟩ :=
      hI.exists_sampleContinuous_closedSlab_lagLocalizedHiggs hT hT₀ le_rfl hK hρ
        hχsmooth hχunit hSupp hε hN₀ hW
    let Z (p : Q × Ω) := Y (clamp p.1, p.2)
    have hZzero : ∀ᵐ ω ∂P, ∀ p : Q, (p.1 : ℝ) = 0 → Z (p, ω) = 0 :=
      hZ0.mono fun _ hω p hp => hω p (hp.trans_le (le_min hT₀.le (by positivity)))
    obtain ⟨D, hD, hDom, hInt⟩ := hMajorant hρ hε (hN j) hW (U := Z) hZm hZc hZzero hZL
    exact ⟨Z, hZc, hZm, hZzero, hZL, D, hD, hDom,
      hInt.trans_eq (by dsimp only [c, M, N]; rw [hPow])⟩
  choose Y hYc hYm hY0 hYL D hDm hDom hInt using hBand
  have hU0 (k : ℕ) : ∀ᵐ ω ∂P, ∀ p : Q, (p.1 : ℝ) = 0 → U k (p, ω) = 0 :=
    (hUzero k).mono fun _ hω p hp => hω p (hp.trans_le (le_min hT₀.le (sq_nonneg _)))
  have hRecon := hW.noiseHiggs.ae_sampleContinuous_slab_dyadicCutoff_and_bands_of_fundamentalSol
    hT (a := 0) le_rfl (b := T) le_rfl (show IsFundamentalSolOn _ T K from hK)
    hρ hχsmooth hSupp hPart hUc hYc
    (fun k p hp => (hU0 k).mono fun _ hz => hz p hp)
    (fun k j p hp => (hY0 k j).mono fun _ hz => hz p hp) hUL hYL
  have hc : ∑' j, c j ≠ ⊤ := by
    dsimp only [c]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg) (pow_nonneg hr₀ j))
      ((summable_geometric_of_lt_one hr₀ hr₁).mul_left (C * M.toReal))]
    exact ENNReal.ofReal_ne_top
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨u, hu⟩ := exists_cutoffLimit_of_sampleContinuous_dyadicReconstruction
    hκ (hκ₁.le.trans (by norm_num)) hUc hYc hRecon hc hDm hDom hInt
  obtain ⟨hSupport, hUnregulated⟩ := ae_support_and_tendsto_unregulated_of_dyadicVersions
    K hρ hSupp hYc (fun k j p hp => (hY0 k j).mono fun _ hz => hz p hp) hYL
  refine ⟨U, fun j => Y (j + 3) j, u, hUc, hUm, fun j => ⟨hYm (j + 3) j, hYc (j + 3) j⟩,
    hUL, hUnregulated, ?_⟩
  filter_upwards [hu, hSupport, ae_all_iff.2 hU0] with ω hω hs hz
  exact ⟨hz, hs, hω⟩

end YangMillsGlobal

end
