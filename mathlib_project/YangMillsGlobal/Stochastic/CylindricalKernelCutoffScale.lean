module

public import YangMillsGlobal.Stochastic.CylindricalKernelCovariantRowBounds
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mean-square continuity in the positive cutoff scale -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {W : Ω → ℝ → TestDual Y} [IsProbabilityMeasure μ]

/-- Same-noise mean-square variation with the cutoff scale on a compact positive-gap slab. -/
theorem IsCylindricalWiener.exists_integral_sq_norm_regularizedNoise_scale_le
    (hW : IsCylindricalWiener 𝓕 μ W)
    {L : ℝ → (Torus2 → Y) → Torus2 → Y} {T r₀ δ ε₀ ε₁ : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y} (hK : IsFundamentalSolOn L T K)
    {ρ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hr₀ : 0 < r₀) (hrT : r₀ ≤ T) (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ C : ℝ≥0, ∀ ε ∈ Icc ε₀ ε₁, ∀ ε' ∈ Icc ε₀ ε₁, ∀ b ∈ Icc r₀ T,
      ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Icc 0 (2 * Real.pi)) →
      ∀ r t : ℝ≥0, r₀ ≤ (r : ℝ) → r ≤ t → (t : ℝ) + δ ≤ b →
        ∫ ω, ‖noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε b (torusProj x)) r t -
            noisePathIntegral (W ω)
              (regularizedCovariantHeatKernel K ρ ε' b (torusProj x)) r t‖ ^ 2 ∂μ ≤
          (C : ℝ) * |ε - ε'| ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_regularizedCovariantHeatKernel_scale_lipschitz
    (ε₁ := ε₁) hK hρ hr₀ hrT hδ hε₀
  let V := ((volume : Measure Torus2) univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hT := hr₀.trans_le hrT
  refine ⟨C₀ ^ 2 * (Module.finrank ℝ Y : ℝ≥0) * (T * V).toNNReal, ?_⟩
  intro ε hε ε' hε' b hb x hx r t hr hrt hgap
  let J := regularizedCovariantHeatKernel K ρ ε b (torusProj x)
  let J' := regularizedCovariantHeatKernel K ρ ε' b (torusProj x)
  have hlt : (t : ℝ) < b := by linarith only [hgap, hδ]
  have hI : Icc (r : ℝ) (t : ℝ) ⊆ Ioo (0 : ℝ) b :=
    fun s hs => ⟨hr₀.trans_le (hr.trans hs.1), hs.2.trans_lt hlt⟩
  obtain ⟨F, hF, hFeq⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := J) isOpen_Ioo hrt hI
    (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε hb.2 x)
  obtain ⟨G, hG, hGeq⟩ := hW.exists_ae_noisePathIntegral_eq_cylindricalVectorIntegral
    (K := J') isOpen_Ioo hrt hI
    (contDiffOn_regularizedCovariantHeatKernel_source hK hρ ε' hb.2 x)
  calc
    _ = ∫ ω, ‖hW.cylindricalVectorIntegral F ω - hW.cylindricalVectorIntegral G ω‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hFeq, hGeq] with ω h1 h2
      change ‖noisePathIntegral (W ω) J r t - noisePathIntegral (W ω) J' r t‖ ^ 2 = _
      rw [h1, h2]
    _ = ∑ j, ‖F j - G j‖ ^ 2 := hW.integral_sq_norm_sub_cylindricalVectorIntegral F G
    _ ≤ _ := ?_
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ)
  have hDm : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hvol : volume D =
      ENNReal.ofReal ((t : ℝ) - (r : ℝ)) * (volume : Measure Torus2) univ := by
    have hset : D = Ioc (r : ℝ) (t : ℝ) ×ˢ (univ : Set Torus2) := by ext; simp [D]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  have hDfin : volume D ≠ ∞ := by
    rw [hvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hDle : (volume D).toReal ≤ T * V := by
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (show (r : ℝ) ≤ t from hrt))]
    exact mul_le_mul_of_nonneg_right (by linarith [r.2, hlt, hb.2]) hV
  let M : ℝ := (C₀ : ℝ) * |ε - ε'|
  have hCj (j : Fin (Module.finrank ℝ Y)) : ‖F j - G j‖ ^ 2 ≤ M ^ 2 * (T * V) := by
    let ν : Measure (ℝ × Torus2) := volume
    let H : Lp Y 2 ν := (F j : Lp Y 2 ν) - (G j : Lp Y 2 ν)
    have hnorm : ‖F j - G j‖ ^ 2 = ∫ z, ‖H z‖ ^ 2 ∂ν := by
      change ‖H‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    have hH : Integrable (fun z => ‖H z‖ ^ 2) ν :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).1 (Lp.memLp H)
    have hconst : Integrable (D.indicator (fun _ => M ^ 2)) ν :=
      (integrable_indicator_iff hDm).2 (integrableOn_const (C := M ^ 2) hDfin (by finiteness))
    have hle : ∀ᵐ z ∂ν, ‖H z‖ ^ 2 ≤ D.indicator (fun _ => M ^ 2) z := by
      filter_upwards [Lp.coeFn_sub (F j : Lp Y 2 ν) (G j : Lp Y 2 ν), hF j, hG j]
        with z hz hFz hGz
      change H z = (F j : Lp Y 2 ν) z - (G j : Lp Y 2 ν) z at hz
      rw [hz, hFz, hGz]
      by_cases hzD : z ∈ D
      · have hs : z.1 ∈ Ioc (r : ℝ) (t : ℝ) := hzD
        have hzD' : z ∈ Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ) := hzD
        rw [indicator_of_mem hzD]
        simp only [cylindricalKernelRowOn, indicator_of_mem hzD', cylindricalKernelRow_eq_adjoint,
          ← sub_apply, ← map_sub]
        have hrow := hC₀ ε hε ε' hε' b hb z.1
          ⟨hr.trans hs.1.le, hs.2.trans (hlt.le.trans hb.2)⟩ (by linarith [hs.2]) x hx z.2
        have hnorm : ‖(J z.1 z.2 - J' z.1 z.2).adjoint (stdOrthonormalBasis ℝ Y j)‖ ≤ M := by
          calc
            _ ≤ ‖(J z.1 z.2 - J' z.1 z.2).adjoint‖ * ‖stdOrthonormalBasis ℝ Y j‖ :=
              (J z.1 z.2 - J' z.1 z.2).adjoint.le_opNorm _
            _ = ‖J z.1 z.2 - J' z.1 z.2‖ := by
              rw [ContinuousLinearMap.adjoint.norm_map, (stdOrthonormalBasis ℝ Y).norm_eq_one j,
                mul_one]
            _ ≤ M := hrow
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      · have hzD' : z ∉ Prod.fst ⁻¹' Ioc (r : ℝ) (t : ℝ) := hzD
        simp [cylindricalKernelRowOn, indicator_of_notMem hzD, indicator_of_notMem hzD']
    calc
      _ = ∫ z, ‖H z‖ ^ 2 ∂ν := hnorm
      _ ≤ ∫ z, D.indicator (fun _ => M ^ 2) z ∂ν := integral_mono_ae hH hconst hle
      _ = (volume D).toReal * M ^ 2 := by
        rw [integral_indicator hDm, setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ M ^ 2 * (T * V) := by
        rw [mul_comm ((volume D).toReal)]
        exact mul_le_mul_of_nonneg_left hDle (sq_nonneg _)
  calc
    _ ≤ ∑ _j : Fin (Module.finrank ℝ Y), M ^ 2 * (T * V) :=
      Finset.sum_le_sum fun j _ => hCj j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg hT.le hV)]
      dsimp [M]
      ring


end YangMillsGlobal

end
