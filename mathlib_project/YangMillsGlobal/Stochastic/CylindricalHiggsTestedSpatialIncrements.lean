/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHeatTestSpatialIncrement
public import YangMillsGlobal.Stochastic.CylindricalHiggsTestedRows

import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # Spatial increments of the flat-tested Higgs lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An arbitrary spatial test of the actual Higgs lag band has squared row
mass controlled by its squared `L¹` norm and by its squared `L²` norm times the lag width. -/
theorem exists_const_lintegral_enorm_sq_testedHiggsLagBand_le_L1_L2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsInitialClassFlow S κ T A₀ B →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        ∀ {b : ℝ≥0}, (b : ℝ) ≤ T → (b : ℝ) ≤ 2 →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
        Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 → ∀ (ε : ℝ) {N : ℝ}, 0 < N →
        ∀ φ : C(Torus2, V),
          let R := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel K ρ χ ε N b x z.1 z.2).adjoint (φ x))
          (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (C * (∫ x, ‖φ x‖) ^ 2) ∧
            (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤
              ENNReal.ofReal (16 * (N ^ 2)⁻¹ * ∫ x, ‖φ x‖ ^ 2) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨256 * C, by positivity, ?_⟩
  intro S κ T A₀ B hI K hK b hbT hb₂ ρ χ hρ hχ hSupp ε N hN φ R
  let lo := (b : ℝ) - 16 * (N ^ 2)⁻¹
  let hi := (b : ℝ) - (N ^ 2)⁻¹ / 16
  let L₁ := (16 * C * N ^ 2) * (∫ x, ‖φ x‖) ^ 2
  let L₂ := ∫ x, ‖φ x‖ ^ 2
  have hN₂ : 0 < N ^ 2 := sq_pos_of_pos hN
  have hWidth : 0 ≤ hi - lo := by
    dsimp only [hi, lo]
    linarith only [inv_nonneg.2 hN₂.le]
  have hWidth' : hi - lo ≤ 16 * (N ^ 2)⁻¹ := by
    dsimp only [hi, lo]
    linarith only [inv_nonneg.2 hN₂.le]
  have hSlice (s : ℝ) : (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Icc lo hi).indicator (fun _ => ENNReal.ofReal L₁) s ∧
      (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤ (Icc lo hi).indicator (fun _ => ENNReal.ofReal L₂) s := by
    by_cases hBand : s ∈ Ioc (0 : ℝ) (b : ℝ) ∧ χ (N ^ 2 * ((b : ℝ) - s)) ≠ 0
    · obtain ⟨hlo, hhi⟩ := lagBand_bounds_of_ne_zero hSupp hN hBand.2
      have hs : s ∈ Icc lo hi := ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
      have hu : 0 < (b : ℝ) - s := (by positivity : 0 < (N ^ 2)⁻¹ / 16).trans_le hlo
      have hpt (y : Torus2) : ‖R (s, y)‖ ≤ ∫ x, torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖ := by
        rw [show R (s, y) = ∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel K ρ χ ε N b x s y).adjoint (φ x) from
          indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hBand.1) _]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hCont : Continuous (fun x => torusHeatKernel ((b : ℝ) - s) (x - y) * ‖φ x‖) :=
          ((continuous_torusHeatKernel hu).comp (continuous_id.sub continuous_const)).mul
            φ.continuous.norm
        refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
          (hCont.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun x => ?_)
        refine ((lagLocalizedCovariantHeatKernel K ρ χ ε N b x s y).adjoint.le_opNorm _).trans ?_
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_right
          (norm_lagLocalizedHiggs_le_torusHeatKernel hI hK hρ hχ ε N
            hBand.1.1 (sub_pos.mp hu) hbT x y) (norm_nonneg _)
      obtain ⟨h₂, h₁⟩ :=
        lintegral_enorm_sq_le_of_heatConvolution hu φ.continuous.norm (fun x => norm_nonneg _) hpt
      have hd : torusHeatKernel (2 * ((b : ℝ) - s)) 0 ≤ 16 * C * N ^ 2 := by
        refine (hDiag _ hu (by linarith only [hBand.1.1, hb₂])).trans ?_
        have hInv := (inv_le_inv₀ hu (by positivity : 0 < (N ^ 2)⁻¹ / 16)).mpr hlo
        rw [inv_div, div_inv_eq_mul] at hInv
        calc
          C / ((b : ℝ) - s) = C * ((b : ℝ) - s)⁻¹ := div_eq_mul_inv _ _
          _ ≤ C * (16 * N ^ 2) := mul_le_mul_of_nonneg_left hInv hC.le
          _ = 16 * C * N ^ 2 := by ring
      simp only [indicator_of_mem hs]
      exact ⟨h₁.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [L₁]
        rw [mul_comm (16 * C * N ^ 2)]
        exact mul_le_mul_of_nonneg_left hd (sq_nonneg _))), h₂⟩
    · have hRzero (y : Torus2) : R (s, y) = 0 := by
        by_cases hs : s ∈ Ioc (0 : ℝ) (b : ℝ)
        · have hχz : χ (N ^ 2 * ((b : ℝ) - s)) = 0 := by
            by_contra h
            exact hBand ⟨hs, h⟩
          simp only [R, cylindricalTimeWindow,
            indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs),
            lagLocalizedCovariantHeatKernel, hχz, mul_zero, zero_smul,
            map_zero, zero_apply, integral_zero]
        · exact indicator_of_notMem
            (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs) _
      simp only [hRzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero, zero_le,
        and_self]
  have hInt (L : ℝ) (hL : 0 ≤ L)
      (h : ∀ s, (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
        (Icc lo hi).indicator (fun _ => ENNReal.ofReal L) s) :
      (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (16 * (N ^ 2)⁻¹ * L) := by
    refine (lintegral_enorm_sq_le_of_slices R h).trans ?_
    rw [← ENNReal.ofReal_mul hWidth]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWidth' hL)
  refine ⟨(hInt L₁ (by dsimp only [L₁]; positivity) (fun s => (hSlice s).1)).trans_eq ?_,
    hInt L₂ (integral_nonneg fun _ => sq_nonneg _) (fun s => (hSlice s).2)⟩
  congr 1
  dsimp only [L₁]
  field_simp
  ring

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The difference of two tests of the same actual Higgs band has Gaussian
moments controlled by the better of the two row bounds for the difference test. -/
theorem exists_const_eLpNorm_sub_testedHiggsLagBand_le_L1_L2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsInitialClassFlow S κ T A₀ B → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        ∀ {b : ℝ≥0}, 0 < b → (b : ℝ) ≤ T →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ {ε N : ℝ}, 0 < N → IsCylindricalWiener 𝓕 P w →
        ∀ {U : Torus2 × Ω → V}, Measurable U →
          (∀ x, ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral
            (fun r => noiseHiggs (w ω r)) (lagLocalizedCovariantHeatKernel K ρ χ ε N b x) s b)
            (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) →
        ∀ (φ ψ : C(Torus2, V)) (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => (∫ x, inner ℝ (φ x) (U (x, ω))) - ∫ x, inner ℝ (ψ x) (U (x, ω)))
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Real.sqrt (p + 2) *
              Real.sqrt (min (C * (∫ x, ‖(φ - ψ) x‖) ^ 2)
                (16 * (N ^ 2)⁻¹ * ∫ x, ‖(φ - ψ) x‖ ^ 2))) := by
  obtain ⟨C, hC, hRow⟩ := exists_const_lintegral_enorm_sq_testedHiggsLagBand_le_L1_L2
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S κ T A₀ B hI hT K hK b hb hbT ρ χ hρ hχsmooth hχ hSupp ε N hN hW U hU hLim
    φ ψ p hp
  have hTest := hI.exists_test_row_of_lagLocalizedHiggs_version hT hb hbT hK hρ hχsmooth
    hχ hSupp hN hW hU hLim
  obtain ⟨_, hφ, _, _, _⟩ := hTest φ
  obtain ⟨_, hψ, _, _, _⟩ := hTest ψ
  obtain ⟨G, _, _, hG, hGmom⟩ := hTest (φ - ψ)
  have hEq : (fun ω => (∫ x, inner ℝ (φ x) (U (x, ω))) - ∫ x, inner ℝ (ψ x) (U (x, ω)))
      =ᵐ[P] (fun ω => ∫ x, inner ℝ ((φ - ψ) x) (U (x, ω))) := by
    filter_upwards [hφ.prod_left_ae, hψ.prod_left_ae] with ω hφω hψω
    simpa only [ContinuousMap.sub_apply, inner_sub_left, Pi.sub_apply] using
      (integral_sub hφω hψω).symm
  obtain ⟨hL₁, hL₂⟩ := hRow hI hK hbT (hbT.trans (hT.trans (by norm_num)))
    hρ hχ hSupp ε hN (φ - ψ)
  have h₁ := norm_sq_lagBandClosure_le_of_lintegral hG (by positivity) hL₁
  have h₂ := norm_sq_lagBandClosure_le_of_lintegral hG (by positivity) hL₂
  have hNorm := Real.sqrt_le_sqrt (le_min h₁ h₂)
  rw [Real.sqrt_sq (norm_nonneg _)] at hNorm
  rw [eLpNorm_congr_ae hEq]
  exact (hGmom p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)))

/-- Spatial increments of the flat-tested physical Higgs band retain the
pointwise smoothing gain and scale as the displacement divided by `√r`. -/
theorem exists_const_eLpNorm_sub_testedHiggsLagBand_space_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsInitialClassFlow S κ T A₀ B → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        ∀ {b : ℝ≥0}, 0 < b → (b : ℝ) ≤ T →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ {ε N : ℝ}, 0 < N → IsCylindricalWiener 𝓕 P w →
        ∀ {U : Torus2 × Ω → V}, Measurable U →
          (∀ x, ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral
            (fun r => noiseHiggs (w ω r)) (lagLocalizedCovariantHeatKernel K ρ χ ε N b x) s b)
            (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) →
        ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 →
          ∀ (x : Torus2) (δ : Fin 2 → ℝ) (v : V) (p : ℝ), 2 ≤ p →
            let Y (y : Torus2) (ω : Ω) :=
              ∫ z, inner ℝ (torusHeatSmoothingTest hr y v z) (U (z, ω))
            eLpNorm (fun ω => Y (x + torusProj δ) ω - Y x ω) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) *
                (C * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ * ((∑ j, |δ j|) / Real.sqrt r))) := by
  obtain ⟨K₀, hK₀, hDiff⟩ := exists_const_eLpNorm_sub_testedHiggsLagBand_le_L1_L2
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (w := w)
  obtain ⟨C₁, hC₁, hSpatial₁⟩ :=
    exists_integral_norm_torusHeatSmoothingTest_spatialIncrement_le (E := V)
  obtain ⟨C₂, hC₂, hSpatial₂⟩ :=
    exists_integral_norm_sq_torusHeatSmoothingTest_spatialIncrement_le (E := V)
  let A := K₀ * C₁ ^ 2 + 16 * C₂
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨Real.sqrt A, Real.sqrt_pos.2 hA, ?_⟩
  intro S κ T A₀ B hI hT K hK b hb hbT ρ χ hρ hχsmooth hχ hSupp ε N hN hW U hU hLim
    r hr hr₁ x δ v p hp Y
  let φ := torusHeatSmoothingTest hr (x + torusProj δ) v
  let ψ := torusHeatSmoothingTest hr x v
  let d := (∑ j : Fin 2, |δ j|) / Real.sqrt r
  let t := (N * Real.sqrt r)⁻¹
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht₂ : t ^ 2 = (N ^ 2)⁻¹ * r⁻¹ := by
    simp only [t, inv_pow, mul_pow, Real.sq_sqrt hr.le, mul_inv]
  have hL₁ : (∫ z, ‖(φ - ψ) z‖) ≤ C₁ * d * ‖v‖ := by
    have h := hSpatial₁ hr hr₁ x δ v
    rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow] at h
    simpa only [φ, ψ, d, div_eq_mul_inv, mul_assoc, ContinuousMap.sub_apply] using h
  have hL₂ : (∫ z, ‖(φ - ψ) z‖ ^ 2) ≤ C₂ * d ^ 2 * r⁻¹ * ‖v‖ ^ 2 := by
    have h := hSpatial₂ hr hr₁ x δ v
    calc
      _ ≤ C₂ * (∑ j, |δ j|) ^ 2 / r ^ 2 * ‖v‖ ^ 2 := h
      _ = _ := by dsimp only [d]; rw [div_pow, Real.sq_sqrt hr.le]; field_simp
  have hL₁' : K₀ * (∫ z, ‖(φ - ψ) z‖) ^ 2 ≤ A * ‖v‖ ^ 2 * d ^ 2 := calc
    _ ≤ K₀ * (C₁ * d * ‖v‖) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hL₁ 2) hK₀.le
    _ = (K₀ * C₁ ^ 2) * ‖v‖ ^ 2 * d ^ 2 := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  have hL₂' : 16 * (N ^ 2)⁻¹ * (∫ z, ‖(φ - ψ) z‖ ^ 2) ≤ A * t ^ 2 * ‖v‖ ^ 2 * d ^ 2 := calc
    _ ≤ 16 * (N ^ 2)⁻¹ * (C₂ * d ^ 2 * r⁻¹ * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hL₂ (by positivity)
    _ = (16 * C₂) * t ^ 2 * ‖v‖ ^ 2 * d ^ 2 := by rw [ht₂]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have hSquare : min (K₀ * (∫ z, ‖(φ - ψ) z‖) ^ 2)
      (16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ - ψ) z‖ ^ 2) ≤
        (Real.sqrt A * min 1 t * ‖v‖ * d) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le]
    rcases min_choice (1 : ℝ) t with h | h
    · rw [h, one_pow, mul_one]
      exact (min_le_left _ _).trans hL₁'
    · rw [h]
      exact (min_le_right _ _).trans hL₂'
  have hNorm := Real.sqrt_le_sqrt hSquare
  rw [Real.sqrt_sq (by positivity)] at hNorm
  exact (hDiff hI hT hK hb hbT hρ hχsmooth hχ hSupp hN hW hU hLim φ ψ p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)))

end YangMillsGlobal

end
