/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsTestedRows
public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing

import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # Fixed-time moments of the flat-tested Higgs lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

private theorem inv_add_lag_le_testedHiggsScale {N r u : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hu : (N ^ 2)⁻¹ / 16 ≤ u) :
    (r + u)⁻¹ ≤ 16 * N ^ 2 * (min 1 (N * Real.sqrt r)⁻¹) ^ 2 := by
  have hlo : 0 < (N ^ 2)⁻¹ / 16 := by positivity
  have hu₀ : 0 < u := hlo.trans_le hu
  have hsum : 0 < r + u := add_pos hr hu₀
  rcases min_choice (1 : ℝ) (N * Real.sqrt r)⁻¹ with h | h
  · rw [h, one_pow, mul_one]
    calc
      _ ≤ ((N ^ 2)⁻¹ / 16)⁻¹ := (inv_le_inv₀ hsum hlo).mpr (by linarith)
      _ = _ := by rw [div_eq_mul_inv, mul_inv, inv_inv, inv_inv, mul_comm]
  · rw [h, inv_pow, mul_pow, Real.sq_sqrt hr.le]
    calc
      _ ≤ r⁻¹ := (inv_le_inv₀ hsum hr).mpr (le_add_of_nonneg_right hu₀.le)
      _ ≤ 16 * r⁻¹ := by
        exact le_mul_of_one_le_left (inv_nonneg.mpr hr.le) (by norm_num)
      _ = _ := by
        rw [mul_inv]
        field_simp [hN.ne', hr.ne']

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The fixed-time flat heat test of the regulated Higgs kernel has squared
row mass bounded by the square of the smoothing gain in TeX L11564–11571. -/
theorem exists_const_lintegral_enorm_sq_testedHiggsLagBand_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsInitialClassFlow S κ T A₀ B → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        ∀ {b : ℝ≥0}, (b : ℝ) ≤ T →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) →
          Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {N r : ℝ}, 0 < N → ∀ (hr : 0 < r), r ≤ 1 →
        ∀ (x₀ : Torus2) (v : V),
          let φ := torusHeatSmoothingTest hr x₀ v
          let R := cylindricalTimeWindow b (fun z => ∫ x : Torus2,
            (lagLocalizedCovariantHeatKernel K ρ χ ε N b x z.1 z.2).adjoint (φ x))
          (∫⁻ z, ‖R z‖ₑ ^ (2 : ℕ)) ≤
            ENNReal.ofReal (C * (min 1 (N * Real.sqrt r)⁻¹) ^ 2 * ‖v‖ ^ 2) := by
  obtain ⟨C, hC, hDiag⟩ := exists_torusHeatKernel_two_mul_zero_le_div_of_le_two
  refine ⟨256 * C, by positivity, ?_⟩
  intro S κ T A₀ B hI hT K hK b hbT ρ χ hρ hχ hSupp ε N r hN hr hr₁ x₀ v φ R
  let m := min 1 (N * Real.sqrt r)⁻¹
  let δ := (N ^ 2)⁻¹ / 16
  let D := 16 * (N ^ 2)⁻¹
  let A := 16 * C * N ^ 2 * m ^ 2 * ‖v‖ ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hφ (x : Torus2) : ‖φ x‖ = torusHeatKernel r (x₀ - x) * ‖v‖ := by
    rw [show φ x = torusHeatKernel r (x₀ - x) • v from rfl,
      norm_smul, Real.norm_of_nonneg (torusHeatKernel_pos hr _).le]
  have hSlice (s : ℝ) : (∫⁻ y, ‖R (s, y)‖ₑ ^ (2 : ℕ)) ≤
      (Icc ((b : ℝ) - D) ((b : ℝ) - δ)).indicator (fun _ => ENNReal.ofReal A) s := by
    by_cases hBand : s ∈ Ioc (0 : ℝ) (b : ℝ) ∧ χ (N ^ 2 * ((b : ℝ) - s)) ≠ 0
    · obtain ⟨hs, hχs⟩ := hBand
      let u := (b : ℝ) - s
      obtain ⟨hlo, hhi⟩ := lagBand_bounds_of_ne_zero hSupp hN hχs
      have hδu : δ ≤ u := hlo
      have huD : u ≤ D := hhi
      have hu : 0 < u := hδ.trans_le hδu
      have hu₁ : u ≤ 1 := (sub_le_self _ hs.1.le).trans (hbT.trans hT)
      rw [indicator_of_mem (show s ∈ Icc ((b : ℝ) - D) ((b : ℝ) - δ) from
        ⟨by dsimp only [u] at huD; linarith, by dsimp only [u] at hδu; linarith⟩)]
      have hPoint (y : Torus2) : ‖R (s, y)‖ ≤ torusHeatKernel (r + u) (x₀ - y) * ‖v‖ := by
        change ‖cylindricalTimeWindow b _ (s, y)‖ ≤ _
        rw [cylindricalTimeWindow, indicator_of_mem
          (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs)]
        refine (norm_integral_le_integral_norm _).trans ?_
        let f (x : Torus2) := torusHeatKernel r (x₀ - x) * torusHeatKernel u (x - y)
        have hf : Continuous f :=
          ((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).mul
            ((continuous_torusHeatKernel hu).comp (continuous_id.sub continuous_const))
        calc
          _ ≤ ∫ x : Torus2, f x * ‖v‖ := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hf.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
            filter_upwards with x
            let J := lagLocalizedCovariantHeatKernel K ρ χ ε N b x s y
            have hJ : ‖J‖ ≤ torusHeatKernel u (x - y) :=
              norm_lagLocalizedHiggs_le_torusHeatKernel hI hK hρ hχ ε N hs.1
                (sub_pos.mp hu) hbT x y
            calc
              ‖J.adjoint (φ x)‖ ≤ ‖J‖ * ‖φ x‖ := by
                simpa only [ContinuousLinearMap.adjoint.norm_map] using J.adjoint.le_opNorm (φ x)
              _ ≤ torusHeatKernel u (x - y) * ‖φ x‖ :=
                mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
              _ = f x * ‖v‖ := by rw [hφ]; dsimp only [f]; ring
          _ = torusHeatKernel (r + u) (x₀ - y) * ‖v‖ := by
            rw [integral_mul_const]
            congr 1
            calc
              _ = ∫ x : Torus2, torusHeatKernel r (x - x₀) * torusHeatKernel u (x - y) := by
                apply integral_congr_ae
                filter_upwards with x
                dsimp only [f]
                rw [← neg_sub x x₀, torusHeatKernel_neg hr]
              _ = _ := integral_torusHeatKernel_mul_sub_sub hr hu x₀ y
      let g (y : Torus2) := (torusHeatKernel (r + u) (x₀ - y) * ‖v‖) ^ 2
      have hg : Continuous g :=
        (((continuous_torusHeatKernel (add_pos hr hu)).comp
          (continuous_const.sub continuous_id)).mul continuous_const).pow 2
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal (g y) := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hPoint y) 2)
        _ = ENNReal.ofReal (∫ y, g y) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
            (ae_of_all _ fun _ => sq_nonneg _)).symm
        _ = ENNReal.ofReal (torusHeatKernel (2 * (r + u)) 0 * ‖v‖ ^ 2) := by
          simp only [g, mul_pow, integral_mul_const, Proofs.integral_torusHeatKernel_sub_sq
            (add_pos hr hu)]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hInv := inv_add_lag_le_testedHiggsScale hN hr hδu
          calc
            _ ≤ (C / (r + u)) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hDiag _ (add_pos hr hu) (by linarith)) (sq_nonneg _)
            _ ≤ C * (16 * N ^ 2 * m ^ 2) * ‖v‖ ^ 2 := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hC.le) (sq_nonneg _)
            _ = A := by dsimp only [A]; ring
    · have hzero (y : Torus2) : R (s, y) = 0 := by
        change cylindricalTimeWindow b _ (s, y) = 0
        rw [cylindricalTimeWindow]
        by_cases hs : s ∈ Ioc (0 : ℝ) (b : ℝ)
        · have hχs : χ (N ^ 2 * ((b : ℝ) - s)) = 0 := by
            by_contra h
            exact hBand ⟨hs, h⟩
          rw [indicator_of_mem (show (s, y) ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs)]
          simp only [lagLocalizedCovariantHeatKernel, hχs, mul_zero, zero_smul,
            map_zero, zero_apply, integral_zero]
        · exact indicator_of_notMem
            (show (s, y) ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hs) _
      simp only [hzero, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      exact zero_le
  refine (lintegral_enorm_sq_le_of_slices R hSlice).trans ?_
  have hLen : (b : ℝ) - δ - ((b : ℝ) - D) ≤ D := by linarith [hδ.le]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  calc
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal A :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hLen) zero_le
    _ = ENNReal.ofReal (D * A) := (ENNReal.ofReal_mul hD).symm
    _ = _ := by
      congr 1
      change D * A = 256 * C * m ^ 2 * ‖v‖ ^ 2
      dsimp only [D, A]
      field_simp [hN.ne']
      ring

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- Gaussian point moments of the actual flat-tested Higgs field on one
lag band, uniform over positive terminal times and regulator scales. -/
theorem exists_const_tested_lagBandHiggs_heatSmoothing_moment_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
        {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsInitialClassFlow S κ T A₀ B → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        ∀ {b : ℝ≥0}, 0 < b → (b : ℝ) ≤ T →
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ {ε N : ℝ}, 0 < N → ∀ (_hW : IsCylindricalWiener 𝓕 P w),
        ∀ {U : Torus2 × Ω → V}, Measurable U →
          (∀ x, ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral
            (fun r => noiseHiggs (w ω r)) (lagLocalizedCovariantHeatKernel K ρ χ ε N b x) s b)
            (𝓝[>] (0 : ℝ)) (𝓝 (U (x, ω)))) →
        ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : V) (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (U (x, ω)))
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal
              (Real.sqrt (p + 2) * (C * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖)) := by
  obtain ⟨C, hC, hBound⟩ := exists_const_lintegral_enorm_sq_testedHiggsLagBand_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro S κ T A₀ B hI hT K hK b hb hbT ρ χ hρ hχsmooth hχ hSupp ε N hN hW U hU hLim
    r hr hr₁ x₀ v p hp
  let φ := torusHeatSmoothingTest hr x₀ v
  obtain ⟨G, _, _, hG, hMom⟩ :=
    hI.exists_test_row_of_lagLocalizedHiggs_version hT hb hbT hK hρ hχsmooth hχ hSupp
      hN hW hU hLim φ
  let m := min 1 (N * Real.sqrt r)⁻¹
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have hG₂ : ‖G‖ ^ 2 ≤ C * m ^ 2 * ‖v‖ ^ 2 :=
    norm_sq_lagBandClosure_le_of_lintegral hG (by positivity)
      (hBound hI hT hK hbT hρ hχ hSupp ε hN hr hr₁ x₀ v)
  have hG₁ : ‖G‖ ≤ Real.sqrt C * m * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow, Real.sq_sqrt hC.le] using hG₂
  exact (hMom p hp).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hG₁ (Real.sqrt_nonneg _)))

end YangMillsGlobal
