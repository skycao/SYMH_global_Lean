/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMDecayInitialWindowBound

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Stochastic.NearYMDecaySmallness

/-! # The logarithmic near–Yang–Mills expectation bound -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

universe u

private theorem exists_decayKernelCutoff :
    ∃ χ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2} ∧
      (∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1) ∧ ∀ z, |χ z| ≤ 1 := by
  let χ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨1 / 20, 1 / 15, by norm_num, by norm_num⟩
  refine ⟨χ, χ.contDiff, ?_, ?_, fun z => (abs_of_nonneg (χ.nonneg' z)).trans_le χ.le_one⟩
  · rw [χ.tsupport_eq]
    intro z hz
    have hz₀ : ‖z‖ ≤ 1 / 15 := mem_closedBall_zero_iff.mp hz
    have hcoord (j : Fin 2) : z j ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg (z j)) ((norm_le_pi_norm z j).trans hz₀) 2
    change z 0 ^ 2 + z 1 ^ 2 ≤ _
    linarith only [hcoord 0, hcoord 1]
  · intro z hz
    apply χ.one_of_mem_closedBall
    exact mem_closedBall_zero_iff.mpr
      ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        ((Proofs.norm_sq_le_planeSq z).trans hz))

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Near–Yang–Mills curvature expectation for the actual stochastic response
on a positive initial noise window (TeX L12670–12695). -/
theorem exists_nearYM_terminalCurvature_expectation_logarithmic_le (S : YMHSetting n 𝔤 V) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ C₁ : ℝ, 0 ≤ C₁ →
      ∃ C U₁ : ℝ, 0 ≤ C ∧ 0 < U₁ ∧
        ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
          {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)},
          IsCylindricalWiener 𝓕 P w →
          ∀ {U : ℝ≥0}, 0 < U → (U : ℝ) < U₁ →
            ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 (U : ℝ)) B →
              ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
                IsCovHeatKernelCurv S S.bracket U B q →
                ∀ {σ : ℝ≥0}, 0 < σ → (σ : ℝ) ≤ U / 2 →
                let ℓ := Real.log |Real.log U|
                (Proofs.nearYangMillsFlowNorm S U B).toReal ≤
                  C₁ * ℓ ^ 100 / (Real.sqrt |Real.log U| * U) →
                (∀ s ∈ Icc 0 (U : ℝ), ∀ y : Torus2,
                  ‖curvature S (B s) y 0 1‖ ≤ cstar * ℓ / U) →
                let a (s : ℝ) (y : Torus2) :=
                  ‖(S.bracket (curvature S (B s) y 0 1)).toContinuousLinearMap‖
                ∃ Z : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable Z ∧
                  MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
                  (∀ x, ∀ᵐ ω ∂P, Tendsto
                    (fun r => noisePathIntegral (w ω) (fun s y => q s y U x) r σ)
                    (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, ω)))) ∧
                  (∫ ω, (∫ x : Torus2, inner ℝ (curvature S (B U) x 0 1)
                      (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))) ∂P) ≤
                    -(1 / (4 * Real.pi)) * (∫ s in Ioc (0 : ℝ) (σ : ℝ), ∫ y : Torus2,
                      a s y ^ 2 * Real.exp (2 * a s y * (U - s))) + C * (ℓ ^ 2 / U) := by
  obtain ⟨χ, hχ, hχs, hχ₁, hχN⟩ := exists_decayKernelCutoff
  obtain ⟨c, K, C₀, U₀, hc, hK, hC₀, hU₀, hBound⟩ :=
    exists_initialWindow_terminalCurvature_expectation_bound.{u} S hχ hχs hχ₁ hχN
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let K' := max K (2 * b)
  let cstar := min 1 (min (1 / 4) c / (2 * K'))
  have hb : 0 ≤ b := norm_nonneg _
  have hK' : 0 < K' := hK.trans_le (le_max_left _ _)
  have hcstar : 0 < cstar := lt_min zero_lt_one
    (div_pos (lt_min (by norm_num) hc) (mul_pos zero_lt_two hK'))
  have hcstar₁ : cstar ≤ 1 := min_le_left _ _
  have hsmall : 2 * K' * cstar ≤ min (1 / 4) c := by
    rw [mul_comm]
    exact (le_div_iff₀ (show 0 < 2 * K' by positivity)).mp
      (min_le_right (1 : ℝ) (min (1 / 4) c / (2 * K')))
  refine ⟨cstar, hcstar, fun C₁ hC₁ => ?_⟩
  obtain ⟨U₂, hU₂, hEventually⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Proofs.eventually_nearYM_scalar_smallness cstar C₁ K' hcstar.le hC₁ hK'.le
      (hsmall.trans (min_le_left _ _)))
  let U₁ := min U₂ (min 1 U₀)
  let d := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) * (1 / (8 * Real.pi))
  let v := (volume : Measure Torus2).real univ
  let C := v * (d * (b ^ 2 + 2 * b) + b / 2 + 5 * C₀)
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, U₁, hC, lt_min hU₂ (lt_min zero_lt_one hU₀), ?_⟩
  intro Ω mΩ 𝓕 P hP w hW U hUpos hUU₁ B hB q hq σ hσ hσhalf ℓ hΥbound hFbound a
  have hU : 0 < (U : ℝ) := NNReal.coe_pos.mpr hUpos
  have hUU₂ : (U : ℝ) < U₂ := hUU₁.trans_le (min_le_left _ _)
  have hUU₀ : (U : ℝ) ≤ U₀ := hUU₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUle : (U : ℝ) ≤ 1 := hUU₁.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hℓ, hℓInv, hBounds⟩ := hEventually ⟨hU, hUU₂⟩
  let Φ := (Proofs.nearYangMillsCurvatureSize S U B).toReal
  let Υ := (Proofs.nearYangMillsFlowNorm S U B).toReal
  let c₀ := (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5
  have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΥ : 0 ≤ Υ := ENNReal.toReal_nonneg
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hΦbound : Φ ≤ cstar * ℓ / U := by
    have hR : 0 ≤ cstar * ℓ / U := by positivity
    have hI : Proofs.nearYangMillsCurvatureSize S U B ≤ ENNReal.ofReal (cstar * ℓ / U) := by
      apply iSup_le
      intro p
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hFbound p.1 p.1.property p.2)
    simpa only [Φ, ENNReal.toReal_ofReal hR] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
  obtain ⟨hReplace, hFlow, hc₀₁⟩ := hBounds Φ Υ hΦ hΦbound hΥ hΥbound
  obtain ⟨Z, hZ, hLp, hPath, hExpect⟩ :=
    hBound hW hB hq hUle hUU₀ hσ hσhalf (c₀ := c₀) le_rfl hc₀₁
  refine ⟨Z, hZ, hLp, hPath, hExpect.trans ?_⟩
  let M := b * Φ
  let E := Real.exp (K * U * Φ) ^ 2
  let E' := Real.exp (K' * U * Φ) ^ 2
  let tail := Real.exp (-(c / U))
  let ε := c₀ + (U : ℝ) ^ 10
  let error := d * (M ^ 2 + M / (U / 2)) +
    (1 / 2) * (M * Real.exp (4 * M * U) * tail) +
    C₀ * E * (Φ * tail + (Υ + Φ * ε) / (U / 2))
  have hM : 0 ≤ M := mul_nonneg hb hΦ
  have hε : 0 ≤ ε := by dsimp only [ε, c₀]; positivity
  have hE : 0 ≤ E := sq_nonneg _
  have hE' : 0 ≤ E' := sq_nonneg _
  have htail : 0 ≤ tail := (Real.exp_pos _).le
  have hUΦ : (U : ℝ) * Φ ≤ cstar * ℓ := by
    have h := mul_le_mul_of_nonneg_left hΦbound hU.le
    calc
      _ ≤ (U : ℝ) * (cstar * ℓ / U) := h
      _ = _ := by field_simp [hU.ne']
  have hUΦ' : (U : ℝ) * Φ ≤ ℓ := hUΦ.trans (mul_le_of_le_one_left hℓ₀ hcstar₁)
  have hΦ' : Φ ≤ ℓ / U := (le_div_iff₀ hU).mpr (by simpa only [mul_comm Φ] using hUΦ')
  have hUM : (U : ℝ) * M ≤ b * ℓ := by
    calc
      _ = b * ((U : ℝ) * Φ) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hUΦ' hb
  have hEE' : E ≤ E' := by
    dsimp only [E, E']
    gcongr
    exact le_max_left _ _
  have hME' : Real.exp (4 * M * U) ≤ E' := by
    dsimp only [M, E']
    rw [← Real.exp_nat_mul]
    norm_num
    calc
      _ = 2 * ((2 * b) * (U : ℝ) * Φ) := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_right _ _
  have hTail' : E' * tail ≤ 1 := by
    dsimp only [E', tail]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
    norm_num
    have hArgument : 2 * (K' * U * Φ) ≤ c / U := calc
      _ = (2 * K') * ((U : ℝ) * Φ) := by ring
      _ ≤ (2 * K') * (cstar * ℓ) :=
        mul_le_mul_of_nonneg_left hUΦ (by positivity)
      _ = (2 * K' * cstar) * ℓ := by ring
      _ ≤ c * ℓ := mul_le_mul_of_nonneg_right (hsmall.trans (min_le_right _ _)) hℓ₀
      _ ≤ c / U := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hℓInv hc.le
    exact hArgument
  have hETail : E * tail ≤ 1 :=
    (mul_le_mul_of_nonneg_right hEE' htail).trans hTail'
  have hModeTail : Real.exp (4 * M * U) * tail ≤ 1 :=
    (mul_le_mul_of_nonneg_right hME' htail).trans hTail'
  have hEε : E * ε ≤ 1 := (mul_le_mul_of_nonneg_right hEE' hε).trans hReplace
  have hEΥ : E * (U : ℝ) * Υ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEE' hU.le) hΥ).trans hFlow
  have hℓsq : ℓ ≤ ℓ ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hℓ hℓ₀
  have hPow₁ : 1 ≤ ℓ ^ 2 := hℓ.trans hℓsq
  have hℓScale : ℓ ≤ ℓ ^ 2 / U :=
    (le_div_iff₀ hU).2 ((mul_le_of_le_one_right hℓ₀ hUle).trans hℓsq)
  have hOneScale : 1 / (U : ℝ) ≤ ℓ ^ 2 / U := div_le_div_of_nonneg_right hPow₁ hU.le
  have hΦScale : Φ ≤ ℓ ^ 2 / U := hΦ'.trans (div_le_div_of_nonneg_right hℓsq hU.le)
  have hSpectral : (U : ℝ) * (d * (M ^ 2 + M / (U / 2))) ≤
      d * (b ^ 2 + 2 * b) * (ℓ ^ 2 / U) := calc
    _ = d * (((U : ℝ) * M) ^ 2 / U + 2 * ((U : ℝ) * M) / U) := by
      field_simp [hU.ne']
    _ ≤ d * ((b * ℓ) ^ 2 / U + 2 * (b * ℓ ^ 2) / U) := by
      have hSquared := pow_le_pow_left₀ (mul_nonneg hU.le hM) hUM 2
      have hLinear := hUM.trans (mul_le_mul_of_nonneg_left hℓsq hb)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hSquared hU.le)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLinear zero_le_two) hU.le)) hd
    _ = _ := by ring
  have hModeError : (U : ℝ) * ((1 / 2) * (M * Real.exp (4 * M * U) * tail)) ≤
      (b / 2) * (ℓ ^ 2 / U) := calc
    _ = (1 / 2) * ((U : ℝ) * M) * (Real.exp (4 * M * U) * tail) := by ring
    _ ≤ (1 / 2) * (b * ℓ) * 1 := by gcongr
    _ ≤ (1 / 2) * (b * (ℓ ^ 2 / U)) * 1 := by gcongr
    _ = _ := by ring
  have hTraceError : (U : ℝ) * (C₀ * E * (Φ * tail + (Υ + Φ * ε) / (U / 2))) ≤
      5 * C₀ * (ℓ ^ 2 / U) := calc
    _ = C₀ * (((U : ℝ) * Φ) * (E * tail) + 2 / U * (E * U * Υ) + 2 * Φ * (E * ε)) := by
      field_simp [hU.ne']
      ring
    _ ≤ C₀ * (ℓ * 1 + 2 / U * 1 + 2 * Φ * 1) := by gcongr
    _ = C₀ * (ℓ + 2 * (1 / U) + 2 * Φ) := by ring
    _ ≤ C₀ * (ℓ ^ 2 / U + 2 * (ℓ ^ 2 / U) + 2 * (ℓ ^ 2 / U)) := by gcongr
    _ = _ := by ring
  have hError : 0 ≤ error := by dsimp only [error]; positivity
  have hσU : (σ : ℝ) ≤ U := hσhalf.trans (half_le_self hU.le)
  apply add_le_add_right
  rw [← mul_assoc (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) (1 / (8 * Real.pi))]
  change (σ : ℝ) * v * error ≤ C * (ℓ ^ 2 / U)
  calc
    _ ≤ (U : ℝ) * v * error := by gcongr
    _ = v * ((U : ℝ) * error) := by ring
    _ ≤ v * ((d * (b ^ 2 + 2 * b) + b / 2 + 5 * C₀) * (ℓ ^ 2 / U)) := by
      apply mul_le_mul_of_nonneg_left _ hv
      calc
        _ = (U : ℝ) * (d * (M ^ 2 + M / (U / 2))) +
            (U : ℝ) * ((1 / 2) * (M * Real.exp (4 * M * U) * tail)) +
            (U : ℝ) * (C₀ * E * (Φ * tail + (Υ + Φ * ε) / (U / 2))) := by
          dsimp only [error]
          ring
        _ ≤ _ := (add_le_add (add_le_add hSpectral hModeError) hTraceError).trans_eq (by ring)
    _ = _ := by dsimp only [C]; ring

end YangMillsGlobal
