/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NearYMDecayExpectation
public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm

import YangMillsGlobal.Stochastic.NearYMDecayCutoffError
import YangMillsGlobal.Stochastic.NearYMDecaySourceTraceBound
import YangMillsGlobal.Stochastic.NearYMDecayTraceIntegral
import YangMillsGlobal.Stochastic.RefinedFluctuations

/-! # Near–Yang–Mills expectation on the initial noise window -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature expectation on the initial noise window, before simplifying
the error using the small-time logarithmic assumptions of the paper.
The constants are independent of the noise realization and probability space. -/
theorem exists_initialWindow_terminalCurvature_expectation_bound
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ c K C U₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 ≤ C ∧ 0 < U₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
        {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)},
        IsCylindricalWiener 𝓕 P w →
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Icc 0 (U : ℝ)) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 → (U : ℝ) ≤ U₀ →
          ∀ {σ : ℝ≥0}, 0 < σ → (σ : ℝ) ≤ U / 2 →
          ∀ {c₀ : ℝ},
            let Φ := (Proofs.nearYangMillsCurvatureSize S U B).toReal
            let Υ := (Proofs.nearYangMillsFlowNorm S U B).toReal
            (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5 ≤ c₀ → c₀ ≤ 1 →
            let M := ‖S.bracket.toContinuousBilinearMap‖ * Φ
            let a (s : ℝ) (y : Torus2) :=
              ‖(S.bracket (curvature S (B s) y 0 1)).toContinuousLinearMap‖
            let error := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
                ((1 / (8 * Real.pi)) * (M ^ 2 + M / (U / 2))) +
              (1 / 2) * (M * Real.exp (4 * M * U) * Real.exp (-(c / U))) +
              C * Real.exp (K * U * Φ) ^ 2 *
                (Φ * Real.exp (-(c / U)) + (Υ + Φ * (c₀ + (U : ℝ) ^ 10)) / (U / 2))
            ∃ Z : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable Z ∧
              MemLp Z 2 ((volume : Measure Torus2).prod P) ∧
              (∀ x, ∀ᵐ ω ∂P, Tendsto
                (fun r => noisePathIntegral (w ω) (fun s y => q s y U x) r σ)
                (𝓝[>] (0 : ℝ)) (𝓝 (Z (x, ω)))) ∧
              (∫ ω, (∫ x : Torus2, inner ℝ (curvature S (B U) x 0 1)
                  (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))) ∂P) ≤
                -(1 / (4 * Real.pi)) * (∫ s in Ioc (0 : ℝ) (σ : ℝ), ∫ y : Torus2,
                  a s y ^ 2 * Real.exp (2 * a s y * (U - s))) +
                (σ : ℝ) * ((volume : Measure Torus2).real univ) * error := by
  obtain ⟨c, K, C, U₀, hc, hK, hC, hU₀, hTrace⟩ :=
    Proofs.exists_neg_half_integral_terminalCurvatureTrace_le S hχ hχs hχ₁ hχN
  refine ⟨c, K, C, U₀, hc, hK, hC, hU₀, ?_⟩
  intro Ω mΩ 𝓕 P hP w hW U B hB q hq hU₁ hUmode σ hσ hσhalf c₀ Φ Υ hSmall hc₀₁ M a error
  have hσ₀ : 0 < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  have hU : 0 < (U : ℝ) := by linarith
  have hσU : (σ : ℝ) < U := by linarith
  obtain ⟨Z, hZ, hLp, hPath, hExpect⟩ :=
    hW.exists_terminalCurvature_expectation_of_initialWindow S hB hU₁ hq hσ hσU
  refine ⟨Z, hZ, hLp, hPath, ?_⟩
  let J := Ioc (0 : ℝ) (σ : ℝ)
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' J
  let ν : Measure (ℝ × Torus2) := volume.restrict D
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let F (p : Torus2 × (ℝ × Torus2)) :=
    ∑ j, inner ℝ (q p.2.1 p.2.2 U p.1 (e j))
      (Proofs.curvatureHeatAction S.bracket (curvature S (B U) p.1)
        (q p.2.1 p.2.2 U p.1 (e j)))
  let L (p : ℝ × Torus2) := a p.1 p.2
  let N (p : ℝ × Torus2) := L p ^ 2 * Real.exp (2 * L p * (U - p.1))
  let trace (p : ℝ × Torus2) := ∫ x : Torus2, F (x, p)
  have hD : D = J ×ˢ (univ : Set Torus2) := by ext p; simp [D]
  have hν : ν = (volume.restrict J).prod (volume : Measure Torus2) := by
    change (volume : Measure (ℝ × Torus2)).restrict D = _
    rw [Measure.volume_eq_prod, hD, ← Measure.restrict_prod_eq_prod_univ]
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let : IsFiniteMeasure ν := hν.symm ▸ inferInstance
  have hF : Integrable F ((volume : Measure Torus2).prod ν) :=
    integrable_terminalCurvatureTrace S hU₁ hB hq hσ hσU
  have hTraceInt : Integrable trace ν := hF.integral_prod_right
  have hCurv : ContinuousOn (fun p : ℝ × Torus2 => curvature S (B p.1) p.2)
      (Icc 0 (U : ℝ) ×ˢ (univ : Set Torus2)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_curvature_on_torus_slab S hU (hB.1.of_le (by simp))).comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun p => p.property.1)).prodMk (continuous_snd.comp continuous_subtype_val))
  have hL : ContinuousOn L (Icc 0 (U : ℝ) ×ˢ (univ : Set Torus2)) := by
    exact (S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
      ((continuous_apply 1).comp_continuousOn
        ((continuous_apply 0).comp_continuousOn hCurv))).norm
  have hN : ContinuousOn N (Icc 0 (U : ℝ) ×ˢ (univ : Set Torus2)) :=
    (hL.pow 2).mul (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hL).mul (continuousOn_const.sub continuous_fst.continuousOn)))
  have hNI : Integrable N ν := by
    apply (hN.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    rw [hD]
    exact prod_mono (fun _ ht => ⟨ht.1.le, ht.2.trans hσU.le⟩) Subset.rfl
  let k : ℝ := -(1 / (4 * Real.pi))
  have hUpper : ∀ᵐ p ∂ν, -(1 / 2 : ℝ) * trace p ≤ k * N p + error := by
    have hDmeas : MeasurableSet D := measurable_fst measurableSet_Ioc
    filter_upwards [ae_restrict_mem hDmeas] with p hp
    have hp' : p.1 ∈ J := hp
    have hpI : p.1 ∈ Ioo 0 (U : ℝ) := ⟨hp'.1, hp'.2.trans_lt hσU⟩
    have hLag : (U : ℝ) / 2 ≤ (U : ℝ) - p.1 := by linarith [hp'.2]
    have hLagPos : 0 < (U : ℝ) - p.1 := sub_pos.mpr hpI.2
    have hLagU : (U : ℝ) - p.1 ≤ U := sub_le_self _ hpI.1.le
    have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
    have hΥ : 0 ≤ Υ := ENNReal.toReal_nonneg
    have hc₀ : 0 ≤ c₀ := (by positivity : 0 ≤ (U : ℝ) * (1 + U * Φ) ^ 5 * Υ *
      (1 + U * Υ) ^ 5).trans hSmall
    have hLn : 0 ≤ L p := norm_nonneg _
    have hLM : L p ≤ M := by
      let X := curvature S (B p.1) p.2 0 1
      have hX : ‖X‖ ≤ Φ := Proofs.norm_curvature01_le_enclosingCurvatureSize S hB hU
        ⟨hpI.1.le, hpI.2.le⟩ p.2
      exact (S.bracket.toContinuousBilinearMap.le_opNorm X).trans
        (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
    have h := hTrace hB hq hU₁ hUmode hSmall hc₀₁ hpI p.2
    refine h.trans ?_
    change k * L p ^ 2 * Real.exp (2 * L p * (U - p.1)) +
        (Module.finrank ℝ (OneFormVal 𝔤) : ℝ) *
          ((1 / (8 * Real.pi)) * (L p ^ 2 + L p / (U - p.1))) +
        (1 / 2) * (L p * Real.exp (4 * L p * (U - p.1)) * Real.exp (-(c / U))) +
        C * Real.exp (K * U * Φ) ^ 2 *
          (Φ * Real.exp (-(c / U)) + (Υ + Φ * (c₀ + (U : ℝ) ^ 10)) / (U - p.1)) ≤
      k * N p + error
    rw [mul_assoc k (L p ^ 2)]
    dsimp only [error]
    simp only [← add_assoc]
    gcongr
  have hInt := integral_mono_ae (hTraceInt.const_mul (-(1 / 2 : ℝ)))
    ((hNI.const_mul k).add (integrable_const error)) hUpper
  have hInt' : -(1 / 2) * (∫ p, trace p ∂ν) ≤
      k * (∫ p, N p ∂ν) + ν.real univ * error := by
    have hSum := integral_add (hNI.const_mul k) (integrable_const (μ := ν) error)
    rw [integral_const_mul, integral_const, smul_eq_mul] at hSum
    rw [← integral_const_mul]
    exact hInt.trans_eq hSum
  have hVol : ν.real univ = (σ : ℝ) * (volume : Measure Torus2).real univ := by
    rw [hν, Measure.real_def, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hσ₀.le,
      Measure.real_def]
  have hNeg : (∫ p, N p ∂ν) = ∫ s in J, ∫ y : Torus2, N (s, y) := by
    rw [hν] at hNI ⊢
    exact integral_prod _ hNI
  change (∫ ω, (∫ x : Torus2, inner ℝ (curvature S (B U) x 0 1)
    (S.bracket (Z (x, ω) 0) (Z (x, ω) 1))) ∂P) =
    -(1 / 2) * ∫ x : Torus2, ∫ p : ℝ × Torus2, F (x, p) ∂ν at hExpect
  rw [hExpect, integral_integral_swap hF]
  rw [hNeg, hVol] at hInt'
  exact hInt'

end YangMillsGlobal
