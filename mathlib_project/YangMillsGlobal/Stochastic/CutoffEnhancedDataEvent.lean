/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import YangMillsGlobal.Stochastic.CutoffEnhancementClassical
import YangMillsGlobal.Stochastic.CutoffEnhancementSoftLimit

/-! # Measurable events for the cutoff enhanced data

The Gaussian size tail and the almost-sure cutoff limits give a measurable event on the original
noise paths. On this event the size and distance of the same enhanced data satisfy the stochastic
premises of the local proposition.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem ae_lt_top_of_gaussianTail {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ≥0∞} {a d : ℝ} (hd : 0 < d)
    (hTail : ∀ R ≥ (1 : ℝ), P {ω | ENNReal.ofReal (a * R) ≤ U ω} ≤
      ENNReal.ofReal (d⁻¹ * Real.exp (-d * R ^ 2))) :
    ∀ᵐ ω ∂P, U ω < ⊤ := by
  have hExp : Tendsto (fun R : ℝ => Real.exp (-d * R ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (by decide) (neg_neg_of_pos hd))
  have hLimit : Tendsto (fun R : ℝ => ENNReal.ofReal (d⁻¹ * Real.exp (-d * R ^ 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hExp.const_mul d⁻¹)
  apply ae_iff.mpr
  apply le_antisymm _ bot_le
  refine ge_of_tendsto hLimit ((eventually_ge_atTop (1 : ℝ)).mono fun R hR => ?_)
  refine (measure_mono ?_).trans (hTail R hR)
  intro ω hω
  change ¬ U ω < ⊤ at hω
  change ENNReal.ofReal (a * R) ≤ U ω
  rw [top_unique (le_of_not_gt hω)]
  exact le_top

private theorem gaussianTail_le_of_small_time {T l c d : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hc : 0 < c) (hcd : c ≤ d) (hcl : c ≤ l) :
    d⁻¹ * Real.exp (-d * T ^ (-l)) ≤ c⁻¹ * Real.exp (-c * T ^ (-c)) := by
  have hPow : T ^ (-c) ≤ T ^ (-l) :=
    Real.rpow_le_rpow_of_exponent_ge hT hT₁ (neg_le_neg hcl)
  have hExp : -d * T ^ (-l) ≤ -c * T ^ (-c) := by
    simpa only [neg_mul, neg_le_neg_iff] using
      mul_le_mul hcd hPow (Real.rpow_nonneg hT.le _) (hc.trans_le hcd).le
  exact mul_le_mul (inv_anti₀ hc hcd) (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _)
    (inv_nonneg.mpr hc.le)

/-- Internal (#106). Assemble the measurable events from the enhanced-data tail and Cauchy
conclusion, together with the almost-sure classical equations and soft limits. -/
theorem exists_cutoffEnhancedData_event_of_tail (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass)
    (hTail : ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ →
          let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
          AEMeasurable U I.P ∧
          (∀ R ≥ (1 : ℝ),
            I.P {ω | ENNReal.ofReal (I.T ^ (-lambda1Of ϰ / 2) * R) ≤ U ω} ≤
              ENNReal.ofReal (c⁻¹ * Real.exp (-c * R ^ 2))) ∧
          (∀ᵐ ω ∂I.P, Tendsto (fun mm : ℕ × ℕ =>
            enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) atTop (𝓝 0))) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ T₀ ∈ Ioc (0 : ℝ) (1 / 128), ∃ c > (0 : ℝ),
        ∀ {Ω : Type u} [MeasurableSpace Ω] (I : Inputs S χ Ω),
          I.Admissible C₀ ϰ T₀ →
          let U := fun ω => ⨆ m, enhancedDataSize S I.B ϰ I.T (I.D ϰ ω m)
          ∃ E₀ E : Set Ω,
            MeasurableSet E₀ ∧ I.P E₀ = 1 ∧
            MeasurableSet E ∧ E ⊆ E₀ ∧
            ENNReal.ofReal (1 - c⁻¹ * Real.exp (-c * I.T ^ (-c))) ≤ I.P E ∧
            (∀ ω ∈ E₀, U ω < ⊤ ∧ I.LinearFacts ϰ ω ∧ SoftLimit I ϰ ω ∧
              Tendsto (fun mm : ℕ × ℕ =>
                enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2))
                atTop (𝓝 0)) ∧
            (∀ ω ∈ E, U ω ≤ ENNReal.ofReal (I.T ^ (-lambda1Of ϰ))) := by
  filter_upwards [hTail] with C₀ hC₀
  filter_upwards [hC₀, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ϰ hϰTail hϰ
  obtain ⟨T₀, hT₀, d, hd, hUniform⟩ := hϰTail
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 := pow_lt_one₀ hϰ.1.le hϰ.2 (by decide)
  have hLambda : 0 < lambda1Of ϰ := pow_pos hϰ.1 _
  let c := min d (lambda1Of ϰ)
  have hc : 0 < c := lt_min hd hLambda
  refine ⟨T₀, hT₀, c, hc, ?_⟩
  intro Ω _ I hI U
  let : IsProbabilityMeasure I.P := hI.1
  have hT : 0 < I.T := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num))
  obtain ⟨hU, hGaussian, hCauchy⟩ := hUniform I hI
  have hLinear := ae_cutoffLinearEquationsAndQuadraticIdentity I _hχ hT₀.2 hκ hκ₁ hI
  have hSoft := ae_cutoffSoftLimit I _hχ hT₀.2 hκ hκ₁ hI
  have hFinite := ae_lt_top_of_gaussianTail hd hGaussian
  -- Remove a measurable null cover of paths where a fact or the representative equality fails.
  let Urep := hU.mk U
  let Good := fun ω =>
    (U ω < ⊤ ∧ I.LinearFacts ϰ ω ∧ SoftLimit I ϰ ω ∧
      Tendsto (fun mm : ℕ × ℕ =>
        enhancedDataDistance S I.B ϰ I.T (I.D ϰ ω mm.1) (I.D ϰ ω mm.2)) atTop (𝓝 0)) ∧
      U ω = Urep ω
  have hGood : ∀ᵐ ω ∂I.P, Good ω := by
    filter_upwards [hFinite, hLinear, hSoft, hCauchy, hU.ae_eq_mk] with ω hf hl hs hcauchy heq
    exact ⟨⟨hf, hl, hs, hcauchy⟩, heq⟩
  obtain ⟨N, hNcover, hN, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hGood)
  let E₀ := Nᶜ
  have hE₀ : MeasurableSet E₀ := hN.compl
  have hE₀ae : E₀ ∈ ae I.P := compl_mem_ae_iff.mpr hNzero
  have hGoodOn (ω : Ω) (hω : ω ∈ E₀) : Good ω := by
    by_contra hBad
    exact hω (hNcover hBad)
  -- Almost every path outside E lies in the upper tail of the original size function.
  let a := ENNReal.ofReal (I.T ^ (-lambda1Of ϰ))
  let E := E₀ ∩ {ω | Urep ω ≤ a}
  have hE : MeasurableSet E := hE₀.inter (measurableSet_le hU.measurable_mk measurable_const)
  have hEcompl : I.P Eᶜ ≤ I.P {ω | a ≤ U ω} := by
    apply measure_mono_ae
    filter_upwards [hE₀ae] with ω hω hωE
    rw [(hGoodOn ω hω).2]
    exact le_of_not_ge fun hle => hωE ⟨hω, hle⟩
  -- At this radius both the threshold and the squared radius use the same power of time.
  let R := I.T ^ (-lambda1Of ϰ / 2)
  have hR : 1 ≤ R := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁ (by linarith)
  have hThreshold : R * R = I.T ^ (-lambda1Of ϰ) := by
    dsimp [R]
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hSquare : R ^ (2 : ℕ) = I.T ^ (-lambda1Of ϰ) := (sq R).trans hThreshold
  have hTailAtR := hGaussian R hR
  change I.P {ω | ENNReal.ofReal (R * R) ≤ U ω} ≤
    ENNReal.ofReal (d⁻¹ * Real.exp (-d * R ^ 2)) at hTailAtR
  rw [hThreshold, hSquare] at hTailAtR
  have hBadProb : I.P Eᶜ ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c * I.T ^ (-c))) :=
    hEcompl.trans (hTailAtR.trans (ENNReal.ofReal_le_ofReal
      (gaussianTail_le_of_small_time hT hT₁ hc (min_le_left _ _) (min_le_right _ _))))
  -- Subtract the complement bound from the total mass of the probability space.
  refine ⟨E₀, E, hE₀, (mem_ae_iff_prob_eq_one hE₀).mp hE₀ae, hE, inter_subset_left,
    ?_, fun ω hω => (hGoodOn ω hω).1, ?_⟩
  · have hNonneg : 0 ≤ c⁻¹ * Real.exp (-c * I.T ^ (-c)) := by positivity
    rw [ENNReal.ofReal_sub 1 hNonneg, ENNReal.ofReal_one]
    calc
      _ ≤ 1 - I.P Eᶜ := tsub_le_tsub_left hBadProb 1
      _ = I.P E := by rw [← prob_compl_eq_one_sub hE.compl, compl_compl]
  · intro ω hω
    rw [(hGoodOn ω hω.1).2]
    exact hω.2

end YangMillsGlobal.Proofs.CutoffEnhancement

end
