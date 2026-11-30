/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.DerivativeDuhamelWickTime
public import YangMillsGlobal.Stochastic.SharpDerivativeWickMoments

/-! # Time-integrated Wick bounds with the actual curvature losses -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology NNReal

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem sqrt_covariance_time_width_le {δ R w : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hw : 0 ≤ w) (hWidth : 2 * R ≤ 64 * w ^ 2) :
    Real.sqrt (δ * min δ (2 * R)) ≤ 8 * Real.sqrt δ * min (Real.sqrt δ) w := by
  have hMin : min δ (2 * R) ≤ 64 * (min (Real.sqrt δ) w) ^ 2 := by
    rcases le_total (Real.sqrt δ) w with h | h
    · rw [min_eq_left h, Real.sq_sqrt hδ]
      exact (min_le_left _ _).trans (by linarith only [hδ])
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hWidth
  have hProd : 0 ≤ δ * min δ (2 * R) := mul_nonneg hδ (le_min hδ (by positivity))
  have hRhs : 0 ≤ 8 * Real.sqrt δ * min (Real.sqrt δ) w :=
    mul_nonneg (by positivity) (le_min (Real.sqrt_nonneg _) hw)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hRhs).mp
  rw [Real.sq_sqrt hProd, mul_pow, mul_pow, Real.sq_sqrt hδ]
  calc
    _ ≤ δ * (64 * (min (Real.sqrt δ) w) ^ 2) := mul_le_mul_of_nonneg_left hMin hδ
    _ = _ := by ring

section ActualSharpTimeMoment

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The ordinary integral of the same-noise tested curvature-block Wick
product, with the actual full-interval curvature losses and the shorter
covariance bandwidth. -/
theorem exists_derivativeDuhamelWick_timeIntegral_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernel S.bracket T B p₀ → IsCovHeatKernelCurv S S.bracket T B q →
        ∀ (hW : IsCylindricalWiener 𝓕 P w),
        let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
        let J := ∫ t in 0..T, ⨆ z : Torus2, ‖curvature S (B t) z 0 1‖
        let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
        let U := ∫ t in 0..T, Real.sqrt t * (⨆ z : Torus2, ‖covDivCurvature S (B t) z‖)
        ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
          (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
          ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
          ∀ (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤),
          let I := Icc (0 : ℝ) T
          let K₁ (t : I) (s : ℝ) (y : Torus2) :=
            derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ s y t x
          let K₂ (t : I) := lagLocalizedCovariantHeatKernel
            (curvatureTerminalGradientKernel S B q j) ρ χ ε N₂ t x
          ∃ (a b : I → cylindricalIntervalClosure (OneFormVal 𝔤)) (X Z Q : I × Ω → ℝ),
            Continuous a ∧ Continuous b ∧ Measurable X ∧ Measurable Z ∧ Measurable Q ∧
            (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
            (∀ t, (b t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
              (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
            (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.cylindricalIntegration (a t)) ∧
            (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.cylindricalIntegration (b t)) ∧
            (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω) - ∫ ω', X (t, ω') * Z (t, ω') ∂P) ∧
            (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp (a t) (b t)) ∧
            ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
              let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
              (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
                ∀ p : ℝ, 1 ≤ p →
                  MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                  eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (C * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
                      (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                      (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
  obtain ⟨C₁, hC₁, hDuhamel⟩ := exists_norm_sq_closed_derivativeDuhamel_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hGradient⟩ :=
    exists_norm_sq_closed_lagLocalizedCurvatureGradient_test_le_fullInterval
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨192 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ q hp₀ hq hW L J W U
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j u v I K₁ K₂
  obtain ⟨a, b, X, Z, Q, ha, hb, ha', hb', hX, hZ, hQ, hXe, hZe, hCenter, hAe⟩ :=
    hI.exists_measurable_derivativeDuhamelWick_time hW hκ hT hp₀ hq hρ hSmooth hχ hSupp
      ε hM hN₁ hN₂ x k j u v
  refine ⟨a, b, X, Z, Q, ha, hb, hX, hZ, hQ, ha', hb', hXe, hZe, hCenter, hAe, ?_⟩
  let A := C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2
  let G := C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)
  let D := Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)
  let R₁ := 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)
  let R₂ := 16 * (N₂ ^ 2)⁻¹
  let R := min R₁ R₂
  let Ctime := Real.sqrt 2 * ((N₂ / max M N₁) * ‖u‖ * ‖v‖ *
    (Real.sqrt C₁ * Real.sqrt C₂ * D))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  obtain ⟨_, _, _, _, hU, _, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  change 0 ≤ U at hU
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hCtime : 0 ≤ Ctime := by dsimp only [Ctime, D]; positivity
  have hCoef : Real.sqrt A * Real.sqrt G ≤ Real.sqrt C₁ * Real.sqrt C₂ * D :=
    sqrt_derivativeWick_loss_mul_le hC₁.le hC₂.le hL hW₀ hU
  have hNorm (t : I) : ‖hW.centeredPairLp (a t) (b t)‖ ≤ Ctime := by
    obtain ⟨a', haRow, hArow⟩ :=
      hDuhamel S hI hκ hT hp₀ hq k hρ hSmooth hχ hSupp ε hM hN₁ t t.2 x u
    obtain ⟨b', hbRow, hGrow⟩ :=
      hGradient S hI hκ hT hq hρ hSmooth hχ hSupp ε hN₂ t t.2 j x v
    have haEq : a' = a t := Subtype.ext (Lp.ext (haRow.trans (ha' t).symm))
    have hbEq : b' = b t := Subtype.ext (Lp.ext (hbRow.trans (hb' t).symm))
    rw [haEq] at hArow
    rw [hbEq] at hGrow
    have hNormA : ‖a t‖ ≤ ‖u‖ * (Real.sqrt A / max M N₁) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, div_pow, Real.sq_sqrt hA]
      exact hArow
    have hNormB : ‖b t‖ ≤ ‖v‖ * (Real.sqrt G * N₂) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hG]
      exact hGrow
    apply (norm_centeredPairLp_le_row_norms hW (a t) (b t)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (‖u‖ * (Real.sqrt A / max M N₁)) * (‖v‖ * (Real.sqrt G * N₂)) :=
        mul_le_mul hNormA hNormB (norm_nonneg _) (by positivity)
      _ = (N₂ / max M N₁) * ‖u‖ * ‖v‖ * (Real.sqrt A * Real.sqrt G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (by positivity)
  have hR : 0 ≤ R := by dsimp only [R, R₁, R₂]; positivity
  have hSupp₁ (t : I) := ae_closedTest_zero_outside_lag (ha' t)
    (R := R₁) (fun s y hs =>
      derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B p₀ q k ρ hSupp ε
        hM hN₁ y x (fun ht => (not_le_of_gt hs) ht.2))
  have hSupp₂ (t : I) := ae_closedTest_zero_outside_lag (hb' t)
    (R := R₂) (fun s y hs => lagLocalized_eq_zero_of_lag_upper
      (curvatureTerminalGradientKernel S B q j) hSupp ρ ε hN₂ x y hs)
  have hOrth : ∀ s t : I, R < |(t : ℝ) - s| →
      inner ℝ (hW.centeredPairLp (a s) (b s)) (hW.centeredPairLp (a t) (b t)) = 0 :=
    inner_centeredPairLp_eq_zero_of_separated hW a b hSupp₁ hSupp₂
  intro l r hl hlr hr f
  obtain ⟨hInt, hMom⟩ := hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport
    hI.1.1.le hR hCtime (fun t => hW.centeredPairLp (a t) (b t))
    (continuous_centeredPairLp_of_continuous hW ha hb)
    (fun t => hW.centeredPairLp_mem_secondChaos (a t) (b t)) hQ hAe hNorm hOrth hl hlr hr
  refine ⟨hInt, fun p hp => ⟨(hMom p hp).1, (hMom p hp).2.trans ?_⟩⟩
  let width := (max (min M N₁) N₂)⁻¹
  have hWidth : 2 * R ≤ 64 * width ^ 2 := by
    rw [show width ^ 2 = (max (min M N₁) N₂ ^ 2)⁻¹ by dsimp only [width]; rw [inv_pow]]
    exact derivativeDuhamelWick_two_lagWidths_le hM hN₁ hN₂
  have hGain := sqrt_covariance_time_width_le (sub_nonneg.2 hlr) hR
    (show 0 ≤ width by dsimp only [width]; positivity) hWidth
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 24 * p * ((8 * Real.sqrt (r - l) * min (Real.sqrt (r - l)) width) * Ctime) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGain hCtime) (by positivity)
    _ = _ := by dsimp only [Ctime, D, width]; ring

end ActualSharpTimeMoment

end YangMillsGlobal
