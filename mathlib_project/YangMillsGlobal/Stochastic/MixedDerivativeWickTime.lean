/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.NoiseProjectionWick
public import YangMillsGlobal.Stochastic.HiggsDerivativeWickTime
public import YangMillsGlobal.Stochastic.SharpDerivativeWickMoments

/-! # Mixed connection and Higgs Wick moments and interval bounds -/

public section

open ENNReal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology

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

/-- The square roots of the connection-Duhamel and Higgs-gradient squared-mass factors. -/
private theorem sqrt_connectionHiggsWick_loss_mul_le
    {C₁ C₂ LA LH J W : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLA : 0 ≤ LA) (hLH : 0 ≤ LH) (hW : 0 ≤ W) :
    Real.sqrt (C₁ * Real.exp (2 * LA * J) * (1 + LA * W) ^ 2) *
        Real.sqrt (C₂ * (1 + LH ^ 2 * W ^ 2)) ≤
      Real.sqrt C₁ * Real.sqrt C₂ * (Real.exp (LA * J) * (1 + LA * W) * (1 + LH * W)) := by
  have hE : Real.sqrt (Real.exp (2 * LA * J)) = Real.exp (LA * J) := by
    rw [show 2 * LA * J = LA * J + LA * J by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
  have h₁ : Real.sqrt (C₁ * Real.exp (2 * LA * J) * (1 + LA * W) ^ 2) =
      Real.sqrt C₁ * Real.exp (LA * J) * (1 + LA * W) := by
    rw [Real.sqrt_mul (mul_nonneg hC₁ (Real.exp_nonneg _)), Real.sqrt_mul hC₁, hE,
      Real.sqrt_sq (by positivity)]
  have h₂ : Real.sqrt (1 + LH ^ 2 * W ^ 2) ≤ 1 + LH * W := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg hLH hW]
  rw [h₁, Real.sqrt_mul hC₂]
  calc
    _ ≤ (Real.sqrt C₁ * Real.exp (LA * J) * (1 + LA * W)) * (Real.sqrt C₂ * (1 + LH * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
        (by positivity)
    _ = _ := by ring

section MixedMoment

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The actual connection-Duhamel row and Higgs-gradient row tested against the same full
Wiener noise: zero-mean product, sharp fixed-time moment and interval moment with the
bandwidth `max (min M N₁) N₂`. -/
theorem exists_connectionDuhamelHiggsGradientWick_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {pA : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {qA : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        {pH : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel S.bracket T B pA → IsCovHeatKernelCurv S S.bracket T B qA →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B pH →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let LA := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let LH := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2) (u : OneFormVal 𝔤) (v : V),
        let I := Icc (0 : ℝ) T
        let K₁ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B pA qA k ρ χ ε M N₁ s y t x
        let K₂ (t : I) :=
          lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B pH j) ρ χ ε N₂ t x
        ∃ (a : I → cylindricalIntervalClosure (OneFormVal 𝔤))
          (b : I → cylindricalIntervalClosure V) (X Z Q : I × Ω → ℝ),
          Continuous a ∧ Continuous b ∧ Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
          (∀ t, (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.noiseConn.cylindricalIntegration (a t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (b t)) ∧
          (∀ t, (∫ ξ, X (t, ξ) * Z (t, ξ) ∂P) = 0) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω)) ∧
          (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp
            (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (a t))
            (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (b t))) ∧
          (∀ (t : I) (p : ℝ), 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * p * (Real.exp (LA * J) * (1 + LA * W) * (1 + LH * W)) *
                (N₂ / max M N₁) * ‖u‖ * ‖v‖)) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  ENNReal.ofReal (C * p * (Real.exp (LA * J) * (1 + LA * W) * (1 + LH * W)) *
                    (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                    (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
  obtain ⟨C₁, hC₁, hDuhamel⟩ := exists_norm_sq_closed_derivativeDuhamel_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hGradient⟩ :=
    exists_norm_sq_closed_lagLocalizedHiggsGradient_test_le_fullInterval
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨192 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT pA qA pH hpA hqA hpH hW LA LH J W
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j u v I K₁ K₂
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  -- actual rows (discard the companion rows with zero test vectors)
  obtain ⟨a, -, ha, -, ha', -⟩ := hI.exists_continuous_derivativeDuhamelWick_inputs
    hκ hT hpA hqA hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j u (0 : OneFormVal 𝔤)
  obtain ⟨-, b, -, hb, -, hb'⟩ := hI.exists_continuous_derivativeDuhamelHiggsWick_inputs
    hW hκ hT hpH hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (0 : V) v
  -- lift both rows into the original noise
  let ιA := cylindricalIntervalClosureMap (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V))
  let ιH := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V))
  let a' (t : I) := ιA (a t)
  let b' (t : I) := ιH (b t)
  have ha'c : Continuous a' := ιA.continuous.comp ha
  have hb'c : Continuous b' := ιH.continuous.comp hb
  obtain ⟨X, Z, Q, hX, hZ, hQ, hXe, hZe, hCenter, hAe⟩ :=
    exists_measurable_centeredCylindricalPair_family hW a' b' ha'c hb'c
  have hXc (t : I) : (fun ω => X (t, ω)) =ᵐ[P] hW.noiseConn.cylindricalIntegration (a t) := by
    filter_upwards [hXe t] with ω h
    rw [h, hW.cylindricalIntegration_connectionEmbedding]
  have hZc (t : I) : (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (b t) := by
    filter_upwards [hZe t] with ω h
    rw [h, hW.cylindricalIntegration_higgsEmbedding]
  have hMean (t : I) : (∫ ξ, X (t, ξ) * Z (t, ξ) ∂P) = 0 :=
    (integral_congr_ae ((hXc t).mul (hZc t))).trans
      (hW.integral_mul_cylindricalIntegration_connection_higgs (a t) (b t))
  have hProd (t : I) (ω : Ω) : Q (t, ω) = X (t, ω) * Z (t, ω) := by
    rw [hCenter, hMean, sub_zero]
  -- exact loss bookkeeping
  let A := C₁ * Real.exp (2 * LA * J) * (1 + LA * W) ^ 2
  let G := C₂ * (1 + LH ^ 2 * weightedCurvature01L2Sq S B 0 T)
  let D := Real.exp (LA * J) * (1 + LA * W) * (1 + LH * W)
  let R₁ := 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)
  let R₂ := 16 * (N₂ ^ 2)⁻¹
  let R := min R₁ R₂
  let Ctime := Real.sqrt 2 * ((N₂ / max M N₁) * ‖u‖ * ‖v‖ *
    (Real.sqrt C₁ * Real.sqrt C₂ * D))
  obtain ⟨_, _, _, _, _, hFull, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  have hLA : 0 ≤ LA := by dsimp only [LA]; positivity
  have hLH : 0 ≤ LH := by dsimp only [LH]; positivity
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  have hWsq : W ^ 2 = weightedCurvature01L2Sq S B 0 T := Real.sq_sqrt hFull
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hCtime : 0 ≤ Ctime := by dsimp only [Ctime, D]; positivity
  have hCoef : Real.sqrt A * Real.sqrt G ≤ Real.sqrt C₁ * Real.sqrt C₂ * D := by
    have hGW : G = C₂ * (1 + LH ^ 2 * W ^ 2) := by dsimp only [G]; rw [hWsq]
    rw [hGW]
    exact sqrt_connectionHiggsWick_loss_mul_le hC₁.le hC₂.le hLA hLH hW₀
  have hNorm (t : I) : ‖hW.centeredPairLp (a' t) (b' t)‖ ≤ Ctime := by
    obtain ⟨a₀, haRow, hArow⟩ :=
      hDuhamel S hI hκ hT hpA hqA k hρ hSmooth hχ hSupp ε hM hN₁ t t.2 x u
    have haEq : a₀ = a t := Subtype.ext (Lp.ext (haRow.trans (ha' t).symm))
    rw [haEq] at hArow
    have hGrow := hGradient S hI hκ hT hpH hρ hχ hSupp ε hN₂ t t.2 j x v (b t) (hb' t)
    have hNormA : ‖a' t‖ ≤ ‖u‖ * (Real.sqrt A / max M N₁) := by
      rw [show ‖a' t‖ = ‖a t‖ from ιA.norm_map (a t)]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, div_pow, Real.sq_sqrt hA]
      exact hArow
    have hNormB : ‖b' t‖ ≤ ‖v‖ * (Real.sqrt G * N₂) := by
      rw [show ‖b' t‖ = ‖b t‖ from ιH.norm_map (b t)]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hG]
      exact hGrow
    apply (norm_centeredPairLp_le_row_norms hW (a' t) (b' t)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (‖u‖ * (Real.sqrt A / max M N₁)) * (‖v‖ * (Real.sqrt G * N₂)) :=
        mul_le_mul hNormA hNormB (norm_nonneg _) (by positivity)
      _ = (N₂ / max M N₁) * ‖u‖ * ‖v‖ * (Real.sqrt A * Real.sqrt G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (by positivity)
  refine ⟨a, b, X, Z, Q, ha, hb, hX, hZ, hQ, ha', hb', hXc, hZc, hMean, hProd, hAe, ?_, ?_⟩
  · intro t p hp
    have hPoint : eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Ctime) := by
      rw [eLpNorm_congr_ae (hAe t)]
      exact (hW.eLpNorm_le_of_mem_secondChaos (hW.centeredPairLp_mem_secondChaos _ _) hp).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hNorm t) (by positivity)))
    refine ⟨memLp_iff.2 (hPoint.trans_lt ENNReal.ofReal_lt_top), hPoint.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 192 * p * Ctime := mul_le_mul_of_nonneg_right (by linarith only [hp]) hCtime
      _ = _ := by dsimp only [Ctime, D]; ring
  · have hR : 0 ≤ R := by dsimp only [R, R₁, R₂]; positivity
    have hSupp₁ (t : I) := ae_cylindricalIntervalClosureMap_zero
      (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)) (a t) _
      (ae_closedTest_zero_outside_lag (ha' t) (R := R₁) (fun s y hs =>
        derivativeDuhamelCurvatureKernel_eq_zero_outside_lag S B pA qA k ρ hSupp ε
          hM hN₁ y x (fun ht => (not_le_of_gt hs) ht.2)))
    have hSupp₂ (t : I) := ae_cylindricalIntervalClosureMap_zero
      (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)) (b t) _
      (ae_closedTest_zero_outside_lag (hb' t) (R := R₂) (fun s y hs =>
        lagLocalized_eq_zero_of_lag_upper (higgsTerminalGradientKernel S B pH j)
          hSupp ρ ε hN₂ x y hs))
    have hOrth : ∀ s t : I, R < |(t : ℝ) - s| →
        inner ℝ (hW.centeredPairLp (a' s) (b' s)) (hW.centeredPairLp (a' t) (b' t)) = 0 :=
      inner_centeredPairLp_eq_zero_of_separated hW a' b' hSupp₁ hSupp₂
    intro l r hl hlr hr f
    obtain ⟨hInt, hMom⟩ := hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport
      hI.1.1.le hR hCtime (fun t => hW.centeredPairLp (a' t) (b' t))
      (continuous_centeredPairLp_of_continuous hW ha'c hb'c)
      (fun t => hW.centeredPairLp_mem_secondChaos (a' t) (b' t)) hQ hAe hNorm hOrth hl hlr hr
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

end MixedMoment

/-- The square roots of the connection-gradient and Higgs-Duhamel squared-mass factors. -/
private theorem sqrt_connectionGradientHiggsDuhamelWick_loss_mul_le
    {C₁ C₂ LA LH J U W : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLA : 0 ≤ LA) (hLH : 0 ≤ LH) (hU : 0 ≤ U) (hW : 0 ≤ W) :
    Real.sqrt (C₂ * Real.exp (4 * LA * J) * (1 + (LA * U) ^ 2)) *
        Real.sqrt (C₁ * (1 + LH * W) ^ 2) ≤
      Real.sqrt C₁ * Real.sqrt C₂ *
        (Real.exp (2 * LA * J) * (1 + LA * U) * (1 + LH * W)) := by
  have hE : Real.sqrt (Real.exp (4 * LA * J)) = Real.exp (2 * LA * J) := by
    rw [show 4 * LA * J = 2 * LA * J + 2 * LA * J by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_nonneg _)]
  have h₁ : Real.sqrt (C₂ * Real.exp (4 * LA * J) * (1 + (LA * U) ^ 2)) =
      Real.sqrt C₂ * Real.exp (2 * LA * J) * Real.sqrt (1 + (LA * U) ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hC₂ (Real.exp_nonneg _)), Real.sqrt_mul hC₂, hE]
  have h₂ : Real.sqrt (1 + (LA * U) ^ 2) ≤ 1 + LA * U := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + (LA * U) ^ 2)]
    nlinarith only [mul_nonneg hLA hU]
  have h₃ : Real.sqrt (C₁ * (1 + LH * W) ^ 2) = Real.sqrt C₁ * (1 + LH * W) := by
    rw [Real.sqrt_mul hC₁, Real.sqrt_sq (by positivity)]
  rw [h₁, h₃]
  calc
    _ ≤ (Real.sqrt C₂ * Real.exp (2 * LA * J) * (1 + LA * U)) *
        (Real.sqrt C₁ * (1 + LH * W)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity))
        (by positivity)
    _ = _ := by ring

section ReverseMixedMoment

variable [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The reverse mixed orientation: the actual connection terminal-gradient row and the actual
Higgs-Duhamel row tested against the same full Wiener noise: zero-mean product, sharp
fixed-time moment and interval moment with the bandwidth `max (min M N₁) N₂`. -/
theorem exists_connectionGradientHiggsDuhamelWick_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      ∀ (hI : IsInitialClassFlow S κ T A₀ B), κ < 1 → T ≤ 1 →
      ∀ {pA : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {qA : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        {pH : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel S.bracket T B pA → IsCovHeatKernelCurv S S.bracket T B qA →
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B pH →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let LA := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let LH := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let U := ∫ r in 0..T, Real.sqrt r * (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖)
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ (x : Torus2) (k j : Fin 2) (u : OneFormVal 𝔤) (v : V),
        let I := Icc (0 : ℝ) T
        let K₁ (t : I) :=
          lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B qA j) ρ χ ε N₂ t x
        let K₂ (t : I) (s : ℝ) (y : Torus2) :=
          derivativeDuhamelHiggsKernel S B pH k ρ χ ε M N₁ s y t x
        ∃ (a : I → cylindricalIntervalClosure (OneFormVal 𝔤))
          (b : I → cylindricalIntervalClosure V) (X Z Q : I × Ω → ℝ),
          Continuous a ∧ Continuous b ∧ Measurable X ∧ Measurable Z ∧ Measurable Q ∧
          (∀ t, (a t : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₁ t z.1 z.2).adjoint u)) ∧
          (∀ t, (b t : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) (t : ℝ)).indicator (fun z => (K₂ t z.1 z.2).adjoint v)) ∧
          (∀ t, (fun ω => X (t, ω)) =ᵐ[P] hW.noiseConn.cylindricalIntegration (a t)) ∧
          (∀ t, (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (b t)) ∧
          (∀ t, (∫ ξ, X (t, ξ) * Z (t, ξ) ∂P) = 0) ∧
          (∀ t ω, Q (t, ω) = X (t, ω) * Z (t, ω)) ∧
          (∀ t, (fun ω => Q (t, ω)) =ᵐ[P] hW.centeredPairLp
            (cylindricalIntervalClosureMap (connectionNoiseEmbedding (V := V)) (a t))
            (cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤)) (b t))) ∧
          (∀ (t : I) (p : ℝ), 1 ≤ p →
            MemLp (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ∧
            eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (C * p * (Real.exp (2 * LA * J) * (1 + LA * U) * (1 + LH * W)) *
                (N₂ / max M N₁) * ‖u‖ * ‖v‖)) ∧
          ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ T →
            let f (t : ℝ) (ω : Ω) := Q (projIcc (0 : ℝ) T hI.1.1.le t, ω)
            (∀ᵐ ω ∂P, IntervalIntegrable (fun t => f t ω) volume l r) ∧
              ∀ p : ℝ, 1 ≤ p →
                MemLp (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ∧
                eLpNorm (fun ω => ∫ t in l..r, f t ω) (ENNReal.ofReal p) P ≤
                  ENNReal.ofReal (C * p * (Real.exp (2 * LA * J) * (1 + LA * U) * (1 + LH * W)) *
                    (Real.sqrt (r - l) * min (Real.sqrt (r - l)) (max (min M N₁) N₂)⁻¹) *
                    (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
  obtain ⟨C₁, hC₁, hDuhamel⟩ := exists_norm_sq_closed_derivativeDuhamelHiggs_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hGradient⟩ :=
    exists_norm_sq_closed_lagLocalizedCurvatureGradient_test_le_fullInterval
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨192 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT pA qA pH hpA hqA hpH hW LA LH J U W
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ x k j u v I K₁ K₂
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  -- actual rows: keep the two companions discarded by the forward orientation
  obtain ⟨-, a, -, ha, -, ha'⟩ := hI.exists_continuous_derivativeDuhamelWick_inputs
    hκ hT hpA hqA hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j (0 : OneFormVal 𝔤) u
  obtain ⟨b, -, hb, -, hb', -⟩ := hI.exists_continuous_derivativeDuhamelHiggsWick_inputs
    hW hκ hT hpH hρ hSmooth hχ hSupp ε hM hN₁ hN₂ x k j v (0 : V)
  -- lift both rows into the original noise
  let ιA := cylindricalIntervalClosureMap (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V))
  let ιH := cylindricalIntervalClosureMap (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V))
  let a' (t : I) := ιA (a t)
  let b' (t : I) := ιH (b t)
  have ha'c : Continuous a' := ιA.continuous.comp ha
  have hb'c : Continuous b' := ιH.continuous.comp hb
  obtain ⟨X, Z, Q, hX, hZ, hQ, hXe, hZe, hCenter, hAe⟩ :=
    exists_measurable_centeredCylindricalPair_family hW a' b' ha'c hb'c
  have hXc (t : I) : (fun ω => X (t, ω)) =ᵐ[P] hW.noiseConn.cylindricalIntegration (a t) := by
    filter_upwards [hXe t] with ω h
    rw [h, hW.cylindricalIntegration_connectionEmbedding]
  have hZc (t : I) : (fun ω => Z (t, ω)) =ᵐ[P] hW.noiseHiggs.cylindricalIntegration (b t) := by
    filter_upwards [hZe t] with ω h
    rw [h, hW.cylindricalIntegration_higgsEmbedding]
  have hMean (t : I) : (∫ ξ, X (t, ξ) * Z (t, ξ) ∂P) = 0 :=
    (integral_congr_ae ((hXc t).mul (hZc t))).trans
      (hW.integral_mul_cylindricalIntegration_connection_higgs (a t) (b t))
  have hProd (t : I) (ω : Ω) : Q (t, ω) = X (t, ω) * Z (t, ω) := by
    rw [hCenter, hMean, sub_zero]
  -- exact loss bookkeeping
  let G := C₂ * Real.exp (4 * LA * J) * (1 + (LA * U) ^ 2)
  let A := C₁ * (1 + LH * W) ^ 2
  let D := Real.exp (2 * LA * J) * (1 + LA * U) * (1 + LH * W)
  let R₁ := 16 * (N₂ ^ 2)⁻¹
  let R₂ := 16 * ((M ^ 2)⁻¹ + (N₁ ^ 2)⁻¹)
  let R := min R₁ R₂
  let Ctime := Real.sqrt 2 * ((N₂ / max M N₁) * ‖u‖ * ‖v‖ *
    (Real.sqrt C₁ * Real.sqrt C₂ * D))
  obtain ⟨_, _, _, _, hU, _, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  change 0 ≤ U at hU
  have hLA : 0 ≤ LA := by dsimp only [LA]; positivity
  have hLH : 0 ≤ LH := by dsimp only [LH]; positivity
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hCtime : 0 ≤ Ctime := by dsimp only [Ctime, D]; positivity
  have hCoef : Real.sqrt G * Real.sqrt A ≤ Real.sqrt C₁ * Real.sqrt C₂ * D :=
    sqrt_connectionGradientHiggsDuhamelWick_loss_mul_le hC₁.le hC₂.le hLA hLH hU hW₀
  have hNorm (t : I) : ‖hW.centeredPairLp (a' t) (b' t)‖ ≤ Ctime := by
    obtain ⟨a₀, haRow, hArow⟩ :=
      hGradient S hI hκ hT hqA hρ hSmooth hχ hSupp ε hN₂ t t.2 j x u
    have haEq : a₀ = a t := Subtype.ext (Lp.ext (haRow.trans (ha' t).symm))
    rw [haEq] at hArow
    have hBrow := hDuhamel S hI hκ hT hpH k hρ hχ hSupp ε hM hN₁ t t.2 x v (b t) (hb' t)
    have hNormA : ‖a' t‖ ≤ ‖u‖ * (Real.sqrt G * N₂) := by
      rw [show ‖a' t‖ = ‖a t‖ from ιA.norm_map (a t)]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt hG]
      exact hArow
    have hNormB : ‖b' t‖ ≤ ‖v‖ * (Real.sqrt A / max M N₁) := by
      rw [show ‖b' t‖ = ‖b t‖ from ιH.norm_map (b t)]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, div_pow, Real.sq_sqrt hA]
      exact hBrow
    apply (norm_centeredPairLp_le_row_norms hW (a' t) (b' t)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (‖u‖ * (Real.sqrt G * N₂)) * (‖v‖ * (Real.sqrt A / max M N₁)) :=
        mul_le_mul hNormA hNormB (norm_nonneg _) (by positivity)
      _ = (N₂ / max M N₁) * ‖u‖ * ‖v‖ * (Real.sqrt G * Real.sqrt A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (by positivity)
  refine ⟨a, b, X, Z, Q, ha, hb, hX, hZ, hQ, ha', hb', hXc, hZc, hMean, hProd, hAe, ?_, ?_⟩
  · intro t p hp
    have hPoint : eLpNorm (fun ω => Q (t, ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (24 * p * Ctime) := by
      rw [eLpNorm_congr_ae (hAe t)]
      exact (hW.eLpNorm_le_of_mem_secondChaos (hW.centeredPairLp_mem_secondChaos _ _) hp).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hNorm t) (by positivity)))
    refine ⟨memLp_iff.2 (hPoint.trans_lt ENNReal.ofReal_lt_top), hPoint.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 192 * p * Ctime := mul_le_mul_of_nonneg_right (by linarith only [hp]) hCtime
      _ = _ := by dsimp only [Ctime, D]; ring
  · have hR : 0 ≤ R := by dsimp only [R, R₁, R₂]; positivity
    have hSupp₁ (t : I) := ae_cylindricalIntervalClosureMap_zero
      (connectionNoiseEmbedding (𝔤 := 𝔤) (V := V)) (a t) _
      (ae_closedTest_zero_outside_lag (ha' t) (R := R₁) (fun s y hs =>
        lagLocalized_eq_zero_of_lag_upper (curvatureTerminalGradientKernel S B qA j)
          hSupp ρ ε hN₂ x y hs))
    have hSupp₂ (t : I) := ae_cylindricalIntervalClosureMap_zero
      (higgsNoiseEmbedding (𝔤 := 𝔤) (V := V)) (b t) _
      (ae_closedTest_zero_outside_lag (hb' t) (R := R₂) (fun s y hs =>
        derivativeDuhamelHiggsKernel_eq_zero_outside_lag S B pH k ρ hSupp ε
          hM hN₁ y x (fun ht => (not_le_of_gt hs) ht.2)))
    have hOrth : ∀ s t : I, R < |(t : ℝ) - s| →
        inner ℝ (hW.centeredPairLp (a' s) (b' s)) (hW.centeredPairLp (a' t) (b' t)) = 0 :=
      inner_centeredPairLp_eq_zero_of_separated hW a' b' hSupp₁ hSupp₂
    intro l r hl hlr hr f
    obtain ⟨hInt, hMom⟩ := hW.intervalIntegral_eLpNorm_le_of_secondChaos_covarianceSupport
      hI.1.1.le hR hCtime (fun t => hW.centeredPairLp (a' t) (b' t))
      (continuous_centeredPairLp_of_continuous hW ha'c hb'c)
      (fun t => hW.centeredPairLp_mem_secondChaos (a' t) (b' t)) hQ hAe hNorm hOrth hl hlr hr
    refine ⟨hInt, fun p hp => ⟨(hMom p hp).1, (hMom p hp).2.trans ?_⟩⟩
    let width := (max (min M N₁) N₂)⁻¹
    have hWidth : 2 * R ≤ 64 * width ^ 2 := by
      rw [show width ^ 2 = (max (min M N₁) N₂ ^ 2)⁻¹ by dsimp only [width]; rw [inv_pow],
        show R = min R₂ R₁ from min_comm R₁ R₂]
      exact derivativeDuhamelWick_two_lagWidths_le hM hN₁ hN₂
    have hGain := sqrt_covariance_time_width_le (sub_nonneg.2 hlr) hR
      (show 0 ≤ width by dsimp only [width]; positivity) hWidth
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 24 * p * ((8 * Real.sqrt (r - l) * min (Real.sqrt (r - l)) width) * Ctime) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGain hCtime) (by positivity)
      _ = _ := by dsimp only [Ctime, D, width]; ring

end ReverseMixedMoment

end YangMillsGlobal

end
