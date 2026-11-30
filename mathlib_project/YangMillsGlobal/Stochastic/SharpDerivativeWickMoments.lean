/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.SharpDerivativeBandRows

/-! # Fixed-time Wick bounds with the actual curvature losses -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology NNReal

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The square roots of the two curvature-band squared-mass factors
have total exponential loss `exp (3 * L * J)`. -/
theorem sqrt_derivativeWick_loss_mul_le
    {C₁ C₂ L J W U : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hU : 0 ≤ U) :
    Real.sqrt (C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2) *
        Real.sqrt (C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)) ≤
      Real.sqrt C₁ * Real.sqrt C₂ *
        (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) := by
  have sqrtExp (x : ℝ) : Real.sqrt (Real.exp (2 * x)) = Real.exp x := by
    have h : Real.exp (2 * x) = (Real.exp x) ^ 2 := by
      rw [show (2 : ℝ) * x = x + x by ring, Real.exp_add, pow_two]
    rw [h, Real.sqrt_sq (Real.exp_nonneg _)]
  have hExp₁ : Real.sqrt (Real.exp (2 * L * J)) = Real.exp (L * J) := by
    rw [show (2 : ℝ) * L * J = 2 * (L * J) by ring]
    exact sqrtExp _
  have hExp₂ : Real.sqrt (Real.exp (4 * L * J)) = Real.exp (2 * L * J) := by
    rw [show (4 : ℝ) * L * J = 2 * (2 * L * J) by ring]
    exact sqrtExp _
  have hS₁ : Real.sqrt (C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2) =
      Real.sqrt C₁ * Real.exp (L * J) * (1 + L * W) := by
    rw [Real.sqrt_mul (mul_nonneg hC₁ (Real.exp_nonneg _)), Real.sqrt_mul hC₁,
      hExp₁, Real.sqrt_sq (show 0 ≤ 1 + L * W by positivity)]
  have hS₂ : Real.sqrt (C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)) =
      Real.sqrt C₂ * Real.exp (2 * L * J) * Real.sqrt (1 + (L * U) ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hC₂ (Real.exp_nonneg _)), Real.sqrt_mul hC₂, hExp₂]
  have hDer : Real.sqrt (1 + (L * U) ^ 2) ≤ 1 + L * U := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + (L * U) ^ 2)]
    nlinarith only [mul_nonneg hL hU]
  have hExp₃ : Real.exp (L * J) * Real.exp (2 * L * J) = Real.exp (3 * L * J) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hS₁, hS₂]
  calc
    _ ≤ (Real.sqrt C₁ * Real.exp (L * J) * (1 + L * W)) *
        (Real.sqrt C₂ * Real.exp (2 * L * J) * (1 + L * U)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDer (by positivity)) (by positivity)
    _ = _ := by rw [← hExp₃]; ring

/-- The common loss from L8368–8372 bounds the curvature factors once
its exponential coefficient dominates `L`. Here `Ppert` majorizes
the two unweighted perturbative norm components and `Qweighted`
is the nonnegative additional weighted term. -/
theorem derivativeWick_loss_le_commonLoss_cube
    {L C₀ J W U Ppert Qweighted : ℝ} (hL : 0 ≤ L) (hLC : L ≤ C₀)
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hWP : W ≤ Ppert) (hUP : U ≤ Ppert) (hQ : 0 ≤ Qweighted) :
    Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U) ≤
      (max 1 L) ^ 2 * (Real.exp (C₀ * J) * (1 + Ppert + Qweighted) ^ 100) ^ 3 := by
  let R := 1 + Ppert + Qweighted
  let A := max 1 L
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [hW.trans hWP, hQ]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hFac {x : ℝ} (hx : 0 ≤ x) (hxP : x ≤ Ppert) : 1 + L * x ≤ A * R := by
    calc
      _ ≤ A + A * (Ppert + Qweighted) :=
        add_le_add (le_max_left _ _)
          (mul_le_mul (le_max_right _ _) (hxP.trans (le_add_of_nonneg_right hQ)) hx hA)
      _ = _ := by dsimp only [R]; ring
  have hExp : Real.exp (3 * L * J) ≤ Real.exp (C₀ * J) ^ 3 := by
    rw [← Real.exp_nat_mul (C₀ * J) 3]
    apply Real.exp_le_exp.2
    rw [show (3 : ℝ) * L * J = 3 * (L * J) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLC hJ) (by norm_num)
  have hPow : R ^ 2 ≤ (R ^ 100) ^ 3 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hR (by norm_num)
  change _ ≤ A ^ 2 * (Real.exp (C₀ * J) * R ^ 100) ^ 3
  calc
    _ ≤ Real.exp (C₀ * J) ^ 3 * (A * R) * (A * R) :=
      mul_le_mul
        (mul_le_mul hExp (hFac hW hWP) (by positivity) (by positivity))
        (hFac hU hUP) (by positivity) (by positivity)
    _ = A ^ 2 * Real.exp (C₀ * J) ^ 3 * R ^ 2 := by ring
    _ ≤ A ^ 2 * Real.exp (C₀ * J) ^ 3 * (R ^ 100) ^ 3 :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The two actual band coefficients are absorbed by the cube of the
common loss under the coefficient and perturbative norm comparisons. -/
theorem sqrt_derivativeWick_loss_mul_le_commonLoss_cube
    {C₁ C₂ L C₀ J W U Ppert Qweighted : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hL : 0 ≤ L) (hLC : L ≤ C₀) (hJ : 0 ≤ J) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hWP : W ≤ Ppert) (hUP : U ≤ Ppert) (hQ : 0 ≤ Qweighted) :
    Real.sqrt (C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2) *
        Real.sqrt (C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)) ≤
      Real.sqrt C₁ * Real.sqrt C₂ * (max 1 L) ^ 2 *
        (Real.exp (C₀ * J) * (1 + Ppert + Qweighted) ^ 100) ^ 3 := by
  calc
    _ ≤ Real.sqrt C₁ * Real.sqrt C₂ *
        (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) :=
      sqrt_derivativeWick_loss_mul_le hC₁ hC₂ hL hW hU
    _ ≤ _ := by
      rw [mul_assoc (Real.sqrt C₁ * Real.sqrt C₂)]
      exact mul_le_mul_of_nonneg_left (derivativeWick_loss_le_commonLoss_cube
        hL hLC hJ hW hU hWP hUP hQ) (by positivity)

/-- For the actual full-interval curvature losses the flow itself supplies
all nonnegativity premises on the curvature integrals. -/
theorem IsInitialClassFlow.sqrt_derivativeWick_loss_mul_le_commonLoss_cube
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B) (hκ : κ < 1)
    {C₁ C₂ C₀ Ppert Qweighted : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
    let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
    let U := ∫ r in 0..T, Real.sqrt r * (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖)
    L ≤ C₀ → W ≤ Ppert → U ≤ Ppert → 0 ≤ Qweighted →
      Real.sqrt (C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2) *
          Real.sqrt (C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)) ≤
        Real.sqrt C₁ * Real.sqrt C₂ * (max 1 L) ^ 2 *
          (Real.exp (C₀ * J) * (1 + Ppert + Qweighted) ^ 100) ^ 3 := by
  intro L J W U hLC hWP hUP hQ
  obtain ⟨_, _, _, hJ, hU, _, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  exact YangMillsGlobal.sqrt_derivativeWick_loss_mul_le_commonLoss_cube hC₁ hC₂
    (by dsimp only [L]; positivity) hLC hJ (Real.sqrt_nonneg _) hU hWP hUP hQ


section SharpFixedTimeWick

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The two sharp deterministic rows give the centered same-noise
fixed-time estimate for arbitrary one-form scalar tests. -/
theorem exists_lagLocalized_derivativeDuhamel_wick_eLpNorm_le_fullInterval :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {κ T : ℝ}
      {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
      ∀ {p₀ : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤}
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernel S.bracket T B p₀ → IsCovHeatKernelCurv S S.bracket T B q →
      ∀ (hW : IsCylindricalWiener 𝓕 P w),
      let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
      let J := ∫ r in 0..T, ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
      let W := Real.sqrt (weightedCurvature01L2Sq S B 0 T)
      let U := ∫ r in 0..T, Real.sqrt r * (⨆ z : Torus2, ‖covDivCurvature S (B r) z‖)
      ∀ {ρ χ : ℝ → ℝ}, ρ ∈ mollifierClass → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
        ∀ (ε : ℝ) {M N₁ N₂ : ℝ}, 0 < M → 0 < N₁ → 0 < N₂ →
        ∀ t ∈ Icc 0 T, ∀ (x : Torus2) (k j : Fin 2) (u v : OneFormVal 𝔤),
        let K₁ (r : ℝ) (y : Torus2) :=
          derivativeDuhamelCurvatureKernel S B p₀ q k ρ χ ε M N₁ r y t x
        let K₂ := lagLocalizedCovariantHeatKernel (curvatureTerminalGradientKernel S B q j)
          ρ χ ε N₂ t x
        ∃ a b : cylindricalIntervalClosure (OneFormVal 𝔤),
          ((a : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K₁ z.1 z.2).adjoint u)) ∧
          ((b : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            (Prod.fst ⁻¹' Ioc (0 : ℝ) t).indicator (fun z => (K₂ z.1 z.2).adjoint v)) ∧
          let Z (ω : Ω) := hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
            ∫ ω', hW.cylindricalIntegration a ω' * hW.cylindricalIntegration b ω' ∂P
          ∀ {p : ℝ}, 1 ≤ p →
            MemLp Z (ENNReal.ofReal p) P ∧
            eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal
              (C * p * (Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)) *
                (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
  obtain ⟨C₁, hC₁, hDuhamel⟩ := exists_norm_sq_closed_derivativeDuhamel_test_le_fullInterval
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨C₂, hC₂, hGradient⟩ :=
    exists_norm_sq_closed_lagLocalizedCurvatureGradient_test_le_fullInterval
      (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨24 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂, by positivity, ?_⟩
  intro S κ T A₀ B hI hκ hT p₀ q hp₀ hq hW L J W U
    ρ χ hρ hSmooth hχ hSupp ε M N₁ N₂ hM hN₁ hN₂ t ht x k j u v K₁ K₂
  obtain ⟨a, ha, haSq⟩ :=
    hDuhamel S hI hκ hT hp₀ hq k hρ hSmooth hχ hSupp ε hM hN₁ t ht x u
  obtain ⟨b, hb, hbSq⟩ :=
    hGradient S hI hκ hT hq hρ hSmooth hχ hSupp ε hN₂ t ht j x v
  refine ⟨a, b, ha, hb, ?_⟩
  intro Z p hp
  let A := C₁ * Real.exp (2 * L * J) * (1 + L * W) ^ 2
  let G := C₂ * Real.exp (4 * L * J) * (1 + (L * U) ^ 2)
  let D := Real.exp (3 * L * J) * (1 + L * W) * (1 + L * U)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  obtain ⟨_, _, _, _, hU, _, _⟩ := hI.curvatureLoss_le_fullInterval hκ
  change 0 ≤ U at hU
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hMax : 0 < max M N₁ := hM.trans_le (le_max_left _ _)
  have hNormA : ‖a‖ ≤ ‖u‖ * (Real.sqrt A / max M N₁) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, div_pow, Real.sq_sqrt hA]
    exact haSq
  have hNormB : ‖b‖ ≤ ‖v‖ * (Real.sqrt G * N₂) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hG]
    exact hbSq
  have hCoef : Real.sqrt A * Real.sqrt G ≤ Real.sqrt C₁ * Real.sqrt C₂ * D :=
    sqrt_derivativeWick_loss_mul_le hC₁.le hC₂.le hL hW₀ hU
  have hRows : ‖a‖ * ‖b‖ ≤ (N₂ / max M N₁) * ‖u‖ * ‖v‖ *
      (Real.sqrt C₁ * Real.sqrt C₂ * D) := by
    calc
      _ ≤ (‖u‖ * (Real.sqrt A / max M N₁)) * (‖v‖ * (Real.sqrt G * N₂)) :=
        mul_le_mul hNormA hNormB (norm_nonneg _) (by positivity)
      _ = (N₂ / max M N₁) * ‖u‖ * ‖v‖ * (Real.sqrt A * Real.sqrt G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (by positivity)
  have he (ω : Ω) : Z ω = hW.cylindricalIntegration a ω * hW.cylindricalIntegration b ω -
      inner ℝ a b := by
    dsimp only [Z]
    rw [hW.integral_mul_cylindricalIntegration]
  have hLp : eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal
      ((24 * Real.sqrt 2 * Real.sqrt C₁ * Real.sqrt C₂) * p * D *
        (N₂ / max M N₁) * ‖u‖ * ‖v‖) := by
    rw [eLpNorm_congr_ae (ae_of_all _ he)]
    apply (hW.eLpNorm_centeredCylindricalPair_le a b hp).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 24 * p * (Real.sqrt 2 * ((N₂ / max M N₁) * ‖u‖ * ‖v‖ *
          (Real.sqrt C₁ * Real.sqrt C₂ * D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRows (Real.sqrt_nonneg _))
          (by positivity)
      _ = _ := by ring
  exact ⟨memLp_iff.2 (hLp.trans_lt ENNReal.ofReal_lt_top), hLp⟩

end SharpFixedTimeWick


end YangMillsGlobal
