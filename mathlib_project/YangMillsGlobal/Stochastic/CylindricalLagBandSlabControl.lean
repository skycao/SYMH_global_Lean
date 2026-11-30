/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabNegHolder
public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabSpaceMoments

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # First moments of the physical regulated lag-band majorants -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The actual regulated band's time-uniform negative Hölder norm has a
measurable majorant with a first moment decaying as `N^(-κ/4)`. The positive
slab's endpoints and the regularization scale do not enter the constant
(TeX L11558–11571). -/
theorem eventually_exists_lagBand_slab_negHolder_majorant (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {κ : ℝ}, 0 < κ → κ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → T ≤ 1 → 0 < a → a ≤ b → b ≤ T →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N : ℝ}, 0 < ε → 1 ≤ N → ∀ (_hW : IsCylindricalWiener 𝓕 P W),
          ∀ {U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤}, Measurable U →
            ∀ (hCont : ∀ ω, Continuous fun p => U (p, ω)),
            (∀ (p : Icc a b × Torus2), ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral (W ω)
              (lagLocalizedCovariantHeatKernel q ρ χ ε N p.1 p.2) s p.1)
              (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) →
            ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
              (∀ ω (t : Icc a b),
                let f : C(Torus2, OneFormVal 𝔤) :=
                  ⟨fun x => U ((t, x), ω), (hCont ω).comp (continuous_const.prodMk continuous_id)⟩
                negHolderNorm (-κ) (torusContinuousTestDual f) ≤ D ω) ∧
              (∫⁻ ω, D ω ∂P) ≤ ENNReal.ofReal (C * M.toReal * N ^ (-κ / 4)) := by
  obtain ⟨K, hK, hBox⟩ := exists_eLpNorm_iSup_terminalSlab_torus_le_dyadic_decay (P := P)
  filter_upwards [eventually_slabLagBandHeatTest_point_and_time_moments
      (P := P) (𝓕 := 𝓕) (W := W) S,
    eventually_slabLagBandHeatTest_space_moments (P := P) (𝓕 := 𝓕) (W := W) S] with C₀ hTmom hSmom
  intro χ hχsmooth hχ hSupp κ hκ hκ₁
  obtain ⟨Ct, hCt, hTime⟩ := hTmom.2 hχsmooth hχ hSupp
  obtain ⟨Cs, hCs, hSpace⟩ := hSmom.2 hχsmooth hχ hSupp
  let Cm := max Ct Cs
  have hCm : 0 < Cm := hCt.trans_le (le_max_left _ _)
  let p := 8 / κ
  have hp₈ : 8 ≤ p := (le_div_iff₀ hκ).2 (by linarith only [hκ₁])
  have hp₂ : 2 ≤ p := (by norm_num : (2 : ℝ) ≤ 8).trans hp₈
  have hp₁ : 1 ≤ p := one_le_two.trans hp₂
  let α := κ / 8
  have hα : 0 < α := by dsimp only [α]; positivity
  let bα : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-α)
  let G := bα * (1 - bα)⁻¹
  have hbα : bα < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hG : G ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hbα.le)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hbα).ne')
  let d := Module.finrank ℝ (OneFormVal 𝔤)
  let F := ENNReal.ofReal ((2 : ℝ) ^ (κ / 2)) * (d : ℝ≥0∞) * G
  have hF : F ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top d)) hG
  let C := (F.toReal + 1) * K * Real.sqrt (p + 2) * Cm
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro T a b A₀ B hI hT ha hab hbT q hq M
  obtain ⟨hM, hTime⟩ := hTime hI hκ₁ hT ha hab hbT hq
  obtain ⟨_, hSpace⟩ := hSpace hI hκ₁ hT ha hab hbT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N hε hN hW U hU hCont hLim
  have hT₀ : 0 < T := (ha.trans_le hab).trans_le hbT
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp₁
  let R := cylindricalDyadicRadius 1
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  let A := Real.sqrt (p + 2) * (Cm * M.toReal)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let B₀ := K * A * N ^ (-κ / 4)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hRadius (m : ℕ) : 0 < R m := cylindricalDyadicRadius_pos one_pos m
  have hBound (i : Fin d) (m : ℕ) :
      let Y (ω : Ω) := ENNReal.ofReal (R m ^ (κ / 2)) *
        ⨆ z : Icc a b × Torus2, ‖slabLagBandHeatTest U (hRadius m) (e i) (z, ω)‖ₑ
      AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
        ENNReal.ofReal B₀ * ENNReal.ofReal (R m) ^ α := by
    intro Y
    let r := R m
    have hr : 0 < r := hRadius m
    have hr₁ : r ≤ 1 := by
      have h := two_mul_cylindricalDyadicRadius_le one_pos m
      dsimp only [r, R] at hr ⊢
      linarith only [hr, h]
    let Z := slabLagBandHeatTest U hr (e i)
    let σ := min 1 (N * Real.sqrt r)⁻¹
    have hσ : 0 ≤ σ := le_min zero_le_one (by positivity)
    let L := A * σ
    have hL : 0 ≤ L := mul_nonneg hA hσ
    have hscale {c : ℝ} (hc : c ≤ Cm) : Real.sqrt (p + 2) * (c * M.toReal * σ) ≤ L :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg) hσ)
        (Real.sqrt_nonneg _)).trans_eq (by dsimp only [L, A]; ring)
    have hUnit : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
    have hPoint (t : Icc a b) (x : Torus2) :
        eLpNorm (fun ω => Z ((t, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal L := by
      have h := (hTime hρ hε hN₀ hr hr₁ hW hU hLim x (e i)).1 t p hp₂
      simp only [hUnit, mul_one] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (hscale (le_max_left _ _)))
    have hInc (s t : Icc a b) (x y : Fin 2 → ℝ) :
        eLpNorm (fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω))
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal
            (L * (N ^ 2 * |(s : ℝ) - t| + (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r)) := by
      let f (ω : Ω) := Z ((s, torusProj x), ω) - Z ((s, torusProj y), ω)
      let g (ω : Ω) := Z ((s, torusProj y), ω) - Z ((t, torusProj y), ω)
      let δ := (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r
      let τ := N ^ 2 * |(s : ℝ) - t|
      have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
      have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) (abs_nonneg _)
      have hf : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal (L * δ) := by
        have h := hSpace hρ hε hN₀ hr hr₁ hW hU hLim s x y (e i) p hp₂
        simp only [hUnit, mul_one] at h
        exact h.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hscale (le_max_right _ _)) hδ))
      have hg : eLpNorm g (ENNReal.ofReal p) P ≤ ENNReal.ofReal (L * τ) := by
        have h := (hTime hρ hε hN₀ hr hr₁ hW hU hLim (torusProj y) (e i)).2 t s p hp₂
        simp only [hUnit, mul_one, ← mul_assoc] at h
        have hLt : Real.sqrt (p + 2) * Ct * M.toReal * σ ≤ L := by
          simpa only [mul_assoc] using hscale (le_max_left Ct Cs)
        exact h.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul hLt (min_le_right _ _) (le_min zero_le_one hτ) hL))
      have hfg : f + g = fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω) := by
        funext ω
        dsimp only [Pi.add_apply, f, g]
        ring
      rw [← hfg]
      calc
        _ ≤ eLpNorm f (ENNReal.ofReal p) P + eLpNorm g (ENNReal.ofReal p) P := eLpNorm_add_le hpE
        _ ≤ ENNReal.ofReal (L * δ) + ENNReal.ofReal (L * τ) := add_le_add hf hg
        _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg hL hδ) (mul_nonneg hL hτ)]
          congr 1
          dsimp only [δ, τ]
          ring
    obtain ⟨hY, hYb⟩ := hBox hκ hκ₁.le hN hr hr₁ hT₀ hT ha.le hab hbT hA le_rfl
      Z (measurable_slabLagBandHeatTest hU hr (e i))
        (fun ω => continuous_slabLagBandHeatTest (hCont ω) hr (e i)) hPoint hInc
    refine ⟨hY, hYb.trans_eq ?_⟩
    change ENNReal.ofReal (B₀ * r ^ α) = ENNReal.ofReal B₀ * ENNReal.ofReal r ^ α
    rw [ENNReal.ofReal_rpow_of_nonneg hr.le hα.le, ← ENNReal.ofReal_mul hB₀]
  obtain ⟨D, hD, hDom, hDint⟩ :=
    exists_negHolder_majorant_of_slabLagBandHeatTest_moments hκ hp₁ hα (ENNReal.ofReal B₀)
      U hCont (fun i m => (hBound i m).1) (fun i m => (hBound i m).2)
  refine ⟨D, hD, hDom, hDint.trans ?_⟩
  calc
    _ = F * ENNReal.ofReal B₀ := by dsimp only [F, G, bα, d]; ac_rfl
    _ = ENNReal.ofReal (F.toReal * B₀) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hF]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB₀).trans_eq ?_
      dsimp only [B₀, A, C]
      ring)

end YangMillsGlobal

end
