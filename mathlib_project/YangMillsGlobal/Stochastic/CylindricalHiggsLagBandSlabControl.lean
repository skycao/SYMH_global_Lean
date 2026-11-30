/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsTestedTerminalIncrements
public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabNegHolder

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalHiggsTestedBandMoments
import YangMillsGlobal.Stochastic.CylindricalHiggsTestedSpatialIncrements

/-! # A time-uniform negative Hölder majorant for the physical Higgs band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

/-- The actual regulated Higgs band has a measurable majorant for its
time-uniform negative Hölder norm, with first moment decaying as
`N^(-κ/4)` uniformly in the physical cutoff (TeX L11558–11571). -/
theorem eventually_exists_higgsLagBand_slab_negHolder_majorant (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
      (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∀ {κ : ℝ}, 0 < κ → κ < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → 0 < T → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N : ℝ}, 0 < ε → 1 ≤ N → IsCylindricalWiener 𝓕 P w →
            ∀ {U : (Icc (0 : ℝ) T × Torus2) × Ω → V}, Measurable U →
              ∀ (hCont : ∀ ω, Continuous fun p => U (p, ω)),
                (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) T × Torus2, (p.1 : ℝ) = 0 → U (p, ω) = 0) →
                (∀ p : Icc (0 : ℝ) T × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
                  Tendsto (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r))
                    (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) s p.1)
                    (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) →
                ∃ D : Ω → ℝ≥0∞, AEMeasurable D P ∧
                  (∀ ω (t : Icc (0 : ℝ) T),
                    let f : C(Torus2, V) :=
                      ⟨fun x => U ((t, x), ω),
                        (hCont ω).comp (continuous_const.prodMk continuous_id)⟩
                    negHolderNorm (-κ) (torusContinuousTestDual f) ≤ D ω) ∧
                  (∫⁻ ω, D ω ∂P) ≤ ENNReal.ofReal (C * M.toReal * N ^ (-κ / 4)) := by
  obtain ⟨Cp, hCp, hPoint⟩ := exists_const_tested_lagBandHiggs_heatSmoothing_moment_le
    (n := n) (𝔤 := 𝔤) (V := V) (𝓕 := 𝓕) (P := P) (w := w)
  obtain ⟨Cs, hCs, hSpace⟩ := exists_const_eLpNorm_sub_testedHiggsLagBand_space_le
    (n := n) (𝔤 := 𝔤) (V := V) (𝓕 := 𝓕) (P := P) (w := w)
  filter_upwards [eventually_eLpNorm_sub_tested_terminal_lagLocalizedHiggs_le_Icc_of_version
    (𝓕 := 𝓕) (P := P) (w := w) S] with C₀ h
  intro χ hχ hχ01 hSupp κ hκ hκ₁
  obtain ⟨Ct, hCt, hTime⟩ := h.2 hχ hχ01 hSupp
  obtain ⟨J, hJ, hMajorant⟩ :=
    exists_negHolder_majorant_of_slabLagBandHeatTest_point_and_increment (E := V) (P := P)
      hκ hκ₁.le
  let p := 8 / κ
  have hp₈ : 8 ≤ p := (le_div_iff₀ hκ).2 (by linarith only [hκ₁])
  have hp₂ : 2 ≤ p := (by norm_num : (2 : ℝ) ≤ 8).trans hp₈
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_two.trans hp₂)
  let Cm := max Ct (max Cp Cs)
  have hCm : 0 < Cm := hCt.trans_le (le_max_left _ _)
  let C := J * Real.sqrt (p + 2) * Cm
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T A₀ B hI hT₀ hT K hK M
  obtain ⟨hM, hTime⟩ := hTime hI hκ₁ hT₀ hT hK
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N hε hN hW U hU hCont hZero hLim
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hM₁ : 1 ≤ M.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM).1
    rw [ENNReal.ofReal_one]
    exact (one_le_gronwallFactor h.1 _ _ _).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
  let A := Real.sqrt (p + 2) * (Cm * M.toReal)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let UAt (t : Icc (0 : ℝ) T) (q : Torus2 × Ω) := U ((t, q.1), q.2)
  have hUAt (t : Icc (0 : ℝ) T) : Measurable (UAt t) :=
    hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hMom : ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ v : V, ‖v‖ = 1 →
      let Z := slabLagBandHeatTest U hr v
      let L := A * min 1 (N * Real.sqrt r)⁻¹
      (∀ t x, eLpNorm (fun ω => Z ((t, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal L) ∧
        ∀ (s t : Icc (0 : ℝ) T) (x y : Fin 2 → ℝ),
          eLpNorm (fun ω => Z ((s, torusProj x), ω) - Z ((t, torusProj y), ω))
            (ENNReal.ofReal p) P ≤ ENNReal.ofReal
              (L * (N ^ 2 * |(s : ℝ) - t| + (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r)) := by
    intro r hr hr₁ v hv Z L
    let σ := min 1 (N * Real.sqrt r)⁻¹
    have hσ : 0 ≤ σ := le_min zero_le_one (by positivity)
    have hL : 0 ≤ L := mul_nonneg hA hσ
    have hScale {c : ℝ} (hc : c ≤ Cm) : Real.sqrt (p + 2) * (c * M.toReal * σ) ≤ L :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg) hσ)
        (Real.sqrt_nonneg _)).trans_eq (by dsimp only [L, A, σ]; ring)
    have hScale' {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ Cm) :
        Real.sqrt (p + 2) * (c * σ) ≤ L := by
      refine (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans (hScale hc)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₀ hM₁) hσ
    have hZ0 (t : Icc (0 : ℝ) T) (ht : (t : ℝ) = 0) (x : Torus2) :
        (fun ω => Z ((t, x), ω)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hZero] with ω hω
      have hU0 (y : Torus2) : U ((t, y), ω) = 0 := hω (t, y) ht
      simp [Z, slabLagBandHeatTest, hU0]
    refine ⟨?_, ?_⟩
    · intro t x
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [eLpNorm_congr_ae (hZ0 t ht.symm x)]
        change eLpNorm (0 : Ω → ℝ) (ENNReal.ofReal p) P ≤ _
        simp only [eLpNorm_zero, zero_le]
      · let b : ℝ≥0 := ⟨t, ht.le⟩
        have hh := hPoint hI hT hK (b := b) (NNReal.coe_pos.mp ht) t.2.2 hρ hχ hχ01 hSupp
          hN₀ hW (hUAt t) (fun x => hLim (t, x) ht) hr hr₁ x v p hp₂
        simp only [hv, mul_one] at hh
        exact hh.trans (ENNReal.ofReal_le_ofReal
          (hScale' hCp.le ((le_max_left Cp Cs).trans (le_max_right _ _))))
    · intro s t x y
      let f (ω : Ω) := Z ((s, torusProj x), ω) - Z ((s, torusProj y), ω)
      let g (ω : Ω) := Z ((s, torusProj y), ω) - Z ((t, torusProj y), ω)
      let δ := (|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r
      let τ := N ^ 2 * |(s : ℝ) - t|
      have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
      have hτ : 0 ≤ τ := mul_nonneg (sq_nonneg _) (abs_nonneg _)
      have hf : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal (L * δ) := by
        rcases s.2.1.eq_or_lt with hs | hs
        · have hEq : f =ᵐ[P] fun _ => 0 := by
            filter_upwards [hZ0 s hs.symm (torusProj x), hZ0 s hs.symm (torusProj y)]
              with ω hx hy
            simp only [f, hx, hy, sub_zero]
          rw [eLpNorm_congr_ae hEq]
          change eLpNorm (0 : Ω → ℝ) (ENNReal.ofReal p) P ≤ _
          simp only [eLpNorm_zero, zero_le]
        · let b : ℝ≥0 := ⟨s, hs.le⟩
          have hShift : torusProj y + torusProj (x - y) = torusProj x := by
            have hAdd (u v : Fin 2 → ℝ) : torusProj (u + v) = torusProj u + torusProj v := by
              ext j
              simp [torusProj]
            rw [← hAdd, show y + (x - y) = x by abel]
          have hh := hSpace hI hT hK (b := b) (NNReal.coe_pos.mp hs) s.2.2 hρ hχ hχ01 hSupp
            hN₀ hW (hUAt s) (fun z => hLim (s, z) hs) hr hr₁ (torusProj y) (x - y) v p hp₂
          simp only [hShift, hv, mul_one, Fin.sum_univ_two, Pi.sub_apply, ← mul_assoc] at hh
          have hLs : Real.sqrt (p + 2) * Cs * σ ≤ L := by
            simpa only [mul_assoc] using
              hScale' hCs.le ((le_max_right Cp Cs).trans (le_max_right _ _))
          exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLs hδ))
      have hg : eLpNorm g (ENNReal.ofReal p) P ≤ ENNReal.ofReal (L * τ) := by
        have hh := hTime hρ hε hN₀ hW hU hZero hLim hr hr₁ (torusProj y) v t s p hp₂
        simp only [hv, mul_one, ← mul_assoc] at hh
        have hLt : Real.sqrt (p + 2) * Ct * M.toReal * σ ≤ L := by
          simpa only [mul_assoc] using hScale (le_max_left Ct (max Cp Cs))
        exact hh.trans (ENNReal.ofReal_le_ofReal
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
  obtain ⟨D, hD, hDom, hInt⟩ := hMajorant (p := p) (A := A) hT₀ hT le_rfl hT₀.le
    le_rfl hN hA le_rfl hU hCont hMom
  refine ⟨D, hD, hDom, hInt.trans_eq ?_⟩
  dsimp only [A, C]
  congr 1
  ring

end YangMillsGlobal

end
