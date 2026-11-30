/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalHiggsLagBandClosedSlab
public import YangMillsGlobal.Stochastic.CylindricalHiggsTerminalBandDerivativeBounds
public import YangMillsGlobal.Stochastic.CylindricalHiggsTestedRows

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalHiggsTestedBandMoments
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalTestedTerminalEndpoints

/-! # Time increments of the flat-tested Higgs lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}

private theorem testedHiggsScale_sq {N r : ℝ} (hN : 0 < N) (hr : 0 < r) :
    (min 1 (N * Real.sqrt r)⁻¹) ^ 2 = min 1 (N ^ 2 * r)⁻¹ := by
  have hSq : (N * Real.sqrt r) ^ 2 = N ^ 2 * r := by
    rw [mul_pow, Real.sq_sqrt hr.le]
  rw [← hSq, ← inv_pow]
  have hx : 0 ≤ (N * Real.sqrt r)⁻¹ := by positivity
  by_cases h : (N * Real.sqrt r)⁻¹ ≤ 1
  · rw [min_eq_right h, min_eq_right (by nlinarith only [h, hx])]
  · have hge := le_of_not_ge h
    rw [min_eq_left hge, min_eq_left (by nlinarith only [hge, hx]), one_pow]

/-- A measurable version of the actual regulated Higgs band with zero initial
face has the closed-slab Gaussian time increment bound (TeX L11564–11571). -/
theorem eventually_eLpNorm_sub_tested_terminal_lagLocalizedHiggs_le_Icc_of_version
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → 0 < T → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → IsCylindricalWiener 𝓕 P w →
            ∀ {U : (Icc (0 : ℝ) T × Torus2) × Ω → V}, Measurable U →
              (∀ᵐ ω ∂P, ∀ p : Icc (0 : ℝ) T × Torus2, (p.1 : ℝ) = 0 → U (p, ω) = 0) →
              (∀ p : Icc (0 : ℝ) T × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
                Tendsto (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r))
                  (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) s p.1)
                  (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) →
              ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : V)
                (a b : Icc (0 : ℝ) T) (p : ℝ), 2 ≤ p →
                  let Y (t : Icc (0 : ℝ) T) (ω : Ω) :=
                    ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (U ((t, x), ω))
                  eLpNorm (fun ω => Y b ω - Y a ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) *
                      (C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                        min 1 (N ^ 2 * |(b : ℝ) - a|))) := by
  obtain ⟨J, hJ, hFixed⟩ := exists_const_lintegral_enorm_sq_testedHiggsLagBand_le
    (n := n) (𝔤 := 𝔤) (V := V)
  filter_upwards [exists_lintegral_enorm_sq_tested_terminal_lagLocalizedHiggs_deriv_le S,
    exists_norm_tested_terminal_lagLocalizedHiggs_deriv_le_heat S] with C₀ hMass hHeat
  obtain ⟨hC₀, hMass⟩ := hMass
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨L, hL, hMass⟩ := hMass hχ hχ01 hSupp
  obtain ⟨A, K₀, hA, hK₀, hHeat⟩ := hHeat.2 hχ hχ01 hSupp
  let C := max (Real.sqrt L) (2 * Real.sqrt J)
  have hC : 0 < C := (Real.sqrt_pos.2 hL).trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT₀ hT K hK M
  obtain ⟨hM, hMass⟩ := hMass hI hκ hT hK
  obtain ⟨_, hHeat⟩ := hHeat hI hκ hT hK
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N hε hN hW U hU hZero hLim r hr hr₁ x₀ v
  classical
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let H : ℝ≥0 := ⟨T, hT₀.le⟩
  let μ : Measure (ℝ × Torus2) := volume
  let φ := torusHeatSmoothingTest hr x₀ v
  let Y (t : Icc (0 : ℝ) T) (ω : Ω) :=
    ∫ x, inner ℝ (φ x) (U ((t, x), ω))
  let R (t : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
    (lagLocalizedCovariantHeatKernel K ρ χ ε N t x z.1 z.2).adjoint (φ x))
  let D (t : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
    (deriv (fun u => lagLocalizedCovariantHeatKernel K ρ χ ε N u x z.1 z.2) t).adjoint (φ x))
  have hK' : IsFundamentalSolOn
      (fun t => covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)) T K := hK
  have hRzero (t : ℝ) (ht : N ^ 2 * t < 1 / 16) (z : ℝ × Torus2) : R t z = 0 := by
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · have hOff : N ^ 2 * (t - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun hs =>
        (not_le_of_gt ((mul_le_mul_of_nonneg_left (sub_le_self t hz.1.le)
          (sq_nonneg N)).trans_lt ht)) hs.1
      simp only [R, cylindricalTimeWindow, indicator_of_mem
        (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz),
        lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t _ _ _ hOff,
        map_zero, zero_apply, integral_zero]
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hz) _
  have hRows (t : Icc (0 : ℝ) T) : ∃ G : cylindricalIntervalClosure V,
      (G : Lp V 2 μ) =ᵐ[μ] R t ∧
      Y t =ᵐ[P] (hW.noiseHiggs.cylindricalIntegration G : Ω → ℝ) := by
    rcases t.2.1.eq_or_lt with ht | ht
    · refine ⟨0, ?_, ?_⟩
      · exact (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall
          fun z => (hRzero t (by rw [← ht, mul_zero]; norm_num) z).symm)
      · have hU0 : Y t =ᵐ[P] fun _ => 0 := by
          filter_upwards [hZero] with ω hω
          change (∫ x, inner ℝ (φ x) (U ((t, x), ω))) = 0
          have htx (x : Torus2) : U ((t, x), ω) = 0 :=
            hω (t, x) ht.symm
          simp [htx]
        simpa only [map_zero] using hU0.trans (Lp.coeFn_zero _ _ _).symm
    · let b : ℝ≥0 := ⟨t, ht.le⟩
      let u (q : Torus2 × Ω) := U ((t, q.1), q.2)
      have hu : Measurable u :=
        hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      obtain ⟨G, _, hY, hG, _⟩ := hI.exists_test_row_of_lagLocalizedHiggs_version hT
        (b := b) (NNReal.coe_pos.mp ht) t.2.2 hK hρ hχ hχ01 hSupp hN hW hu
        (fun x => hLim (t, x) ht) φ
      have hWin := cylindricalTimeWindow_tested_eq_terminalWindow K hSupp ρ ε N
        (H := H) (NNReal.coe_le_coe.1 t.2.2 : b ≤ H) φ
      exact ⟨G, hG.trans (Eventually.of_forall fun z => (congrFun hWin z).symm), hY⟩
  choose f hf hfW using hRows
  let F (u : ℝ) : cylindricalIntervalClosure V := if hu : u ∈ Icc 0 T then f ⟨u, hu⟩ else 0
  have hF (u : ℝ) (hu : u ∈ Icc 0 T) : (F u : Lp V 2 μ) =ᵐ[μ] R u := by
    simpa only [F, dite_eq_left hu] using hf ⟨u, hu⟩
  have hFzero (u : ℝ) (hu : u ∈ Icc 0 T) (huSmall : N ^ 2 * u < 1 / 16) : F u = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hF u hu, Lp.coeFn_zero V 2 μ] with z hz hz₀
    exact hz.trans ((hRzero u huSmall z).trans hz₀.symm)
  have hF0 : F 0 = 0 := hFzero 0 ⟨le_rfl, hT₀.le⟩ (by norm_num)
  let σ := min 1 (N * Real.sqrt r)⁻¹
  have hσ : 0 ≤ σ := le_min zero_le_one (by positivity)
  let c := C * M.toReal * σ * ‖v‖
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg hC.le ENNReal.toReal_nonneg)
    hσ) (norm_nonneg _)
  have hM₁ : 1 ≤ M.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM).1
    rw [ENNReal.ofReal_one]
    exact (one_le_gronwallFactor hC₀ _ _ _).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
  have hRow (u : ℝ) (hu : u ∈ Icc 0 T) : ‖F u‖ ≤ Real.sqrt J * σ * ‖v‖ := by
    let b : ℝ≥0 := ⟨u, hu.1⟩
    have hWin := cylindricalTimeWindow_tested_eq_terminalWindow K hSupp ρ ε N
      (H := H) (NNReal.coe_le_coe.1 hu.2 : b ≤ H) φ
    have hF' := (hF u hu).trans (Eventually.of_forall (congrFun hWin))
    have hSq := norm_sq_lagBandClosure_le_of_lintegral (G := F u) hF'
      (show 0 ≤ J * σ ^ 2 * ‖v‖ ^ 2 by positivity)
      (hFixed hI hT hK (b := b) hu.2 hρ hχ01 hSupp ε hN hr hr₁ x₀ v)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow, Real.sq_sqrt hJ.le] using hSq
  have hDrow (b : ℝ) (hb : b ∈ Ioo 0 T) :
      ∃ G : cylindricalIntervalClosure V, (G : Lp V 2 μ) =ᵐ[μ] D b ∧
        ‖G‖ ^ 2 ≤ L * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2 * min 1 (N ^ 2 * r)⁻¹ := by
    let bNN : ℝ≥0 := ⟨b, hb.1.le⟩
    have hbH : bNN ≤ H := NNReal.coe_le_coe.1 hb.2.le
    let Q (z : ℝ × Torus2) := ∫ x : Torus2,
      (deriv (fun u => lagLocalizedCovariantHeatKernel K ρ χ ε N u x z.1 z.2) b).adjoint (φ x)
    have hWin : D b = cylindricalTimeWindow bNN Q := by
      apply cylindricalTimeWindow_eq_of_zero_above hbH
      intro z hz
      have hOff : N ^ 2 * (b - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun hs =>
        (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
          (hs.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) (sub_nonpos.2 hz.le)))
      simp only [deriv_terminal_lagLocalized_eq_zero_of_not_mem K hSupp ρ ε N z.1 b _ _ hOff,
        map_zero, zero_apply, integral_zero]
    apply exists_closed_tested_terminal_deriv_of_lintegral hK' hρ hχ hSupp ε N bNN H hb.2 φ
      (by positivity)
    change (∫⁻ z, ‖D b z‖ₑ ^ (2 : ℕ)) ≤ _
    rw [hWin]
    exact hMass hρ hε hN (b := bNN) hb hr hr₁ x₀ v
  let S₀ : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ)
  have hS₀ : MeasurableSet S₀ := measurableSet_Ioc.preimage measurable_fst
  have hS₀fin : μ S₀ ≠ ∞ := by
    have hProd : S₀ = Ioc (0 : ℝ) (H : ℝ) ×ˢ (univ : Set Torus2) := by
      ext z
      simp [S₀]
    change (volume : Measure (ℝ × Torus2)) S₀ ≠ ∞
    rw [hProd, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  obtain ⟨E, hE, hEbound⟩ := exists_uniform_broad_heat_band_majorant (N := N) hr hA
  let q := K₀ * M.toReal * N ^ 2 * ‖v‖
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hSupport (u : ℝ) (_ : u ∈ Ioo 0 T) (z : ℝ × Torus2) (hz : z ∉ S₀) :
      R u z = 0 ∧ D u z = 0 := ⟨indicator_of_notMem hz _, indicator_of_notMem hz _⟩
  have hBound (u : ℝ) (hu : u ∈ Ioo 0 T) (z : ℝ × Torus2) : ‖D u z‖ ≤ q * E := by
    by_cases hz : z ∈ S₀
    · have hs : 0 < z.1 := (show z.1 ∈ Ioc (0 : ℝ) (H : ℝ) from hz).1
      change ‖(S₀.indicator _) z‖ ≤ _
      rw [indicator_of_mem hz]
      exact ((hHeat hρ hε hN hs hu hr x₀ z.2 v).2).trans
        (mul_le_mul_of_nonneg_left (hEbound (u - z.1) (x₀ - z.2)) hq)
    · rw [(hSupport u hu z hz).2, norm_zero]
      exact mul_nonneg hq hE
  let g (u : ℝ) : Lp V 2 μ := F u
  have hD (u : ℝ) (hu : u ∈ Ioo 0 T) :
      HasDerivWithinAt g (deriv g u) (Ioo 0 T) u ∧ ‖deriv g u‖ ≤ c * N ^ 2 := by
    obtain ⟨G, hG, hSq⟩ := hDrow u hu
    have hDiff : HasDerivAt g (G : Lp V 2 μ) u :=
      hasDerivAt_lp_of_finiteMeasure_representatives hu (mul_nonneg hq hE) hS₀ hS₀fin
        (fun t ht => hF t (Ioo_subset_Icc_self ht)) hG
        (fun t ht => hasDerivAt_tested_terminal_lagLocalizedKernel hK' hρ hχ hSupp ε N H φ ht)
        hBound hSupport
    rw [hDiff.deriv]
    refine ⟨hDiff.hasDerivWithinAt, ?_⟩
    change ‖G‖ ≤ c * N ^ 2
    have hG' : ‖G‖ ≤ Real.sqrt L * M.toReal * σ * ‖v‖ * N ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL.le, testedHiggsScale_sq hN hr]
      exact hSq.trans_eq (by ring)
    refine hG'.trans ?_
    dsimp only [c]
    gcongr
    exact le_max_left _ _
  have hInc (a : ℝ) (ha : a ∈ Ioo 0 T) (b : ℝ) (hb : b ∈ Ioo 0 T) :
      ‖F b - F a‖ ≤ c * min 1 (N ^ 2 * |b - a|) := by
    have hShort := (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hD u hu).1) (fun u hu => (hD u hu).2) ha hb
    rw [mul_min_of_nonneg _ _ hc, mul_one]
    apply le_min
    · calc
        ‖F b - F a‖ ≤ ‖F b‖ + ‖F a‖ := norm_sub_le _ _
        _ ≤ Real.sqrt J * σ * ‖v‖ + Real.sqrt J * σ * ‖v‖ :=
          add_le_add (hRow b (Ioo_subset_Icc_self hb)) (hRow a (Ioo_subset_Icc_self ha))
        _ = 2 * Real.sqrt J * 1 * σ * ‖v‖ := by ring
        _ ≤ c := by
          dsimp only [c]
          gcongr
          exact le_max_right _ _
    · change ‖g b - g a‖ ≤ c * (N ^ 2 * |b - a|)
      simpa only [Real.norm_eq_abs, mul_assoc] using hShort
  have hStart (b : ℝ) (hb : b ∈ Ioo 0 T) : ‖F b - F 0‖ ≤ c * min 1 (N ^ 2 * |b - 0|) := by
    let a := min b (1 / (16 * N ^ 2)) / 2
    have hmin : 0 < min b (1 / (16 * N ^ 2)) := lt_min hb.1 (by positivity)
    have ha₀ : 0 < a := half_pos hmin
    have hab : a < b := (half_lt_self hmin).trans_le (min_le_left _ _)
    have ha : a ∈ Ioo 0 T := ⟨ha₀, hab.trans hb.2⟩
    have haSmall : N ^ 2 * a < 1 / 16 := calc
      _ < N ^ 2 * (1 / (16 * N ^ 2)) := mul_lt_mul_of_pos_left
        ((half_lt_self hmin).trans_le (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
    have hFa : F a = 0 := hFzero a (Ioo_subset_Icc_self ha) haSmall
    rw [hF0, ← hFa]
    refine (hInc a ha b hb).trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg N))) hc)
    rw [abs_of_pos (sub_pos.2 hab), sub_zero, abs_of_pos hb.1]
    exact sub_le_self b ha₀.le
  have hIco (a : ℝ) (ha : a ∈ Ico 0 T) (b : ℝ) (hb : b ∈ Ico 0 T) :
      ‖F b - F a‖ ≤ c * min 1 (N ^ 2 * |b - a|) := by
    rcases ha.1.eq_or_lt with h | ha₀ <;> rcases hb.1.eq_or_lt with h' | hb₀
    · subst a
      subst b
      simp
    · subst a
      exact hStart b ⟨hb₀, hb.2⟩
    · subst b
      rw [norm_sub_rev, abs_sub_comm]
      exact hStart a ⟨ha₀, ha.2⟩
    · exact hInc a ⟨ha₀, ha.2⟩ b ⟨hb₀, hb.2⟩
  have hRcont (z : ℝ × Torus2) : ContinuousOn (fun t => R t z) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_cylindricalTimeWindow_tested_lagLocalized_terminal
        hK' hρ hχ.continuous hSupp ε N H φ z)
  obtain ⟨G, hG, hGinc⟩ := exists_cylindricalIntervalClosure_extension_Icc
    hT₀ hc (sq_nonneg N) (fun t ht => hF t (Ico_subset_Icc_self ht)) hRcont hIco
  have hGeq (t : Icc (0 : ℝ) T) : G t = f t := Subtype.ext
    (Lp.ext ((hG t t.2).trans (hf t).symm))
  intro a b p hp
  change eLpNorm (fun ω => Y b ω - Y a ω) _ _ ≤ _
  have hEq : (fun ω => Y b ω - Y a ω) =ᵐ[P]
      fun ω => hW.noiseHiggs.cylindricalIntegration (G b) ω -
        hW.noiseHiggs.cylindricalIntegration (G a) ω := by
    rw [hGeq a, hGeq b]
    filter_upwards [hfW b, hfW a] with ω hb ha
    rw [hb, ha]
  rw [eLpNorm_congr_ae hEq]
  exact (hW.noiseHiggs.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two (G b) (G a) hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hGinc a a.2 b b.2) (Real.sqrt_nonneg _)))

/-- The actual regulated Higgs band has the Gaussian terminal-time increment
bound on the closed slab for every flat heat test (TeX L11564–11571). -/
theorem exists_eLpNorm_sub_tested_terminal_lagLocalizedHiggs_le_Icc (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → 0 < T → T ≤ 1 →
        ∀ {K : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
          IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B K →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N : ℝ}, 0 < ε → 0 < N → IsCylindricalWiener 𝓕 P w →
            ∃ U : (Icc (0 : ℝ) T × Torus2) × Ω → V,
              Measurable U ∧ (∀ ω, Continuous fun p => U (p, ω)) ∧
              (∀ p : Icc (0 : ℝ) T × Torus2, 0 < (p.1 : ℝ) → ∀ᵐ ω ∂P,
                Tendsto (fun s => noisePathIntegral (fun r => noiseHiggs (w ω r))
                  (lagLocalizedCovariantHeatKernel K ρ χ ε N p.1 p.2) s p.1)
                  (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) ∧
              ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : V)
                (a b : Icc (0 : ℝ) T) (p : ℝ), 2 ≤ p →
                  let Y (t : Icc (0 : ℝ) T) (ω : Ω) :=
                    ∫ x, inner ℝ (torusHeatSmoothingTest hr x₀ v x) (U ((t, x), ω))
                  eLpNorm (fun ω => Y b ω - Y a ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) *
                      (C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                        min 1 (N ^ 2 * |(b : ℝ) - a|))) := by
  filter_upwards [eventually_eLpNorm_sub_tested_terminal_lagLocalizedHiggs_le_Icc_of_version
    (𝓕 := 𝓕) (P := P) (w := w) S] with C₀ h
  refine ⟨h.1, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨C, hC, hTime⟩ := h.2 hχ hχ01 hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T A₀ B hI hκ hT₀ hT K hK M
  obtain ⟨hM, hTime⟩ := hTime hI hκ hT₀ hT hK
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N hε hN hW
  obtain ⟨U₀, _, _, _, hU, hCont, hZero, hLim⟩ :=
    hI.exists_sampleContinuous_closedSlab_lagLocalizedHiggs hT hT₀ le_rfl hK hρ hχ
      hχ01 hSupp hε hN hW
  let start := min T (1 / (32 * N ^ 2))
  let U (p : (Icc (0 : ℝ) T × Torus2) × Ω) := U₀
    ((⟨max (p.1.1 : ℝ) start, le_max_right _ _,
      max_le p.1.1.2.2 (min_le_left _ _)⟩, p.1.2), p.2)
  refine ⟨U, hU, hCont, hLim, hTime hρ hε hN hW hU ?_ hLim⟩
  exact hZero.mono fun _ hω p hp => hω p (hp.trans_le (le_min hT₀.le (by positivity)))

end YangMillsGlobal

end
