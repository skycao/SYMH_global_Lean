/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabTimeMoments
public import YangMillsGlobal.Stochastic.CylindricalHeatTestSpatialIncrement

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalTestedTerminalEndpoints

/-! # Spatial increments of physical flat-tested bands on a terminal slab -/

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

/-- At a fixed terminal parameter, spatial increments of the actual flat-tested
lag band have the heat-test scale `|x-y|₁ / √r` (TeX L11558–11571). -/
theorem eventually_slabLagBandHeatTest_space_moments (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T a b : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 → 0 < a → a ≤ b → b ≤ T →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ}, 0 < ε → 0 < N → ∀ (hr : 0 < r), r ≤ 1 →
            ∀ (_hW : IsCylindricalWiener 𝓕 P W),
            ∀ {U : (Icc a b × Torus2) × Ω → OneFormVal 𝔤}, Measurable U →
            (∀ (p : Icc a b × Torus2), ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral (W ω)
              (lagLocalizedCovariantHeatKernel q ρ χ ε N p.1 p.2) s p.1)
              (𝓝[>] (0 : ℝ)) (𝓝 (U (p, ω)))) →
            ∀ (u : Icc a b) (x y : Fin 2 → ℝ) (v : OneFormVal 𝔤) (p : ℝ), 2 ≤ p →
            eLpNorm (fun ω => slabLagBandHeatTest U hr v ((u, torusProj x), ω) -
              slabLagBandHeatTest U hr v ((u, torusProj y), ω)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) *
                (C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖) *
                  ((|x 0 - y 0| + |x 1 - y 1|) / Real.sqrt r)) := by
  obtain ⟨Cinc, hCinc, hRows⟩ := exists_const_tested_lagBandCurvature_increment_moment_le
    (n := n) (𝔤 := 𝔤) (V := V) (P := P) (W := W)
  obtain ⟨C₁, hC₁, hSpatial₁⟩ :=
    exists_integral_norm_torusHeatSmoothingTest_spatialIncrement_le (E := OneFormVal 𝔤)
  obtain ⟨C₂, hC₂, hSpatial₂⟩ :=
    exists_integral_norm_sq_torusHeatSmoothingTest_spatialIncrement_le (E := OneFormVal 𝔤)
  let K : ℝ := Cinc * C₁ ^ 2 + 16 * C₂
  have h16 : 0 ≤ (16 : ℝ) := by norm_num
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (mul_nonneg hCinc.le (sq_nonneg C₁))
      (mul_nonneg h16 hC₂.le)
  let C : ℝ := Real.sqrt K + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  filter_upwards [eventually_slabLagBandHeatTest_point_and_time_moments
      (P := P) (𝓕 := 𝓕) (W := W) S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ h hBracket
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχsmooth hχ hSupp
  obtain ⟨_, _, hTime⟩ := h hχsmooth hχ hSupp
  refine ⟨C, hC, ?_⟩
  intro κ T a b A₀ B hI hκ hT ha hab hbT q hq M
  have hT₀ : 0 < T := (ha.trans_le hab).trans_le hbT
  obtain ⟨hM, _⟩ := hTime hI hκ hT ha hab hbT (q := q) hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r hε hN hr hr₁ hW U hU hUL u x y v p hp
  let H : ℝ≥0 := ⟨T, hT₀.le⟩
  let uNN (u : Icc a b) : ℝ≥0 := ⟨u, ha.le.trans u.2.1⟩
  have hIcc (u : Icc a b) : (u : ℝ) ∈ Icc 0 T :=
    ⟨ha.le.trans u.2.1, u.2.2.trans hbT⟩
  have hPos (u : Icc a b) : 0 < uNN u := NNReal.coe_pos.mp (ha.trans_le u.2.1)
  have hUm (u : Icc a b) : Measurable (fun z : Torus2 × Ω => U ((u, z.1), z.2)) :=
    hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  obtain ⟨F, X, hX, hVersion, hFRep, hTests⟩ :=
    hRows hI hκ hT (b := uNN u) (hIcc u).2 (q := q) hq hρ hχsmooth hχ hSupp ε hN hW
  have hLim : ∀ z : Torus2, ∀ᵐ ω ∂P, Tendsto (fun s => noisePathIntegral (W ω)
      (lagLocalizedCovariantHeatKernel q ρ χ ε N (uNN u) z) s (uNN u))
      (𝓝[>] (0 : ℝ)) (𝓝 (U ((u, z), ω))) := by
    intro z
    exact hUL (u, z)
  have hSame := hI.ae_lagLocalizedCurvature_version_eq_of_rows hκ hT
    (hPos u) (hIcc u).2 hq hρ hχsmooth hχ hSupp hN hW
    (U := fun z => U ((u, z.1), z.2)) hLim hFRep hVersion
  have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Torus2),
      U ((u, z), ω) = X (z, ω) :=
    (Measure.ae_ae_comm (p := fun z ω => U ((u, z), ω) = X (z, ω))
      (measurableSet_eq_fun (hUm u) hX)).1 (ae_of_all _ hSame)
  let φ₁ := torusHeatSmoothingTest hr (torusProj y) v
  let φ₂ := torusHeatSmoothingTest hr (torusProj x) v
  have hTest₁ : (fun ω => slabLagBandHeatTest U hr v ((u, torusProj y), ω)) =ᵐ[P]
      fun ω => ∫ z, inner ℝ (φ₁ z) (X (z, ω)) := by
    filter_upwards [hSpatial] with ω hω
    change (∫ z, inner ℝ (φ₁ z) (U ((u, z), ω))) = _
    exact integral_congr_ae (hω.mono fun z hz => congrArg (inner ℝ (φ₁ z)) hz)
  have hTest₂ : (fun ω => slabLagBandHeatTest U hr v ((u, torusProj x), ω)) =ᵐ[P]
      fun ω => ∫ z, inner ℝ (φ₂ z) (X (z, ω)) := by
    filter_upwards [hSpatial] with ω hω
    change (∫ z, inner ℝ (φ₂ z) (U ((u, z), ω))) = _
    exact integral_congr_ae (hω.mono fun z hz => congrArg (inner ℝ (φ₂ z)) hz)
  obtain ⟨G, hTest, hGWin, hMom⟩ := hTests φ₁ φ₂
  let ΔX := fun ω => (∫ z, inner ℝ (φ₂ z) (X (z, ω))) -
    ∫ z, inner ℝ (φ₁ z) (X (z, ω))
  have hDiff : (fun ω => slabLagBandHeatTest U hr v ((u, torusProj x), ω) -
      slabLagBandHeatTest U hr v ((u, torusProj y), ω)) =ᵐ[P] ΔX := by
    filter_upwards [hTest₂, hTest₁] with ω hx hy
    rw [hx, hy]
  let δ : Fin 2 → ℝ := x - y
  let d : ℝ := |x 0 - y 0| + |x 1 - y 1|
  have hCenter : torusProj y + torusProj δ = torusProj x := by
    have hproj (z w : Fin 2 → ℝ) : torusProj (z + w) = torusProj z + torusProj w := by
      ext j
      simp [torusProj]
    rw [← hproj, show y + δ = x by ext j; simp [δ]]
  have hδ : (∑ j : Fin 2, |δ j|) = d := by
    simp [d, δ, Fin.sum_univ_two]
  have hL₁ : (∫ z, ‖(φ₂ - φ₁) z‖) ≤
      C₁ * (d / Real.sqrt r) * ‖v‖ := by
    have h := hSpatial₁ hr hr₁ (torusProj y) δ v
    change (∫ z, ‖torusHeatSmoothingTest hr (torusProj x) v z -
      torusHeatSmoothingTest hr (torusProj y) v z‖) ≤ _
    have h' : (∫ z, ‖torusHeatSmoothingTest hr (torusProj x) v z -
        torusHeatSmoothingTest hr (torusProj y) v z‖) ≤
        C₁ * d * r ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
      simpa only [torusHeatSmoothingTest_apply, hCenter, hδ] using h
    calc
      _ ≤ C₁ * d * r ^ (-(1 / 2 : ℝ)) * ‖v‖ := h'
      _ = C₁ * (d / Real.sqrt r) * ‖v‖ := by
        rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
        ring
  have hL₂ : (∫ z, ‖(φ₂ - φ₁) z‖ ^ 2) ≤
      C₂ * d ^ 2 / r ^ 2 * ‖v‖ ^ 2 := by
    have h := hSpatial₂ hr hr₁ (torusProj y) δ v
    change (∫ z, ‖torusHeatSmoothingTest hr (torusProj x) v z -
      torusHeatSmoothingTest hr (torusProj y) v z‖ ^ 2) ≤ _
    simpa only [torusHeatSmoothingTest_apply, hCenter, hδ] using h
  let s := d / Real.sqrt r
  let t := (N * Real.sqrt r)⁻¹
  have hs : 0 ≤ s := by dsimp [s, d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrt : t ^ 2 = (N ^ 2 * r)⁻¹ := by
    dsimp [t]
    rw [inv_pow, mul_pow, Real.sq_sqrt hr.le]
  have hK : 0 ≤ Cinc * C₁ ^ 2 + 16 * C₂ := by positivity
  have hV : 0 ≤ ‖v‖ := norm_nonneg _
  have hScale : 0 ≤ s * min 1 t * ‖v‖ := by positivity
  have hSqrtKleC : Real.sqrt K ≤ C := by
    dsimp [C]
    linarith
  have hL1sq : (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2 ≤ C₁ ^ 2 * s ^ 2 * ‖v‖ ^ 2 := by
    have hInt : 0 ≤ ∫ z, ‖(φ₂ - φ₁) z‖ := integral_nonneg fun z => norm_nonneg _
    have hBound : 0 ≤ C₁ * s * ‖v‖ := by positivity
    have hL₁' : (∫ z, ‖(φ₂ - φ₁) z‖) ≤ C₁ * s * ‖v‖ := by
      calc
        _ ≤ C₁ * (d / Real.sqrt r) * ‖v‖ := hL₁
        _ = C₁ * s * ‖v‖ := rfl
    calc
      _ ≤ (C₁ * s * ‖v‖) ^ 2 := (sq_le_sq₀ hInt hBound).2 hL₁'
      _ = C₁ ^ 2 * s ^ 2 * ‖v‖ ^ 2 := by ring
  have hMin : min (Cinc * (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2)
      (16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ₂ - φ₁) z‖ ^ 2) ≤
      (Real.sqrt K * s * min 1 t * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK]
    rcases min_choice (1 : ℝ) t with ht1 | ht1
    · rw [ht1, one_pow, mul_one]
      calc
        _ ≤ Cinc * (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2 := min_le_left _ _
        _ ≤ Cinc * (C₁ ^ 2 * s ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hL1sq (by positivity)
        _ = (Cinc * C₁ ^ 2) * s ^ 2 * ‖v‖ ^ 2 := by ring
        _ = (Cinc * C₁ ^ 2) * (s ^ 2 * ‖v‖ ^ 2) := by ring
        _ ≤ (Cinc * C₁ ^ 2 + 16 * C₂) * (s ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by positivity)) (by positivity)
        _ = (Cinc * C₁ ^ 2 + 16 * C₂) * s ^ 2 * ‖v‖ ^ 2 := by ring
    · rw [ht1]
      have hL₂' : (∫ z, ‖(φ₂ - φ₁) z‖ ^ 2) ≤ C₂ * s ^ 2 / r * ‖v‖ ^ 2 := by
        calc
          _ ≤ C₂ * d ^ 2 / r ^ 2 * ‖v‖ ^ 2 := hL₂
          _ = C₂ * s ^ 2 / r * ‖v‖ ^ 2 := by
            dsimp [s]
            rw [div_pow, Real.sq_sqrt hr.le]
            ring
      calc
        _ ≤ 16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ₂ - φ₁) z‖ ^ 2 := min_le_right _ _
        _ ≤ 16 * (N ^ 2)⁻¹ *
              (C₂ * s ^ 2 / r * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hL₂' (by positivity)
        _ = (16 * C₂) * s ^ 2 * t ^ 2 * ‖v‖ ^ 2 := by
          rw [hrt]
          field_simp [ne_of_gt hN, ne_of_gt hr]
        _ = (16 * C₂) * (s ^ 2 * t ^ 2 * ‖v‖ ^ 2) := by ring
        _ ≤ (Cinc * C₁ ^ 2 + 16 * C₂) * (s ^ 2 * t ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (by positivity)
        _ = (Cinc * C₁ ^ 2 + 16 * C₂) * s ^ 2 * t ^ 2 * ‖v‖ ^ 2 := by ring
  have hSqrt : Real.sqrt (min (Cinc * (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2)
        (16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ₂ - φ₁) z‖ ^ 2)) ≤ C * s * min 1 t * ‖v‖ := by
    calc
      _ ≤ Real.sqrt ((Real.sqrt K * s * min 1 t * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hMin
      _ = Real.sqrt K * s * min 1 t * ‖v‖ := Real.sqrt_sq (by positivity)
      _ = Real.sqrt K * (s * min 1 t * ‖v‖) := by ring
      _ ≤ C * (s * min 1 t * ‖v‖) := mul_le_mul_of_nonneg_right hSqrtKleC hScale
      _ = C * s * min 1 t * ‖v‖ := by ring
  have hRow : lollipopRowGronwallFactor S B (u : ℝ) ≤ M.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM).1
    let G (t : ℝ) := curvature S (B t)
    have hExp : ENNReal.ofReal (lollipopRowGronwallFactor S B (u : ℝ)) ≤
        gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖) G 0 u :=
      ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) (hIcc u).1
    exact hExp.trans ((gronwallFactor_mono_const hBracket G 0 u).trans
      ((gronwallFactor_mono_interval hC₀ G le_rfl (hIcc u).2).trans
        (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)))
  have hMomentFactor : lollipopRowGronwallFactor S B (u : ℝ) *
      Real.sqrt (min (Cinc * (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2)
        (16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ₂ - φ₁) z‖ ^ 2)) ≤
      C * M.toReal * min 1 t * ‖v‖ * s := by
    calc
      _ ≤ M.toReal * (C * s * min 1 t * ‖v‖) :=
        mul_le_mul hRow hSqrt (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
      _ = _ := by ring
  rw [eLpNorm_congr_ae hDiff]
  refine (hMom p hp).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    Real.sqrt (p + 2) * (lollipopRowGronwallFactor S B (u : ℝ) *
        Real.sqrt (min (Cinc * (∫ z, ‖(φ₂ - φ₁) z‖) ^ 2)
          (16 * (N ^ 2)⁻¹ * ∫ z, ‖(φ₂ - φ₁) z‖ ^ 2)))
      ≤ Real.sqrt (p + 2) * (C * M.toReal * min 1 t * ‖v‖ * s) :=
        mul_le_mul_of_nonneg_left hMomentFactor (Real.sqrt_nonneg _)
    _ = _ := by simp only [s, t, d]; ring

end YangMillsGlobal

end
