/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Stochastic.CylindricalLagBandSlabVersion
public import YangMillsGlobal.Stochastic.CylindricalKernelDyadicSmoothing

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase
import YangMillsGlobal.Stochastic.CylindricalTestedTerminalEndpoints
import YangMillsGlobal.Stochastic.CylindricalTestedTerminalGaussianIncrements

/-! # Point and terminal-time moments of the physical flat-tested bands -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

section Test

variable {E A Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The flat heat test of a field at a terminal parameter, a spatial center
and an outcome. The continuous test is taken with the given vector coefficient. -/
@[expose] noncomputable def slabLagBandHeatTest
    (U : (A × Torus2) × Ω → E) {r : ℝ} (hr : 0 < r) (v : E)
    (p : (A × Torus2) × Ω) : ℝ :=
  ∫ z : Torus2, inner ℝ (torusHeatSmoothingTest hr p.1.2 v z) (U ((p.1.1, z), p.2))

private theorem continuous_torusHeatSmoothingTest_pair {r : ℝ} (hr : 0 < r) (v : E) :
    Continuous (fun p : Torus2 × Torus2 => torusHeatSmoothingTest hr p.1 v p.2) := by
  simp only [torusHeatSmoothingTest_apply]
  exact ((continuous_torusHeatKernel hr).comp (continuous_fst.sub continuous_snd)).smul
    continuous_const

theorem measurable_slabLagBandHeatTest
    [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {U : (A × Torus2) × Ω → E} (hU : Measurable U) {r : ℝ} (hr : 0 < r) (v : E) :
    Measurable (slabLagBandHeatTest U hr v) := by
  let points (p : ((A × Torus2) × Ω) × Torus2) : Torus2 × Torus2 := (p.1.1.2, p.2)
  have hPoints : Measurable points := measurable_fst.fst.snd.prodMk measurable_snd
  have hTest := (continuous_torusHeatSmoothingTest_pair hr v).measurable.comp hPoints
  have hField : Measurable (fun p : ((A × Torus2) × Ω) × Torus2 => U ((p.1.1.1, p.2), p.1.2)) :=
    hU.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact ((hTest.inner hField).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure Torus2))).measurable

theorem continuous_slabLagBandHeatTest
    [TopologicalSpace A] [FirstCountableTopology A] [LocallyCompactSpace A]
    {U : (A × Torus2) × Ω → E} {ω : Ω} (hU : Continuous fun p => U (p, ω))
    {r : ℝ} (hr : 0 < r) (v : E) :
    Continuous fun p => slabLagBandHeatTest U hr v (p, ω) := by
  let points (p : (A × Torus2) × Torus2) : Torus2 × Torus2 := (p.1.2, p.2)
  have hPoints : Continuous points := continuous_fst.snd.prodMk continuous_snd
  have hTest := (continuous_torusHeatSmoothingTest_pair hr v).comp hPoints
  have hField : Continuous (fun p : (A × Torus2) × Torus2 => U ((p.1.1, p.2), ω)) :=
    hU.comp (continuous_fst.fst.prodMk continuous_snd)
  simpa only [slabLagBandHeatTest, Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := (volume : Measure Torus2))
      (f := fun (p : A × Torus2) (z : Torus2) =>
        inner ℝ (torusHeatSmoothingTest hr p.2 v z) (U ((p.1, z), ω)))
      (hTest.inner hField) isCompact_univ

end Test

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- Point and terminal-time moments for the actual flat-tested band on a
positive terminal slab (TeX L11558–11571). The same physical version appears
at every parameter, so the estimates can be combined with spatial increments. -/
theorem eventually_slabLagBandHeatTest_point_and_time_moments (S : YMHSetting n 𝔤 V) :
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
            ∀ (x : Torus2) (v : OneFormVal 𝔤),
            let L := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖
            let X (u : Icc a b) (ω : Ω) := slabLagBandHeatTest U hr v ((u, x), ω)
            (∀ u p, 2 ≤ p → eLpNorm (X u) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) * L)) ∧
            ∀ s t p, 2 ≤ p → eLpNorm (fun ω => X t ω - X s ω) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) * (L * min 1 (N ^ 2 * |(t : ℝ) - s|))) := by
  obtain ⟨Cpoint, hCpoint, hPoint⟩ :=
    exists_const_tested_lagBandCurvature_heatSmoothing_moment_le (P := P) (W := W)
      (n := n) (𝔤 := 𝔤) (V := V)
  filter_upwards [exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le_Icc
    (P := P) (W := W) S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ h hBracket
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχsmooth hχ hSupp
  obtain ⟨Ctime, hCtime, hTime⟩ := h hχsmooth hχ hSupp
  let C := max Cpoint Ctime
  refine ⟨C, hCpoint.trans_le (le_max_left _ _), ?_⟩
  intro κ T a b A₀ B hI hκ hT ha hab hbT q hq M
  have hT₀ : 0 < T := (ha.trans_le hab).trans_le hbT
  obtain ⟨hM, hTime⟩ := hTime hI hκ hT₀ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r hε hN hr hr₁ hW U hU hUL x v L X
  let H : ℝ≥0 := ⟨T, hT₀.le⟩
  let uNN (u : Icc a b) : ℝ≥0 := ⟨u, ha.le.trans u.2.1⟩
  let φ := torusHeatSmoothingTest hr x v
  have hIcc (u : Icc a b) : (u : ℝ) ∈ Icc 0 T := ⟨ha.le.trans u.2.1, u.2.2.trans hbT⟩
  have hPos (u : Icc a b) : 0 < uNN u := NNReal.coe_pos.mp (ha.trans_le u.2.1)
  have hUm (u : Icc a b) : Measurable (fun z : Torus2 × Ω => U ((u, z.1), z.2)) :=
    hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hσ : 0 ≤ min 1 (N * Real.sqrt r)⁻¹ := le_min zero_le_one (by positivity)
  have hLtime : Ctime * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ ≤ L := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Cpoint Ctime) ENNReal.toReal_nonneg) hσ)
      (norm_nonneg _)
  constructor
  · intro u p hp
    obtain ⟨_, _, U', hU', hRows, hRow, _, _, hMom⟩ :=
      hPoint hI hκ hT (b := uNN u) (hIcc u).2 hq hρ hχsmooth hχ hSupp ε hN hW hr hr₁ x v
    have hSame := hI.ae_lagLocalizedCurvature_version_eq_of_rows hκ hT (hPos u) (hIcc u).2
      hq hρ hχsmooth hχ hSupp hN hW (U := fun z => U ((u, z.1), z.2))
      (fun z => hUL (u, z)) hRow hRows
    have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure Torus2), U ((u, z), ω) = U' (z, ω) :=
      (Measure.ae_ae_comm (p := fun z ω => U ((u, z), ω) = U' (z, ω))
      (measurableSet_eq_fun (hUm u) hU')).1 (ae_of_all _ hSame)
    have hTests : X u =ᵐ[P] fun ω => ∫ z, inner ℝ (φ z) (U' (z, ω)) := by
      filter_upwards [hSpatial] with ω hω
      exact integral_congr_ae (hω.mono fun z hz => congrArg (inner ℝ (φ z)) hz)
    have hG : lollipopRowGronwallFactor S B (u : ℝ) ≤ M.toReal := by
      apply (ENNReal.ofReal_le_iff_le_toReal hM).1
      let G (t : ℝ) := curvature S (B t)
      have hExp : ENNReal.ofReal (lollipopRowGronwallFactor S B (u : ℝ)) ≤
          gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖) G 0 u :=
        ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) (hIcc u).1
      exact hExp.trans ((gronwallFactor_mono_const hBracket G 0 u).trans
        ((gronwallFactor_mono_interval hC₀ G le_rfl (hIcc u).2).trans
          (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)))
    have hPointFactor : Cpoint * lollipopRowGronwallFactor S B (u : ℝ) *
        min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ ≤ L := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left Cpoint Ctime) hG (Real.exp_nonneg _)
          (hCpoint.le.trans (le_max_left _ _))) hσ) (norm_nonneg _)
    rw [eLpNorm_congr_ae hTests]
    exact (hMom p hp).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hPointFactor (Real.sqrt_nonneg _)))
  · intro s t p hp
    obtain ⟨F, hF, hInc⟩ := hTime hρ hε hN (H := H) le_rfl hr hr₁ x v hW
    have hExact (u : Icc a b) : X u =ᵐ[P] (hW.cylindricalIntegration (F u) : Ω → ℝ) := by
      obtain ⟨G, hG, hEq, _⟩ := hI.exists_test_row_of_lagLocalizedCurvature_version
        hκ hT (hPos u) (hIcc u).2 hq hρ hχsmooth hχ hSupp hN hW
        (hUm u) (fun z => hUL (u, z)) φ
      have hWindow := cylindricalTimeWindow_tested_eq_terminalWindow q hSupp ρ ε N
        (b := uNN u) (H := H) (NNReal.coe_le_coe.1 (hIcc u).2) φ
      have hRow := hF u (hIcc u)
      change (F u : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        cylindricalTimeWindow H (fun z => ∫ y : Torus2,
          (lagLocalizedCovariantHeatKernel q ρ χ ε N (uNN u) y z.1 z.2).adjoint (φ y)) at hRow
      rw [hWindow] at hRow
      have hGF : G = F u := Subtype.ext (Lp.ext (hG.trans hRow.symm))
      rw [hGF] at hEq
      exact hEq
    have hDiff : (fun ω => X t ω - X s ω) =ᵐ[P]
        fun ω => hW.cylindricalIntegration (F t) ω - hW.cylindricalIntegration (F s) ω := by
      filter_upwards [hExact t, hExact s] with ω ht hs
      rw [ht, hs]
    rw [eLpNorm_congr_ae hDiff]
    refine ((hInc s (hIcc s) t (hIcc t)).2 p hp).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLtime
      (le_min zero_le_one (mul_nonneg (sq_nonneg N) (abs_nonneg _)))) (Real.sqrt_nonneg _)

/-- The flat smoothing weight absorbs the time and spatial box counts while
leaving decay in the dyadic band and a summable positive power of the
smoothing scale (TeX L11558–11571). -/
theorem lagBand_heatSmoothing_dyadic_decay {κ N r p : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hN : 1 ≤ N) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hp : 8 / κ ≤ p) :
    N ^ (2 / p) * r ^ (κ / 2 - 1 / p) * min 1 (N * Real.sqrt r)⁻¹ ≤
      N ^ (-κ / 4) * r ^ (κ / 8) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hp₀ : 0 < p := (div_pos (by norm_num) hκ).trans_le hp
  have hpκ : 1 / p ≤ κ / 8 := (div_le_iff₀ hp₀).2 (by
    have h := (div_le_iff₀ hκ).1 hp
    nlinarith only [h])
  let d := N * Real.sqrt r
  have hd : 0 < d := mul_pos hN₀ (Real.sqrt_pos.2 hr)
  have hCut : min 1 d⁻¹ ≤ d ^ (-κ / 2) := by
    rcases le_or_gt d 1 with hd₁ | hd₁
    · calc
        min 1 d⁻¹ ≤ 1 := min_le_left _ _
        _ = d ^ (0 : ℝ) := (Real.rpow_zero d).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith only [hκ])
    · calc
        min 1 d⁻¹ ≤ d⁻¹ := min_le_right _ _
        _ = d ^ (-1 : ℝ) := (Real.rpow_neg_one d).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd₁.le (by linarith only [hκ₁])
  have hFactor : d ^ (-κ / 2) = N ^ (-κ / 2) * r ^ (-κ / 4) := by
    dsimp only [d]
    rw [Real.mul_rpow hN₀.le (Real.sqrt_nonneg r), Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    rw [show (1 / 2 : ℝ) * (-κ / 2) = -κ / 4 by ring]
  calc
    _ ≤ N ^ (2 / p) * r ^ (κ / 2 - 1 / p) * (N ^ (-κ / 2) * r ^ (-κ / 4)) :=
      mul_le_mul_of_nonneg_left (hCut.trans_eq hFactor) (by positivity)
    _ = (N ^ (2 / p) * N ^ (-κ / 2)) * (r ^ (κ / 2 - 1 / p) * r ^ (-κ / 4)) := by ring
    _ = N ^ (2 / p - κ / 2) * r ^ (κ / 4 - 1 / p) := by
      rw [← Real.rpow_add hN₀, ← Real.rpow_add hr]
      rw [show 2 / p + -κ / 2 = 2 / p - κ / 2 by ring,
        show κ / 2 - 1 / p + -κ / 4 = κ / 4 - 1 / p by ring]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hN (by
        linarith only [hpκ, show 2 / p = 2 * (1 / p) by ring]))
      (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith only [hpκ]))
      (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hN₀.le _)

end YangMillsGlobal

end
