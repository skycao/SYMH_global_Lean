/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalTerminalBandDerivativeBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Prod
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalKernelGaussianBounds
import YangMillsGlobal.Stochastic.CylindricalKernelLollipopBase

/-! # Time increments of the flat-tested curvature lag band -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

private theorem sqrt_min_one_inv_sq_mul {N r : ℝ} (hN : 0 < N) (hr : 0 < r) :
    Real.sqrt (min 1 (N ^ 2 * r)⁻¹) = min 1 (N * Real.sqrt r)⁻¹ := by
  have hNrs : 0 < N * Real.sqrt r := mul_pos hN (Real.sqrt_pos.2 hr)
  have hSq : (N * Real.sqrt r) ^ 2 = N ^ 2 * r := by
    rw [mul_pow, Real.sq_sqrt hr.le]
  rw [← hSq, ← inv_pow]
  have hNonneg : 0 ≤ (N * Real.sqrt r)⁻¹ := inv_nonneg.2 hNrs.le
  by_cases h : (N * Real.sqrt r)⁻¹ ≤ 1
  · rw [min_eq_right h, min_eq_right (by nlinarith only [h, hNonneg]),
      Real.sqrt_sq hNonneg]
  · have hge := le_of_not_ge h
    rw [min_eq_left hge, min_eq_left (by nlinarith only [hge, hNonneg]), Real.sqrt_one]

/-- Internal (TeX L11564–11572). The actual flat-tested lag-band rows on one
noise horizon have the short-time increment bound in the cylindrical closure. -/
theorem exists_norm_sub_tested_terminal_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤),
            IsCylindricalWiener 𝓕 P W →
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ F : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤),
              (∀ u ∈ Ioo 0 T, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
                ‖F b - F a‖ ≤ C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                  (N ^ 2 * |b - a|) := by
  filter_upwards [exists_hasDerivAt_tested_terminal_lagLocalizedCurvature_sameWiener
    (P := P) (W := W) S] with C₀ h
  obtain ⟨hC₀, h⟩ := h
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨K, hK, h⟩ := h hχ hχ01 hSupp
  refine ⟨Real.sqrt K, Real.sqrt_pos.2 hK, ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, h⟩ := h hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R μ
  obtain ⟨F, hF, hDeriv⟩ := h hρ hε hN hH hr hr₁ x₀ v hW
  refine ⟨F, hF, ?_⟩
  let f (u : ℝ) : Lp (OneFormVal 𝔤) 2 μ := F u
  let L := Real.sqrt K * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖
  have hD (u : ℝ) (hu : u ∈ Ioo 0 T) :
      HasDerivWithinAt f (deriv f u) (Ioo 0 T) u ∧ ‖deriv f u‖ ≤ L * N ^ 2 := by
    obtain ⟨G, _, hDiff, _, hSq⟩ := hDeriv u hu
    have hEq : deriv f u = (G : Lp (OneFormVal 𝔤) 2 μ) := hDiff.deriv
    rw [hEq]
    refine ⟨hDiff.hasDerivWithinAt, ?_⟩
    change ‖G‖ ≤ L * N ^ 2
    have hRoot := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_sq (norm_nonneg _)] at hRoot
    refine hRoot.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ K * M.toReal ^ 2 * N ^ 4 * ‖v‖ ^ 2),
      Real.sqrt_mul (by positivity : 0 ≤ K * M.toReal ^ 2 * N ^ 4),
      Real.sqrt_mul (by positivity : 0 ≤ K * M.toReal ^ 2),
      Real.sqrt_mul hK.le, Real.sqrt_sq ENNReal.toReal_nonneg,
      show N ^ 4 = (N ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg N),
      Real.sqrt_sq (norm_nonneg _), sqrt_min_one_inv_sq_mul hN hr]
    dsimp only [L]
    ring
  intro a ha b hb
  have hMV := (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hD u hu).1) (fun u hu => (hD u hu).2) ha hb
  change ‖f b - f a‖ ≤ L * (N ^ 2 * |b - a|)
  simpa only [Real.norm_eq_abs, mul_assoc] using hMV

/-- A tested lag-band row is unchanged by extending the noise horizon past its terminal time. -/
theorem cylindricalTimeWindow_tested_eq_terminalWindow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (q : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ρ : ℝ → ℝ) (ε N : ℝ)
    {b H : ℝ≥0} (hbH : b ≤ H) (φ : C(Torus2, E)) :
    let R := fun z : ℝ × Torus2 => ∫ x : Torus2,
      (lagLocalizedCovariantHeatKernel q ρ χ ε N (b : ℝ) x z.1 z.2).adjoint (φ x)
    cylindricalTimeWindow H R = cylindricalTimeWindow b R := by
  intro R
  funext z
  unfold cylindricalTimeWindow
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) (b : ℝ)
  · have hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ) := ⟨hz.1, hz.2.trans (NNReal.coe_le_coe.2 hbH)⟩
    simp only [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz),
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (b : ℝ) from hz)]
    by_cases hzH : z.1 ∈ Ioc (0 : ℝ) (H : ℝ)
    · have hbz : (b : ℝ) < z.1 := lt_of_not_ge fun h => hz ⟨hzH.1, h⟩
      have hOut : N ^ 2 * ((b : ℝ) - z.1) ∉ Icc (1 / 16 : ℝ) 16 := fun h =>
        (by norm_num : ¬ (1 / 16 : ℝ) ≤ 0)
          (h.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.2 hbz.le)))
      rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH)]
      simp only [R, lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem q hSupp ρ ε N b _ _ _ hOut,
        map_zero, zero_apply, integral_zero]
    · exact indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ioc (0 : ℝ) (H : ℝ) from hzH) _

/-- Internal (TeX L11564–11572). The time increment of the actual flat-tested
lag band on the original Wiener process has both the short-time derivative
bound and the fixed-time bound, with the spatial smoothing gain in each. -/
theorem exists_norm_sub_and_eLpNorm_sub_tested_terminal_lagLocalizedCurvature_le
    [MeasurableSpace (OneFormVal 𝔤)] [BorelSpace (OneFormVal 𝔤)] (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) → Function.support χ ⊆ Icc (1 / 16 : ℝ) 16 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsInitialClassFlow S κ T A₀ B → κ < 1 → T ≤ 1 →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket T B q →
        let M := gronwallPertLoss S C₀ T B 2
        M ≠ ⊤ ∧ ∀ {ρ : ℝ → ℝ}, ρ ∈ mollifierClass →
          ∀ {ε N r : ℝ} {H : ℝ≥0}, 0 < ε → 0 < N → T ≤ (H : ℝ) →
          ∀ (hr : 0 < r), r ≤ 1 → ∀ (x₀ : Torus2) (v : OneFormVal 𝔤)
            (hW : IsCylindricalWiener 𝓕 P W),
            let R (u : ℝ) := cylindricalTimeWindow H (fun z => ∫ x : Torus2,
              (lagLocalizedCovariantHeatKernel q ρ χ ε N u x z.1 z.2).adjoint
                (torusHeatSmoothingTest hr x₀ v x))
            let μ : Measure (ℝ × Torus2) := volume
            ∃ F : ℝ → cylindricalIntervalClosure (OneFormVal 𝔤),
              (∀ u ∈ Ioo 0 T, (F u : Lp (OneFormVal 𝔤) 2 μ) =ᵐ[μ] R u) ∧
              ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
                let D := C * M.toReal * min 1 (N * Real.sqrt r)⁻¹ * ‖v‖ *
                  min 1 (N ^ 2 * |b - a|)
                ‖F b - F a‖ ≤ D ∧
                ∀ p : ℝ, 2 ≤ p →
                  eLpNorm (fun ω => hW.cylindricalIntegration (F b) ω -
                    hW.cylindricalIntegration (F a) ω) (ENNReal.ofReal p) P ≤
                    ENNReal.ofReal (Real.sqrt (p + 2) * D) := by
  obtain ⟨L, hL, hFixed⟩ :=
    exists_const_tested_lagBandCurvature_heatSmoothing_moment_le (n := n) (𝔤 := 𝔤)
      (V := V) (P := P) (W := W)
  let K := 2 * ‖S.bracket.toContinuousBilinearMap‖
  filter_upwards [exists_norm_sub_tested_terminal_lagLocalizedCurvature_le
    (P := P) (W := W) S, eventually_ge_atTop K] with C₀ hShort hK
  obtain ⟨hC₀, hShort⟩ := hShort
  refine ⟨hC₀, ?_⟩
  intro χ hχ hχ01 hSupp
  obtain ⟨J, hJ, hShort⟩ := hShort hχ hχ01 hSupp
  let C := max J (2 * L)
  refine ⟨C, hJ.trans_le (le_max_left _ _), ?_⟩
  intro κ T A₀ B hI hκ hT q hq M
  obtain ⟨hM, hShort⟩ := hShort hI hκ hT hq
  refine ⟨hM, ?_⟩
  intro ρ hρ ε N r H hε hN hH hr hr₁ x₀ v hW R μ
  obtain ⟨F, hF, hShort⟩ := hShort hρ hε hN hH hr hr₁ x₀ v hW
  refine ⟨F, hF, ?_⟩
  let Y := OneFormVal 𝔤
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  let φ := torusHeatSmoothingTest hr x₀ v
  let σ := min 1 (N * Real.sqrt r)⁻¹
  have hσ : 0 ≤ σ := le_min zero_le_one (inv_nonneg.2 (mul_nonneg hN.le (Real.sqrt_nonneg r)))
  have hLoss (u : ℝ) (hu : u ∈ Ioo 0 T) :
      lollipopRowGronwallFactor S B u ≤ M.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM).1
    let Bcurv (t : ℝ) := curvature S (B t)
    have hExp : ENNReal.ofReal (lollipopRowGronwallFactor S B u) ≤
        gronwallFactor K Bcurv 0 u :=
      ofReal_exp_curvature01_le_gronwallFactor S B (c := K) (by positivity) hu.1.le
    exact hExp.trans ((gronwallFactor_mono_const hK Bcurv 0 u).trans
      ((gronwallFactor_mono_interval hC₀ Bcurv le_rfl hu.2.le).trans
        (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)))
  have hRow (u : ℝ) (hu : u ∈ Ioo 0 T) : ‖F u‖ ≤ L * M.toReal * σ * ‖v‖ := by
    let uNN : ℝ≥0 := ⟨u, hu.1.le⟩
    have huH : uNN ≤ H := NNReal.coe_le_coe.1 (hu.2.le.trans hH)
    obtain ⟨J₀, G₀, X₀, hX₀, hXW₀, hJ₀, hTest₀, hNorm, _⟩ :=
      hFixed hI hκ hT (b := uNN) hu.2.le hq hρ hχ hχ01 hSupp ε hN hW hr hr₁ x₀ v
    obtain ⟨J₁, G₁, X₁, hX₁, hXW₁, hJ₁, _, hTest₁, hG₁, _⟩ :=
      hI.exists_tested_lagBandCurvature_sameWiener hκ hT (b := uNN) hu.2.le hq
        hρ hχ hχ01 hSupp ε hN hW φ
    -- Both jointly measurable fields integrate the same basis rows on W.
    have hSections (x : Torus2) : ∀ᵐ ω ∂P, X₀ (x, ω) = X₁ (x, ω) := by
      have hEq : J₀ x = J₁ x := funext fun j =>
        Subtype.ext (Lp.ext ((hJ₀ x j).trans (hJ₁ x j).symm))
      have hX := hXW₀ x
      rw [hEq] at hX
      exact hX.trans (hXW₁ x).symm
    have hSpatial : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2), X₀ (x, ω) = X₁ (x, ω) :=
      (Measure.ae_ae_comm (p := fun x ω => X₀ (x, ω) = X₁ (x, ω))
        (measurableSet_eq_fun hX₀ hX₁)).1 (ae_of_all _ hSections)
    have hIntegrals : (fun ω => ∫ x, inner ℝ (φ x) (X₀ (x, ω))) =ᵐ[P]
        (fun ω => ∫ x, inner ℝ (φ x) (X₁ (x, ω))) :=
      hSpatial.mono fun ω hω => integral_congr_ae (hω.mono fun x hx => congrArg (inner ℝ (φ x)) hx)
    have hG₀₁ : G₀ = G₁ := hW.cylindricalIntegration.injective
      (Lp.ext (hTest₀.symm.trans (hIntegrals.trans hTest₁)))
    have hWin := cylindricalTimeWindow_tested_eq_terminalWindow q hSupp ρ ε N huH φ
    have hEq : F u = G₁ :=
      Subtype.ext (Lp.ext (((hF u hu).trans (Eventually.of_forall (congrFun hWin))).trans hG₁.symm))
    rw [hEq, ← hG₀₁]
    exact hNorm.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hLoss u hu) hL.le) hσ) (norm_nonneg _))
  intro a ha b hb D
  let B₀ := C * M.toReal * σ * ‖v‖
  have hB₀ : 0 ≤ B₀ := by
    dsimp only [B₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hJ.le.trans (le_max_left _ _))
      ENNReal.toReal_nonneg) hσ) (norm_nonneg _)
  have hTime : 0 ≤ N ^ 2 * |b - a| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hSmall : ‖F b - F a‖ ≤ B₀ * (N ^ 2 * |b - a|) :=
    (hShort a ha b hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left J (2 * L))
          ENNReal.toReal_nonneg) hσ) (norm_nonneg _)) hTime)
  have hLarge : ‖F b - F a‖ ≤ B₀ := calc
    _ ≤ ‖F b‖ + ‖F a‖ := norm_sub_le _ _
    _ ≤ L * M.toReal * σ * ‖v‖ + L * M.toReal * σ * ‖v‖ :=
      add_le_add (hRow b hb) (hRow a ha)
    _ = 2 * L * M.toReal * σ * ‖v‖ := by ring
    _ ≤ B₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right J (2 * L)) ENNReal.toReal_nonneg) hσ)
      (norm_nonneg _)
  have hBoth : ‖F b - F a‖ ≤ D := by
    change ‖F b - F a‖ ≤ B₀ * min 1 (N ^ 2 * |b - a|)
    rw [mul_min_of_nonneg _ _ hB₀, mul_one]
    exact le_min hLarge hSmall
  refine ⟨hBoth, fun p hp => ?_⟩
  exact (hW.eLpNorm_sub_cylindricalIntegration_le_sqrt_add_two (F b) (F a) hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBoth (Real.sqrt_nonneg _)))

end YangMillsGlobal
