/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Stochastic.CylindricalLollipopJointMoments

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.CylindricalLollipopWeightedSup
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Loss-controlled moments of the weighted scalar lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

private theorem exists_lollipop_chaining_factor_bound : ∃ J : ℝ, 0 < J ∧
    ∀ p : ℝ, 9 ≤ p → (2 : ℝ≥0∞) ^ (4 / p) *
      (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ ≤ ENNReal.ofReal J := by
  let g : ℝ≥0∞ := (1 - (2 : ℝ≥0∞) ^ (-1 / 18 : ℝ))⁻¹
  have hg : g ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).ne'
  refine ⟨2 * g.toReal + 1, by positivity, fun p hp => ?_⟩
  have hdiv : 4 / p ≤ 4 / 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have hpow : (2 : ℝ≥0∞) ^ (4 / p) ≤ 2 := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (hdiv.trans (by norm_num : (4 : ℝ) / 9 ≤ 1))
  have hInv : (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ ≤ g :=
    ENNReal.inv_le_inv' (tsub_le_tsub_left
      (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith only [hdiv] : 4 / p - 1 / 2 ≤ (-1 / 18 : ℝ))) 1)
  calc
    _ ≤ 2 * g := mul_le_mul' hpow hInv
    _ = ENNReal.ofReal (2 * g.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal hg]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

private theorem lollipop_point_coefficient_le {d C₁ C₂ G M L : ℝ}
    (hG : G ≤ M) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    √d * G * √C₁ * L + √(d * C₂) * M ≤ (√d * √C₁ + √(d * C₂)) * M * L := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h₁ : √d * G * √C₁ * L ≤ √d * √C₁ * M * L := calc
    _ ≤ √d * M * √C₁ * L := by gcongr
    _ = _ := by ring
  have h₂ : √(d * C₂) * M ≤ √(d * C₂) * M * L :=
    le_mul_of_one_le_right (by positivity) hL
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem lollipop_space_coefficient_le {d C M R p L : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hM : 1 ≤ M) (hR : 0 < R) (hp : 0 ≤ p + 2)
    (hL : 1 ≤ L) :
    √((p + 2) * (d * (C * M * R⁻¹))) * √(2 * R) ≤
      √(2 * d * C) * (√(p + 2) * M * L) := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hBase : 0 ≤ (p + 2) * (d * (C * M * R⁻¹)) := by positivity
  have hSqrt : √M ≤ M := (Real.sqrt_le_left hM₀).2 (by
    rw [sq]
    exact le_mul_of_one_le_right hM₀ hM)
  calc
    _ = √(((p + 2) * (d * (C * M * R⁻¹))) * (2 * R)) := (Real.sqrt_mul hBase _).symm
    _ = √((2 * d * C) * ((p + 2) * M)) := by congr 1; field_simp
    _ = √(2 * d * C) * (√(p + 2) * √M) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * d * C), Real.sqrt_mul hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) hL)) (Real.sqrt_nonneg _)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}
  {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weighted short-lag moment estimate of TeX 11593–11600 for the
continuous scalar version of the actual covariant lollipop integral. Its
identification with the integral is almost sure at each parameter. -/
theorem eventually_exists_covariantLollipop_weighted_shortLag_moment
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ δ : ℝ}, 0 < κ → 0 ≤ δ → δ ≤ κ / 12 →
      ∃ C : ℝ, 0 < C ∧ ∀ {T H R C_B : ℝ},
        0 < T → T ≤ 1 → 0 < R → 2 * R ≤ H → H ≤ 1 → 1 ≤ C_B →
        ∀ (ϰ : ℝ) {B : ℝ → Torus2 → OneFormVal 𝔤},
          IsYMFlowOn S (Icc 0 (T + H)) B →
          lossFactor S C₀ ϰ (T + H) B ≤ ENNReal.ofReal (C_B * (T + H) ^ (-δ)) →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
          IsCovHeatKernelCurv S S.bracket (T + H) B q →
        ∀ (hW : IsCylindricalWiener 𝓕 P W),
          let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
          let d := Module.finrank ℝ (OneFormVal 𝔤)
          ∃ (F : Q → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤))
            (Z : (Q × Torus2) × Ω → ℝ),
            (∀ a x j,
              (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
                cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
            Measurable Z ∧ (∀ ω, Continuous fun z => Z (z, ω)) ∧
            (∀ a x, (fun ω => Z ((a, x), ω)) =ᵐ[P]
              fun ω => ‖hW.cylindricalVectorIntegral (F a x) ω‖) ∧
            let Y (ω : Ω) :=
              ⨆ z : Q × Torus2, ENNReal.ofReal (z.1.1.1 ^ (κ / 2)) * ‖Z (z, ω)‖ₑ
            Measurable Y ∧ ∀ p : ℝ, 2 ≤ p →
              eLpNorm Y (ENNReal.ofReal p) P ≤
                ENNReal.ofReal (C * √p * C_B * R ^ (κ / 100) * H ^ (κ / 4)) := by
  obtain ⟨J, hJ, hSeries⟩ := exists_lollipop_chaining_factor_bound
  filter_upwards [eventually_exists_continuous_covariantLollipop_scalar_norm
    (P := P) (𝓕 := 𝓕) (W := W) S,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ h hC₀K
  obtain ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hVersion⟩ := h
  intro κ δ hκ hδ hδκ
  obtain ⟨Cw, hCw, hPower⟩ := lollipop_weighted_power_bound hκ hδκ
  let d := Module.finrank ℝ (OneFormVal 𝔤)
  let ca := √d * √C₁ + √((d : ℝ) * C₂)
  let cb := √(2 * (d : ℝ) * C₃)
  let Cg := (4 * ca * √2 + cb) * J + ca + 1
  let p₀ := max 9 (24 / κ)
  have hp₀ : 9 ≤ p₀ := le_max_left _ _
  have hCa : 0 ≤ ca := by dsimp only [ca]; positivity
  have hCb : 0 ≤ cb := Real.sqrt_nonneg _
  have hCg : 0 < Cg := by dsimp only [Cg]; positivity
  refine ⟨Cg * Cw * √(p₀ + 2), by positivity, ?_⟩
  intro T H R C_B hT hT₁ hR hRH hH₁ hCB ϰ B hB hLoss q hq hW Q _
  let U := T + H
  let M := gronwallPertLoss S C₀ U B 2
  let G := lollipopRowGronwallFactor S B U
  let L := √(Real.log (2 / R)) + 1
  let N := (T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R)
  have hH : 0 < H := (by positivity : 0 < 2 * R).trans_le hRH
  have hU : 0 < U := add_pos hT hH
  have hCB₀ : 0 ≤ C_B := zero_le_one.trans hCB
  have hL : 1 ≤ L := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hMle : M ≤ ENNReal.ofReal (C_B * U ^ (-δ)) :=
    (gronwallPertLoss_mono_k S C₀ U B (by decide : 2 ≤ 10)).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ U B).trans hLoss)
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMle
  let Fcurv (t : ℝ) := curvature S (B t)
  have hGr := gronwallFactor_le_gronwallPertLoss S C₀ U B 2
  have hM₁ : 1 ≤ M.toReal := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono hM ((one_le_gronwallFactor hC₀ Fcurv 0 U).trans hGr)
  have hG : G ≤ M.toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal hM).1
    have hExp : ENNReal.ofReal G ≤
        gronwallFactor (2 * ‖S.bracket.toContinuousBilinearMap‖) Fcurv 0 U :=
      ofReal_exp_curvature01_le_gronwallFactor S B (by positivity) hU.le
    exact hExp.trans ((gronwallFactor_mono_const hC₀K Fcurv 0 U).trans hGr)
  have hMReal : M.toReal ≤ C_B * H ^ (-δ) :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hMle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hCB₀ (Real.rpow_nonneg hU.le _)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH (by dsimp only [U]; linarith)
        (neg_nonpos.mpr hδ)) hCB₀)
  obtain ⟨F, Z, hF, hZ, hCont, hEq, hSup⟩ := hVersion hR hT.le
    (add_le_add_right hRH T) (by linarith only [hT₁, hH₁])
    (hB.mono Ioc_subset_Icc_self) (twoFormL1LinfNorm_curvature_ne_top S hU hB) hq hM hW
  refine ⟨F, Z, hF, hZ, hCont, hEq, ?_⟩
  intro Y
  have hLarge (p : ℝ) (hp : p₀ ≤ p) : Measurable Y ∧
      eLpNorm Y (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (Cg * Cw * √(p + 2) * C_B * R ^ (κ / 100) * H ^ (κ / 4)) := by
    have hp9 : 9 ≤ p := hp₀.trans hp
    have hp2 : 2 ≤ p := (by norm_num : (2 : ℝ) ≤ 9).trans hp9
    have hpPos : 0 < p := zero_lt_two.trans_le hp2
    obtain ⟨hY, hMom⟩ := (hSup p hp2).2.2 hT
    obtain ⟨hWY, hWmom⟩ := measurable_weighted_lollipop_sup_and_eLpNorm_le
      hR hT.le hκ.le rfl Z hZ hCont hY
    refine ⟨hWY, ?_⟩
    let A := √(p + 2) * (√d * G * √C₁ * L + √((d : ℝ) * C₂) * M.toReal)
    let Bp := √((p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹)))
    let D := 4 * A * √2 + Bp * √(2 * R)
    let X := √(p + 2) * M.toReal * L
    let E := (2 : ℝ≥0∞) ^ (4 / p) * (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹
    have hG₀ : 0 ≤ G := Real.exp_nonneg _
    have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
    have hD₀ : 0 ≤ D := by dsimp only [D, Bp]; positivity
    have hX₀ : 0 ≤ X := by dsimp only [X]; positivity
    have hA : A ≤ ca * X := by
      calc
        _ ≤ √(p + 2) * (ca * M.toReal * L) :=
          mul_le_mul_of_nonneg_left (lollipop_point_coefficient_le hG ENNReal.toReal_nonneg hL)
            (Real.sqrt_nonneg _)
        _ = _ := by dsimp only [X]; ring
    have hSpace : Bp * √(2 * R) ≤ cb * X :=
      lollipop_space_coefficient_le (Nat.cast_nonneg d) hC₃.le hM₁ hR (by positivity) hL
    have hD : D ≤ (4 * ca * √2 + cb) * X := by
      have ht := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 4))
        (Real.sqrt_nonneg 2)
      exact (add_le_add ht hSpace).trans_eq (by ring)
    have hDX : D * J + A ≤ Cg * X := by
      refine (add_le_add (mul_le_mul_of_nonneg_right hD hJ.le) hA).trans ?_
      dsimp only [Cg]
      linarith only [mul_nonneg zero_le_one hX₀]
    have hLocal : ENNReal.ofReal D * E + ENNReal.ofReal A ≤
        ENNReal.ofReal (Cg * √(p + 2) * C_B * H ^ (-δ) * L) := by
      calc
        _ ≤ ENNReal.ofReal D * ENNReal.ofReal J + ENNReal.ofReal A :=
          add_le_add (mul_le_mul_right (hSeries p hp9) _) le_rfl
        _ = ENNReal.ofReal (D * J + A) := by
          rw [ENNReal.ofReal_add (mul_nonneg hD₀ hJ.le) hA₀, ENNReal.ofReal_mul hD₀]
        _ ≤ ENNReal.ofReal (Cg * X) := ENNReal.ofReal_le_ofReal hDX
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have hXle : X ≤ √(p + 2) * (C_B * H ^ (-δ)) * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMReal (Real.sqrt_nonneg _)) hL₀
          exact (mul_le_mul_of_nonneg_left hXle hCg.le).trans_eq (by ring))
    have hMoment : eLpNorm (fun ω => ⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ)
        (ENNReal.ofReal p) P ≤ (ENNReal.ofReal N) ^ p⁻¹ *
          (ENNReal.ofReal D * E + ENNReal.ofReal A) := by
      simpa only [A, Bp, D, E, L, G, N, M, U, mul_assoc] using hMom
    calc
      _ ≤ ENNReal.ofReal ((2 * R) ^ (κ / 2)) *
            ((ENNReal.ofReal N) ^ p⁻¹ *
              ENNReal.ofReal (Cg * √(p + 2) * C_B * H ^ (-δ) * L)) :=
        hWmom.trans (mul_le_mul_right (hMoment.trans (mul_le_mul_right hLocal _)) _)
      _ = ENNReal.ofReal (Cg * √(p + 2) * C_B * ((2 * R) ^ (κ / 2) * N ^ p⁻¹ * H ^ (-δ) * L)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hN (inv_nonneg.mpr hpPos.le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ 2 * R) _)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hb := hPower hR hRH hH₁ hT.le hT₁ hp
        have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ Cg * √(p + 2) * C_B by positivity)
        exact hc.trans_eq (by ring))
  refine ⟨(hLarge p₀ le_rfl).1, fun p hp => ?_⟩
  let p' := max p p₀
  have hMax : p' ≤ p₀ * p := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (by positivity) (by linarith only [hp₀])
    · exact le_mul_of_one_le_right (by positivity) (one_le_two.trans hp)
  have hSqrt : √(p' + 2) ≤ √(p₀ + 2) * √p := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ p₀ + 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hMax, hp])
  calc
    _ ≤ eLpNorm Y (ENNReal.ofReal p') P :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ ≤ ENNReal.ofReal (Cg * Cw * √(p' + 2) * C_B * R ^ (κ / 100) * H ^ (κ / 4)) :=
      (hLarge p' (le_max_right _ _)).2
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hRoot := mul_le_mul_of_nonneg_left hSqrt (mul_nonneg hCg.le hCw.le)
      have hRadius := Real.rpow_nonneg hR.le (κ / 100)
      have hHorizon := Real.rpow_nonneg hH.le (κ / 4)
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRoot hCB₀) hRadius) hHorizon
      exact hb.trans_eq (by ring))

end YangMillsGlobal

end
