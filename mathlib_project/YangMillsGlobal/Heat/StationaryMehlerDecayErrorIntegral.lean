/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerQuadraticError

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrated Mehler error in the curvature quadratic term -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace YangMillsGlobal.Proofs

theorem lintegral_mehlerTorusError_le {c C T σ : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hσT : σ < T)
    (error : ℝ → Torus2 → Torus2 → ℝ)
    (hErr : ∀ s ∈ Ioc 0 σ, ∀ y x : Torus2,
      |error s y x| ≤ C * (Real.exp (-(c * dist x y ^ 2 / (T - s))) / (T - s)) ^ 2) :
    (∫⁻ s in Ioc 0 σ, ∫⁻ y : Torus2, ∫⁻ x : Torus2, ENNReal.ofReal |error s y x|) ≤
      volume (univ : Set Torus2) * ENNReal.ofReal (C * (Real.pi / c) * Real.log (T / (T - σ))) := by
  have hT : 0 < T := hσ.trans_lt hσT
  let W := C * (Real.pi / c)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hSpace (s : ℝ) (hs : s ∈ Ioc 0 σ) (y : Torus2) :
      (∫⁻ x : Torus2, ENNReal.ofReal |error s y x|) ≤ ENNReal.ofReal (W * (T - s)⁻¹) := by
    have hsT : 0 < T - s := sub_pos.2 (hs.2.trans_lt hσT)
    let g (x : Torus2) := C * (Real.exp (-(c * dist x y ^ 2 / (T - s))) / (T - s)) ^ 2
    have hCont : Continuous g := by
      dsimp only [g]
      fun_prop
    have hg : Integrable g := hCont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg₀ : 0 ≤ᵐ[volume] g := Eventually.of_forall fun _ => mul_nonneg hC (sq_nonneg _)
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hErr s hs y x)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg hg₀]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [g]
    rw [integral_const_mul]
    calc
      _ ≤ C * (Real.pi / (c * (T - s))) := mul_le_mul_of_nonneg_left
        (by simpa only [dist_comm y] using integral_sq_mehlerTorusGaussian_le hc hsT y) hC
      _ = _ := by dsimp only [W]; rw [div_mul_eq_div_div, div_eq_mul_inv (Real.pi / c)]; ring
  have hContinuous : ContinuousOn (fun s : ℝ => W * (T - s)⁻¹) (Icc 0 σ) :=
    continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.inv₀
      (fun s hs => sub_ne_zero.mpr (ne_of_gt (hs.2.trans_lt hσT))))
  have hIntegrable : IntervalIntegrable (fun s : ℝ => W * (T - s)⁻¹) volume 0 σ :=
    hContinuous.intervalIntegrable_of_Icc hσ
  have hAe : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) σ)] fun s => W * (T - s)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hW (inv_nonneg.2 (sub_nonneg.2 (hs.2.trans hσT.le)))
  have hTime : (∫ s in (0 : ℝ)..σ, (T - s)⁻¹) = Real.log (T / (T - σ)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r⁻¹), sub_zero]
    exact integral_inv_of_pos (sub_pos.2 hσT) hT
  calc
    _ ≤ ∫⁻ s in Ioc 0 σ, volume (univ : Set Torus2) * ENNReal.ofReal (W * (T - s)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      refine (lintegral_mono (hSpace s hs)).trans_eq ?_
      rw [lintegral_const, mul_comm]
    _ = _ := by
      rw [lintegral_const_mul' _ _ (measure_ne_top volume _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable.1 hAe,
        ← intervalIntegral.integral_of_le hσ, intervalIntegral.integral_const_mul, hTime]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def mehlerPoleLift (y : Torus2) : Fin 2 → ℝ :=
  fun j => (AddCircle.equivIco (2 * Real.pi) 0 (y j) : ℝ)

private theorem torusProj_mehlerPoleLift (y : Torus2) : torusProj (mehlerPoleLift y) = y := by
  funext j
  exact AddCircle.coe_equivIco

/-- Difference of the two localized curvature quadratic traces at a
positive source time. The source integral only uses these positive times. -/
@[expose] noncomputable def stationaryMehlerTerminalQuadraticDifference
    (S : YMHSetting n 𝔤 V) {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B)
    (q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
    (χ : (Fin 2 → ℝ) → ℝ) (a : ℝ) (y x : Torus2) : ℝ :=
  if ha : a ∈ Ioo 0 (U : ℝ) then
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let ξ : Fin 2 → ℝ := fun j => (AddCircle.equivIco (2 * Real.pi) 0 (y j) : ℝ)
    let z := centredCellLift ξ x - ξ
    let b : ℝ≥0 := ⟨U - a, sub_nonneg.2 ha.2.le⟩
    let X := curvature S (B a) (torusProj ξ) 0 1
    let D := oneFormDiagonalAction S.bracket
    let hShift : IsYMFlowOn S (Icc 0 (b : ℝ)) (fun r => B (a + r)) :=
      (hB.comp_const_add a).mono fun _r hr =>
        ⟨add_nonneg ha.1.le hr.1, (add_le_add le_rfl hr.2).trans_eq (add_sub_cancel _ _)⟩
    let P := transportAlongRay D
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      (B := fun r => B (a + r)) (s := 0) (T := (b : ℝ)) hShift.1.continuousOn ξ b z 1
    let A := χ z • P.adjoint.comp (q a (torusProj ξ) U x)
    let M := χ z • stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z
    let F := curvatureHeatAction S.bracket (curvature S (B a) (torusProj ξ))
    let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
    (∑ j, inner ℝ (A (e j)) (F (A (e j)))) - (∑ j, inner ℝ (M (e j)) (F (M (e j))))
  else 0

/-- The bound of TeX lines 12736–12743, including the factor
`log (U / (U - σ))` from integrating the inverse terminal lag. -/
theorem exists_lintegral_stationaryMehlerTerminalQuadraticDifference_le
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S U B).toReal
          let Υ := (nearYangMillsFlowNorm S U B).toReal
          (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5 ≤ c₀ → c₀ ≤ 1 →
          ∀ {σ : ℝ}, 0 ≤ σ → σ < (U : ℝ) →
            (∫⁻ a in Ioc 0 σ, ∫⁻ y : Torus2, ∫⁻ x : Torus2,
              ENNReal.ofReal |stationaryMehlerTerminalQuadraticDifference S hB q χ a y x|) ≤
              volume (univ : Set Torus2) *
                ENNReal.ofReal (C * Φ * (c₀ + (U : ℝ) ^ (10 : ℕ)) *
                  Real.exp (K * U * Φ) ^ 2 * Real.log (U / (U - σ))) := by
  obtain ⟨c, K, C, hc, hK, hC, hPoint⟩ :=
    exists_abs_stationaryMehler_quadratic_sub_le S hχ hχs hχ₁ hχN
  refine ⟨K, C * (Real.pi / c), hK, by positivity, ?_⟩
  intro U B hB q hq hU₁ c₀ Φ Υ hSmall hc₀₁ σ hσ hσU
  have hU₀ : 0 < (U : ℝ) := hσ.trans_lt hσU
  have hΦ₀ : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΥ₀ : 0 ≤ Υ := ENNReal.toReal_nonneg
  have hc₀ : 0 ≤ c₀ := (show 0 ≤ (U : ℝ) * (1 + U * Φ) ^ 5 * Υ *
    (1 + U * Υ) ^ 5 by positivity).trans hSmall
  let W := C * Φ * (c₀ + (U : ℝ) ^ (10 : ℕ)) * Real.exp (K * U * Φ) ^ 2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hΦFin := (nearYangMills_sourceNorms_ne_top_of_isYMFlowOn S hU₀ hB).1
  have hErr (a : ℝ) (ha : a ∈ Ioc 0 σ) (y x : Torus2) :
      |stationaryMehlerTerminalQuadraticDifference S hB q χ a y x| ≤
        W * (Real.exp (-(c * dist x y ^ 2 / (U - a))) / (U - a)) ^ 2 := by
    have haU : a ∈ Ioo 0 (U : ℝ) := ⟨ha.1, ha.2.trans_lt hσU⟩
    let b : ℝ≥0 := ⟨U - a, sub_nonneg.2 haU.2.le⟩
    have hb : 0 < (b : ℝ) := sub_pos.2 haU.2
    have hab : a + (b : ℝ) = U := add_sub_cancel _ _
    have hX : ‖curvature S (B a) y 0 1‖ ≤ Φ := by
      apply (ENNReal.ofReal_le_iff_le_toReal hΦFin).1
      rw [ofReal_norm]
      exact le_iSup (fun p : Icc 0 (U : ℝ) × Torus2 => ‖curvature S (B p.1) p.2 0 1‖ₑ)
        (⟨a, ⟨ha.1.le, haU.2.le⟩⟩, y)
    have h := hPoint hB hq hU₁ hSmall hc₀₁ ha.1 hb hab.le
      (fun j => (AddCircle.equivIco (2 * Real.pi) 0 (y j) : ℝ)) x
    have hLift : torusProj (fun j => (AddCircle.equivIco (2 * Real.pi) 0 (y j) : ℝ)) = y :=
      torusProj_mehlerPoleLift y
    calc
      _ ≤ C * ‖curvature S (B a) y 0 1‖ * (c₀ + (b : ℝ) ^ (10 : ℕ)) *
          Real.exp (K * U * Φ) ^ 2 *
            (Real.exp (-(c * dist x y ^ 2 / (b : ℝ))) / (b : ℝ)) ^ 2 := by
        rw [stationaryMehlerTerminalQuadraticDifference, dite_eq_left haU]
        simpa only [hab, hLift] using h
      _ ≤ _ := by
        dsimp only [W, b]
        gcongr <;> first | exact sub_le_self _ ha.1.le | rfl
  refine (lintegral_mehlerTorusError_le hc hW hσ hσU _ hErr).trans_eq ?_
  congr 2
  dsimp only [W]
  ring

end YangMillsGlobal.Proofs
