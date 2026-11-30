/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalLollipopHeatRectangle
public import YangMillsGlobal.Stochastic.CylindricalLollipopScalarVersion
public import YangMillsGlobal.Stochastic.CylindricalLollipopSpatialIncrements

import Mathlib.Data.Fin.Tuple.Basic
import YangMillsGlobal.Stochastic.CylindricalKernelRectangleChaining
import YangMillsGlobal.Stochastic.CylindricalLollipopTorusBoxes

/-! # Joint scalar moments of the time and space lollipop -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual E}

private theorem eLpNorm_norm_cylindricalVectorIntegral_le
    (hW : IsCylindricalWiener 𝓕 P W)
    (F : Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
    {A p : ℝ} (hp : 2 ≤ p) (hF : √(∑ j, ‖F j‖ ^ 2) ≤ A) :
    eLpNorm (fun ω => ‖hW.cylindricalVectorIntegral F ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (√(p + 2) * A) := by
  have hTrace : √(∑ j, ‖F j - 0‖ ^ 2) ≤ A := by simpa only [sub_zero] using hF
  have hEq : (fun ω => hW.cylindricalVectorIntegral F ω -
      hW.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P] hW.cylindricalVectorIntegral F := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    have h₀ : hW.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
    rw [h₀, sub_zero]
  rw [eLpNorm_norm _ (hW.stronglyMeasurable_cylindricalVectorIntegral F).aestronglyMeasurable,
    ← eLpNorm_congr_ae hEq]
  exact hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp hTrace

private theorem eLpNorm_sub_lollipopNorm_le_of_timeDirections
    (hW : IsCylindricalWiener 𝓕 P W) {R T A p : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hp : 2 ≤ p)
    {Q : Set (ℝ × ℝ)} (hQ : Q = Icc R (2 * R) ×ˢ Icc (0 : ℝ) T)
    (F : Q → Fin (Module.finrank ℝ E) → cylindricalIntervalClosure E)
    (hPoint : ∀ a, √(∑ j, ‖F a j‖ ^ 2) ≤ A)
    (hDir : ∀ a b : Q, (a.1.2 = b.1.2 ∨ a.1.1 + a.1.2 = b.1.1 + b.1.2) →
      √(∑ j, ‖F a j - F b j‖ ^ 2) ≤ A * √(|a.1.1 - b.1.1| / R)) (a b : Q) :
    eLpNorm (fun ω => ‖hW.cylindricalVectorIntegral (F a) ω‖ -
      ‖hW.cylindricalVectorIntegral (F b) ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * (√(p + 2) * A) *
        √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1)) := by
  classical
  subst Q
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  let X (v : ℝ × ℝ) (ω : Ω) :=
    if hv : v ∈ Q then ‖hW.cylindricalVectorIntegral (F ⟨v, hv⟩) ω‖ else 0
  have hX (v : Q) : X v = fun ω => ‖hW.cylindricalVectorIntegral (F v) ω‖ :=
    funext fun _ => dite_eq_left v.2
  have hAp : 0 ≤ √(p + 2) * A := mul_nonneg (Real.sqrt_nonneg _) hA
  have h := eLpNorm_sub_le_of_heatRectangle_directions X (one_le_two.trans hp) hR hAp
    (fun v hv => by
      rw [show X v = _ from hX ⟨v, hv⟩]
      exact eLpNorm_norm_cylindricalVectorIntegral_le hW _ hp (hPoint ⟨v, hv⟩))
    (fun v hv w hw he => by
      rw [show X v = _ from hX ⟨v, hv⟩, show X w = _ from hX ⟨w, hw⟩, mul_assoc]
      have hm : AEStronglyMeasurable (fun ω => ‖hW.cylindricalVectorIntegral (F ⟨v, hv⟩) ω‖ -
          ‖hW.cylindricalVectorIntegral (F ⟨w, hw⟩) ω‖) P :=
        ((hW.stronglyMeasurable_cylindricalVectorIntegral (F ⟨v, hv⟩)).norm.sub
          (hW.stronglyMeasurable_cylindricalVectorIntegral (F ⟨w, hw⟩)).norm).aestronglyMeasurable
      exact (eLpNorm_mono hm (fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_norm_sub_norm_le _ _)).trans
          (hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp
            (hDir ⟨v, hv⟩ ⟨w, hw⟩ he))) a a.2 b b.2
  have hEq : ((fun ω => ‖hW.cylindricalVectorIntegral (F a) ω‖) -
      (fun ω => ‖hW.cylindricalVectorIntegral (F b) ω‖)) =
        fun ω => ‖hW.cylindricalVectorIntegral (F a) ω‖ -
          ‖hW.cylindricalVectorIntegral (F b) ω‖ := by
    funext ω
    rw [Pi.sub_apply]
  simpa only [hX, hEq] using h

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Scalar (L^p) increments of a single family of actual lollipop rows.
The time increment is taken at fixed terminal position. The spatial increment
compares the scalar norms after using the ray-transport estimate (TeX L11605–11659). -/
theorem eventually_exists_covariantLollipop_scalar_norm_increments
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {U T R : ℝ}, 0 < R → 0 ≤ T → T + 2 * R ≤ U → U ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤ →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let d := Module.finrank ℝ (OneFormVal 𝔤)
      let K := Real.sqrt d * lollipopRowGronwallFactor S B U * Real.sqrt C₁
      let A := K * (Real.sqrt (Real.log (2 / R)) + 1) + Real.sqrt ((d : ℝ) * C₂) * M.toReal
      M ≠ ⊤ → ∀ (hW : IsCylindricalWiener 𝓕 P W),
      ∃ F : Q → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ a x j, (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        ∀ p : ℝ, 2 ≤ p →
          let X (a : Q) (x : Torus2) (ω : Ω) := ‖hW.cylindricalVectorIntegral (F a x) ω‖
          let Aₚ := Real.sqrt (p + 2) * A
          let Bₚ := Real.sqrt ((p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹)))
          (∀ a x, eLpNorm (X a x) (ENNReal.ofReal p) P ≤ ENNReal.ofReal Aₚ) ∧
          ∀ (a b : Q) (x y : Fin 2 → ℝ),
            eLpNorm (X a (torusProj x) - X b (torusProj y)) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal
                (4 * Aₚ * √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1) +
                  Bₚ * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) := by
  filter_upwards [eventually_exists_covariantLollipop_rows_directions S,
    eventually_exists_eLpNorm_sub_lollipop_norm_spatial_le (P := P) (𝓕 := 𝓕) (W := W) S]
    with C₀ hTime hSpace
  obtain ⟨hC₀, C₁, C₂, hC₁, hC₂, hRows⟩ := hTime
  obtain ⟨_, C₃, hC₃, hSpatial⟩ := hSpace
  refine ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
  intro U T R hR hT hS hU B hB hH q hq M Q d K A hM hW
  obtain ⟨F, hF, hPoint, hDir⟩ := hRows hR hT hS hU hB hH hq hM
  have hGron : 0 ≤ lollipopRowGronwallFactor S B U := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp only [A, K]; positivity
  refine ⟨F, hF, ?_⟩
  intro p hp X Aₚ Bₚ
  refine ⟨fun a x => eLpNorm_norm_cylindricalVectorIntegral_le hW _ hp (hPoint a x), ?_⟩
  intro a b x y
  let δ := x - y
  have hProj : torusProj (y + δ) = torusProj x := by
    dsimp only [δ]
    rw [add_comm, sub_add_cancel]
  have ht : a.1.2 < a.1.1 + a.1.2 := by linarith only [hR, a.2.1.1]
  have ha : a.1.1 + a.1.2 ≤ U := by linarith only [a.2.1.2, a.2.2.2, hS]
  let D := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLag : (a.1.1 + a.1.2 - a.1.2)⁻¹ ≤ R⁻¹ := by
    rw [add_sub_cancel_right]
    exact inv_anti₀ hR a.2.1.1
  have hBase : 0 ≤ (p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹)) := by positivity
  have hSpatial' : eLpNorm (X a (torusProj x) - X a (torusProj y)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Bₚ * √D) := by
    have h := hSpatial hB hq hM a.2.2.1 ht ha (ha.trans hU) y δ
      (F a (torusProj x)) (F a (torusProj y))
      (fun j => by rw [hProj]; exact hF a _ j) (hF a _) hW hp
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change √((p + 2) * ((d : ℝ) * (C₃ * M.toReal * D *
      (a.1.1 + a.1.2 - a.1.2)⁻¹))) ≤ Bₚ * √D
    calc
      _ ≤ √((p + 2) * ((d : ℝ) * (C₃ * M.toReal * D * R⁻¹))) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLag (by positivity)) (Nat.cast_nonneg _)) (by positivity)
      _ = √(((p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹))) * D) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul hBase]
  let L := 4 * Aₚ * √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1)
  have hTemporal : eLpNorm (X a (torusProj y) - X b (torusProj y)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal L :=
    eLpNorm_sub_lollipopNorm_le_of_timeDirections hW hR hA hp rfl
      (fun v => F v (torusProj y)) (fun v => hPoint v _) (fun v w he => hDir v w he _) a b
  have hSplit : X a (torusProj x) - X b (torusProj y) =
      (X a (torusProj x) - X a (torusProj y)) + (X a (torusProj y) - X b (torusProj y)) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hSplit]
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_two.trans hp)
  have hL : 0 ≤ L := by
    dsimp only [L, Aₚ]
    positivity
  have hB : 0 ≤ Bₚ * √D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ eLpNorm (X a (torusProj x) - X a (torusProj y)) (ENNReal.ofReal p) P +
        eLpNorm (X a (torusProj y) - X b (torusProj y)) (ENNReal.ofReal p) P :=
      eLpNorm_add_le hp₁
    _ ≤ ENNReal.ofReal (Bₚ * √D) + ENNReal.ofReal L := add_le_add hSpatial' hTemporal
    _ = _ := by rw [← ENNReal.ofReal_add hB hL, add_comm]


private theorem abs_sub_unitInterval_apply_le_dist {d : ℕ}
    (x y : Fin d → unitInterval) (j : Fin d) : |(x j : ℝ) - (y j : ℝ)| ≤ dist x y := by
  rw [← Real.dist_eq, ← Subtype.dist_eq]
  exact dist_le_pi_dist x y j

private theorem dist_unitBox_le_one {d : ℕ} (x y : Fin d → unitInterval) : dist x y ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun j => ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith only [(x j).2.1, (y j).2.2], by linarith only [(x j).2.2, (y j).2.1]⟩

private theorem sqrt_boxHeatRectanglePoint_time_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (x y : Fin 4 → unitInterval) :
    let a := (boxHeatRectanglePoint hR.le hT x).1.1
    let b := (boxHeatRectanglePoint hR.le hT y).1.1
    √(min ((|a.1 - b.1| + |a.2 - b.2|) / R) 1) ≤
      √((R + T) / R) * dist x y ^ (1 / 2 : ℝ) := by
  intro a b
  have hLag : |a.1 - b.1| ≤ R * dist x y := by
    change |R + (x 0 : ℝ) * R - (R + (y 0 : ℝ) * R)| ≤ _
    rw [show R + (x 0 : ℝ) * R - (R + (y 0 : ℝ) * R) =
      R * ((x 0 : ℝ) - (y 0 : ℝ)) by ring, abs_mul, abs_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (abs_sub_unitInterval_apply_le_dist x y 0) hR.le
  have hTime : |a.2 - b.2| ≤ T * dist x y := by
    change |0 + (x 1 : ℝ) * (T - 0) - (0 + (y 1 : ℝ) * (T - 0))| ≤ _
    rw [show 0 + (x 1 : ℝ) * (T - 0) - (0 + (y 1 : ℝ) * (T - 0)) =
      T * ((x 1 : ℝ) - (y 1 : ℝ)) by ring, abs_mul, abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_left (abs_sub_unitInterval_apply_le_dist x y 1) hT
  have hSum : (|a.1 - b.1| + |a.2 - b.2|) / R ≤ ((R + T) / R) * dist x y := by
    calc
      _ ≤ (R * dist x y + T * dist x y) / R :=
        div_le_div_of_nonneg_right (add_le_add hLag hTime) hR.le
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt ((min_le_left _ _).trans hSum)).trans_eq (by
    rw [Real.sqrt_mul (div_nonneg (add_nonneg hR.le hT) hR.le), Real.sqrt_eq_rpow (dist x y)])

private theorem sqrt_boxHeatRectanglePoint_space_le (x y : Fin 4 → unitInterval) :
    let a := boxCellPoint (Fin.tail x)
    let b := boxCellPoint (Fin.tail y)
    √((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) ≤
      (√2 * (2 * Real.pi)) * dist x y ^ (1 / 2 : ℝ) := by
  intro a b
  have hπ : 0 ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
  have hAbs (j : Fin 2) : |a j - b j| ≤ (2 * Real.pi) * dist x y := by
    change |2 * Real.pi * (x j.succ.succ : ℝ) - 2 * Real.pi * (y j.succ.succ : ℝ)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hπ]
    exact mul_le_mul_of_nonneg_left (abs_sub_unitInterval_apply_le_dist x y _) hπ
  have hSq (j : Fin 2) : (a j - b j) ^ 2 ≤ ((2 * Real.pi) * dist x y) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hAbs j) 2
  have hSum : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ 2 * ((2 * Real.pi) * dist x y) ^ 2 := by
    linarith only [hSq 0, hSq 1]
  have hDist : dist x y ≤ (dist x y) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right dist_nonneg (dist_unitBox_le_one x y)
  calc
    _ ≤ √(2 * ((2 * Real.pi) * dist x y) ^ 2) := Real.sqrt_le_sqrt hSum
    _ = (√2 * (2 * Real.pi)) * dist x y := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg hπ dist_nonneg)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDist (mul_nonneg (Real.sqrt_nonneg _) hπ)

omit [IsProbabilityMeasure P] in
/-- Chain on the product of heat-scale time boxes and parabolic spatial boxes.
The spatial width `√R` cancels the inverse width in the scalar increment estimate. -/
theorem eLpNorm_iSup_lollipop_scalar_parabolicBoxes_le
    {R T A B p : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hT : 0 < T) (hp : 1 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {Q : Set (ℝ × ℝ)} (hQ : Q = Icc R (2 * R) ×ˢ Icc (0 : ℝ) T)
    (Z : (Q × Torus2) × Ω → ℝ) (hZ : Measurable Z) (hCont : ∀ ω, Continuous fun z => Z (z, ω))
    (hPoint : ∀ a x, eLpNorm (fun ω => Z ((a, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal A)
    (hInc : ∀ (a b : Q) (x y : Fin 2 → ℝ),
      eLpNorm (fun ω => Z ((a, torusProj x), ω) - Z ((b, torusProj y), ω)) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal
          (4 * A * √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1) +
            B * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))) :
    let Y (ω : Ω) := ⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ
    let K := 4 * A * √2 + B * √(2 * R)
    AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
      (ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
        (ENNReal.ofReal K * (2 : ℝ≥0∞) ^ (4 / p) *
          (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A) := by
  subst Q
  let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
  intro Y K
  obtain ⟨N, _, hN, ct, hct, htIn, htCover, htDist⟩ := exists_unitBox_cover_heatRectangle hR hT
  obtain ⟨M, _, hM, cs, hcs, hsCover, hsDist⟩ := exists_unitBox_cover_torus2 hR hR₁
  let ι := Fin N × (Fin 2 → Fin M)
  let lo (x : Fin 4 → unitInterval) (j : Fin 2) := x (Fin.castAdd 2 j)
  let hi (x : Fin 4 → unitInterval) (j : Fin 2) := x (Fin.natAdd 2 j)
  have hlo : Continuous lo := continuous_pi fun j => continuous_apply (Fin.castAdd 2 j)
  have hhi : Continuous hi := continuous_pi fun j => continuous_apply (Fin.natAdd 2 j)
  have hloD (x y : Fin 4 → unitInterval) : dist (lo x) (lo y) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Fin.castAdd 2 j)
  have hhiD (x y : Fin 4 → unitInterval) : dist (hi x) (hi y) ≤ dist x y :=
    (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist x y (Fin.natAdd 2 j)
  let chart (i : ι) (x : Fin 4 → unitInterval) : Q × Torus2 :=
    (⟨ct i.1 (lo x), htIn i.1 (lo x)⟩, torusProj (cs i.2 (hi x)))
  have hChart (i : ι) : Continuous (chart i) :=
    (Continuous.subtype_mk ((hct i.1).comp hlo) _).prodMk
      (torusProj_isOpenQuotientMap.continuous.comp ((hcs i.2).comp hhi))
  have hCover (z : Q × Torus2) : ∃ i x, chart i x = z := by
    obtain ⟨i, u, hu⟩ := htCover z.1.1 z.1.2
    obtain ⟨j, v, hv⟩ := hsCover z.2
    refine ⟨(i, j), Fin.append u v, Prod.ext (Subtype.ext ?_) ?_⟩
    · change ct i (lo (Fin.append u v)) = z.1.1
      rw [show lo (Fin.append u v) = u from funext fun k => Fin.append_left u v k]
      exact hu
    · change torusProj (cs j (hi (Fin.append u v))) = z.2
      rw [show hi (Fin.append u v) = v from funext fun k => Fin.append_right u v k]
      exact hv
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let U (i : ι) (ω : Ω) := ⨆ x : Fin 4 → unitInterval, ‖Z (chart i x, ω)‖ₑ
  let D := ENNReal.ofReal K * (2 : ℝ≥0∞) ^ (4 / p) *
    (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal A
  have hBox (i : ι) : AEStronglyMeasurable (U i) P ∧
      eLpNorm (U i) (ENNReal.ofReal p) P ≤ D := by
    let X (x : Fin 4 → unitInterval) (ω : Ω) := Z (chart i x, ω)
    have hX (x : Fin 4 → unitInterval) : StronglyMeasurable (X x) :=
      (hZ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    have hC (ω : Ω) : Continuous (fun x => X x ω) := (hCont ω).comp (hChart i)
    have hMom (x y : Fin 4 → unitInterval) :
        eLpNorm (X x - X y) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (K * dist x y ^ (1 / 2 : ℝ)) := by
      let a := (chart i x).1
      let b := (chart i y).1
      let v := cs i.2 (hi x)
      let w := cs i.2 (hi y)
      have hTemporal : √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1) ≤
          √2 * dist x y ^ (1 / 2 : ℝ) := by
        have hD := (htDist i.1 (lo x) (lo y)).trans
          (mul_le_mul_of_nonneg_left (hloD x y) zero_le_two)
        exact (Real.sqrt_le_sqrt ((min_le_left _ _).trans hD)).trans_eq (by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (dist x y)])
      have hSpatial : √((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) ≤
          √(2 * R) * dist x y ^ (1 / 2 : ℝ) := by
        have hD : dist x y ≤ dist x y ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          rw [sq]
          exact mul_le_of_le_one_right dist_nonneg (dist_unitBox_le_one x y)
        have hSq (j : Fin 2) : (v j - w j) ^ 2 ≤ (√R * dist x y) ^ 2 := by
          have h := (hsDist i.2 (hi x) (hi y) j).trans
            (mul_le_mul_of_nonneg_left (hhiD x y) (Real.sqrt_nonneg _))
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
        have hSum : (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 ≤ (2 * R) * dist x y ^ 2 := by
          calc
            _ ≤ 2 * (√R * dist x y) ^ 2 := by linarith only [hSq 0, hSq 1]
            _ = _ := by rw [mul_pow, Real.sq_sqrt hR.le]; ring
        calc
          _ ≤ √((2 * R) * dist x y ^ 2) := Real.sqrt_le_sqrt hSum
          _ = √(2 * R) * dist x y := by
            rw [Real.sqrt_mul (mul_nonneg zero_le_two hR.le), Real.sqrt_sq dist_nonneg]
          _ ≤ _ := mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
      have hEq : X x - X y = fun ω => Z ((a, torusProj v), ω) - Z ((b, torusProj w), ω) := by
        funext ω
        rw [Pi.sub_apply]
      rw [hEq]
      refine (hInc a b v w).trans (ENNReal.ofReal_le_ofReal ?_)
      have ht := mul_le_mul_of_nonneg_left hTemporal
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA)
      have hs := mul_le_mul_of_nonneg_left hSpatial hB
      exact (add_le_add ht hs).trans_eq (by dsimp only [K]; ring)
    have h := eLpNorm_iSup_continuous_unitBox_le X X (fun _ => (0 : unitInterval)) hX
      (Eventually.of_forall hC) (fun _ => EventuallyEq.rfl) hp
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) hK hMom
    exact ⟨h.1, h.2.trans (add_le_add_right (hPoint (chart i (fun _ => 0)).1 _) _)⟩
  have hY : Y = fun ω => ⨆ i, U i ω := by
    funext ω
    apply le_antisymm
    · refine iSup_le fun z => ?_
      obtain ⟨i, x, rfl⟩ := hCover z
      exact le_iSup_of_le i (le_iSup (fun y => ‖Z (chart i y, ω)‖ₑ) x)
    · exact iSup_le fun i => iSup_le fun x => le_iSup (fun z => ‖Z (z, ω)‖ₑ) (chart i x)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hMeas, hBound⟩ := eLpNorm_iSup_ennreal_le (fun i => (hBox i).1) hp₀
    (fun i => (hBox i).2)
  have hCard : (Fintype.card ι : ℝ≥0∞) ≤
      ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R)) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hId : Fintype.card ι = N * M ^ 2 := by simp [ι]
    rw [hId, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul hN hM (sq_nonneg _) (by positivity)
  rw [hY]
  exact ⟨hMeas, hBound.trans (mul_le_mul_left
    (ENNReal.rpow_le_rpow hCard (inv_nonneg.mpr hp₀.le)) _)⟩

/-- A jointly measurable continuous scalar version of the actual covariant
lollipop on the lag/time rectangle and torus, with point, increment and
parabolic-box supremum bounds. -/
theorem eventually_exists_continuous_covariantLollipop_scalar_norm
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {U T R : ℝ}, 0 < R → 0 ≤ T → T + 2 * R ≤ U → U ≤ 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 U) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤ →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let M := gronwallPertLoss S C₀ U B 2
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let d := Module.finrank ℝ (OneFormVal 𝔤)
      let K := √d * lollipopRowGronwallFactor S B U * √C₁
      let A := K * (√(Real.log (2 / R)) + 1) + √((d : ℝ) * C₂) * M.toReal
      M ≠ ⊤ → ∀ (hW : IsCylindricalWiener 𝓕 P W),
      ∃ (F : Q → Torus2 → Fin d → cylindricalIntervalClosure (OneFormVal 𝔤))
        (Z : (Q × Torus2) × Ω → ℝ),
        (∀ a x j, (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        Measurable Z ∧ (∀ ω, Continuous fun z => Z (z, ω)) ∧
        (∀ a x, (fun ω => Z ((a, x), ω)) =ᵐ[P] fun ω => ‖hW.cylindricalVectorIntegral (F a x) ω‖) ∧
        ∀ p : ℝ, 2 ≤ p →
          let Aₚ := √(p + 2) * A
          let Bₚ := √((p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹)))
          (∀ a x, eLpNorm (fun ω => Z ((a, x), ω)) (ENNReal.ofReal p) P ≤ ENNReal.ofReal Aₚ) ∧
          (∀ (a b : Q) (x y : Fin 2 → ℝ),
            eLpNorm (fun ω => Z ((a, torusProj x), ω) - Z ((b, torusProj y), ω))
                (ENNReal.ofReal p) P ≤
              ENNReal.ofReal
                (4 * Aₚ * √(min ((|a.1.1 - b.1.1| + |a.1.2 - b.1.2|) / R) 1) +
                  Bₚ * √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2))) ∧
          (0 < T →
            let Y (ω : Ω) := ⨆ z : Q × Torus2, ‖Z (z, ω)‖ₑ
            let D := 4 * Aₚ * √2 + Bₚ * √(2 * R)
            AEStronglyMeasurable Y P ∧ eLpNorm Y (ENNReal.ofReal p) P ≤
              (ENNReal.ofReal ((T / R + 1) * ((2 * Real.pi + 1) ^ 2 / R))) ^ p⁻¹ *
                (ENNReal.ofReal D * (2 : ℝ≥0∞) ^ (4 / p) *
                  (1 - (2 : ℝ≥0∞) ^ (4 / p - 1 / 2))⁻¹ + ENNReal.ofReal Aₚ)) := by
  filter_upwards [eventually_exists_covariantLollipop_scalar_norm_increments
    (P := P) (𝓕 := 𝓕) (W := W) S] with C₀ h
  obtain ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hRows⟩ := h
  refine ⟨hC₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
  intro U T R hR hT hS hU B hB hH q hq M Q d K A hM hW
  obtain ⟨F, hF, hMom⟩ := hRows hR hT hS hU hB hH hq hM hW
  let X (a : Q × Torus2) (ω : Ω) := ‖hW.cylindricalVectorIntegral (F a.1 a.2) ω‖
  have hX (a : Q × Torus2) : Measurable (X a) :=
    (hW.stronglyMeasurable_cylindricalVectorIntegral (F a.1 a.2)).norm.measurable
  let p : ℝ := 17
  let Aₚ := √(p + 2) * A
  let Bₚ := √((p + 2) * ((d : ℝ) * (C₃ * M.toReal * R⁻¹)))
  let L := 4 * Aₚ * √((R + T) / R) + Bₚ * (√2 * (2 * Real.pi))
  have hGron : 0 ≤ lollipopRowGronwallFactor S B U := Real.exp_nonneg _
  have hAₚ : 0 ≤ Aₚ := by dsimp only [Aₚ, A, K]; positivity
  have hBₚ : 0 ≤ Bₚ := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hBox (x y : Fin 4 → unitInterval) :
      eLpNorm (X (boxHeatRectanglePoint hR.le hT x) - X (boxHeatRectanglePoint hR.le hT y))
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (L * dist x y ^ (1 / 2 : ℝ)) := by
    let a := boxHeatRectanglePoint hR.le hT x
    let b := boxHeatRectanglePoint hR.le hT y
    let v := boxCellPoint (Fin.tail x)
    let w := boxCellPoint (Fin.tail y)
    have ha : a.2 = torusProj v := rfl
    have hb : b.2 = torusProj w := rfl
    have h := (hMom p (by norm_num [p])).2 a.1 b.1 v w
    change eLpNorm (X a - X b) (ENNReal.ofReal p) P ≤ _
    have hEq (u : Q × Torus2) : X u = X (u.1, u.2) := rfl
    rw [hEq a, hEq b, ha, hb]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hTime := mul_le_mul_of_nonneg_left (sqrt_boxHeatRectanglePoint_time_le hR hT x y)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hAₚ)
    have hSpace := mul_le_mul_of_nonneg_left (sqrt_boxHeatRectanglePoint_space_le x y) hBₚ
    exact (add_le_add hTime hSpace).trans_eq (by dsimp only [L]; ring)
  obtain ⟨Z, hZ, hCont, hEq⟩ :=
    exists_continuous_scalar_modification_heatRectangle_torus_of_eLpNorm_sub_le
      hR hT hX (show 0 < p by norm_num [p]) (by norm_num : (0 : ℝ) < 1 / 2)
      hL (by norm_num [p]) hBox
  refine ⟨F, Z, hF, hZ, hCont, fun a x => hEq (a, x), ?_⟩
  intro p' hp' A' B'
  obtain ⟨hPoint, hInc⟩ := hMom p' hp'
  have hZPoint (a : Q) (x : Torus2) :=
    (eLpNorm_congr_ae (hEq (a, x))).le.trans (hPoint a x)
  have hZInc (a b : Q) (x y : Fin 2 → ℝ) :=
    (eLpNorm_congr_ae ((hEq (a, torusProj x)).sub (hEq (b, torusProj y)))).le.trans (hInc a b x y)
  have hA' : 0 ≤ A' := by dsimp only [A', A, K]; positivity
  have hR₁ : R ≤ 1 := by linarith only [hT, hS, hU]
  exact ⟨hZPoint, hZInc, fun hT' => eLpNorm_iSup_lollipop_scalar_parabolicBoxes_le
    hR hR₁ hT' (one_le_two.trans hp') hA' (Real.sqrt_nonneg _) rfl Z hZ hCont hZPoint hZInc⟩

end YangMillsGlobal

end
