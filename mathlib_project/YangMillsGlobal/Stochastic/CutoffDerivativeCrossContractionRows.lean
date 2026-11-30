/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
public import YangMillsGlobal.Stochastic.CylindricalIntegration
public import YangMillsGlobal.Stochastic.CutoffLinearJetMoments
import YangMillsGlobal.Stochastic.CylindricalDyadicIntegralConvergence
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import Mathlib.MeasureTheory.Integral.Prod

/-! # Deterministic row estimates for the first–third contraction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

section RowMass

variable {A B U : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U]
  {μ : Measure A} {ν : Measure B} {σ : Measure U} [SFinite μ] [SFinite ν] [SFinite σ]

/-- Internal. The four-leg majorant for a first–third contraction. The source
of the two paired noise legs is integrated first. -/
@[expose] noncomputable def cutoffCrossRowEnvelope
    (μ : Measure A) (ν : Measure B) (F : A → ℝ≥0∞) (G : A × B → ℝ≥0∞)
    (H : A × U → ℝ≥0∞) (J : B → ℝ≥0∞) (u : U) : ℝ≥0∞ :=
  ∫⁻ a, F a * H (a, u) * (∫⁻ b, G (a, b) * J b ∂ν) ∂μ

/-- Internal. The first–third envelope has two pointwise bounds, obtained
by integrating either the outer Duhamel kernel or the surviving noise kernel.
Its integral is controlled by the row masses of both kernels. -/
theorem cutoffCrossRowEnvelope_mass_le
    (F : A → ℝ≥0∞) (G : A × B → ℝ≥0∞) (H : A × U → ℝ≥0∞) (J : B → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) (hJ : Measurable J)
    (f₁ fSup h₁ hSup c : ℝ≥0∞)
    (hf₁ : (∫⁻ a, F a ∂μ) ≤ f₁) (hfSup : ∀ a, F a ≤ fSup)
    (hh₁ : (∀ u, (∫⁻ a, H (a, u) ∂μ) ≤ h₁) ∧ (∀ a, (∫⁻ u, H (a, u) ∂σ) ≤ h₁))
    (hhSup : ∀ a u, H (a, u) ≤ hSup)
    (hc : ∀ a, (∫⁻ b, G (a, b) * J b ∂ν) ≤ c) :
    let R := cutoffCrossRowEnvelope μ ν F G H J
    Measurable R ∧
      (∀ u, R u ≤ min (f₁ * hSup) (fSup * h₁) * c) ∧
      (∫⁻ u, R u ∂σ) ≤ f₁ * h₁ * c := by
  intro R
  let C (a : A) := ∫⁻ b, G (a, b) * J b ∂ν
  have hC : Measurable C := (hG.mul (hJ.comp measurable_snd)).lintegral_prod_right'
  have hR : Measurable (fun p : A × U => F p.1 * H p * C p.1) :=
    ((hF.comp measurable_fst).mul hH).mul (hC.comp measurable_fst)
  have hR' : Measurable (fun p : U × A => F p.2 * H (p.2, p.1) * C p.2) :=
    hR.comp measurable_swap
  refine ⟨hR'.lintegral_prod_right', fun u => ?_, ?_⟩
  · rw [← min_mul_mul_right]
    refine le_min ?_ ?_
    · calc
        R u ≤ ∫⁻ a, (hSup * c) * F a ∂μ := lintegral_mono fun a => by
          rw [mul_comm (hSup * c), ← mul_assoc]
          exact mul_le_mul' (mul_le_mul' le_rfl (hhSup a u)) (hc a)
        _ ≤ f₁ * hSup * c := by
          rw [lintegral_const_mul _ hF, mul_comm (hSup * c), ← mul_assoc]
          exact mul_le_mul' (mul_le_mul' hf₁ le_rfl) le_rfl
    · have hHu : Measurable (fun a => H (a, u)) :=
        hH.comp (measurable_prodMk_right (y := u))
      calc
        R u ≤ ∫⁻ a, (fSup * c) * H (a, u) ∂μ := lintegral_mono fun a => by
          rw [mul_right_comm]
          exact mul_le_mul' (mul_le_mul' (hfSup a) (hc a)) le_rfl
        _ ≤ fSup * h₁ * c := by
          rw [lintegral_const_mul _ hHu, mul_right_comm]
          exact mul_le_mul' (mul_le_mul' le_rfl (hh₁.1 u)) le_rfl
  · change (∫⁻ u, ∫⁻ a, F a * H (a, u) * C a ∂μ ∂σ) ≤ _
    rw [lintegral_lintegral_swap hR'.aemeasurable]
    calc
      _ ≤ ∫⁻ a, (h₁ * c) * F a ∂μ := lintegral_mono fun a => by
        have hHa : Measurable (fun u => H (a, u)) :=
          hH.comp (measurable_prodMk_left (x := a))
        simp_rw [mul_right_comm (F a) _ (C a)]
        rw [lintegral_const_mul _ hHa, mul_comm (h₁ * c), mul_right_comm (F a)]
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' (hh₁.2 a) (hc a))
      _ ≤ f₁ * h₁ * c := by
        rw [lintegral_const_mul _ hF, mul_comm (h₁ * c), ← mul_assoc]
        exact mul_le_mul' (mul_le_mul' hf₁ le_rfl) le_rfl

omit [SFinite σ] in
/-- Internal. Squaring an envelope costs its uniform bound times its mass. -/
theorem cutoffCrossRowEnvelope_sq_le (R : U → ℝ≥0∞) (hR : Measurable R)
    {r₁ rSup : ℝ≥0∞} (h₁ : (∫⁻ u, R u ∂σ) ≤ r₁) (hSup : ∀ u, R u ≤ rSup) :
    (∫⁻ u, R u ^ (2 : ℕ) ∂σ) ≤ rSup * r₁ := by
  calc
    _ ≤ ∫⁻ u, rSup * R u ∂σ := lintegral_mono fun u => by
      rw [pow_two]
      exact mul_le_mul' (hSup u) le_rfl
    _ ≤ _ := by rw [lintegral_const_mul _ hR]; exact mul_le_mul' le_rfl h₁

end RowMass

section Lag

/-- Internal. Source times at a closed dyadic lag from the terminal time. -/
@[expose] noncomputable def cutoffCrossLagWindow (D t : ℝ) : Set ℝ :=
  Icc (t - 16 / D ^ 2) (t - (1 / 16) / D ^ 2)

/-- Internal. Intersecting two closed dyadic lag windows gives the time volume
gain at the larger scale. -/
theorem volume_cutoffCrossLagWindow_inter_le {M L r t : ℝ} :
    volume (cutoffCrossLagWindow M r ∩ cutoffCrossLagWindow L t) ≤
      ENNReal.ofReal (16 / max M L ^ 2) := by
  have hbound (D v : ℝ) : volume (cutoffCrossLagWindow D v) ≤
      ENNReal.ofReal (16 / D ^ 2) := by
    rw [cutoffCrossLagWindow, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith [show 0 ≤ (1 / 16 : ℝ) / D ^ 2 by positivity]
  rcases le_total M L with h | h
  · rw [max_eq_right h]
    exact (measure_mono inter_subset_right).trans (hbound L t)
  · rw [max_eq_left h]
    exact (measure_mono inter_subset_left).trans (hbound M r)

/-- Internal. The surviving noise source has lag at most the sum of the
Duhamel lag and its own band lag. -/
theorem cutoffCrossLag_mem_Icc {K N r s t : ℝ}
    (hK : 0 < K) (hN : 0 < N)
    (hr : K ^ 2 * (t - r) ∈ Icc (1 / 16 : ℝ) 16)
    (hs : N ^ 2 * (r - s) ∈ Icc (1 / 16 : ℝ) 16) :
    t - s ∈ Icc 0 (16 / K ^ 2 + 16 / N ^ 2) := by
  have hK₂ := pow_pos hK 2
  have hN₂ := pow_pos hN 2
  have hr₀ := nonneg_of_mul_nonneg_right ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans hr.1) hK₂
  have hs₀ := nonneg_of_mul_nonneg_right ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans hs.1) hN₂
  have hr₁ := (le_div_iff₀ hK₂).2 ((mul_comm _ _).trans_le hr.2)
  have hs₁ := (le_div_iff₀ hN₂).2 ((mul_comm _ _).trans_le hs.2)
  exact ⟨by linarith, by linarith⟩

/-- Internal. If the Duhamel lag and the terminal copy lag overlap causally,
the terminal scale is at most sixteen times the Duhamel scale. -/
theorem cutoffCross_terminalScale_le {K L r s t : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hs : s ≤ r) (hr : K ^ 2 * (t - r) ∈ Icc (1 / 16 : ℝ) 16)
    (ht : L ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16) : L ≤ 16 * K := by
  have hK₂ := pow_pos hK 2
  have hL₂ := pow_pos hL 2
  have h₁ : (1 / 16 : ℝ) / K ^ 2 ≤ t - r :=
    (div_le_iff₀ hK₂).2 (by simpa only [mul_comm] using hr.1)
  have h₂ := (le_div_iff₀ hL₂).2 ((mul_comm _ _).trans_le ht.2)
  have h₃ : (1 / 16 : ℝ) / K ^ 2 ≤ 16 / L ^ 2 := by linarith
  have h₄ := (div_le_div_iff₀ hK₂ hL₂).1 h₃
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < L + 16 * K by positivity)
  nlinarith

end Lag

section Scales

/-- Internal. The geometric mean of the two row masses yields the smaller of
the terminal-copy and surviving-noise scales divided by the largest band. -/
theorem cutoffCross_rowScale_le {K L M N : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hN : 0 < N) (hLK : L ≤ 16 * K) :
    L ^ 3 * N / (max M L ^ 2 * max K N ^ 2) ≤
      256 * min L N / max (max M L) (max K N) := by
  let a := max M L
  let b := max K N
  have ha : 0 < a := hL.trans_le (le_max_right _ _)
  have hb : 0 < b := hK.trans_le (le_max_left _ _)
  have hLa : L ≤ a := le_max_right _ _
  have hNb : N ≤ b := le_max_right _ _
  have hLb : L ≤ 16 * b := hLK.trans (by gcongr; exact le_max_left _ _)
  change L ^ 3 * N / (a ^ 2 * b ^ 2) ≤ 256 * min L N / max a b
  rcases le_total L N with hLN | hNL
  · have h₁ : L ^ 2 * N ≤ 16 * a * b ^ 2 := by
      calc
        L ^ 2 * N = L * L * N := by ring
        _ ≤ a * (16 * b) * b := by gcongr
        _ = _ := by ring
    have h₂ : L ^ 2 * N ≤ a ^ 2 * b := by gcongr
    rw [min_eq_left hLN]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      apply (div_le_div_iff₀ (by positivity) hb).2
      calc
        L ^ 3 * N * b = (L * b) * (L ^ 2 * N) := by ring
        _ ≤ (L * b) * (a ^ 2 * b) := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ L * (a ^ 2 * b ^ 2) by positivity]
    · rw [max_eq_left hba]
      apply (div_le_div_iff₀ (by positivity) ha).2
      calc
        L ^ 3 * N * a = (L * a) * (L ^ 2 * N) := by ring
        _ ≤ (L * a) * (16 * a * b ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ L * (a ^ 2 * b ^ 2) by positivity]
  · have h₁ : L ^ 3 ≤ 256 * a * b ^ 2 := by
      calc
        L ^ 3 = L * L ^ 2 := by ring
        _ ≤ a * (16 * b) ^ 2 := by gcongr
        _ = _ := by ring
    have h₂ : L ^ 3 ≤ 16 * a ^ 2 * b := by
      calc
        L ^ 3 = L ^ 2 * L := by ring
        _ ≤ a ^ 2 * (16 * b) := by gcongr
        _ = _ := by ring
    rw [min_eq_right hNL]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      apply (div_le_div_iff₀ (by positivity) hb).2
      calc
        L ^ 3 * N * b = (N * b) * L ^ 3 := by ring
        _ ≤ (N * b) * (16 * a ^ 2 * b) := by gcongr
        _ ≤ _ := by nlinarith [show 0 ≤ N * (a ^ 2 * b ^ 2) by positivity]
    · rw [max_eq_left hba]
      apply (div_le_div_iff₀ (by positivity) ha).2
      calc
        L ^ 3 * N * a = (N * a) * L ^ 3 := by ring
        _ ≤ (N * a) * (256 * a * b ^ 2) := by gcongr
        _ = _ := by ring

/-- Internal. The lag gain of the surviving noise and the smaller-scale gain of
the pointwise row combine to give decay at the largest band. -/
theorem cutoffCross_primitiveScale_le {K L M N α : ℝ} (hK : 0 < K)
    (hN : 0 < N) (hLK : L ≤ 16 * K) (hα : α ≤ 1 / 2) :
    let H := max (max M L) (max K N)
    (min L N / H) * (min K N) ^ (-2 * α) ≤ 16 * H ^ (-2 * α) := by
  intro H
  have hH : 0 < H := hK.trans_le ((le_max_left K N).trans (le_max_right _ _))
  have hA : 0 < min K N := lt_min hK hN
  have hAH : min K N ≤ H := (min_le_left K N).trans
    ((le_max_left K N).trans (le_max_right _ _))
  have hB : min L N ≤ 16 * min K N := by
    rcases le_total K N with h | h
    · rw [min_eq_left h]
      exact (min_le_left L N).trans hLK
    · rw [min_eq_right h]
      exact (min_le_right L N).trans (by linarith)
  have hp : (min K N) ^ (1 - 2 * α) ≤ H ^ (1 - 2 * α) :=
    Real.rpow_le_rpow hA.le hAH (by linarith)
  have hr (x : ℝ) (hx : 0 < x) : x ^ (1 - 2 * α) = x * x ^ (-2 * α) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    congr 2
    ring
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hH).2
  calc
    min L N * (min K N) ^ (-2 * α) ≤
        16 * ((min K N) * (min K N) ^ (-2 * α)) := by
      rw [← mul_assoc]
      gcongr
    _ ≤ 16 * (H * H ^ (-2 * α)) := by
      rw [← hr _ hA, ← hr _ hH]
      gcongr
    _ = _ := by ring

end Scales

section Gaussian

private abbrev SpaceTime := ℝ × Torus2

/-- Internal. The spatial factor of the normalized dyadic Gaussian envelope. -/
@[expose] noncomputable def crossSpatialGaussian (c D : ℝ) (x y : Torus2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(c * D ^ 2 * dist x y ^ 2)))

/-- Internal. The normalized scalar envelope for a dyadic kernel, with
the terminal point first and the source point second. -/
@[expose] noncomputable def cutoffCrossGaussian (c D : ℝ)
    (a b : ℝ × Torus2) : ℝ≥0∞ :=
  (cutoffCrossLagWindow D a.1).indicator (fun _ => (1 : ℝ≥0∞)) b.1 *
    crossSpatialGaussian c D a.2 b.2

private theorem crossLag_iff {D t s : ℝ} (hD : 0 < D) :
    s ∈ cutoffCrossLagWindow D t ↔ D ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16 := by
  have hd := pow_pos hD 2
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [mul_comm]
      exact (div_le_iff₀ hd).1 (by linarith [h.2])
    · rw [mul_comm]
      exact (le_div_iff₀ hd).1 (by linarith [h.1])
  · intro h
    rw [cutoffCrossLagWindow]
    refine ⟨?_, ?_⟩
    · have hu := (le_div_iff₀ hd).2 (by simpa only [mul_comm] using h.2)
      linarith
    · have hl := (div_le_iff₀ hd).2 (by simpa only [mul_comm] using h.1)
      linarith

private theorem measurable_cutoffCrossGaussian (c D : ℝ) :
    Measurable (fun p : SpaceTime × SpaceTime => cutoffCrossGaussian c D p.1 p.2) := by
  let lo (p : SpaceTime × SpaceTime) := p.1.1 - 16 / D ^ 2
  let hi (p : SpaceTime × SpaceTime) := p.1.1 - (1 / 16) / D ^ 2
  have hlo : Measurable lo := (measurable_fst.comp measurable_fst).sub_const _
  have hhi : Measurable hi := (measurable_fst.comp measurable_fst).sub_const _
  have hs : Measurable (fun p : SpaceTime × SpaceTime => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hwin : MeasurableSet {p : SpaceTime × SpaceTime | p.2.1 ∈ cutoffCrossLagWindow D p.1.1} :=
    (measurableSet_le hlo hs).inter (measurableSet_le hs hhi)
  have hxy : Continuous (fun p : SpaceTime × SpaceTime => dist p.1.2 p.2.2) :=
    (continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)
  exact (measurable_const.indicator hwin).mul
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((hxy.pow 2).const_mul (c * D ^ 2)).neg)).measurable

private theorem crossSpatialGaussian_le_one {c D : ℝ} (hc : 0 ≤ c) (x y : Torus2) :
    crossSpatialGaussian c D x y ≤ 1 := by
  rw [crossSpatialGaussian, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))

private theorem cutoffCrossGaussian_le_one {c D : ℝ} (hc : 0 ≤ c) (a b : SpaceTime) :
    cutoffCrossGaussian c D a b ≤ 1 := by
  by_cases hb : b.1 ∈ cutoffCrossLagWindow D a.1
  · simpa only [cutoffCrossGaussian, indicator_of_mem hb, one_mul] using
      crossSpatialGaussian_le_one (D := D) hc a.2 b.2
  · simp [cutoffCrossGaussian, indicator_of_notMem hb]

private theorem lintegral_crossSpatialGaussian_le {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (x : Torus2) :
    (∫⁻ y, crossSpatialGaussian c D x y) ≤ ENNReal.ofReal (2 * Real.pi / (c * D ^ 2)) := by
  let d := (16 * (c * D ^ 2))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have he (y : Torus2) : -(c * D ^ 2 * dist x y ^ 2) = -dist x y ^ 2 / (16 * d) := by
    dsimp only [d]
    field_simp
  have hcont : Continuous (fun y : Torus2 => Real.exp (-dist x y ^ 2 / (16 * d))) :=
    Real.continuous_exp.comp (((continuous_const.dist continuous_id).pow 2).neg.div_const _)
  simp_rw [crossSpatialGaussian, he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun _ => Real.exp_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (32 * Real.pi * d) :=
      ENNReal.ofReal_le_ofReal (integral_exp_neg_dist_sq_le hd x)
    _ = _ := by
      congr 1
      dsimp only [d]
      field_simp
      ring

private theorem lintegral_crossGaussian_product (c D : ℝ) (x : Torus2) {W : Set ℝ}
    (hW : MeasurableSet W) :
    (∫⁻ p : SpaceTime, W.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
      crossSpatialGaussian c D x p.2) =
      volume W * ∫⁻ y, crossSpatialGaussian c D x y := by
  change (∫⁻ p : SpaceTime, _ ∂(volume.prod volume)) = _
  have hS : Measurable (crossSpatialGaussian c D x) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((((continuous_const.dist continuous_id).pow 2).const_mul (c * D ^ 2))).neg)).measurable
  rw [lintegral_prod_mul (measurable_const.indicator hW).aemeasurable hS.aemeasurable,
    lintegral_indicator hW, lintegral_const, one_mul, Measure.restrict_apply_univ]

private theorem cutoffCrossGaussian_mass_le {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (a : SpaceTime) :
    (∫⁻ b, cutoffCrossGaussian c D a b) ≤ ENNReal.ofReal (32 * Real.pi / c / D ^ 4) ∧
      (∫⁻ b, cutoffCrossGaussian c D b a) ≤ ENNReal.ofReal (32 * Real.pi / c / D ^ 4) := by
  let W := cutoffCrossLagWindow D a.1
  let W' := Icc (a.1 + (1 / 16) / D ^ 2) (a.1 + 16 / D ^ 2)
  have hW : MeasurableSet W := measurableSet_Icc
  have hW' : MeasurableSet W' := measurableSet_Icc
  have hw : volume W ≤ ENNReal.ofReal (16 / D ^ 2) := by
    simpa only [W, inter_self, max_self] using
      (volume_cutoffCrossLagWindow_inter_le (M := D) (L := D) (r := a.1) (t := a.1))
  have hw' : volume W' ≤ ENNReal.ofReal (16 / D ^ 2) := by
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith [show 0 ≤ (1 / 16 : ℝ) / D ^ 2 by positivity]
  have hmul {W₀ : Set ℝ} (h : volume W₀ ≤ ENNReal.ofReal (16 / D ^ 2)) :
      volume W₀ * (∫⁻ y, crossSpatialGaussian c D a.2 y) ≤
        ENNReal.ofReal (32 * Real.pi / c / D ^ 4) := by
    refine (mul_le_mul' h (lintegral_crossSpatialGaussian_le hc hD a.2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  constructor
  · rw [show (fun b => cutoffCrossGaussian c D a b) =
        fun b : SpaceTime => W.indicator (fun _ => (1 : ℝ≥0∞)) b.1 *
          crossSpatialGaussian c D a.2 b.2 from rfl,
      lintegral_crossGaussian_product c D a.2 hW]
    exact hmul hw
  · have hflip (b : SpaceTime) : a.1 ∈ cutoffCrossLagWindow D b.1 ↔ b.1 ∈ W' := by
      change (b.1 - 16 / D ^ 2 ≤ a.1 ∧ a.1 ≤ b.1 - (1 / 16) / D ^ 2) ↔
        a.1 + (1 / 16) / D ^ 2 ≤ b.1 ∧ b.1 ≤ a.1 + 16 / D ^ 2
      constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
    have he (b : SpaceTime) : cutoffCrossGaussian c D b a =
        W'.indicator (fun _ => (1 : ℝ≥0∞)) b.1 * crossSpatialGaussian c D a.2 b.2 := by
      have hg : crossSpatialGaussian c D b.2 a.2 = crossSpatialGaussian c D a.2 b.2 := by
        simp only [crossSpatialGaussian, dist_comm b.2 a.2]
      by_cases hb : a.1 ∈ cutoffCrossLagWindow D b.1
      · rw [cutoffCrossGaussian, indicator_of_mem hb, indicator_of_mem ((hflip b).1 hb), hg]
      · rw [cutoffCrossGaussian, indicator_of_notMem hb,
          indicator_of_notMem (mt (hflip b).2 hb), zero_mul, zero_mul]
    simp_rw [he]
    rw [lintegral_crossGaussian_product c D a.2 hW']
    exact hmul hw'

private theorem cutoffCrossGaussian_pair_mass_le {c M L : ℝ}
    (hc : 0 < c) (hM : 0 < M) (a v : SpaceTime) :
    (∫⁻ b, cutoffCrossGaussian c M a b * cutoffCrossGaussian c L v b) ≤
      ENNReal.ofReal (32 * Real.pi / c / (M ^ 2 * max M L ^ 2)) := by
  let W := cutoffCrossLagWindow M a.1 ∩ cutoffCrossLagWindow L v.1
  have hW : MeasurableSet W := measurableSet_Icc.inter measurableSet_Icc
  calc
    _ ≤ ∫⁻ b : SpaceTime,
        W.indicator (fun _ => (1 : ℝ≥0∞)) b.1 * crossSpatialGaussian c M a.2 b.2 :=
      lintegral_mono fun b => by
        by_cases hm : b.1 ∈ cutoffCrossLagWindow M a.1
        · by_cases hl : b.1 ∈ cutoffCrossLagWindow L v.1
          · have hw : b.1 ∈ W := ⟨hm, hl⟩
            simp only [cutoffCrossGaussian, indicator_of_mem hm, indicator_of_mem hl,
              indicator_of_mem hw, one_mul]
            exact (mul_le_mul' le_rfl (crossSpatialGaussian_le_one hc.le v.2 b.2)).trans_eq
              (mul_one _)
          · simp [cutoffCrossGaussian, W, hl]
        · simp [cutoffCrossGaussian, W, hm]
    _ = volume W * ∫⁻ y, crossSpatialGaussian c M a.2 y :=
      lintegral_crossGaussian_product c M a.2 hW
    _ ≤ _ := by
      refine (mul_le_mul' volume_cutoffCrossLagWindow_inter_le
        (lintegral_crossSpatialGaussian_le hc hM a.2)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hmax : 0 < max M L := lt_max_iff.2 (Or.inl hM)
      field_simp
      ring

/-- Internal. The normalized Gaussian majorant of the first–third contraction
has the row and total-mass gains from the four lag bands. -/
theorem cutoffCrossGaussianEnvelope_mass_le {c K L M N : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hM : 0 < M) (hN : 0 < N)
    (v : ℝ × Torus2) :
    let d := 32 * Real.pi / c
    let R := cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
      (fun p => cutoffCrossGaussian c M p.1 p.2)
      (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v)
    let P := ENNReal.ofReal (d / (M ^ 2 * max M L ^ 2))
    Measurable R ∧
      (∀ u, R u ≤ ENNReal.ofReal (d / max K N ^ 4) * P) ∧
      (∫⁻ u, R u) ≤ ENNReal.ofReal (d / K ^ 4) * ENNReal.ofReal (d / N ^ 4) * P := by
  intro d R P
  have hμ (D : ℝ) (hD : 0 < D) (a : SpaceTime) := cutoffCrossGaussian_mass_le hc hD a
  have hmeas (D : ℝ) (a : SpaceTime) : Measurable (cutoffCrossGaussian c D a) :=
    (measurable_cutoffCrossGaussian c D).comp (measurable_prodMk_left (x := a))
  have h := cutoffCrossRowEnvelope_mass_le (μ := volume) (ν := volume) (σ := volume)
    (cutoffCrossGaussian c K v) (fun p => cutoffCrossGaussian c M p.1 p.2)
    (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v)
    (hmeas K v) (measurable_cutoffCrossGaussian c M)
    (measurable_cutoffCrossGaussian c N) (hmeas L v)
    (ENNReal.ofReal (d / K ^ 4)) 1 (ENNReal.ofReal (d / N ^ 4)) 1 P
    (hμ K hK v).1 (cutoffCrossGaussian_le_one hc.le v)
    ⟨fun u => (hμ N hN u).2, fun a => (hμ N hN a).1⟩
    (cutoffCrossGaussian_le_one hc.le)
    (fun a => cutoffCrossGaussian_pair_mass_le hc hM a v)
  refine ⟨h.1, fun u => (h.2.1 u).trans ?_, h.2.2⟩
  rw [mul_one, one_mul]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  rcases le_total K N with hKN | hNK
  · rw [max_eq_right hKN]
    exact mul_le_mul' (min_le_right _ _) le_rfl
  · rw [max_eq_left hNK]
    exact mul_le_mul' (min_le_left _ _) le_rfl

/-- Internal. A row dominated by the four Gaussian factors with the
undifferentiated and first-derivative band amplitudes has the squared L² gain. -/
theorem cutoffCrossGaussianEnvelope_lintegral_sq_le
    {E : Type*} [NormedAddCommGroup E] {c K L M N G : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hG : 0 ≤ G)
    (v : ℝ × Torus2) (F : ℝ × Torus2 → E)
    (hF : ∀ᵐ u ∂volume, ‖F u‖ₑ ≤ ENNReal.ofReal (G * K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3) *
      cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
        (fun p => cutoffCrossGaussian c M p.1 p.2)
        (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v) u) :
    (∫⁻ u, ‖F u‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal
      ((32 * Real.pi / c) ^ 5 * (G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ^ 2) := by
  let d := 32 * Real.pi / c
  let a := G * K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3
  let R := cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
    (fun p => cutoffCrossGaussian c M p.1 p.2)
    (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v)
  let T := ENNReal.ofReal (d / (M ^ 2 * max M L ^ 2))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm : 0 < max M L := hM.trans_le (le_max_left _ _)
  have hk : 0 < max K N := hK.trans_le (le_max_left _ _)
  obtain ⟨hmeas, hSup, hmass⟩ := cutoffCrossGaussianEnvelope_mass_le hc hK hM hN v
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal a ^ (2 : ℕ) * R u ^ (2 : ℕ) := by
      apply lintegral_mono_ae
      filter_upwards [hF] with u hu
      rw [← mul_pow]
      exact pow_le_pow_left' hu _
    _ = ENNReal.ofReal a ^ (2 : ℕ) * ∫⁻ u, R u ^ (2 : ℕ) :=
      lintegral_const_mul _ (hmeas.pow_const _)
    _ ≤ ENNReal.ofReal a ^ (2 : ℕ) * ((ENNReal.ofReal (d / max K N ^ 4) * T) *
        (ENNReal.ofReal (d / K ^ 4) * ENNReal.ofReal (d / N ^ 4) * T)) :=
      mul_le_mul' le_rfl (cutoffCrossRowEnvelope_sq_le R hmeas hmass hSup)
    _ = _ := by
      dsimp only [T]
      rw [← ENNReal.ofReal_pow ha]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [a, d]
      field_simp
/-- Internal. The Gaussian row vanishes outside the sum of the outer and
surviving noise lag windows, giving a common width for the primitive estimate. -/
theorem cutoffCrossGaussianEnvelope_eq_zero_of_lag {c K L M N : ℝ} (hK : 0 < K) (hN : 0 < N)
    (v u : ℝ × Torus2) (hu : v.1 - u.1 ∉ Icc 0 (16 / K ^ 2 + 16 / N ^ 2)) :
    cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
      (fun p => cutoffCrossGaussian c M p.1 p.2)
      (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v) u = 0 := by
  rw [cutoffCrossRowEnvelope]
  refine (lintegral_congr (g := fun _ : SpaceTime => 0) fun a => ?_).trans lintegral_zero
  by_cases ha : a.1 ∈ cutoffCrossLagWindow K v.1
  · have hs : u.1 ∉ cutoffCrossLagWindow N a.1 :=
      fun hs => hu (cutoffCrossLag_mem_Icc hK hN ((crossLag_iff hK).1 ha)
        ((crossLag_iff hN).1 hs))
    simp [cutoffCrossGaussian, indicator_of_notMem hs]
  · simp [cutoffCrossGaussian, indicator_of_notMem ha]

/-- Internal. There is no first–third overlap when the terminal copy band is
more than sixteen times the Duhamel band. -/
theorem cutoffCrossGaussianEnvelope_eq_zero_of_terminalScale {c K L M N : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hKL : 16 * K < L) (v u : ℝ × Torus2) :
    cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
      (fun p => cutoffCrossGaussian c M p.1 p.2)
      (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v) u = 0 := by
  rw [cutoffCrossRowEnvelope]
  refine (lintegral_congr (g := fun _ : SpaceTime => 0) fun a => ?_).trans lintegral_zero
  by_cases ha : a.1 ∈ cutoffCrossLagWindow K v.1
  · have hPair : (∫⁻ b : SpaceTime, cutoffCrossGaussian c M a b *
        cutoffCrossGaussian c L v b) = 0 := by
      refine (lintegral_congr (g := fun _ : SpaceTime => 0) fun b => ?_).trans lintegral_zero
      by_cases hb : b.1 ∈ cutoffCrossLagWindow M a.1
      · have hba : b.1 ≤ a.1 := by
          have hpos : 0 ≤ (1 / 16 : ℝ) / M ^ 2 := by positivity
          exact hb.2.trans (sub_le_self _ hpos)
        have hbl : b.1 ∉ cutoffCrossLagWindow L v.1 := fun hbl =>
          hKL.not_ge (cutoffCross_terminalScale_le hK hL hba
            ((crossLag_iff hK).1 ha) ((crossLag_iff hL).1 hbl))
        simp [cutoffCrossGaussian, indicator_of_notMem hbl]
      · simp [cutoffCrossGaussian, indicator_of_notMem hb]
    rw [hPair, mul_zero]
  · simp [cutoffCrossGaussian, indicator_of_notMem ha]

end Gaussian

/-- Internal. The lag support of the first–third envelope yields the
primitive interval gain for any closed row it dominates. -/
theorem cutoffCrossRow_interval_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {c K L M N a b B : ℝ} (hK : 0 < K) (hN : 0 < N) (hab : a ≤ b) (hB : 0 ≤ B)
    (x : Torus2) (F : ℝ → cylindricalIntervalClosure E) (C : ℝ≥0∞)
    (hInt : IntegrableOn F (Ioc a b) volume) (hNorm : ∀ t ∈ Ioc a b, ‖F t‖ ^ 2 ≤ B)
    (hDom : ∀ t ∈ Ioc a b, ∀ᵐ u ∂(volume : Measure (ℝ × Torus2)),
      ‖(F t : Lp E 2 volume) u‖ₑ ≤ C *
        cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K (t, x))
          (fun p => cutoffCrossGaussian c M p.1 p.2)
          (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L (t, x)) u) :
    let R := 16 / K ^ 2 + 16 / N ^ 2
    ‖∫ t in Ioc a b, F t‖ ^ 2 ≤ (b - a) * min (b - a) (2 * R) * B := by
  intro R
  let : CompleteSpace (cylindricalIntervalClosure E) :=
    (cylindricalIntervalSteps E).isClosed_topologicalClosure.completeSpace_coe
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hSupp (t : ℝ) (ht : t ∈ Ioc a b) :
      ∀ᵐ u ∂(volume : Measure (ℝ × Torus2)),
        t - u.1 ∉ Icc 0 R → (F t : Lp E 2 volume) u = 0 := by
    filter_upwards [hDom t ht] with u hu hlag
    rw [cutoffCrossGaussianEnvelope_eq_zero_of_lag hK hN (t, x) u hlag, mul_zero] at hu
    exact enorm_eq_zero.mp (le_antisymm hu bot_le)
  exact norm_setIntegral_Ioc_sq_le_of_inner_eq_zero hab hR hB hInt hNorm
    (fun s hs t ht hgap => inner_eq_zero_of_ae_lag_support (hSupp s hs) (hSupp t ht) hgap)

section ActualKernels

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

/-- Internal. The Duhamel kernel restricted to the strictly positive source interval. -/
@[expose] noncomputable def cutoffCrossOuterKernel
    (I : Inputs S χ Ω) (j : ℕ) (v a : ℝ × Torus2) : Y →L[ℝ] Y :=
  (Ioo 0 v.1).indicator
    (fun r => dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) v.1 v.2 r a.2) a.1

/-- Internal. The actual regulated Wiener kernel with its closed-row source restriction. -/
@[expose] noncomputable def cutoffCrossNoiseKernel
    (I : Inputs S χ Ω) (m j : ℕ) (w : List (Option (Fin 2)))
    (a b : ℝ × Torus2) : Y →L[ℝ] Y :=
  (Ioc 0 a.1).indicator (fun s => cutoffLinearWordKernel I m j w a.1 a.2 s b.2) b.1

private theorem ofReal_lagIndicator_eq_crossGaussian {c D : ℝ}
    (hD : 0 < D) (a b : ℝ × Torus2) :
    ENNReal.ofReal ((Icc (1 / 16 : ℝ) 16).indicator
      (fun _ => Real.exp (-(c * D ^ 2 * dist a.2 b.2 ^ 2))) (D ^ 2 * (a.1 - b.1))) =
      cutoffCrossGaussian c D a b := by
  by_cases hb : b.1 ∈ cutoffCrossLagWindow D a.1
  · simp only [cutoffCrossGaussian, crossSpatialGaussian, indicator_of_mem hb,
      indicator_of_mem ((crossLag_iff hD).mp hb), one_mul]
  · simp only [cutoffCrossGaussian, indicator_of_notMem hb,
      indicator_of_notMem (mt (crossLag_iff hD).mpr hb), ENNReal.ofReal_zero, zero_mul]

/-- Internal. The unregulated Duhamel band and the regulated Wiener bands
have a common Gaussian constant, obtained from the Wiener word bounds and
the fine-cutoff plateau for the unregulated band. -/
theorem eventually_cutoffCrossKernels_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        let G := A * I.T ^ (-deltaLossOf ϰ)
        (∀ j (v a : ℝ × Torus2), v.1 ∈ Ioc 0 I.T →
          ‖cutoffCrossOuterKernel I j v a‖ₑ ≤
            ENNReal.ofReal (G * ((2 : ℝ) ^ j) ^ 2) * cutoffCrossGaussian c ((2 : ℝ) ^ j) v a) ∧
        ∀ m j (w : List (Option (Fin 2))), parabolicOrder w ≤ 13 →
          ∀ a b : ℝ × Torus2, a.1 ∈ Ioc 0 I.T →
          ‖cutoffCrossNoiseKernel I m j w a b‖ₑ ≤
            ENNReal.ofReal (G * ((2 : ℝ) ^ j) ^ (parabolicOrder w + 2)) *
              cutoffCrossGaussian c ((2 : ℝ) ^ j) a b := by
  filter_upwards [eventually_exists_cutoffLinearWordKernel_bound S hχ] with C₀ h
  obtain ⟨A, c, hA, hc, hK⟩ := h
  refine ⟨A, c, hA, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI G
  have hG : 0 ≤ G := mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hB (m j : ℕ) (w : List (Option (Fin 2))) (hw : parabolicOrder w ≤ 13)
      (a b : ℝ × Torus2) (ha : a.1 ∈ Ioc 0 I.T) (hb : 0 < b.1) :
      ‖cutoffLinearWordKernel I m j w a.1 a.2 b.1 b.2‖ₑ ≤
        ENNReal.ofReal (G * ((2 : ℝ) ^ j) ^ (parabolicOrder w + 2)) *
          cutoffCrossGaussian c ((2 : ℝ) ^ j) a b := by
    have h := hK I hT₀ hI m j w hw hb ha a.2 b.2
    dsimp only at h
    rw [← ofReal_lagIndicator_eq_crossGaussian (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  constructor
  · intro j v a hv
    by_cases ha : a.1 ∈ Ioo 0 v.1
    · have he : cutoffLinearWordKernel I (j + 3) j [] v.1 v.2 a.1 a.2 =
          dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) v.1 v.2 a.1 a.2 := by
        change lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
          (((2 : ℝ) ^ (j + 3))⁻¹) ((2 : ℝ) ^ j) v.1 v.2 a.1 a.2 = _
        have h := lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
          (yKernel I.q I.p) hI.2.2.2.1 hχ.2.2.1 (j := j) le_rfl v.1 v.2
        simpa only [one_div, inv_pow, dyadicKernel, dyadicCutoffN] using
          congrFun (congrFun h a.1) a.2
      rw [cutoffCrossOuterKernel, indicator_of_mem ha, ← he]
      exact hB (j + 3) j [] (by decide) v a hv ha.1
    · rw [cutoffCrossOuterKernel, indicator_of_notMem ha, ← ofReal_norm,
        ContinuousLinearMap.opNorm_zero, ENNReal.ofReal_zero]
      exact zero_le
  · intro m j w hw a b ha
    by_cases hb : b.1 ∈ Ioc 0 a.1
    · simpa only [cutoffCrossNoiseKernel, indicator_of_mem hb] using hB m j w hw a b ha hb.1
    · rw [cutoffCrossNoiseKernel, indicator_of_notMem hb, ← ofReal_norm,
        ContinuousLinearMap.opNorm_zero, ENNReal.ofReal_zero]
      exact zero_le

private noncomputable def crossScalarMap
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (A M J : Y →L[ℝ] Y) (e : Y) :
    Y →L[ℝ] ℝ :=
  ℓ.comp (((TensorProduct.mk ℝ Y Y).flip (J e)).toContinuousLinearMap.comp
    (A.comp (Q (M e)).toContinuousLinearMap))

/-- Internal. The deterministic coefficient obtained by contracting the two copied noise
inputs against the canonical orthonormal basis. -/
@[expose] noncomputable def cutoffCrossCovector
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (A M J : Y →L[ℝ] Y) : Y :=
  ∑ i, (ℓ.comp (((TensorProduct.mk ℝ Y Y).flip
    (J (stdOrthonormalBasis ℝ Y i))).toContinuousLinearMap.comp
    (A.comp (Q (M (stdOrthonormalBasis ℝ Y i))).toContinuousLinearMap))).adjoint (1 : ℝ)

/-- Internal. Testing the covector on the surviving noise leaf reproduces the
finite covariance sum of scalar-tested cubic integrands. -/
theorem cutoffCrossCovector_inner
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (A M J N : Y →L[ℝ] Y) (u : Y) :
    inner ℝ (N.adjoint (cutoffCrossCovector Q ℓ A M J)) u =
      ∑ i, ℓ (A (Q (M (stdOrthonormalBasis ℝ Y i)) (N u)) ⊗ₜ[ℝ]
        J (stdOrthonormalBasis ℝ Y i)) := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  unfold cutoffCrossCovector
  simp only [sum_inner, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, TensorProduct.mk_apply,
    RCLike.inner_apply, conj_trivial, mul_one]

private theorem norm_cutoffCrossCovector_le
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (A M J : Y →L[ℝ] Y)
    {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ u v, ‖Q u v‖ ≤ B * ‖u‖ * ‖v‖) :
    ‖cutoffCrossCovector Q ℓ A M J‖ ≤
      ((Module.finrank ℝ Y : ℝ) * B * ‖ℓ‖) * ‖A‖ * ‖M‖ * ‖J‖ := by
  let e := stdOrthonormalBasis ℝ Y
  let C := ‖ℓ‖ * ‖A‖ * (B * ‖M‖) * ‖J‖
  have hC (i : Fin (Module.finrank ℝ Y)) : ‖crossScalarMap Q ℓ A M J (e i)‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by dsimp [C]; positivity)
    intro v
    have hM : ‖M (e i)‖ ≤ ‖M‖ := by
      simpa only [e.norm_eq_one, mul_one] using M.le_opNorm (e i)
    have hJ : ‖J (e i)‖ ≤ ‖J‖ := by
      simpa only [e.norm_eq_one, mul_one] using J.le_opNorm (e i)
    have hF : ‖Q (M (e i)) v‖ ≤ B * ‖M‖ * ‖v‖ :=
      (hQ _ _).trans (by gcongr)
    change ‖ℓ (A (Q (M (e i)) v) ⊗ₜ[ℝ] J (e i))‖ ≤ C * ‖v‖
    calc
      _ ≤ ‖ℓ‖ * ‖A (Q (M (e i)) v) ⊗ₜ[ℝ] J (e i)‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * (‖A (Q (M (e i)) v)‖ * ‖J (e i)‖) := by rw [TensorProduct.norm_tmul]
      _ ≤ ‖ℓ‖ * ((‖A‖ * (B * ‖M‖ * ‖v‖)) * ‖J‖) := by
        gcongr
        exact (A.le_opNorm _).trans (by gcongr)
      _ = _ := by dsimp [C]; ring
  change ‖∑ i, (crossScalarMap Q ℓ A M J (e i)).adjoint (1 : ℝ)‖ ≤ _
  calc
    _ ≤ ∑ i, ‖(crossScalarMap Q ℓ A M J (e i)).adjoint (1 : ℝ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ Y), C := Finset.sum_le_sum fun i _ => by
      have h := (crossScalarMap Q ℓ A M J (e i)).adjoint.le_opNorm (1 : ℝ)
      exact (by simpa only [ContinuousLinearMap.adjoint.norm_map, norm_one, mul_one] using h :
        ‖(crossScalarMap Q ℓ A M J (e i)).adjoint (1 : ℝ)‖ ≤
          ‖crossScalarMap Q ℓ A M J (e i)‖).trans (hC i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
                ring

/-- Internal. The tested first–third kernel after integration over the
intermediate Duhamel point and the common source of the two copied leaves. -/
@[expose] noncomputable def cutoffCrossTestKernel
    (I : Inputs S χ Ω) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ)
    (k l : Fin 2) (m jK jL jM jN : ℕ) (v u : ℝ × Torus2) : Y :=
  ∫ a : ℝ × Torus2, ∫ b : ℝ × Torus2,
    (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
      (cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
        (cutoffCrossNoiseKernel I m jM [] a b) (cutoffCrossNoiseKernel I m jL [some l] v b))

private theorem enorm_crossIntegrand_le
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (A M J N : Y →L[ℝ] Y)
    {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ u v, ‖Q u v‖ ≤ B * ‖u‖ * ‖v‖) :
    ‖N.adjoint (cutoffCrossCovector Q ℓ A M J)‖ₑ ≤
      ENNReal.ofReal ((Module.finrank ℝ Y : ℝ) * B * ‖ℓ‖) * ‖A‖ₑ * ‖N‖ₑ * (‖M‖ₑ * ‖J‖ₑ) := by
  have h := N.adjoint.le_opNorm (cutoffCrossCovector Q ℓ A M J)
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_cutoffCrossCovector_le Q ℓ A M J hB hQ)
    (norm_nonneg N)).trans_eq ?_)
  ring

/-- Internal. The contracted deterministic kernel of the actual bands has the four-leg
Gaussian envelope with the amplitudes for the two value legs and two derivative legs. -/
theorem eventually_cutoffCrossTestKernel_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ)
          (v u : ℝ × Torus2), v.1 ∈ Ioc 0 I.T →
          let K := (2 : ℝ) ^ jK
          let L := (2 : ℝ) ^ jL
          let M := (2 : ℝ) ^ jM
          let N := (2 : ℝ) ^ jN
          let G := B * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4
          ‖cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v u‖ₑ ≤
            ENNReal.ofReal (G * K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3) *
              cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
                (fun p => cutoffCrossGaussian c M p.1 p.2)
                (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v) u := by
  filter_upwards [eventually_cutoffCrossKernels_le S hχ] with C₀ h
  obtain ⟨A, c, hA, hc, hKernel⟩ := h
  obtain ⟨B, hB, hQ⟩ := Q.toContinuousBilinearMap.isBoundedBilinearMap.bound
  let d := (Module.finrank ℝ Y : ℝ)
  refine ⟨(d + 1) * B * A ^ 4, c, by dsimp [d]; positivity, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI ℓ k l m jK jL jM jN v u hv K L M N G
  obtain ⟨hOut, hNoise⟩ := hKernel I hT₀ hI
  let X := A * I.T ^ (-deltaLossOf ϰ)
  let D := ENNReal.ofReal (G * K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3)
  let f := cutoffCrossGaussian c K v
  let g (a b : SpaceTime) := cutoffCrossGaussian c M a b
  let n (a : SpaceTime) := cutoffCrossGaussian c N a u
  let j := cutoffCrossGaussian c L v
  have hj : Measurable j :=
    (measurable_cutoffCrossGaussian c L).comp (measurable_prodMk_left (x := v))
  have hg (a : SpaceTime) : Measurable (g a) :=
    (measurable_cutoffCrossGaussian c M).comp (measurable_prodMk_left (x := a))
  have hgj : Measurable (fun p : SpaceTime × SpaceTime => g p.1 p.2 * j p.2) :=
    (measurable_cutoffCrossGaussian c M).mul (hj.comp measurable_snd)
  have hC : Measurable (fun a => ∫⁻ b, g a b * j b) := hgj.lintegral_prod_right'
  have hf : Measurable f :=
    (measurable_cutoffCrossGaussian c K).comp (measurable_prodMk_left (x := v))
  have hn : Measurable n :=
    (measurable_cutoffCrossGaussian c N).comp (measurable_prodMk_right (y := u))
  have hX : 0 ≤ X := mul_nonneg hA.le (Real.rpow_nonneg hI.2.2.1.1.le _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let P (a b : SpaceTime) :=
    (cutoffCrossNoiseKernel I m jN [some k] a u).adjoint
      (cutoffCrossCovector Q ℓ (cutoffCrossOuterKernel I jK v a)
        (cutoffCrossNoiseKernel I m jM [] a b) (cutoffCrossNoiseKernel I m jL [some l] v b))
  have hP (a b : SpaceTime) :
      ‖P a b‖ₑ ≤ D * (f a * n a) * (g a b * j b) := by
    by_cases ha : a.1 ∈ Ioo 0 v.1
    · have ha' : a.1 ∈ Ioc 0 I.T := ⟨ha.1, ha.2.le.trans hv.2⟩
      have hf' := hOut jK v a hv
      have hg' := hNoise m jM [] (by decide) a b ha'
      have hn' := hNoise m jN [some k] (by norm_num [parabolicOrder]) a u ha'
      have hj' := hNoise m jL [some l] (by norm_num [parabolicOrder]) v b hv
      change ‖cutoffCrossNoiseKernel I m jM [] a b‖ₑ ≤ ENNReal.ofReal (X * M ^ 2) * g a b at hg'
      change ‖cutoffCrossNoiseKernel I m jN [some k] a u‖ₑ ≤
        ENNReal.ofReal (X * N ^ 3) * n a at hn'
      change ‖cutoffCrossNoiseKernel I m jL [some l] v b‖ₑ ≤
        ENNReal.ofReal (X * L ^ 3) * j b at hj'
      calc
        _ ≤ ENNReal.ofReal (d * B * ‖ℓ‖) *
            (ENNReal.ofReal (X * K ^ 2) * f a) * (ENNReal.ofReal (X * N ^ 3) * n a) *
            ((ENNReal.ofReal (X * M ^ 2) * g a b) * (ENNReal.ofReal (X * L ^ 3) * j b)) :=
          (enorm_crossIntegrand_le Q ℓ _ _ _ _ hB.le hQ).trans
            (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hf') hn') (mul_le_mul' hg' hj'))
        _ = (ENNReal.ofReal (d * B * ‖ℓ‖) * ENNReal.ofReal (X * K ^ 2) *
              ENNReal.ofReal (X * M ^ 2) * ENNReal.ofReal (X * N ^ 3) *
              ENNReal.ofReal (X * L ^ 3)) * (f a * n a) * (g a b * j b) := by ac_rfl
        _ ≤ _ := by
          apply mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
          repeat rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (d * B * A ^ 4 * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4) *
                K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3 := by dsimp [X]; ring
            _ ≤ _ := by dsimp [G]; gcongr; exact le_add_of_nonneg_right zero_le_one
    · have hzero : P a b = 0 := by
        simp [P, cutoffCrossOuterKernel, indicator_of_notMem ha, cutoffCrossCovector]
      rw [hzero, enorm_zero]
      exact zero_le
  calc
    ‖cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v u‖ₑ ≤
        ∫⁻ a, ∫⁻ b, ‖P a b‖ₑ :=
      (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _)
    _ ≤ ∫⁻ a, ∫⁻ b, (D * (f a * n a)) * (g a b * j b) :=
      lintegral_mono fun a => lintegral_mono (hP a)
    _ = D * cutoffCrossRowEnvelope volume volume f (fun p => g p.1 p.2)
          (fun p => cutoffCrossGaussian c N p.1 p.2) j u := by
      change (∫⁻ a, ∫⁻ b, (D * (f a * n a)) * (g a b * j b)) =
        D * ∫⁻ a, (f a * n a) * ∫⁻ b, g a b * j b
      calc
        _ = ∫⁻ a, D * ((f a * n a) * ∫⁻ b, g a b * j b) := by
          apply lintegral_congr
          intro a
          have hgb : Measurable (fun b => g a b * j b) := (hg a).mul hj
          rw [lintegral_const_mul _ hgb, mul_assoc]
        _ = _ := lintegral_const_mul D ((hf.mul hn).mul hC)

/-- Internal. Every fixed regulated Wiener kernel word stabilizes on the
fine-cutoff plateau. -/
theorem cutoffCrossNoiseKernel_eq_of_plateau
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    {m m' j : ℕ} (hm : j + 3 ≤ m) (hm' : j + 3 ≤ m')
    (w : List (Option (Fin 2))) (a b : ℝ × Torus2) :
    cutoffCrossNoiseKernel I m j w a b = cutoffCrossNoiseKernel I m' j w a b := by
  let H (i : ℕ) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) :=
    lagLocalizedCovariantHeatKernel (yKernel I.q I.p) I.ρ χ
      (((2 : ℝ) ^ i)⁻¹) ((2 : ℝ) ^ j) t x s y
  have he : H m = H m' := by
    funext s y t x
    have h₁ := lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
      (yKernel I.q I.p) hρ hχ.2.2.1 hm t x
    have h₂ := lagLocalizedCovariantHeatKernel_dyadic_eq_unregulated
      (yKernel I.q I.p) hρ hχ.2.2.1 hm' t x
    simpa only [H, one_div, inv_pow] using congrFun (congrFun (h₁.trans h₂.symm) s) y
  unfold cutoffCrossNoiseKernel cutoffLinearWordKernel
  change (Ioc 0 a.1).indicator
    (fun s => mixedKernelRow (yAct S) I.B (H m) I.T w [] 0 s b.2 a.1 a.2) b.1 = _
  change _ = (Ioc 0 a.1).indicator
    (fun s => mixedKernelRow (yAct S) I.B (H m') I.T w [] 0 s b.2 a.1 a.2) b.1
  rw [he]

/-- Internal. The contracted deterministic kernel stabilizes once all three
Wiener bands reach their plateaux. -/
theorem cutoffCrossTestKernel_eq_of_plateau
    (I : Inputs S χ Ω) (hχ : χ ∈ dyadicCutoffClass) (hρ : I.ρ ∈ mollifierClass)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2)
    {m m' jK jL jM jN : ℕ} (hm : max jL (max jM jN) + 3 ≤ m)
    (hm' : max jL (max jM jN) + 3 ≤ m') (v u : ℝ × Torus2) :
    cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v u =
      cutoffCrossTestKernel I Q ℓ k l m' jK jL jM jN v u := by
  have h (j : ℕ) (hj : j ≤ max jL (max jM jN)) :=
    cutoffCrossNoiseKernel_eq_of_plateau I hχ hρ (by omega : j + 3 ≤ m)
      (by omega : j + 3 ≤ m')
  unfold cutoffCrossTestKernel
  simp_rw [h jL (le_max_left _ _), h jM ((le_max_left _ _).trans (le_max_right _ _)),
    h jN ((le_max_right _ _).trans (le_max_right _ _))]

/-- Internal. The actual deterministic kernel satisfies the squared L² row
bound and the surviving-lag and compatible-band support conditions. -/
theorem eventually_cutoffCrossTestKernel_sq_and_support (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ →
        ∀ (ℓ : Y₂ →L[ℝ] ℝ) (k l : Fin 2) (m jK jL jM jN : ℕ)
          (v : ℝ × Torus2), v.1 ∈ Ioc 0 I.T →
          let K := (2 : ℝ) ^ jK
          let L := (2 : ℝ) ^ jL
          let M := (2 : ℝ) ^ jM
          let N := (2 : ℝ) ^ jN
          let G := B * ‖ℓ‖ * (I.T ^ (-deltaLossOf ϰ)) ^ 4
          let F := cutoffCrossTestKernel I Q ℓ k l m jK jL jM jN v
          (∫⁻ u, ‖F u‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal
            ((32 * Real.pi / c) ^ 5 * (G * L ^ 3 * N / (max M L ^ 2 * max K N ^ 2)) ^ 2) ∧
          (∀ u, v.1 - u.1 ∉ Icc 0 (16 / K ^ 2 + 16 / N ^ 2) → F u = 0) ∧
          (16 * K < L → F = 0) := by
  filter_upwards [eventually_cutoffCrossTestKernel_le S hχ Q] with C₀ h
  obtain ⟨B, c, hB, hc, h⟩ := h
  refine ⟨B, c, hB, hc, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI ℓ k l m jK jL jM jN v hv K L M N G F
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  have hG : 0 ≤ G := by
    dsimp only [G]
    positivity
  have hF (u : ℝ × Torus2) : ‖F u‖ₑ ≤ ENNReal.ofReal (G * K ^ 2 * M ^ 2 * N ^ 3 * L ^ 3) *
      cutoffCrossRowEnvelope volume volume (cutoffCrossGaussian c K v)
        (fun p => cutoffCrossGaussian c M p.1 p.2)
        (fun p => cutoffCrossGaussian c N p.1 p.2) (cutoffCrossGaussian c L v) u :=
    h I hT₀ hI ℓ k l m jK jL jM jN v u hv
  refine ⟨cutoffCrossGaussianEnvelope_lintegral_sq_le hc hK hL hM hN hG v F
    (ae_of_all _ hF), ?_, ?_⟩
  · intro u hu
    have hb := hF u
    rw [cutoffCrossGaussianEnvelope_eq_zero_of_lag hK hN v u hu, mul_zero] at hb
    exact enorm_eq_zero.mp (le_antisymm hb bot_le)
  · intro hKL
    funext u
    have hb := hF u
    rw [cutoffCrossGaussianEnvelope_eq_zero_of_terminalScale hK hL hKL v u, mul_zero] at hb
    exact enorm_eq_zero.mp (le_antisymm hb bot_le)

end ActualKernels

end YangMillsGlobal.Proofs.CutoffEnhancement
