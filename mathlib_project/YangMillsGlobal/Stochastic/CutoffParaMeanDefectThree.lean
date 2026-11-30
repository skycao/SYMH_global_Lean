/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffParaMeanDefectTwo

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.ParametrixLeadingGradient
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.Stochastic.DerivativeDuhamelBandMoments
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The three-leg paracontrolled covariance error -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Cell" => (Fin 2 → ℝ)
local notation "Point" => (ℝ × Torus2)
local notation "Y" => NoiseSpace 𝔤 V

/-- Internal (#106). The pointwise time and Gaussian envelope prior to the lag cutoffs. -/
@[expose] noncomputable def RemainingBareTriangleEnvelope
    (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ UniformBound.{uΩ} S χ (fun I ϰ C =>
    ∀ i l : Fin 2, ∀ t a p : ℝ × Torus2,
      0 < p.1 → p.1 < a.1 → a.1 < t.1 → t.1 ≤ I.T →
        let κ := kappaOf ϰ
        let u := t.1 - a.1
        let v := a.1 - p.1
        let w := t.1 - p.1
        ‖paraBareCovarianceDefect I i l t a p‖ ≤
          C * I.T ^ (-3 * deltaLossOf ϰ) * I.T ^ (-(1 - 4 * κ) / 2) *
            p.1 ^ (-κ) * w ^ (1 / 2 - κ) * (w / v) ^ (κ / 16) *
            u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(c * (dist t.2 a.2 ^ 2 / u +
              dist a.2 p.2 ^ 2 / v + dist t.2 p.2 ^ 2 / w))))

private theorem para_eventually_kappa :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), kappaOf ϰ ∈ Ioo (0 : ℝ) (1 / 2) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  exact ⟨pow_pos hϰ.1 _,
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2⟩

private theorem para_chainGaussian_nonneg {d τ : ℝ} (hτ : 0 < τ) (k : ℕ) (x y : Torus2) :
    0 ≤ paraGaussian d τ k x y := by
  unfold paraGaussian
  positivity

private theorem para_chainGaussian_mono {d c τ : ℝ} (hdc : d ≤ c) (hτ : 0 < τ)
    (k : ℕ) (x y : Torus2) : paraGaussian c τ k x y ≤ paraGaussian d τ k x y := by
  unfold paraGaussian
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdc (sq_nonneg _)) hτ.le))

private theorem para_chainGaussian_product (c u v w : ℝ) (x z y : Torus2) :
    paraGaussian c u 1 x z * paraGaussian c v 0 z y * paraGaussian c w 1 x y =
      (u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ))) *
        Real.exp (-(c * (dist x z ^ 2 / u + dist z y ^ 2 / v + dist x y ^ 2 / w))) := by
  unfold paraGaussian
  norm_num only [Nat.cast_one, Nat.cast_zero, zero_add,
    show (-((1 : ℝ) + 2) / 2) = -(3 / 2) from by norm_num,
    show -(2 : ℝ) / 2 = -1 from by norm_num, Real.rpow_neg_one]
  rw [show -(c * (dist x z ^ 2 / u + dist z y ^ 2 / v + dist x y ^ 2 / w)) =
    -(c * dist x z ^ 2 / u) + -(c * dist z y ^ 2 / v) + -(c * dist x y ^ 2 / w) by ring,
    Real.exp_add, Real.exp_add]
  ring

private theorem para_chainFlatValue {τ : ℝ} (hτ : 0 < τ)
    {c : ℝ} (hc : c ≤ 1 / 8) (D : ℝ) (hD : 0 ≤ D)
    (hFlat : ∀ x : Torus2, torusHeatKernel τ x ≤
      D * Real.exp (-(‖x‖ ^ 2) / (8 * τ)) / τ) (x y : Torus2) :
    |torusHeatKernel τ (x - y)| ≤ D * paraGaussian c τ 0 x y := by
  rw [abs_of_pos (torusHeatKernel_pos hτ _)]
  refine (hFlat (x - y)).trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (para_chainGaussian_mono hc hτ 0 x y) hD))
  calc
    _ = D * paraGaussian (1 / 8) τ 0 x y := by
      rw [paraGaussian, dist_eq_norm]
      norm_num only [Nat.cast_zero, zero_add, show -(2 : ℝ) / 2 = -1 by norm_num,
        Real.rpow_neg_one]
      rw [show -(‖x - y‖ ^ 2) / (8 * τ) = -((1 / 8 : ℝ) * ‖x - y‖ ^ 2 / τ) by ring]
      ring

private theorem para_chainFlatGradient {τ : ℝ} (hτ : 0 < τ) {c : ℝ} (hc : c ≤ 1 / 16)
    (D : ℝ) (hD : 0 ≤ D) (i : Fin 2) (x y : Torus2)
    (hFlat : |torusPartial i (torusHeatKernel τ) (x - y)| ≤
      D * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x y ^ 2 / (16 * τ)))) :
    |torusPartial i (torusHeatKernel τ) (x - y)| ≤ D * paraGaussian c τ 1 x y := by
  refine hFlat.trans ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (para_chainGaussian_mono hc hτ 1 x y) hD))
  unfold paraGaussian
  norm_num only [Nat.cast_one, show -((1 : ℝ) + 2) / 2 = -(3 / 2) by norm_num]
  rw [show -(dist x y ^ 2 / (16 * τ)) = -((1 / 16 : ℝ) * dist x y ^ 2 / τ) by ring]
  ring

private theorem para_chainWeightedCurvature {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    let β := 1 / 2 - kappaOf ϰ
    let F := fun t x i j => t ^ (-β) • curvature S (I.B t) x i j
    let Λ := I.T ^ (-deltaLossOf ϰ)
    curvNorm S I.B F 0 I.T 1 ≤ ENNReal.ofReal (I.T ^ (-β) * Λ) := by
  intro β F Λ
  have hT := hI.2.2.1.1
  let P := 1 + curvNorm S I.B (fun r => curvature S (I.B r)) 0 I.T 100 +
    ENNReal.ofReal (I.T ^ β) * curvNorm S I.B F 0 I.T 1
  have hP₁ : 1 ≤ P := le_self_add.trans le_self_add
  have hP : P ≤ ENNReal.ofReal Λ := by
    have hG := one_le_gronwallFactor hC₀ (fun r => curvature S (I.B r)) 0 I.T
    have hpow : P ≤ P ^ (100 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hP₁ (by decide : (1 : ℕ) ≤ 100))
    refine hpow.trans ((le_mul_of_one_le_left zero_le hG).trans ?_)
    have hLoss := hI.2.2.2.2.2.1
    rw [lossFactor, roughDataWeightOf,
      show (1 - 2 * kappaOf ϰ) / 2 = β by dsimp only [β]; ring,
      show -(1 - 2 * kappaOf ϰ) / 2 = -β by dsimp only [β]; ring] at hLoss
    exact hLoss
  have hX : ENNReal.ofReal (I.T ^ β) * curvNorm S I.B F 0 I.T 1 ≤ ENNReal.ofReal Λ :=
    (le_add_of_nonneg_left
      (show 0 ≤ 1 + curvNorm S I.B (fun r => curvature S (I.B r)) 0 I.T 100 from zero_le)).trans hP
  have hY : ENNReal.ofReal (I.T ^ (-β)) * _ ≤ ENNReal.ofReal (I.T ^ (-β)) * _ :=
    mul_le_mul' le_rfl hX
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _),
    ← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)] at hY
  exact hY

private theorem para_chainTransport_smul {S : YMHSetting n 𝔤 V}
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s t T : ℝ}
    (hB : ContinuousOn (fun p : ℝ × Cell => B p.1 (torusProj p.2)) (Icc s T ×ˢ univ))
    (hst : s ≤ t) (htT : t ≤ T) (y x : Cell) (b : ℝ) :
    ‖b • transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hB y (t - s) (x - y) 1‖ ≤
      |b| := by
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u : Y => ?_))
  rw [norm_transportAlongRay_apply (yAct S) (yAct_bracket_and_skew S).2 hB y (x - y)
    ⟨sub_nonneg.mpr hst, sub_le_sub_right htT _⟩ (by simp), one_mul]

private theorem para_chainProduct_first {a b c A B C H : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C) (hH : 0 ≤ H)
    (h₁ : a ≤ A * H) (h₂ : b ≤ B) (h₃ : c ≤ C) :
    a * b * c ≤ A * B * C * H := by
  calc
    _ ≤ (A * H) * B * C :=
      mul_le_mul (mul_le_mul h₁ h₂ hb (mul_nonneg hA hH)) h₃ hc (mul_nonneg
        (mul_nonneg hA hH) hB)
    _ = _ := by ring

private theorem para_chainProduct_second {a b c A B C H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (h₁ : a ≤ A) (h₂ : b ≤ B * H) (h₃ : c ≤ C) :
    a * b * c ≤ A * B * C * H := by
  have h := para_chainProduct_first hb ha hc hB hA hC hH h₂ h₁ h₃
  simpa only [mul_comm b a, mul_comm B A] using h

private theorem para_chainProduct_third {a b c A B C H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (h₁ : a ≤ A) (h₂ : b ≤ B) (h₃ : c ≤ C * H) :
    a * b * c ≤ A * B * C * H := by
  have h := para_chainProduct_first hc ha hb hC hA hB hH h₃ h₁ h₂
  convert h using 1 <;> ring

private theorem para_chainCovariance_norm (A B C : Y →L[ℝ] Y) :
    ‖paraCovarianceRow A B C‖ ≤ (‖A‖ * ‖B‖ * ‖C‖) *
      ‖noiseCovarianceTensor 𝔤 V‖ := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right
      ((TensorProduct.norm_mapL_le _ _).trans
        (mul_le_mul_of_nonneg_right (A.opNorm_comp_le B) (norm_nonneg C))) (norm_nonneg _))

private theorem para_chainTransport_product {f D g k s A W H g' Λ J : ℝ} {U : ℝ≥0∞}
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hA : 0 ≤ A) (hW : 0 ≤ W) (_hH : 0 ≤ H)
    (hΛ : 1 ≤ Λ) (hD : 0 ≤ D) (hg : 0 ≤ g) (hg' : 0 ≤ g') (hJ : 0 ≤ J)
    (hf : |f| ≤ D ^ 3 * g) (hU : U ≤ ENNReal.ofReal (W * Λ))
    (hGeometry : g * A ≤ H * g') (hTime : s * W * H ≤ J) :
    ENNReal.ofReal (|f| * (k * s * A)) * U ≤
      ENNReal.ofReal (D ^ 3 * k * J * Λ ^ 3 * g') := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛ₃ : Λ ≤ Λ ^ 3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hΛ (by decide : (1 : ℕ) ≤ 3))
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hf (by positivity))) hU).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ D ^ 3 * g * (k * s * A))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = D ^ 3 * k * (s * W) * (g * A) * Λ := by ring
    _ ≤ D ^ 3 * k * (s * W) * (H * g') * Λ := by gcongr
    _ = D ^ 3 * k * (s * W * H) * Λ * g' := by ring
    _ ≤ D ^ 3 * k * J * Λ ^ 3 * g' := by gcongr

private theorem para_chainRealFromEnorm {Z : Type*} [NormedAddCommGroup Z] {z v : Z}
    {a b d A B : ℝ} {U : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ‖z‖ₑ ≤ (ENNReal.ofReal (a + b) + ENNReal.ofReal d * U) * ‖v‖ₑ)
    (h₁ : a + b ≤ A) (h₂ : ENNReal.ofReal d * U ≤ ENNReal.ofReal B) :
    ‖z‖ ≤ (A + B) * ‖v‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A + B), ENNReal.ofReal_add hA hB,
    ofReal_norm, ofReal_norm]
  exact h.trans (mul_le_mul' (add_le_add (ENNReal.ofReal_le_ofReal h₁) h₂) le_rfl)

private theorem para_chainExpNear {u v w d e F H : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hGeom : F * Real.exp (-d * e) ≤ H * Real.exp (-d * e / 2)) :
    let P := u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ))
    (P * Real.exp (-(d * e))) * F ≤ H * (P * Real.exp (-(d / 2 * e))) := by
  intro P
  rw [show -(d * e) = -d * e by ring, show -(d / 2 * e) = -d * e / 2 by ring]
  calc
    _ = P * (F * Real.exp (-d * e)) := by ring
    _ ≤ P * (H * Real.exp (-d * e / 2)) :=
      mul_le_mul_of_nonneg_left hGeom (by dsimp only [P]; positivity)
    _ = _ := by ring

private theorem para_chainNearFinish {Z : Type*} [NormedAddCommGroup Z] {z cov : Z}
    {B K A M D Λ J R g x y k : ℝ} {W : ℝ≥0∞}
    (hB : B = D ^ 3 * Λ ^ 3 * (2 * J * R * g))
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hΛ : 0 ≤ Λ) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hNorm : ‖z‖ₑ ≤ (ENNReal.ofReal (x + y) + ENNReal.ofReal k * W) * ‖cov‖ₑ)
    (hSum : x + y ≤ B + B + B)
    (hTransport : ENNReal.ofReal k * W ≤ ENNReal.ofReal (D ^ 3 * K * (2 * J * A * R) * Λ ^ 3 * g)) :
    ‖z‖ ≤ (D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + ‖cov‖)) * Λ ^ 3 * J * R * g := by
  have hB₀ : 0 ≤ B := hB ▸ (by positivity)
  have hDirect := para_chainRealFromEnorm (v := cov) (A := B + B + B) (by positivity)
    (by positivity) hNorm hSum hTransport
  refine hDirect.trans ?_
  calc
    _ = (D ^ 3 * (6 + 2 * K * A) * ‖cov‖) * (Λ ^ 3 * J * R * g) := by rw [hB]; ring
    _ ≤ (D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + ‖cov‖)) * (Λ ^ 3 * J * R * g) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hM' : 6 + 2 * K * A ≤ 6 + 2 * K * A + 4 * M :=
        le_add_of_nonneg_right (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ D ^ 3))
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg cov) (by positivity)
    _ = _ := by ring

private theorem para_chainFarFinish (E₁ E₂ E₃ : Y →L[ℝ] Y) {f D Λ J R M K A g₁ g₂ g₃ g' w : ℝ}
    (hD : 0 ≤ D) (hΛ : 1 ≤ Λ) (hJ : 0 ≤ J) (hR : 1 ≤ R)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃) (hg' : 0 ≤ g')
    (hE₁ : ‖E₁‖ ≤ D * Λ * g₁) (hE₂ : ‖E₂‖ ≤ D * Λ * g₂) (hE₃ : ‖E₃‖ ≤ D * Λ * g₃)
    (hf : |f| ≤ D ^ 3 * (g₁ * g₂ * g₃)) (hFar : g₁ * g₂ * g₃ ≤ M * w * g')
    (hwJ : w ≤ 2 * J) :
    let cov := noiseCovarianceTensor 𝔤 V
    ‖paraCovarianceRow E₁ E₂ E₃ - f • cov‖ ≤
      (D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + ‖cov‖)) * Λ ^ 3 * J * R * g' := by
  intro cov
  let σ := ‖cov‖
  let g := g₁ * g₂ * g₃
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hRow := (para_chainCovariance_norm E₁ E₂ E₃).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul hE₁ hE₂ (norm_nonneg E₂) (by positivity)) hE₃
      (norm_nonneg E₃) (by positivity)) (norm_nonneg cov))
  have hFlat : ‖f • cov‖ ≤ D ^ 3 * Λ ^ 3 * g * σ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right (hf.trans ?_) (norm_nonneg cov)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hΛ)) hg
  have hNorm := (norm_sub_le (paraCovarianceRow E₁ E₂ E₃) (f • cov)).trans
    (add_le_add hRow hFlat)
  let C := D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + σ)
  refine hNorm.trans ?_
  calc
    _ = 2 * D ^ 3 * Λ ^ 3 * σ * g := by change _ * σ + _ = _; dsimp only [g]; ring
    _ ≤ 2 * D ^ 3 * Λ ^ 3 * σ * (M * w * g') := by gcongr
    _ ≤ 2 * D ^ 3 * Λ ^ 3 * σ * (M * (2 * J) * g') := by gcongr
    _ = (D ^ 3 * (4 * M) * σ) * (Λ ^ 3 * J * g') := by ring
    _ ≤ C * (Λ ^ 3 * J * g') := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold C
      have hKA : 0 ≤ 2 * K * A := by positivity
      gcongr <;> linarith
    _ ≤ C * Λ ^ 3 * J * R * g' := by
      have hC : 0 ≤ C := by dsimp only [C, σ]; positivity
      calc
        _ ≤ (C * (Λ ^ 3 * J * g')) * R := le_mul_of_one_le_right (by positivity) hR
        _ = _ := by ring

private theorem para_chainNearGeometry {u v w d η : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hwuv : w = u + v) (hd : 0 < d) (hη : 0 < η)
    (x z y : Cell) (X Z Y' : Torus2)
    (h₁ : ‖x - z‖ = dist X Z) (h₂ : ‖z - y‖ = dist Z Y') (h₃ : ‖x - y‖ = dist X Y') :
    let A := (1 + 2 / d) * (1 + 1 / η) + 2 / d
    let R := (w / v) ^ η
    let D := max ‖x - y‖ ‖z - y‖
    let F := D * Real.log (w / v) + ‖x - z‖ * (1 + D / Real.sqrt u)
    (paraGaussian d u 1 X Z * paraGaussian d v 0 Z Y' * paraGaussian d w 1 X Y') * F ≤
      (A * Real.sqrt w * R) *
        (paraGaussian (d / 2) u 1 X Z * paraGaussian (d / 2) v 0 Z Y' *
          paraGaussian (d / 2) w 1 X Y') := by
  intro A R D F
  let e := dist X Z ^ 2 / u + dist Z Y' ^ 2 / v + dist X Y' ^ 2 / w
  have hGeom := paraTriangle_geometry_mul_gaussian_le hu hv hd hη x y z
  dsimp only at hGeom
  rw [← hwuv, h₁, h₂, h₃,
    show dist X Y' ^ 2 / w + dist Z Y' ^ 2 / v + dist X Z ^ 2 / u =
      e by dsimp only [e]; ring] at hGeom
  have hF : F = max (dist X Y') (dist Z Y') * Real.log (w / v) +
      dist X Z * (1 + max (dist X Y') (dist Z Y') / Real.sqrt u) := by
    dsimp only [F, D]
    rw [h₁, h₂, h₃]
  rw [← hF] at hGeom
  change F * Real.exp (-d * e) ≤ A * Real.sqrt w * R * Real.exp (-d * e / 2) at hGeom
  rw [para_chainGaussian_product, para_chainGaussian_product]
  exact para_chainExpNear hu hv hw hGeom

private theorem para_chainGeometryTime {s W w A J R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hTime : W * s * Real.sqrt w ≤ 2 * J) :
    s * W * (A * Real.sqrt w * R) ≤ 2 * J * A * R := by
  calc
    _ = (W * s * Real.sqrt w) * (A * R) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hTime (mul_nonneg hA hR)).trans_eq (by ring)

private theorem para_chainProductGain {D Λ g₁ g₂ g₃ J R g' : ℝ} (hD : 0 ≤ D)
    (hΛ : 0 ≤ Λ) (hJg : (g₁ * g₂ * g₃) * (2 * J) ≤ 2 * J * R * g') :
    (D * Λ * g₁) * (D * Λ * g₂) * (D * Λ * g₃) * (2 * J) ≤
      D ^ 3 * Λ ^ 3 * (2 * J * R * g') := by
  calc
    _ = D ^ 3 * Λ ^ 3 * ((g₁ * g₂ * g₃) * (2 * J)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJg (by positivity)

private noncomputable def para_chainTriangleConstant (S : YMHSetting n 𝔤 V) : ℝ :=
  (exists_enorm_paraCovarianceRow_sub_flat_le_on_triangle S (yAct S)
    (yAct_bracket_and_skew S).2 (yAct_bracket_and_skew S).1).choose

private theorem para_chainTriangleConstant_pos (S : YMHSetting n 𝔤 V) :
    0 < para_chainTriangleConstant S :=
  (exists_enorm_paraCovarianceRow_sub_flat_le_on_triangle S (yAct S)
    (yAct_bracket_and_skew S).2 (yAct_bracket_and_skew S).1).choose_spec.1

private noncomputable def para_chainRay (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T : ℝ} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {s t : ℝ} (hs : 0 < s) (y : Cell) (x : Torus2) : Y →L[ℝ] Y :=
  let hS := hB.1.continuousOn.mono
    (prod_mono (show Icc s T ⊆ Ioc 0 T from fun _ h =>
      ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
  transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hS y
    (t - s) (centredCellLift y x - y) 1

private theorem para_chainNearMain {S : YMHSetting n 𝔤 V} {T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (t a p : Point) (hp : 0 < p.1) (hpa : p.1 < a.1) (hat : a.1 < t.1) (ht : t.1 ≤ T)
    {κ d D Λ J : ℝ} (hκ : κ ∈ Ioo 0 (1 / 2)) (hd : 0 < d)
    (hD : 0 < D) (hΛ : 1 ≤ Λ) (hJ : 0 ≤ J)
    (hTA : dist t.2 a.2 < 1 / 20) (hAP : dist a.2 p.2 < 1 / 20)
    (hTP : dist t.2 p.2 < 1 / 20)
    (E₁ E₂ E₃ : Y →L[ℝ] Y) (b₁ b₂ b₃ : ℝ) :
    let β := 1 / 2 - κ
    let u := t.1 - a.1
    let v := a.1 - p.1
    let w := t.1 - p.1
    let g₁ := paraGaussian d u 1 t.2 a.2
    let g₂ := paraGaussian d v 0 a.2 p.2
    let g₃ := paraGaussian d w 1 t.2 p.2
    ‖E₂‖ ≤ D * Λ * g₂ → ‖E₃‖ ≤ D * Λ * g₃ →
    |b₁| ≤ D * g₁ → |b₂| ≤ D * g₂ → |b₁ * b₂ * b₃| ≤ D ^ 3 * (g₁ * g₂ * g₃) →
    (∀ y : Cell, torusProj y = a.2 →
      ‖E₁ - b₁ • para_chainRay S hB (t := t.1) (hp.trans hpa) y t.2‖ ≤
        D * Λ * g₁ * (2 * J)) →
    (∀ y : Cell, torusProj y = p.2 →
      ‖E₂ - b₂ • para_chainRay S hB (t := a.1) hp y a.2‖ ≤ D * Λ * g₂ * (2 * J)) →
    (∀ y : Cell, torusProj y = p.2 →
      ‖E₃ - b₃ • para_chainRay S hB (t := t.1) hp y t.2‖ ≤ D * Λ * g₃ * (2 * J)) →
    T ^ (-β) * p.1 ^ (-κ) * Real.sqrt w ≤ 2 * J →
    curvNorm S B (fun t x j k => t ^ (-β) • curvature S (B t) x j k) 0 T 1 ≤
      ENNReal.ofReal (T ^ (-β) * Λ) →
    let A := (1 + 2 / d) * (1 + 1 / (κ / 16)) + 2 / d
    let M := 2 / (d * (1 / 20 : ℝ) ^ 2)
    let K := para_chainTriangleConstant S
    let cov := noiseCovarianceTensor 𝔤 V
    let R := (w / v) ^ (κ / 16)
    let g' := paraGaussian (d / 2) u 1 t.2 a.2 * paraGaussian (d / 2) v 0 a.2 p.2 *
      paraGaussian (d / 2) w 1 t.2 p.2
    ‖paraCovarianceRow E₁ E₂ E₃ - (b₁ * b₂ * b₃) • cov‖ ≤
      (D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + ‖cov‖)) * Λ ^ 3 * J * R * g' := by
  intro β u v w g₁ g₂ g₃ hE₂ hE₃ hb₁ hb₂ hf hFirst hSecond hThird hLastTime hWbd A M K cov R g'
  have hT := hp.trans_le ((hpa.trans hat).le.trans ht)
  have hη : 0 < κ / 16 := div_pos hκ.1 (by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hK : 0 < K := para_chainTriangleConstant_pos S
  have hu : 0 < u := sub_pos.mpr hat
  have hv : 0 < v := sub_pos.mpr hpa
  have hw : 0 < w := sub_pos.mpr (hpa.trans hat)
  have hwuv : w = u + v := by dsimp [u, v, w]; ring
  have hhalf : d / 2 ≤ d := by linarith
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hRatio : 1 ≤ w / v := (le_div_iff₀ hv).mpr (by rw [one_mul, hwuv]; linarith)
  have hR₁ : 1 ≤ R := Real.one_le_rpow hRatio hη.le
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hg₁ : 0 ≤ g₁ := para_chainGaussian_nonneg hu _ _ _
  have hg₂ : 0 ≤ g₂ := para_chainGaussian_nonneg hv _ _ _
  have hg₃ : 0 ≤ g₃ := para_chainGaussian_nonneg hw _ _ _
  let g := g₁ * g₂ * g₃
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hg'₁ := para_chainGaussian_nonneg hu 1 t.2 a.2 (d := d / 2)
  have hg'₂ := para_chainGaussian_nonneg hv 0 a.2 p.2 (d := d / 2)
  have hg' : 0 ≤ g' := mul_nonneg (mul_nonneg hg'₁ hg'₂) (para_chainGaussian_nonneg hw _ _ _)
  have hg_mono : g ≤ g' := mul_le_mul
    (mul_le_mul (para_chainGaussian_mono hhalf hu 1 t.2 a.2)
      (para_chainGaussian_mono hhalf hv 0 a.2 p.2) hg₂ hg'₁)
    (para_chainGaussian_mono hhalf hw 1 t.2 p.2) hg₃ (mul_nonneg hg'₁ hg'₂)
  have hJg : g * (2 * J) ≤ 2 * J * R * g' := by
    calc
      _ ≤ g' * (2 * J) := mul_le_mul_of_nonneg_right hg_mono (by positivity)
      _ ≤ g' * (2 * J) * R := le_mul_of_one_le_right (by positivity) hR₁
      _ = _ := by ring
  obtain ⟨ζ, hζ⟩ := torusProj_surjective a.2
  let ξ := centredCellLift ζ t.2
  let υ := centredCellLift ζ p.2
  obtain ⟨_, hυ, hξυ, hζυ, hDist₁, hDist₂, hDist₃⟩ :=
    para_commonChart t.2 a.2 p.2 ζ hζ hTA (by rwa [dist_comm])
  let hSa := hB.1.continuousOn.mono
    (prod_mono (show Icc a.1 T ⊆ Ioc 0 T from fun _ h =>
      ⟨(hp.trans hpa).trans_le h.1, h.2⟩) Subset.rfl)
  let hSp := hB.1.continuousOn.mono
    (prod_mono (show Icc p.1 T ⊆ Ioc 0 T from fun _ h =>
      ⟨hp.trans_le h.1, h.2⟩) Subset.rfl)
  let P := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hSa ζ u (ξ - ζ) 1
  let Q := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hSp υ v (ζ - υ) 1
  let U := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hSp υ w (ξ - υ) 1
  let Ξ := max ‖ξ - υ‖ ‖ζ - υ‖
  let F := Ξ * Real.log (w / v) + ‖ξ - ζ‖ * (1 + Ξ / Real.sqrt u)
  let W := curvNorm S B (fun t x j k => t ^ (-β) • curvature S (B t) x j k) 0 T 1
  let f := b₁ * b₂ * b₃
  have hα : (2 * κ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hTri := (exists_enorm_paraCovarianceRow_sub_flat_le_on_triangle
    S (yAct S) (yAct_bracket_and_skew S).2 (yAct_bracket_and_skew S).1).choose_spec.2
    hp hpa hat ht hα hB υ ζ ξ
    (by rw [hDist₃]; linarith) (by rw [hDist₂]; linarith)
    (by rw [hDist₁]; linarith) E₁ E₂ E₃ b₁ b₂ b₃ f
  dsimp only at hTri
  rw [show -(2 * κ) / 2 = -κ by ring, show -(1 - 2 * κ) / 2 = -β by dsimp [β]; ring] at hTri
  change ‖paraCovarianceRow E₁ E₂ E₃ - f • cov‖ₑ ≤
    (ENNReal.ofReal (‖E₁ - b₁ • P‖ * ‖E₂‖ * ‖E₃‖ +
      ‖b₁ • P‖ * ‖E₂ - b₂ • Q‖ * ‖E₃‖ + ‖b₁ • P‖ * ‖b₂ • Q‖ * ‖E₃ - b₃ • U‖ +
      |b₁ * b₂ * b₃ - f|) + ENNReal.ofReal (|f| * (K * p.1 ^ (-κ) * F)) * W) * ‖cov‖ₑ
    at hTri
  have hBP : ‖b₁ • P‖ ≤ D * Λ * g₁ := by
    refine (para_chainTransport_smul hSa hat.le ht ζ ξ b₁).trans (hb₁.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hΛ) hg₁
  have hBQ : ‖b₂ • Q‖ ≤ D * Λ * g₂ := by
    refine (para_chainTransport_smul hSp hpa.le (hat.le.trans ht) υ ζ b₂).trans (hb₂.trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD.le hΛ) hg₂
  have hE₁' : ‖E₁ - b₁ • P‖ ≤ D * Λ * g₁ * (2 * J) := hFirst ζ hζ
  have hE₂' : ‖E₂ - b₂ • Q‖ ≤ D * Λ * g₂ * (2 * J) := by
    have h := hSecond υ hυ
    dsimp only [para_chainRay] at h
    rwa [hζυ] at h
  have hE₃' : ‖E₃ - b₃ • U‖ ≤ D * Λ * g₃ * (2 * J) := by
    have h := hThird υ hυ
    dsimp only [para_chainRay] at h
    rwa [hξυ] at h
  let H := D ^ 3 * Λ ^ 3 * (2 * J * R * g')
  have hProd : (D * Λ * g₁) * (D * Λ * g₂) * (D * Λ * g₃) * (2 * J) ≤ H :=
    para_chainProductGain hD.le hΛ₀ hJg
  have hTerm₁ := (para_chainProduct_first (norm_nonneg (E₁ - b₁ • P))
    (norm_nonneg E₂) (norm_nonneg E₃)
    (by positivity) (by positivity) (by positivity) (by positivity) hE₁' hE₂ hE₃).trans hProd
  have hTerm₂ := (para_chainProduct_second (norm_nonneg (b₁ • P))
    (norm_nonneg (E₂ - b₂ • Q)) (norm_nonneg E₃)
    (by positivity) (by positivity) (by positivity) (by positivity) hBP hE₂' hE₃).trans hProd
  have hTerm₃ := (para_chainProduct_third (norm_nonneg (b₁ • P))
    (norm_nonneg (b₂ • Q)) (norm_nonneg (E₃ - b₃ • U))
    (by positivity) (by positivity) (by positivity) (by positivity) hBP hBQ hE₃').trans hProd
  have hLog : 0 ≤ Real.log (w / v) := Real.log_nonneg hRatio
  have hF : 0 ≤ F := by dsimp only [F, Ξ]; positivity
  have hGeom : g * F ≤ (A * Real.sqrt w * R) * g' :=
    para_chainNearGeometry hu hv hw hwuv hd hη ξ ζ υ t.2 a.2 p.2 hDist₁ hDist₂ hDist₃
  have hTime : p.1 ^ (-κ) * T ^ (-β) * (A * Real.sqrt w * R) ≤ 2 * J * A * R :=
    para_chainGeometryTime hA.le hR₀ hLastTime
  have hGeomTerm := para_chainTransport_product hK.le (Real.rpow_nonneg hp.le _) hF
    (Real.rpow_nonneg hT.le _) (by positivity) hΛ hD.le hg hg' (by positivity) hf hWbd hGeom hTime
  exact para_chainNearFinish (B := H) (M := M) rfl hK.le hA.le hM.le hD.le
    hΛ₀ hJ hR₀ hg' hTri (by
      rw [show b₁ * b₂ * b₃ - f = 0 from sub_self _, abs_zero, add_zero]
      exact add_le_add (add_le_add hTerm₁ hTerm₂) hTerm₃) hGeomTerm

/-- Internal (#106). Assemble the three transported legs, including the
triangle error and the part outside the common chart. -/
theorem remainingBareTriangleEnvelope (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ) :
    RemainingBareTriangleEnvelope.{uΩ} S χ := by
  obtain ⟨d₀, hd₀, hd₀₁, hRaw⟩ := exists_paraNoiseRows_le_gaussian S
  obtain ⟨d₁, hd₁, hGrad⟩ := exists_paraNoiseGradient_near_le S
  obtain ⟨D₀, hD₀, hFlat₀⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  obtain ⟨D₁, hD₁, hFlat₁⟩ := exists_abs_paraFlatGradient_le_gaussian S
  obtain ⟨D₂, hD₂, hFirst⟩ := exists_paraDuhamelLeg_near_le S
  let K := para_chainTriangleConstant S
  have hK : 0 < K := para_chainTriangleConstant_pos S
  let d := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  have hd64 : d ≤ 1 / 64 := (min_le_left d₀ d₁).trans hd₀₁
  have hd16 : d ≤ 1 / 16 := hd64.trans (by norm_num)
  have hd8 : d ≤ 1 / 8 := hd64.trans (by norm_num)
  refine ⟨d / 2, by positivity, ?_⟩
  unfold UniformBound
  filter_upwards [hRaw, hGrad, exists_paraNoiseValue_near_le S, eventually_ge_atTop (0 : ℝ)]
    with C₀ hR hG hV hC₀
  obtain ⟨B₀, hB₀, hR⟩ := hR
  obtain ⟨B₁, hB₁, hG⟩ := hG
  obtain ⟨B₂, hB₂, hV⟩ := hV
  let D := 1 + D₀ + D₁ + D₂ + B₀ + B₁ + B₂
  have hD : 0 < D := by dsimp only [D]; positivity
  have hDmax : D₀ ≤ D ∧ D₁ ≤ D ∧ D₂ ≤ D ∧ B₀ ≤ D ∧ B₁ ≤ D ∧ B₂ ≤ D := by
    dsimp only [D]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hDD₀, hDD₁, hDD₂, hDB₀, hDB₁, hDB₂⟩ := hDmax
  filter_upwards [para_eventually_kappa] with ϰ hκ
  let κ := kappaOf ϰ
  let η := κ / 16
  let A := (1 + 2 / d) * (1 + 1 / η) + 2 / d
  let M := 2 / (d * (1 / 20 : ℝ) ^ 2)
  let σ := ‖noiseCovarianceTensor 𝔤 V‖
  have hη : 0 < η := div_pos hκ.1 (by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  let C := D ^ 3 * (6 + 2 * K * A + 4 * M) * (1 + σ)
  have hC : 0 < C := by dsimp only [C, σ]; positivity
  refine ⟨1 / 128, ⟨by norm_num, le_rfl⟩, C, hC, ?_⟩
  intro Ω _ I hI i l t a p hp hpa hat ht uκ u v w
  have hκ₀ : kappaOf ϰ ∈ Icc 0 (1 / 2) := ⟨hκ.1.le, hκ.2.le⟩
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (by norm_num)
  have hu : 0 < u := sub_pos.mpr hat
  have hv : 0 < v := sub_pos.mpr hpa
  have hw : 0 < w := sub_pos.mpr (hpa.trans hat)
  have hwuv : w = u + v := by dsimp [u, v, w]; ring
  have huw : u ≤ w := by rw [hwuv]; linarith
  have hvw : v ≤ w := by rw [hwuv]; linarith
  have hwT : w ≤ I.T := (sub_le_self _ hp.le).trans ht
  have hpT : p.1 ≤ I.T := (hpa.trans hat).le.trans ht
  let β := 1 / 2 - κ
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let J := I.T ^ (-(1 - 4 * κ) / 2) * p.1 ^ (-κ) * w ^ β
  let R := (w / v) ^ η
  let g₁ := paraGaussian d u 1 t.2 a.2
  let g₂ := paraGaussian d v 0 a.2 p.2
  let g₃ := paraGaussian d w 1 t.2 p.2
  let g := g₁ * g₂ * g₃
  let g' := paraGaussian (d / 2) u 1 t.2 a.2 *
    paraGaussian (d / 2) v 0 a.2 p.2 * paraGaussian (d / 2) w 1 t.2 p.2
  have hΛ : 1 ≤ Λ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁
    (neg_nonpos.mpr (by unfold deltaLossOf; positivity))
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hR₁ : 1 ≤ R := Real.one_le_rpow ((le_div_iff₀ hv).mpr (by simpa using hvw)) hη.le
  have hg₁ : 0 ≤ g₁ := para_chainGaussian_nonneg hu _ _ _
  have hg₂ : 0 ≤ g₂ := para_chainGaussian_nonneg hv _ _ _
  have hg₃ : 0 ≤ g₃ := para_chainGaussian_nonneg hw _ _ _
  have hg' : 0 ≤ g' := by
    exact mul_nonneg (mul_nonneg (para_chainGaussian_nonneg hu _ _ _)
      (para_chainGaussian_nonneg hv _ _ _)) (para_chainGaussian_nonneg hw _ _ _)
  let E₁ := covariantDerivativeKernelWord (yAct S) (I.B t.1)
    (yKernel I.p' I.p a.1 a.2 t.1) [i] t.2
  let E₂ := yKernel I.q I.p p.1 p.2 a.1 a.2
  let E₃ := covariantDerivativeKernelWord (yAct S) (I.B t.1)
    (yKernel I.q I.p p.1 p.2 t.1) [l] t.2
  let b₁ := torusPartial i (torusHeatKernel u) (t.2 - a.2)
  let b₂ := torusHeatKernel v (a.2 - p.2)
  let b₃ := torusPartial l (torusHeatKernel w) (t.2 - p.2)
  let f := b₁ * b₂ * b₃
  let cov := noiseCovarianceTensor 𝔤 V
  have hDef : paraBareCovarianceDefect I i l t a p = paraCovarianceRow E₁ E₂ E₃ - f • cov := by
    rw [paraBareCovarianceDefect, paraBareCovarianceRow_eq_noiseRows I hI i l t a p hp hpa hat ht]
    rfl
  have hScale {c τ : ℝ} (hc : d ≤ c) (hτ : 0 < τ) {B : ℝ} (hB : 0 ≤ B)
      (hBD : B ≤ D) (j : ℕ) (x y : Torus2) :
      B * Λ * paraGaussian c τ j x y ≤ D * Λ * paraGaussian d τ j x y :=
    mul_le_mul (mul_le_mul_of_nonneg_right hBD hΛ₀) (para_chainGaussian_mono hc hτ j x y)
      (para_chainGaussian_nonneg hτ _ _ _) (by positivity)
  have hE₁ : ‖E₁‖ ≤ D * Λ * g₁ :=
    ((hR I hI (by norm_num) hκ₀ (hp.trans hpa) hat ht [i] (by simp) t.2 a.2).1).trans
      (hScale (min_le_left _ _) hu hB₀.le hDB₀ 1 t.2 a.2)
  have hE₂ : ‖E₂‖ ≤ D * Λ * g₂ :=
    ((hR I hI (by norm_num) hκ₀ hp hpa (hat.le.trans ht) [] (by decide) a.2 p.2).2).trans
      (hScale (min_le_left _ _) hv hB₀.le hDB₀ 0 a.2 p.2)
  have hE₃ : ‖E₃‖ ≤ D * Λ * g₃ :=
    ((hR I hI (by norm_num) hκ₀ hp (hpa.trans hat) ht [l] (by simp) t.2 p.2).2).trans
      (hScale (min_le_left _ _) hw hB₀.le hDB₀ 1 t.2 p.2)
  have hu₁ := huw.trans (hwT.trans hT₁)
  have hv₁ := hvw.trans (hwT.trans hT₁)
  have hw₁ := hwT.trans hT₁
  have hb₁ : |b₁| ≤ D * g₁ :=
    (para_chainFlatGradient hu hd16 _ hD₁.le i t.2 a.2 (hFlat₁ hu hu₁ i t.2 a.2)).trans
      (mul_le_mul_of_nonneg_right hDD₁ hg₁)
  have hb₂ : |b₂| ≤ D * g₂ :=
    (para_chainFlatValue hv hd8 _ hD₀.le (hFlat₀ hv hv₁) a.2 p.2).trans
      (mul_le_mul_of_nonneg_right hDD₀ hg₂)
  have hb₃ : |b₃| ≤ D * g₃ :=
    (para_chainFlatGradient hw hd16 _ hD₁.le l t.2 p.2 (hFlat₁ hw hw₁ l t.2 p.2)).trans
      (mul_le_mul_of_nonneg_right hDD₁ hg₃)
  have hf : |f| ≤ D ^ 3 * g := by
    dsimp only [f]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ D * g₁ * (D * g₂) * (D * g₃) :=
        mul_le_mul (mul_le_mul hb₁ hb₂ (abs_nonneg _) (by positivity)) hb₃
          (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [g]; ring
  have hTime {s τ : ℝ} (hs : p.1 ≤ s) (hτ : 0 < τ) (hτw : τ ≤ w) :
      I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ + I.T ^ (-β) * τ ^ β ≤ 2 * J := by
    simpa only [J, ← mul_assoc] using para_legTimeGain_le hκ₀ hp hs hpT hτ hτw hwT
  have hLastTime : I.T ^ (-β) * p.1 ^ (-κ) * Real.sqrt w ≤ 2 * J :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ I.T ^ (-β) * w ^ β)).trans
      (hTime le_rfl hw le_rfl)
  let e := dist t.2 a.2 ^ 2 / u + dist a.2 p.2 ^ 2 / v + dist t.2 p.2 ^ 2 / w
  have hFinal : ‖paraCovarianceRow E₁ E₂ E₃ - f • cov‖ ≤ C * Λ ^ 3 * J * R * g' := by
    by_cases hNear : dist t.2 a.2 < 1 / 20 ∧ dist a.2 p.2 < 1 / 20 ∧ dist t.2 p.2 < 1 / 20
    · obtain ⟨hTA, hAP, hTP⟩ := hNear
      have hB := hI.2.2.2.2.1.1.2.1
      refine para_chainNearMain hB t a p hp hpa hat ht hκ hd hD hΛ hJ hTA hAP hTP
        E₁ E₂ E₃ b₁ b₂ b₃ hE₂ hE₃ hb₁ hb₂ hf ?_ ?_ ?_ hLastTime
        (para_chainWeightedCurvature I hC₀ hI)
      · intro y hy
        have h := hFirst I hI hC₀ (by norm_num) hκ₀ (hp.trans hpa) hat ht i y t.2 (hy ▸ hTA)
        dsimp only at h
        rw [hy] at h
        apply h.trans
        have hX : 0 ≤ I.T ^ (-β) * a.1 ^ (-κ) * Real.sqrt u :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _)
            (Real.rpow_nonneg (hp.trans hpa).le _)) (Real.sqrt_nonneg _)
        refine mul_le_mul (hScale hd64 hu hD₂.le hDD₂ 1 t.2 a.2) ?_ hX (by positivity)
        exact (le_add_of_nonneg_right (by positivity : 0 ≤ I.T ^ (-β) * u ^ β)).trans
          (hTime hpa.le hu huw)
      · intro y hy
        have h := hV I hI (by norm_num) hκ₀ hp hpa (hat.le.trans ht) y a.2 (hy ▸ hAP)
        dsimp only at h
        rw [hy] at h
        exact h.trans (mul_le_mul (hScale hd64 hv hB₂.le hDB₂ 0 a.2 p.2) (hTime le_rfl hv hvw)
          (by positivity) (by positivity))
      · intro y hy
        have h := hG I hI (by norm_num) hκ₀ hp (hpa.trans hat) ht l y t.2 (hy ▸ hTP)
        dsimp only at h
        rw [hy] at h
        exact h.trans (mul_le_mul (hScale (min_le_right _ _) hw hB₁.le hDB₁ 1 t.2 p.2)
          (hTime le_rfl hw le_rfl) (by positivity) (by positivity))
    · have hfar : (1 / 20 : ℝ) ≤ dist t.2 a.2 ∨ (1 / 20 : ℝ) ≤ dist a.2 p.2 ∨
          (1 / 20 : ℝ) ≤ dist t.2 p.2 := by
        push Not at hNear
        by_cases hTA : dist t.2 a.2 < 1 / 20
        · by_cases hAP : dist a.2 p.2 < 1 / 20
          · exact Or.inr (Or.inr (hNear hTA hAP))
          · exact Or.inr (Or.inl (le_of_not_gt hAP))
        · exact Or.inl (le_of_not_gt hTA)
      have hFar := para_farTriangleGaussian_le hu hv hd (by norm_num : (0 : ℝ) < 1 / 20)
        t.2 a.2 p.2 hfar
      dsimp only at hFar
      rw [← hwuv] at hFar
      have hFar' : g ≤ M * w * g' := by
        let P := u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ))
        have hExp : Real.exp (-(d * e)) ≤ M * w * Real.exp (-(d / 2 * e)) := by
          rw [show -(d * e) = -d * e by ring, show -(d / 2 * e) = -d * e / 2 by ring]
          exact hFar
        dsimp only [g, g₁, g₂, g₃, g']
        rw [para_chainGaussian_product, para_chainGaussian_product]
        change P * Real.exp (-(d * e)) ≤ M * w * (P * Real.exp (-(d / 2 * e)))
        exact (mul_le_mul_of_nonneg_left hExp (by dsimp only [P]; positivity)).trans_eq (by ring)
      have hwJ : w ≤ 2 * J := by
        have hWW := mul_le_of_le_one_right hw.le hw₁
        have hW : w ≤ Real.sqrt w := Real.le_sqrt_of_sq_le (by simpa only [pow_two] using hWW)
        have h₁ : 1 ≤ I.T ^ (-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT₁
          (neg_nonpos.mpr (sub_nonneg.mpr hκ.2.le))
        have h₂ : 1 ≤ p.1 ^ (-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (hpT.trans hT₁)
          (neg_nonpos.mpr hκ.1.le)
        refine hW.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_).trans hLastTime)
        exact one_le_mul_of_one_le_of_one_le h₁ h₂
      exact para_chainFarFinish E₁ E₂ E₃ hD.le hΛ hJ hR₁ hM.le hK.le hA.le
        hg₁ hg₂ hg₃ hg' hE₁ hE₂ hE₃ hf hFar' hwJ
  rw [hDef]
  refine hFinal.trans_eq ?_
  have hΛpow : Λ ^ 3 = I.T ^ (-3 * deltaLossOf ϰ) := by
    dsimp only [Λ]
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    ring
  dsimp only [g']
  rw [para_chainGaussian_product, hΛpow]
  dsimp only [J, R, β, η, κ]
  ring

/-- Internal (#106). The intermediate time weight with the transport lag ratio. -/
@[expose] noncomputable def paraBandRatioIntermediateWeight
    (χ : ℝ → ℝ) (K N η s t r : ℝ) : ℝ :=
  paraBandIntermediateWeight χ K N s t r * ((t - s) / (r - s)) ^ η

/-- Internal (#106). The ratio-weighted intermediate row is a.e. strongly measurable. -/
theorem aestronglyMeasurable_paraBandRatioIntermediateWeight {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (K N η s t : ℝ) :
    AEStronglyMeasurable (paraBandRatioIntermediateWeight χ K N η s t)
      (volume.restrict (Ioo s t)) := by
  have hR : ContinuousOn (fun r => ((t - s) / (r - s)) ^ η) (Ioo s t) := by
    have hd : ContinuousOn (fun r : ℝ => r - s) (Ioo s t) :=
      (continuous_id.sub continuous_const).continuousOn
    apply (continuousOn_const.div hd (fun _ hr => (sub_pos.mpr hr.1).ne')).rpow_const
    intro r hr
    exact Or.inl (div_pos (sub_pos.mpr (hr.1.trans hr.2)) (sub_pos.mpr hr.1)).ne'
  exact (aestronglyMeasurable_paraBandIntermediateWeight hχ K N s t).mul
    (hR.aestronglyMeasurable measurableSet_Ioo)

private theorem paraBandRatioIntermediateWeight_bounds {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K N η s t r : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hη : η ∈ Icc 0 (1 / 2)) (hr : r ∈ Ioo s t) :
    paraBandRatioIntermediateWeight χ K N η s t r ∈ Icc 0 (4 * (257 : ℝ) ^ η * max K N) ∧
      (r ∉ duhamelLagWindow K N s t → paraBandRatioIntermediateWeight χ K N η s t r = 0) := by
  let a := dyadicCutoffN χ K (t - r)
  let b := dyadicCutoffN χ N (r - s)
  let u := t - r
  let v := r - s
  let R := ((t - s) / v) ^ η
  have hu : 0 < u := sub_pos.mpr hr.2
  have hv : 0 < v := sub_pos.mpr hr.1
  have hR : 0 ≤ R :=
    Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr (hr.1.trans hr.2).le) hv.le) _
  change a * b * u ^ (-(1 / 2 : ℝ)) * R ∈ Icc 0 (4 * (257 : ℝ) ^ η * max K N) ∧
    (r ∉ duhamelLagWindow K N s t → a * b * u ^ (-(1 / 2 : ℝ)) * R = 0)
  by_cases ha₀ : a = 0
  · simp [ha₀, show 0 ≤ 4 * (257 : ℝ) ^ η * max K N by positivity]
  by_cases hb₀ : b = 0
  · simp [hb₀, show 0 ≤ 4 * (257 : ℝ) ^ η * max K N by positivity]
  have ha := dyadicCutoffN_mem_Icc hχ K u
  have hb := dyadicCutoffN_mem_Icc hχ N v
  have harg := hχ.2.2.1 (Function.mem_support.mpr ha₀)
  have harg' := hχ.2.2.1 (Function.mem_support.mpr hb₀)
  have hmem : r ∈ duhamelLagWindow K N s t := ⟨harg, harg'⟩
  have hLag : 1 / (16 * K ^ 2) ≤ u := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hl : (1 / 16 : ℝ) ≤ K ^ 2 * u := harg.1
    linarith only [hl]
  have hRoot : 1 / (4 * K) ≤ Real.sqrt u := by
    refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hLag)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (16 : ℝ) * K ^ 2 = (4 * K) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hpow : u ^ (-(1 / 2 : ℝ)) ≤ 4 * K := by
    rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    simpa only [one_div, inv_inv] using inv_anti₀ (by positivity) hRoot
  have hpow₀ := Real.rpow_nonneg hu.le (-(1 / 2 : ℝ))
  have hab : a * b ≤ 1 := (mul_le_of_le_one_right ha.1 hb.2).trans ha.2
  have hRatio : K * R ≤ (257 : ℝ) ^ η * max K N := by
    have h := paraBand_ratio_mul_scale_le hK hN hu hv hη harg.2 harg'.1
    rwa [show u + v = t - s by dsimp only [u, v]; ring] at h
  refine ⟨⟨mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hpow₀) hR, ?_⟩,
    fun h => (h hmem).elim⟩
  calc
    _ ≤ (4 * K) * R := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hpow₀ hab).trans hpow) hR
    _ = 4 * (K * R) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRatio (by norm_num)

/-- Internal (#106). The ratio-weighted intermediate row is integrable. -/
theorem integrableOn_paraBandRatioIntermediateWeight {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K N η : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hη : η ∈ Icc 0 (1 / 2)) (s t : ℝ) :
    IntegrableOn (paraBandRatioIntermediateWeight χ K N η s t) (Ioo s t) := by
  refine (integrable_const (4 * (257 : ℝ) ^ η * max K N)).mono'
    (aestronglyMeasurable_paraBandRatioIntermediateWeight hχ K N η s t) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  have h := (paraBandRatioIntermediateWeight_bounds hχ hK hN hη hr).1
  exact (Real.norm_of_nonneg h.1).trans_le h.2

/-- Internal (#106). The intermediate lag ratio consumes only the difference
between the derivative scale and the largest path scale. -/
theorem integral_paraBandRatioIntermediateWeight_le {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) {K N η : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hη : η ∈ Icc 0 (1 / 2)) (s t : ℝ) :
    (∫ r in Ioo s t, paraBandRatioIntermediateWeight χ K N η s t r) ≤
      64 * (257 : ℝ) ^ η / max K N := by
  let Q := max K N
  let D := Ioo s t ∩ duhamelLagWindow K N s t
  have hD : MeasurableSet D := measurableSet_Ioo.inter (measurableSet_duhamelLagWindow K N s t)
  have hsub : D ⊆ Ioo s t := inter_subset_left
  have hμ : volume D ≤ ENNReal.ofReal (16 * (Q ^ 2)⁻¹) :=
    (measure_mono inter_subset_right).trans (volume_duhamelLagWindow_le hK hN)
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ.trans_lt ENNReal.ofReal_lt_top⟩
  have hInt := integrableOn_paraBandRatioIntermediateWeight hχ hK hN hη s t
  calc
    _ = ∫ r in D, paraBandRatioIntermediateWeight χ K N η s t r := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun r hr => ?_
      exact (paraBandRatioIntermediateWeight_bounds hχ hK hN hη hr.1).2
        (fun h => hr.2 ⟨hr.1, h⟩)
    _ ≤ ∫ _ in D, 4 * (257 : ℝ) ^ η * Q :=
      setIntegral_mono_on (hInt.mono_set hsub) (integrable_const _) hD fun _ hr =>
        (paraBandRatioIntermediateWeight_bounds hχ hK hN hη hr.1).1.2
    _ = (volume D).toReal * (4 * (257 : ℝ) ^ η * Q) := by rw [setIntegral_const]; rfl
    _ ≤ (16 * (Q ^ 2)⁻¹) * (4 * (257 : ℝ) ^ η * Q) := by
      refine mul_le_mul_of_nonneg_right ?_ (by dsimp only [Q]; positivity)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    _ = _ := by
      have hQ : Q ≠ 0 := (hK.trans_le (le_max_left K N)).ne'
      change _ = 64 * (257 : ℝ) ^ η / Q
      field_simp
      ring

/-- Internal (#106). The source-time weight after integrating the ratio-weighted
intermediate leg. -/
@[expose] noncomputable def paraBandRatioTimeWeight
    (χ : ℝ → ℝ) (K N L κ η t s : ℝ) : ℝ :=
  paraBandSourceWeight χ L κ t s *
    ∫ r in Ioo s t, paraBandRatioIntermediateWeight χ K N η s t r

/-- Internal (#106). A.e. strong measurability of the remaining source-time weight. -/
theorem aestronglyMeasurable_paraBandRatioTimeWeight {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (K N L κ η t : ℝ) :
    AEStronglyMeasurable (paraBandRatioTimeWeight χ K N L κ η t) (volume.restrict (Ioo 0 t)) := by
  let D : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo p.1 t}
  have hD : MeasurableSet D := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)
  have hU : Measurable (fun p : ℝ × ℝ => t - p.2) := measurable_const.sub measurable_snd
  have hV : Measurable (fun p : ℝ × ℝ => p.2 - p.1) := measurable_snd.sub measurable_fst
  have hQ : Measurable (fun p : ℝ × ℝ => (t - p.1) / (p.2 - p.1)) :=
    (measurable_const.sub measurable_fst).div hV
  have hT : Measurable (fun p : ℝ × ℝ => paraBandRatioIntermediateWeight χ K N η p.1 t p.2) :=
    ((((continuous_dyadicCutoffN hχ K).measurable.comp hU).mul
      ((continuous_dyadicCutoffN hχ N).measurable.comp hV)).mul (hU.pow_const _)).mul
      (hQ.pow_const _)
  have hI := (hT.indicator hD).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have hEq : (fun s => ∫ r : ℝ, D.indicator
      (fun p => paraBandRatioIntermediateWeight χ K N η p.1 t p.2) (s, r)) =
      fun s => ∫ r in Ioo s t, paraBandRatioIntermediateWeight χ K N η s t r := by
    funext s
    change (∫ r, (Ioo s t).indicator (paraBandRatioIntermediateWeight χ K N η s t) r) = _
    exact integral_indicator measurableSet_Ioo
  exact (aestronglyMeasurable_paraBandSourceWeight hχ L κ t).mul
    (hEq ▸ hI).aestronglyMeasurable

private theorem paraBandSourceWeight_nonneg {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (L κ t : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 t) : 0 ≤ paraBandSourceWeight χ L κ t s :=
  mul_nonneg (mul_nonneg (dyadicCutoffN_mem_Icc hχ L (t - s)).1
    (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

private theorem paraBandRatioIntegral_nonneg {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N η : ℝ} (hK : 0 < K) (hN : 0 < N) (hη : η ∈ Icc 0 (1 / 2)) (s t : ℝ) :
    0 ≤ ∫ r in Ioo s t, paraBandRatioIntermediateWeight χ K N η s t r :=
  setIntegral_nonneg measurableSet_Ioo fun _ hr =>
    (paraBandRatioIntermediateWeight_bounds hχ hK hN hη hr).1.1

/-- Internal (#106). Pointwise integrability of the full time weight. -/
theorem integrableOn_paraBandRatioTimeWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N L κ η t : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (1 / 2)) (hη : η ∈ Icc 0 (1 / 2)) (ht : 0 ≤ t) :
    IntegrableOn (paraBandRatioTimeWeight χ K N L κ η t) (Ioo 0 t) := by
  let M := 64 * (257 : ℝ) ^ η / max K N
  have hκ' : κ ∈ Ico 0 1 := ⟨hκ.1, hκ.2.trans_lt (by norm_num)⟩
  refine ((integrableOn_paraBandSourceWeight hχ hL hκ' ht).mul_const M).mono'
    (aestronglyMeasurable_paraBandRatioTimeWeight hχ K N L κ η t) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  have hS := paraBandSourceWeight_nonneg hχ L κ t hs
  rw [paraBandRatioTimeWeight,
    Real.norm_of_nonneg (mul_nonneg hS (paraBandRatioIntegral_nonneg hχ hK hN hη s t))]
  exact mul_le_mul_of_nonneg_left (integral_paraBandRatioIntermediateWeight_le hχ hK hN hη s t) hS

/-- Internal (#106). Highest-scale gain in the time integral, with the ratio
power retained until the band supports are used. -/
theorem integral_paraBandRatioTimeWeight_le {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N L κ η t : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (1 / 2)) (hη : η ∈ Icc 0 (1 / 2)) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, paraBandRatioTimeWeight χ K N L κ η t s) ≤
      524288 * (257 : ℝ) ^ η * (max K (max N L)) ^ (-1 + 4 * κ) := by
  let Q := max K N
  let H := max K (max N L)
  let M := 64 * (257 : ℝ) ^ η / Q
  have hQ : 0 < Q := hK.trans_le (le_max_left _ _)
  have hH : 0 < H := hK.trans_le (le_max_left _ _)
  have hκ' : κ ∈ Ico 0 1 := ⟨hκ.1, hκ.2.trans_lt (by norm_num)⟩
  have hS := integrableOn_paraBandSourceWeight hχ hL hκ' ht
  have hW := integrableOn_paraBandRatioTimeWeight hχ hK hN hL hκ hη ht
  by_cases hLQ : L ≤ 16 * Q
  · have hQQ : Q ≤ 16 * Q := le_mul_of_one_le_left hQ.le (by norm_num)
    have hHQ : H ≤ 16 * Q := max_le ((le_max_left K N).trans hQQ)
      (max_le ((le_max_right K N).trans hQQ) hLQ)
    have hM : M ≤ 1024 * (257 : ℝ) ^ η / H := by
      apply (div_le_div_iff₀ hQ hH).mpr
      have h := mul_le_mul_of_nonneg_left hHQ (by positivity : 0 ≤ 64 * (257 : ℝ) ^ η)
      exact h.trans_eq (by ring)
    have hS' : (∫ s in Ioo 0 t, paraBandSourceWeight χ L κ t s) ≤ 512 * H ^ (4 * κ) := by
      refine (integral_paraBandSourceWeight_le hχ hL hκ' ht).trans ?_
      have hU : 256 / (1 - κ) ≤ 512 := (div_le_iff₀ (by linarith [hκ.2])).mpr (by
        linarith [hκ.2])
      have hLH : L ≤ H := (le_max_right N L).trans (le_max_right K (max N L))
      exact mul_le_mul hU (Real.rpow_le_rpow hL.le hLH (by linarith [hκ.1]))
        (by positivity) (by norm_num)
    calc
      _ ≤ ∫ s in Ioo 0 t, paraBandSourceWeight χ L κ t s * M :=
        setIntegral_mono_on hW (hS.mul_const M) measurableSet_Ioo fun s hs =>
          mul_le_mul_of_nonneg_left (integral_paraBandRatioIntermediateWeight_le hχ hK hN hη s t)
            (paraBandSourceWeight_nonneg hχ L κ t hs)
      _ = (∫ s in Ioo 0 t, paraBandSourceWeight χ L κ t s) * M := integral_mul_const _ _
      _ ≤ (512 * H ^ (4 * κ)) * (1024 * (257 : ℝ) ^ η / H) :=
        mul_le_mul hS' hM (by dsimp [M]; positivity) (by positivity)
      _ = _ := by
        rw [div_eq_mul_inv, show H⁻¹ = H ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
        calc
          _ = 524288 * (257 : ℝ) ^ η * (H ^ (-1 : ℝ) * H ^ (4 * κ)) := by ring
          _ = _ := by rw [← Real.rpow_add hH]
  · apply (le_of_eq (setIntegral_eq_zero_of_forall_eq_zero ?_)).trans (by positivity)
    intro s _
    by_cases hC : dyadicCutoffN χ L (t - s) = 0
    · simp [paraBandRatioTimeWeight, paraBandSourceWeight, hC]
    · suffices (∫ r in Ioo s t, paraBandRatioIntermediateWeight χ K N η s t r) = 0 by
        rw [paraBandRatioTimeWeight, this, mul_zero]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr
      by_contra! hR
      have hP : dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) ≠ 0 := by
        intro h
        simp [paraBandRatioIntermediateWeight, paraBandIntermediateWeight, h] at hR
      have h := paraBand_directScale_le hχ hK hN hr.1 hr.2 (mul_ne_zero hP hC)
      exact hLQ (h.1.trans (mul_le_mul_of_nonneg_left (le_max_left K N) (by norm_num)))

/-- Internal (#106). A single spatial Gaussian at a fixed band lag. -/
@[expose] noncomputable def para_bandSpatialGaussian (c τ : ℝ) (x y : Torus2) : ℝ :=
  Real.exp (-(c * dist x y ^ 2 / τ))

private theorem para_bandSpatialGaussian_integral_le {c τ : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (x : Torus2) :
    (∫ y, para_bandSpatialGaussian c τ x y) ≤ (2 * Real.pi / c) * τ := by
  have h := integral_exp_neg_dist_sq_le (show 0 < τ / (16 * c) by positivity) x
  have h₀ : 16 * (τ / (16 * c)) = τ / c := by field_simp
  rw [h₀] at h
  simpa only [para_bandSpatialGaussian, neg_mul, neg_div, div_div_eq_mul_div,
    mul_comm (dist x _ ^ 2) c,
    show 32 * Real.pi * (τ / (16 * c)) = (2 * Real.pi / c) * τ by
      field_simp
      ring] using h

private theorem para_bandSpatialGaussian_continuous (c τ : ℝ) (x : Torus2) :
    Continuous (para_bandSpatialGaussian c τ x) :=
  Real.continuous_exp.comp
    ((continuous_const.mul ((continuous_const.dist continuous_id).pow 2)).div_const τ).neg

/-- Internal (#106). Pointwise integrability of the spatial Gaussian. -/
theorem integrable_para_bandSpatialGaussian (c τ : ℝ) (x : Torus2) :
    Integrable (para_bandSpatialGaussian c τ x) (volume : Measure Torus2) :=
  (para_bandSpatialGaussian_continuous c τ x).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Internal (#106). A.e. strong measurability of the spatial Gaussian. -/
theorem aestronglyMeasurable_para_bandSpatialGaussian (c τ : ℝ) (x : Torus2) :
    AEStronglyMeasurable (para_bandSpatialGaussian c τ x) (volume : Measure Torus2) :=
  (integrable_para_bandSpatialGaussian c τ x).aestronglyMeasurable

private theorem para_bandSpatialGaussian_mem {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (x y : Torus2) : para_bandSpatialGaussian c τ x y ∈ Icc 0 1 :=
  ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤
    c * dist x y ^ 2 / τ))⟩

private theorem para_bandSpatialPair_integral_le {c u v : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (x y : Torus2) :
    (∫ z, para_bandSpatialGaussian c u x z * para_bandSpatialGaussian c v y z) ≤
      (2 * Real.pi / c) * min u v := by
  have hU := para_bandSpatialGaussian_continuous c u x
  have hV := para_bandSpatialGaussian_continuous c v y
  have hM : Integrable (fun z => para_bandSpatialGaussian c u x z *
      para_bandSpatialGaussian c v y z) (volume : Measure Torus2) :=
    (hU.mul hV).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₁ := integral_mono hM
    (hU.integrable_of_hasCompactSupport (.of_compactSpace _)) fun z =>
      mul_le_of_le_one_right (para_bandSpatialGaussian_mem hc hu x z).1
        (para_bandSpatialGaussian_mem hc hv y z).2
  have h₂ := integral_mono hM
    (hV.integrable_of_hasCompactSupport (.of_compactSpace _)) fun z =>
      mul_le_of_le_one_left (para_bandSpatialGaussian_mem hc hv y z).1
        (para_bandSpatialGaussian_mem hc hu x z).2
  rw [mul_min_of_nonneg u v (by positivity)]
  exact le_min (h₁.trans (para_bandSpatialGaussian_integral_le hc hu x))
    (h₂.trans (para_bandSpatialGaussian_integral_le hc hv y))

private theorem para_bandSpatialPair_normalization {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u⁻¹ * v⁻¹ * min u v ≤ 2 / (u + v) := by
  by_cases huv : u ≤ v
  · rw [min_eq_left huv, show u⁻¹ * v⁻¹ * u = 1 / v by field_simp]
    exact (div_le_div_iff₀ hv (add_pos hu hv)).mpr (by linarith)
  · rw [min_eq_right (le_of_not_ge huv), show u⁻¹ * v⁻¹ * v = 1 / u by field_simp]
    exact (div_le_div_iff₀ hu (add_pos hu hv)).mpr (by linarith)

/-- Internal (#106). The scalar majorant on the intermediate space-time cylinder. -/
@[expose] noncomputable def para_bandSpatialWeight (χ : ℝ → ℝ) (K N η c s t : ℝ)
    (x y : Torus2) (a : ℝ × Torus2) : ℝ :=
  (paraBandRatioIntermediateWeight χ K N η s t a.1 * (t - a.1)⁻¹ * (a.1 - s)⁻¹) *
    (para_bandSpatialGaussian c (t - a.1) x a.2 * para_bandSpatialGaussian c (a.1 - s) y a.2)

private theorem para_bandSpatialWeight_measurable {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (K N η c s t : ℝ) (x y : Torus2) :
    Measurable (para_bandSpatialWeight χ K N η c s t x y) := by
  have hU : Measurable (fun a : Point => t - a.1) := measurable_const.sub measurable_fst
  have hV : Measurable (fun a : Point => a.1 - s) := measurable_fst.sub measurable_const
  have hR : Measurable (fun a : Point => (t - s) / (a.1 - s)) := measurable_const.div hV
  have hT : Measurable (fun a : Point => paraBandRatioIntermediateWeight χ K N η s t a.1) :=
    ((((continuous_dyadicCutoffN hχ K).measurable.comp hU).mul
      ((continuous_dyadicCutoffN hχ N).measurable.comp hV)).mul (hU.pow_const _)).mul
      (hR.pow_const _)
  have hG (D : Torus2) {f : Point → ℝ} (hf : Measurable f) :
      Measurable (fun a : Point => para_bandSpatialGaussian c (f a) D a.2) :=
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_const.dist measurable_snd).pow_const (2 : ℕ))).div hf).neg
  exact ((hT.mul hU.inv).mul hV.inv).mul ((hG x hU).mul (hG y hV))

private theorem para_bandSpatialWeight_slice {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N η c s t r : ℝ} (hK : 0 < K) (hN : 0 < N) (hη : η ∈ Icc 0 (1 / 2))
    (hc : 0 < c) (hr : r ∈ Ioo s t) (x y : Torus2) :
    let B := para_bandSpatialWeight χ K N η c s t x y
    let W := paraBandRatioIntermediateWeight χ K N η s t
    Integrable (fun z => B (r, z)) ∧
      (∀ z, 0 ≤ B (r, z)) ∧
      (∫ z, B (r, z)) ≤ W r * (2 * (2 * Real.pi / c) / (t - s)) := by
  intro B W
  let u := t - r
  let v := r - s
  have hu : 0 < u := sub_pos.mpr hr.2
  have hv : 0 < v := sub_pos.mpr hr.1
  have hW : 0 ≤ W r := (paraBandRatioIntermediateWeight_bounds hχ hK hN hη hr).1.1
  let A := 2 * Real.pi / c
  let H := W r * u⁻¹ * v⁻¹
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hCont : Continuous (fun z => B (r, z)) := by
    change Continuous (fun z => H * (para_bandSpatialGaussian c u x z *
      para_bandSpatialGaussian c v y z))
    exact continuous_const.mul
      ((para_bandSpatialGaussian_continuous c u x).mul (para_bandSpatialGaussian_continuous c v y))
  refine ⟨hCont.integrable_of_hasCompactSupport (.of_compactSpace _), fun z => ?_, ?_⟩
  · exact mul_nonneg hH (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  · change (∫ z, H * (para_bandSpatialGaussian c u x z * para_bandSpatialGaussian c v y z)) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ H * (A * min u v) :=
        mul_le_mul_of_nonneg_left (para_bandSpatialPair_integral_le hc hu hv x y) hH
      _ = W r * (A * (u⁻¹ * v⁻¹ * min u v)) := by dsimp only [H]; ring
      _ ≤ W r * (A * (2 / (u + v))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (para_bandSpatialPair_normalization hu hv) (by dsimp only [A]; positivity)) hW
      _ = _ := by rw [show u + v = t - s by dsimp [u, v]; ring]; dsimp only [A]; ring

private theorem para_bandProductMeasure (U : Set ℝ) :
    (volume : Measure Point).restrict (U ×ˢ (univ : Set Torus2)) =
      (volume.restrict U).prod (volume : Measure Torus2) := by
  change ((volume : Measure ℝ).prod (volume : Measure Torus2)).restrict (U ×ˢ univ) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- Internal (#106). Pointwise integrability and the integral of the intermediate majorant. -/
theorem para_bandSpatialWeight_integral {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N η c s t : ℝ} (hK : 0 < K) (hN : 0 < N) (hη : η ∈ Icc 0 (1 / 2))
    (hc : 0 < c) (x y : Torus2) :
    let B := para_bandSpatialWeight χ K N η c s t x y
    let W := paraBandRatioIntermediateWeight χ K N η s t
    let H := 2 * (2 * Real.pi / c) / (t - s)
    let U := Ioo s t ×ˢ (univ : Set Torus2)
    IntegrableOn B U ∧
      (∫ a in U, B a) ≤ (∫ r in Ioo s t, W r) * H := by
  intro B W H U
  let μ := (volume : Measure ℝ).restrict (Ioo s t)
  let ν := (volume : Measure Torus2)
  let S := fun r : ℝ => ∫ y, B (r, y) ∂ν
  have hB : Measurable B := para_bandSpatialWeight_measurable hχ K N η c s t x y
  have hW : Integrable (fun r => W r * H) μ :=
    (integrableOn_paraBandRatioIntermediateWeight hχ hK hN hη s t).mul_const H
  have hSlice : ∀ r ∈ Ioo s t,
      Integrable (fun z => B (r, z)) ν ∧ (∀ z, 0 ≤ B (r, z)) ∧ S r ≤ W r * H :=
    fun r hr => para_bandSpatialWeight_slice hχ hK hN hη hc hr x y
  have hS : Integrable S μ := by
    refine hW.mono' (hB.aestronglyMeasurable.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg (hSlice r hr).2.1)]
    exact (hSlice r hr).2.2
  have hP : Integrable B (μ.prod ν) := by
    refine (integrable_prod_iff hB.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      exact (hSlice r hr).1
    · refine hS.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
      exact integral_congr_ae (Eventually.of_forall fun z =>
        (Real.norm_of_nonneg ((hSlice r hr).2.1 z)).symm)
  have hU : (volume : Measure Point).restrict U = μ.prod ν := para_bandProductMeasure _
  refine ⟨by change Integrable B ((volume : Measure Point).restrict U); rwa [hU], ?_⟩
  rw [hU, integral_prod _ hP, ← integral_mul_const]
  exact setIntegral_mono_on hS hW measurableSet_Ioo fun r hr => (hSlice r hr).2.2

/-- Internal (#106). A.e. strong measurability of the intermediate majorant. -/
theorem aestronglyMeasurable_para_bandSpatialWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (K N η c s t : ℝ) (x y : Torus2) :
    AEStronglyMeasurable (para_bandSpatialWeight χ K N η c s t x y)
      (volume.restrict (Ioo s t ×ˢ (univ : Set Torus2))) :=
  (para_bandSpatialWeight_measurable hχ K N η c s t x y).aestronglyMeasurable

/-- Internal (#106). The scalar majorant after integrating the intermediate point. -/
@[expose] noncomputable def para_bandOuterWeight (χ : ℝ → ℝ) (K N L κ η c t : ℝ)
    (x : Torus2) (p : ℝ × Torus2) : ℝ :=
  paraBandRatioTimeWeight χ K N L κ η t p.1 *
    ((2 * (2 * Real.pi / c) / (t - p.1)) * para_bandSpatialGaussian c (t - p.1) x p.2)

/-- Internal (#106). Pointwise integrability and the integral of the source majorant. -/
theorem para_bandOuterWeight_integral {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N L κ η c t : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (1 / 2)) (hη : η ∈ Icc 0 (1 / 2)) (hc : 0 < c) (ht : 0 ≤ t)
    (x : Torus2) :
    let B := para_bandOuterWeight χ K N L κ η c t x
    let W := paraBandRatioTimeWeight χ K N L κ η t
    let U := Ioo 0 t ×ˢ (univ : Set Torus2)
    IntegrableOn B U ∧ (∫ p in U, B p) ≤ 2 * (2 * Real.pi / c) ^ 2 *
      (∫ s in Ioo 0 t, W s) := by
  intro B W U
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  let ν := (volume : Measure Torus2)
  let S := fun r : ℝ => ∫ y, B (r, y) ∂ν
  let A := 2 * Real.pi / c
  let C := 2 * A ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hW := (integrableOn_paraBandRatioTimeWeight hχ hK hN hL hκ hη ht).mul_const C
  have hB : AEStronglyMeasurable B (μ.prod ν) := by
    have hLag : Measurable (fun p : Point => t - p.1) := measurable_const.sub measurable_fst
    have hG : Measurable (fun p : Point => para_bandSpatialGaussian c (t - p.1) x p.2) :=
      Real.continuous_exp.measurable.comp ((measurable_const.mul
        ((measurable_const.dist measurable_snd).pow_const (2 : ℕ))).div hLag).neg
    exact (aestronglyMeasurable_paraBandRatioTimeWeight hχ K N L κ η t).comp_fst.mul
      (((measurable_const.div hLag).mul hG).aestronglyMeasurable)
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Integrable (fun y => B (s, y)) ν ∧ (∀ y, 0 ≤ B (s, y)) ∧ S s ≤ W s * C := by
    have hWs : 0 ≤ W s := mul_nonneg (paraBandSourceWeight_nonneg hχ L κ t hs)
      (paraBandRatioIntegral_nonneg hχ hK hN hη s t)
    let w := t - s
    have hw : 0 < w := sub_pos.mpr hs.2
    have hF : 0 ≤ W s * (2 * A / w) := by positivity
    have hCont : Continuous (fun y => B (s, y)) := by
      change Continuous (fun y => W s * ((2 * A / w) * para_bandSpatialGaussian c w x y))
      exact continuous_const.mul (continuous_const.mul (para_bandSpatialGaussian_continuous c w x))
    refine ⟨hCont.integrable_of_hasCompactSupport (.of_compactSpace _), fun y => ?_, ?_⟩
    · exact mul_nonneg hWs (mul_nonneg (by positivity : 0 ≤ 2 * A / w) (Real.exp_nonneg _))
    · change (∫ y, W s * ((2 * A / w) * para_bandSpatialGaussian c w x y)) ≤ _
      rw [integral_const_mul, integral_const_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (para_bandSpatialGaussian_integral_le hc hw x) hF).trans_eq
        (by dsimp only [C, A]; field_simp)
  have hS : Integrable S μ := by
    refine hW.mono' hB.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (hSlice s hs).2.1)]
    exact (hSlice s hs).2.2
  have hP : Integrable B (μ.prod ν) := by
    refine (integrable_prod_iff hB).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact (hSlice s hs).1
    · refine hS.congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact integral_congr_ae (Eventually.of_forall fun y =>
        (Real.norm_of_nonneg ((hSlice s hs).2.1 y)).symm)
  have hU : (volume : Measure Point).restrict U = μ.prod ν := para_bandProductMeasure _
  refine ⟨by change Integrable B ((volume : Measure Point).restrict U); rwa [hU], ?_⟩
  rw [hU, integral_prod _ hP, mul_comm C, ← integral_mul_const]
  exact setIntegral_mono_on hS hW measurableSet_Ioo fun s hs => (hSlice s hs).2.2

/-- Internal (#106). A.e. strong measurability of the source majorant. -/
theorem aestronglyMeasurable_para_bandOuterWeight {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    {K N L κ η c t : ℝ} (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (1 / 2)) (hη : η ∈ Icc 0 (1 / 2)) (hc : 0 < c) (ht : 0 ≤ t)
    (x : Torus2) :
    AEStronglyMeasurable (para_bandOuterWeight χ K N L κ η c t x)
      (volume.restrict (Ioo 0 t ×ˢ (univ : Set Torus2))) :=
  (para_bandOuterWeight_integral hχ hK hN hL hκ hη hc ht x).1.aestronglyMeasurable

private theorem para_bandIntegral_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) {K N L κ η c H : ℝ}
    (hK : 0 < K) (hN : 0 < N) (hL : 0 < L)
    (hκ : κ ∈ Icc 0 (1 / 2)) (hη : η ∈ Icc 0 (1 / 2)) (hc : 0 < c) (hH : 0 ≤ H)
    (t : Point) (ht : 0 ≤ t.1) (F : Point → Point → Z)
    (hF : ∀ p ∈ Ioo 0 t.1 ×ˢ (univ : Set Torus2), ∀ a ∈ Ioo p.1 t.1 ×ˢ (univ : Set Torus2),
      ‖F p a‖ ≤ H * paraBandSourceWeight χ L κ t.1 p.1 *
        para_bandSpatialGaussian c (t.1 - p.1) t.2 p.2 *
        para_bandSpatialWeight χ K N η c p.1 t.1 t.2 p.2 a) :
    ‖∫ p in Ioo 0 t.1 ×ˢ (univ : Set Torus2),
      ∫ a in Ioo p.1 t.1 ×ˢ (univ : Set Torus2), F p a‖ ≤
      H * (2 * (2 * Real.pi / c) ^ 2) * (524288 * (257 : ℝ) ^ η) *
        (max K (max N L)) ^ (-1 + 4 * κ) := by
  let U := Ioo 0 t.1 ×ˢ (univ : Set Torus2)
  have hU : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  let B := para_bandOuterWeight χ K N L κ η c t.1 t.2
  let A := 2 * (2 * Real.pi / c) ^ 2
  obtain ⟨hB, hBound⟩ := para_bandOuterWeight_integral hχ hK hN hL hκ hη hc ht t.2
  have hPt : ∀ p ∈ U, ‖∫ a in Ioo p.1 t.1 ×ˢ (univ : Set Torus2), F p a‖ ≤ H * B p := by
    intro p hp
    let u := paraBandSourceWeight χ L κ t.1 p.1
    let g := para_bandSpatialGaussian c (t.1 - p.1) t.2 p.2
    let W := para_bandSpatialWeight χ K N η c p.1 t.1 t.2 p.2
    let V := Ioo p.1 t.1 ×ˢ (univ : Set Torus2)
    have hu : 0 ≤ u := paraBandSourceWeight_nonneg hχ L κ t.1 hp.1
    have hg : 0 ≤ g := Real.exp_nonneg _
    obtain ⟨hW, hVol⟩ := para_bandSpatialWeight_integral hχ hK hN hη hc t.2 p.2
    have hInt : IntegrableOn (fun a => (H * u * g) * W a) V := hW.const_mul _
    refine (norm_integral_le_of_norm_le hInt (ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod MeasurableSet.univ) (hF p hp))).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hVol (by positivity : 0 ≤ H * u * g)).trans_eq ?_
    dsimp only [B, para_bandOuterWeight, paraBandRatioTimeWeight, g, u]
    ring
  calc
    _ ≤ ∫ p in U, H * B p :=
      norm_integral_le_of_norm_le (hB.const_mul _) (ae_restrict_of_forall_mem hU hPt)
    _ = H * (∫ p in U, B p) := integral_const_mul _ _
    _ ≤ H * (A * (∫ s in Ioo 0 t.1, paraBandRatioTimeWeight χ K N L κ η t.1 s)) :=
      mul_le_mul_of_nonneg_left hBound hH
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (integral_paraBandRatioTimeWeight_le hχ hK hN hL hκ hη ht)
        (by dsimp only [A]; positivity)).trans_eq (by ring)

/-- Internal (#106). The integrated true-minus-flat covariance on a single band. -/
@[expose] noncomputable def RemainingBandEstimate
    (S : YMHSetting n 𝔤 V) (χ : ℝ → ℝ) : Prop :=
  UniformBound.{uΩ} S χ (fun I ϰ C =>
    ∀ (m j k r : ℕ) (i l : Fin 2) (t : ℝ × Torus2), t.1 ∈ Icc 0 I.T →
      let ε := ((2 : ℝ) ^ m)⁻¹
      let K := (2 : ℝ) ^ j
      let N := (2 : ℝ) ^ k
      let L := (2 : ℝ) ^ r
      lowDyadicScale I.T ≤ K → lowDyadicScale I.T ≤ N → lowDyadicScale I.T ≤ L →
        ‖∫ p in Ioo 0 t.1 ×ˢ (univ : Set Torus2),
          ∫ a in Ioo p.1 t.1 ×ˢ (univ : Set Torus2),
            paraBandCovarianceWeight I.ρ χ ε K N L t.1 a.1 p.1 •
              paraBareCovarianceDefect I i l t a p‖ ≤
          C * I.T ^ (-3 * deltaLossOf ϰ) *
            I.T ^ (-(1 - 4 * kappaOf ϰ) / 2) * (max K (max N L)) ^ (-1 + 4 * kappaOf ϰ))

private theorem para_bandWeight_le {ρ χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass)
    (hρ : ρ ∈ mollifierClass) {ε K N L t r s : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) :
    |paraBandCovarianceWeight ρ χ ε K N L t r s| ≤
      dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) * dyadicCutoffN χ L (t - s) := by
  let F := dyadicCutoffN χ K (t - r) * dyadicCutoffN χ N (r - s) * dyadicCutoffN χ L (t - s)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg (dyadicCutoffN_mem_Icc hχ _ _).1
    (dyadicCutoffN_mem_Icc hχ _ _).1) (dyadicCutoffN_mem_Icc hχ _ _).1
  have h₁ := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.mpr hsr)
  have h₂ := rhoEps_mem_Icc_of_nonneg_lag hρ (ε := ε) (sub_nonneg.mpr (hsr.trans hrt))
  change |F * (rhoEps ρ ε (r - s) * rhoEps ρ ε (t - s))| ≤ F
  rw [abs_of_nonneg (mul_nonneg hF (mul_nonneg h₁.1 h₂.1))]
  exact mul_le_of_le_one_right hF ((mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2)

private theorem para_bandSpatialWeight_factor {χ : ℝ → ℝ} {K N L κ c : ℝ}
    (t a p : Point) (hpa : p.1 < a.1) (hat : a.1 < t.1) :
    let η := κ / 16
    let u := t.1 - a.1
    let v := a.1 - p.1
    let w := t.1 - p.1
    (dyadicCutoffN χ K u * dyadicCutoffN χ N v * dyadicCutoffN χ L w) *
      (p.1 ^ (-κ) * w ^ (1 / 2 - κ) * (w / v) ^ η *
        u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(c * (dist t.2 a.2 ^ 2 / u + dist a.2 p.2 ^ 2 / v + dist t.2 p.2 ^ 2 / w)))) =
      paraBandSourceWeight χ L κ t.1 p.1 * para_bandSpatialGaussian c w t.2 p.2 *
        para_bandSpatialWeight χ K N η c p.1 t.1 t.2 p.2 a := by
  intro η u v w
  have hu : 0 < u := sub_pos.mpr hat
  have hw : 0 < w := sub_pos.mpr (hpa.trans hat)
  change _ = (dyadicCutoffN χ L w * p.1 ^ (-κ) * w ^ (-1 - κ)) *
    Real.exp (-(c * dist t.2 p.2 ^ 2 / w)) *
    ((dyadicCutoffN χ K u * dyadicCutoffN χ N v * u ^ (-(1 / 2 : ℝ)) *
      (w / v) ^ η * u⁻¹ * v⁻¹) *
      (Real.exp (-(c * dist t.2 a.2 ^ 2 / u)) * Real.exp (-(c * dist p.2 a.2 ^ 2 / v))))
  rw [dist_comm p.2 a.2,
    show -(c * (dist t.2 a.2 ^ 2 / u + dist a.2 p.2 ^ 2 / v + dist t.2 p.2 ^ 2 / w)) =
      -(c * dist t.2 a.2 ^ 2 / u) + -(c * dist a.2 p.2 ^ 2 / v) +
        -(c * dist t.2 p.2 ^ 2 / w) by ring, Real.exp_add, Real.exp_add,
    show w ^ (-1 - κ) = w ^ (1 / 2 - κ) * w ^ (-(3 / 2 : ℝ)) by
      rw [← Real.rpow_add hw]; congr 1; ring,
    show u ^ (-(3 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) * u⁻¹ by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]; congr 1; norm_num]
  ring

private theorem para_uniformWeightedBand (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ (K N L : ℝ), 0 < K → 0 < N → 0 < L → ∀ (i l : Fin 2) (t : Point), t.1 ∈ Icc 0 I.T →
        ∀ (W : Point → Point → ℝ) (b : ℝ), 0 ≤ b →
          (∀ p a : Point, p.1 < a.1 → a.1 < t.1 →
            |W p a| ≤ b * (dyadicCutoffN χ K (t.1 - a.1) *
              dyadicCutoffN χ N (a.1 - p.1) * dyadicCutoffN χ L (t.1 - p.1))) →
          ‖∫ p in Ioo 0 t.1 ×ˢ (univ : Set Torus2),
            ∫ a in Ioo p.1 t.1 ×ˢ (univ : Set Torus2),
              W p a • paraBareCovarianceDefect I i l t a p‖ ≤
            b * (C * I.T ^ (-3 * deltaLossOf ϰ) *
              I.T ^ (-(1 - 4 * kappaOf ϰ) / 2) * (max K (max N L)) ^ (-1 + 4 * kappaOf ϰ))) := by
  obtain ⟨c, hc, hEnvelope⟩ := remainingBareTriangleEnvelope.{uΩ} S χ
  unfold UniformBound at hEnvelope
  unfold UniformBound
  filter_upwards [hEnvelope] with C₀ hC₀
  filter_upwards [hC₀, para_eventually_kappa] with ϰ hC₀ hκ
  obtain ⟨T₀, hT₀, C, hC, hPointwise⟩ := hC₀
  let κ := kappaOf ϰ
  let η := κ / 16
  let A := 2 * (2 * Real.pi / c) ^ 2
  let B := 524288 * (257 : ℝ) ^ η
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hκ₀ : κ ∈ Icc 0 (1 / 2) := ⟨hκ.1.le, hκ.2.le⟩
  have hη : η ∈ Icc 0 (1 / 2) :=
    ⟨div_nonneg hκ.1.le (by norm_num), by dsimp [η]; linarith [hκ.2]⟩
  refine ⟨T₀, hT₀, C * A * B, by positivity, ?_⟩
  intro Ω _ I hI K N L hK hN hL i l t ht W b hb hW
  let H := C * I.T ^ (-3 * deltaLossOf ϰ) * I.T ^ (-(1 - 4 * κ) / 2)
  have hT := hI.2.2.1.1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let F (p a : Point) := W p a • paraBareCovarianceDefect I i l t a p
  have hPt (p : Point) (hp : p ∈ Ioo 0 t.1 ×ˢ (univ : Set Torus2))
      (a : Point) (ha : a ∈ Ioo p.1 t.1 ×ˢ (univ : Set Torus2)) :
      ‖F p a‖ ≤ (b * H) * paraBandSourceWeight χ L κ t.1 p.1 *
        para_bandSpatialGaussian c (t.1 - p.1) t.2 p.2 *
        para_bandSpatialWeight χ K N η c p.1 t.1 t.2 p.2 a := by
    let u := t.1 - a.1
    let v := a.1 - p.1
    let w := t.1 - p.1
    let P := p.1 ^ (-κ) * w ^ (1 / 2 - κ) * (w / v) ^ η *
      u ^ (-(3 / 2 : ℝ)) * v⁻¹ * w ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(c * (dist t.2 a.2 ^ 2 / u + dist a.2 p.2 ^ 2 / v + dist t.2 p.2 ^ 2 / w)))
    let Q := dyadicCutoffN χ K u * dyadicCutoffN χ N v * dyadicCutoffN χ L w
    have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (dyadicCutoffN_mem_Icc hχ _ _).1
      (dyadicCutoffN_mem_Icc hχ _ _).1) (dyadicCutoffN_mem_Icc hχ _ _).1
    have hD : ‖paraBareCovarianceDefect I i l t a p‖ ≤ H * P := by
      have h := hPointwise I hI i l t a p hp.1.1 ha.1.1 ha.1.2 ht.2
      simpa only [H, P, η, κ, ← mul_assoc] using h
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (b * Q) * (H * P) := mul_le_mul (hW p a ha.1.1 ha.1.2)
        hD (norm_nonneg (paraBareCovarianceDefect I i l t a p)) (mul_nonneg hb hQ)
      _ = _ := by
        rw [show (b * Q) * (H * P) = (b * H) * (Q * P) by ring,
          para_bandSpatialWeight_factor (χ := χ) t a p ha.1.1 ha.1.2]
        ring
  have h := para_bandIntegral_le hχ hK hN hL hκ₀ hη hc (mul_nonneg hb hH) t ht.1 F hPt
  exact h.trans_eq (by dsimp only [H, A, B, κ]; ring)

/-- Internal (#106). Integrate the pointwise comparison, keeping the
highest-scale gain after paying the small transport lag ratio. -/
theorem remainingBandEstimate (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) : RemainingBandEstimate.{uΩ} S χ := by
  have h := para_uniformWeightedBand.{uΩ} S hχ
  unfold UniformBound at h
  unfold RemainingBandEstimate UniformBound
  filter_upwards [h] with C₀ h
  filter_upwards [h] with ϰ h
  obtain ⟨T₀, hT₀, C, hC, hBand⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI m j k r i l t ht ε K N L _ _ _
  have h := hBand I hI K N L (by dsimp [K]; positivity) (by dsimp [N]; positivity)
    (by dsimp [L]; positivity) i l t ht
    (fun p a => paraBandCovarianceWeight I.ρ χ ε K N L t.1 a.1 p.1) 1 zero_le_one
    (fun p a hpa hat => by
      simpa only [one_mul] using para_bandWeight_le hχ hI.2.2.2.1 (ε := ε)
        (K := K) (N := N) (L := L) hpa.le hat.le)
  simpa only [one_mul] using h

/-- Internal (#106). The integrated band difference retains the regulator
support gain at the middle-band scale. -/
theorem remainingBandDifferenceEstimate (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) :
    UniformBound.{uΩ} S χ (fun I ϰ C =>
      ∀ (ε δ K N L : ℝ), 0 < ε → 0 < δ → 0 < K → 0 < N → 0 < L →
        ∀ (i l : Fin 2) (t : Point), t.1 ∈ Icc 0 I.T →
          let W := fun ε' a p => paraBandCovarianceWeight I.ρ χ ε' K N L t.1 a.1 p.1
          ‖∫ p in Ioo 0 t.1 ×ˢ (univ : Set Torus2),
            ∫ a in Ioo p.1 t.1 ×ˢ (univ : Set Torus2),
              (W ε a p - W δ a p) • paraBareCovarianceDefect I i l t a p‖ ≤
            (6 * max ε δ * N) ^ (kappaOf ϰ / 8) * (C * I.T ^ (-3 * deltaLossOf ϰ) *
              I.T ^ (-(1 - 4 * kappaOf ϰ) / 2) * (max K (max N L)) ^ (-1 + 4 * kappaOf ϰ))) := by
  have h := para_uniformWeightedBand.{uΩ} S hχ
  unfold UniformBound at h ⊢
  filter_upwards [h] with C₀ h
  filter_upwards [h, para_eventually_kappa] with ϰ h hκ
  obtain ⟨T₀, hT₀, C, hC, hBand⟩ := h
  refine ⟨T₀, hT₀, C, hC, ?_⟩
  intro Ω _ I hI ε δ K N L hε hδ hK hN hL i l t ht W
  exact hBand I hI K N L hK hN hL i l t ht (fun p a => W ε a p - W δ a p)
    ((6 * max ε δ * N) ^ (kappaOf ϰ / 8)) (by positivity)
    (fun p a hpa hat => by
      rw [mul_comm]
      exact abs_paraBandCovarianceWeight_sub_le hI.2.2.2.1 hχ hε hδ hN hpa.le hat.le
        (div_nonneg hκ.1.le (by norm_num)))

/-- Internal (#106). Time volume pays the horizon cost while retaining a
summable highest-scale weight and the regulator difference rate. -/
theorem paraBandDifference_timeVolume_le {T H N ε κ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1 / 128) (hH : 0 < H) (hlo : lowDyadicScale T ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hε : 0 < ε) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 8) :
    T ^ (1 / (8 / κ)) * T ^ (-(1 - 4 * κ) / 2) * H ^ (-1 + 4 * κ) *
        (6 * ε * N) ^ (κ / 8) ≤
      (128 : ℝ) ^ (((1 - 4 * κ) - (κ / 8 + κ / 16)) / 2) *
        H ^ (-(κ / 16)) * (6 * ε) ^ (κ / 8) := by
  have h := paraBand_cutoffRate_time_le hT hT₁ hH hlo hκ (by linarith : κ / 8 + κ / 16 ≤ 1 - 4 * κ)
  have hcoeff : 0 ≤ (6 * ε) ^ (κ / 8) := by positivity
  rw [Real.mul_rpow (by positivity : 0 ≤ 6 * ε) hN.le]
  calc
    _ ≤ T ^ (1 / (8 / κ)) * T ^ (-(1 - 4 * κ) / 2) * H ^ (-1 + 4 * κ) *
        ((6 * ε) ^ (κ / 8) * H ^ (κ / 8)) := by
      gcongr
    _ = (T ^ (1 / (8 / κ)) * T ^ (-(1 - 4 * κ) / 2) *
        H ^ (-((1 - 4 * κ) - κ / 8))) * (6 * ε) ^ (κ / 8) := by
      rw [show -((1 - 4 * κ) - κ / 8) = (-1 + 4 * κ) + κ / 8 by ring,
        Real.rpow_add hH (-1 + 4 * κ) (κ / 8)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hcoeff

private theorem para_summable_nonneg_product {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).mpr
  refine ⟨fun x => hg.mul_left (f x), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)

/-- Internal (#106). The remaining negative highest-scale weight is summable
over all three dyadic bands, hence also on the resonant band subsets. -/
theorem summable_paraBandHighestScale_rpow {η : ℝ} (hη : 0 < η) :
    Summable (fun p : ℕ × ℕ × ℕ =>
      (max ((2 : ℝ) ^ p.1) (max ((2 : ℝ) ^ p.2.1) ((2 : ℝ) ^ p.2.2))) ^ (-η)) := by
  let q := (2 : ℝ) ^ (-(η / 3))
  let f (j : ℕ) := ((2 : ℝ) ^ j) ^ (-(η / 3))
  have hq : 0 < q := by dsimp only [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hf₀ (j : ℕ) : 0 ≤ f j := by dsimp only [f]; positivity
  have hf : Summable f := by
    refine (summable_geometric_of_lt_one hq.le hq₁).congr fun j => ?_
    dsimp only [f, q]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have hg := para_summable_nonneg_product hf hf hf₀ hf₀
  have hprod := para_summable_nonneg_product hf hg hf₀
    (fun p => mul_nonneg (hf₀ p.1) (hf₀ p.2))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hprod
  intro p
  let A := (2 : ℝ) ^ p.1
  let B := (2 : ℝ) ^ p.2.1
  let C := (2 : ℝ) ^ p.2.2
  let H := max A (max B C)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hH := hA.trans_le (le_max_left A (max B C))
  have hAB : A ≤ H := le_max_left _ _
  have hBB : B ≤ H := (le_max_left B C).trans (le_max_right _ _)
  have hCB : C ≤ H := (le_max_right B C).trans (le_max_right _ _)
  have hneg : -(η / 3) ≤ 0 := by linarith
  change H ^ (-η) ≤ A ^ (-(η / 3)) * (B ^ (-(η / 3)) * C ^ (-(η / 3)))
  rw [show -η = -(η / 3) + (-(η / 3) + -(η / 3)) by ring, Real.rpow_add hH, Real.rpow_add hH]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hA hAB hneg)
    (mul_le_mul (Real.rpow_le_rpow_of_nonpos hB hBB hneg)
      (Real.rpow_le_rpow_of_nonpos hC hCB hneg) (by positivity) (by positivity))
    (by positivity) (by positivity)

end YangMillsGlobal.Proofs.CutoffEnhancement

end
