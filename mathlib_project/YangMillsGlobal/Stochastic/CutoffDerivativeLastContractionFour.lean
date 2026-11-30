/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffDerivativeLastContractionThree

import YangMillsGlobal.Stochastic.CutoffLinearMultiplier
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectTwo
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
import YangMillsGlobal.LocalTheory.SolutionNorms

/-! # Derivative-outside covariance and high-band contraction -/

public section

open ENNReal Filter MeasureTheory Set
open ENNReal (ofReal)
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace YangMillsGlobal.Proofs.CutoffEnhancement

universe uΩ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type uΩ} [MeasurableSpace Ω]

local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y
local notation "Z" => (ℝ × Torus2)
local notation "d" => (fun j : ℕ => (2 : ℝ) ^ j)

private theorem last_cast_test_covariance_le
    (A B C : Y →L[ℝ] Y) (u v : Y) :
    ‖inner ℝ (u ⊗ₜ[ℝ] v) (paraCovarianceRow A B C)‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖u‖ * ‖v‖ := by
  let e := stdOrthonormalBasis ℝ Y
  have he : inner ℝ (u ⊗ₜ[ℝ] v) (paraCovarianceRow A B C) =
      inner ℝ (B.adjoint (A.adjoint u)) (C.adjoint v) := by
    rw [paraCovarianceRow_eq_sum e, inner_sum, ← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro a _
    rw [TensorProduct.inner_tmul, ← A.adjoint_inner_left, ← B.adjoint_inner_left,
      ← C.adjoint_inner_left, real_inner_comm (e a) (C.adjoint v)]
  have ha (L : Y →L[ℝ] Y) (w : Y) : ‖L.adjoint w‖ ≤ ‖L‖ * ‖w‖ := by
    rw [← (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map L]
    exact L.adjoint.le_opNorm w
  rw [he]
  calc
    _ ≤ (‖B‖ * (‖A‖ * ‖u‖)) * (‖C‖ * ‖v‖) := (norm_inner_le_norm _ _).trans
      (mul_le_mul ((ha B _).trans (mul_le_mul_of_nonneg_left (ha A u) (norm_nonneg B)))
        (ha C v) (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem last_band_gaussian_le {c N τ D : ℝ} {k : ℕ} (hc : 0 ≤ c) (hN : 0 < N)
    (hτ : 0 < τ) (hlag : N ^ 2 * τ ∈ Icc (1 / 16 : ℝ) 16)
    (hD : 0 ≤ D) (x y : Torus2) :
    D * paraGaussian c τ k x y ≤
      D * (4 : ℝ) ^ (k + 2) * N ^ (k + 2) * Real.exp (-(c / 16 * N ^ 2 * dist x y ^ 2)) := by
  have hlagL : ((4 * N) ^ 2)⁻¹ ≤ τ := by
    have h := (div_le_iff₀ (by positivity : 0 < N ^ 2)).2
      (by simpa only [mul_comm τ] using hlag.1 : (1 / 16 : ℝ) ≤ τ * N ^ 2)
    convert h using 1
    field_simp; ring
  have hneg : -((k : ℝ) + 2) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  have hPow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((4 * N) ^ 2)⁻¹) hlagL hneg
  have hEq : (((4 * N) ^ 2)⁻¹ : ℝ) ^ (-((k : ℝ) + 2) / 2) = (4 * N) ^ (k + 2) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (4 * N) 2, ← Real.rpow_mul (by positivity)]
    rw [show (2 : ℕ) * -(-((k : ℝ) + 2) / 2) = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hEq, mul_pow] at hPow
  have hExp : Real.exp (-(c * dist x y ^ 2 / τ)) ≤
      Real.exp (-(c / 16 * N ^ 2 * dist x y ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply (le_div_iff₀ hτ).2
    have h := mul_le_mul_of_nonneg_left hlag.2 (show 0 ≤ c * dist x y ^ 2 / 16 by positivity)
    convert h using 1 <;> ring
  unfold paraGaussian
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul hPow hExp (Real.exp_nonneg _) (by positivity)) hD).trans_eq (by ring)

private theorem last_outside_restrict_Ioo_Ioc (s t : ℝ) :
    (volume : Measure Z).restrict (Ioo s t ×ˢ (univ : Set Torus2)) =
      volume.restrict (Prod.fst ⁻¹' Ioc s t) := by
  have h : Prod.fst ⁻¹' Ioc s t = Ioc s t ×ˢ (univ : Set Torus2) := by
    ext z
    simp [Set.mem_preimage]
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ioc]

private noncomputable def last_outside_envelope (c K L N : ℝ) (t a p : Z) : ℝ≥0∞ :=
  (ofReal (K ^ 3) * cutoffQuadraticLagGaussian c K t a) *
    (ofReal (N ^ 2) * cutoffQuadraticLagGaussian c N a p) *
    (ofReal (L ^ 3) * cutoffQuadraticLagGaussian c L t p)

private theorem last_test_covariance_envelope (I : Inputs S χ Ω) {C₀ ϰ T₀ b Λ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hI : I.Admissible C₀ ϰ T₀) (hb : 0 < b) (hΛ : 0 ≤ Λ)
    (m i j q : ℕ) (k l : Fin 2) (z : ℝ × (Fin 2 → ℝ)) (hz : z.1 ∈ Ioc 0 I.T)
    (u v : Y) (a p : Z) (hpa : p.1 ∈ Ioo 0 a.1) (ha : a.1 < z.1)
    (hA : ‖covariantDerivativeKernelWord (yAct S) (I.B z.1)
        (yKernel I.p' I.p a.1 a.2 z.1) [k] (torusProj z.2)‖ ≤
      Λ * paraGaussian b (z.1 - a.1) 1 (torusProj z.2) a.2)
    (hB : ‖yKernel I.q I.p p.1 p.2 a.1 a.2‖ ≤ Λ * paraGaussian b (a.1 - p.1) 0 a.2 p.2)
    (hC : ‖covariantDerivativeKernelWord (yAct S) (I.B z.1)
        (yKernel I.q I.p p.1 p.2 z.1) [l] (torusProj z.2)‖ ≤
      Λ * paraGaussian b (z.1 - p.1) 1 (torusProj z.2) p.2) :
    ‖paraCutoffMeanCovarianceIntegrand I m i q j k l z u v a p‖ₑ ≤
      ofReal ((4 : ℝ) ^ (8 : ℕ) * Λ ^ 3 * ‖u‖ * ‖v‖) *
        last_outside_envelope (b / 16) (d i) (d j) (d q) (z.1, torusProj z.2) a p := by
  let : NormedAddCommGroup (Y →L[ℝ] Y) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let t : Z := (z.1, torusProj z.2)
  let c := b / 16
  let W (a p : Z) := paraBandCovarianceWeight I.ρ χ (d m)⁻¹ (d i) (d q) (d j) t.1 a.1 p.1
  let F := paraCutoffMeanCovarianceIntegrand I m i q j k l z u v
  let M := (4 : ℝ) ^ (8 : ℕ) * Λ ^ 3 * ‖u‖ * ‖v‖
  change ‖F a p‖ₑ ≤ ofReal M * last_outside_envelope c (d i) (d j) (d q) t a p
  have hpa' := hpa.2.trans ha
  have hF : F a p = W a p * inner ℝ (u ⊗ₜ[ℝ] v) (paraBareCovarianceRow I k l t a p) :=
    paraCutoffMeanCovarianceIntegrand_eq_weight_mul I hI hχ m i q j k l z hz a p hpa.1 hpa.2
      ha u v
  by_cases hW : W a p = 0
  · simp only [hF, hW, zero_mul, enorm_zero, zero_le]
  have hCut₁ := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hW).1).1
  have hCut₂ := (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hW).1).2
  have hi := hχ.2.2.1 hCut₁.1
  have hq := hχ.2.2.1 hCut₁.2
  have hj := hχ.2.2.1 hCut₂
  have hLag {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
      (hl : N ^ 2 * τ ∈ Icc (1 / 16 : ℝ) 16) : τ ∈ Icc 0 (16 / N ^ 2) :=
    ⟨hτ, (le_div_iff₀ (sq_pos_of_pos hN)).2 (by simpa only [mul_comm τ] using hl.2)⟩
  have hA := hA.trans (last_band_gaussian_le hb.le (by positivity)
    (sub_pos.mpr ha) hi hΛ t.2 a.2 (k := 1))
  have hB := hB.trans (last_band_gaussian_le hb.le (by positivity)
    (sub_pos.mpr hpa.2) hq hΛ a.2 p.2 (k := 0))
  have hC := hC.trans (last_band_gaussian_le hb.le (by positivity)
    (sub_pos.mpr hpa') hj hΛ t.2 p.2 (k := 1))
  have hWe : W a p ∈ Icc (0 : ℝ) 1 := by
    have hm {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
        x * y ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
    exact hm (hm (hm (dyadicCutoffN_mem_Icc hχ _ _) (dyadicCutoffN_mem_Icc hχ _ _))
      (dyadicCutoffN_mem_Icc hχ _ _)) (hm
        (rhoEps_mem_Icc_of_nonneg_lag hI.2.2.2.1 (sub_nonneg.mpr hpa.2.le))
        (rhoEps_mem_Icc_of_nonneg_lag hI.2.2.2.1 (sub_nonneg.mpr hpa'.le)))
  rw [hF, ← ofReal_norm, norm_mul, Real.norm_of_nonneg hWe.1]
  apply (ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hWe.2)).trans
  rw [paraBareCovarianceRow_eq_noiseRows I hI k l t a p hpa.1 hpa.2 ha hz.2]
  refine (ofReal_le_ofReal (last_cast_test_covariance_le _ _ _ u v)).trans ?_
  have hABC := mul_le_mul (mul_le_mul hA hB (norm_nonneg _) (by positivity)) hC
    (norm_nonneg _) (by positivity)
  refine (ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hABC (norm_nonneg u)) (norm_nonneg v))).trans_eq ?_
  have hi' : t.1 - a.1 ∈ Icc 0 (16 / (d i) ^ 2) :=
    hLag (by positivity) (sub_nonneg.mpr ha.le) hi
  have hq' : a.1 - p.1 ∈ Icc 0 (16 / (d q) ^ 2) :=
    hLag (by positivity) (sub_nonneg.mpr hpa.2.le) hq
  have hj' : t.1 - p.1 ∈ Icc 0 (16 / (d j) ^ 2) :=
    hLag (by positivity) (sub_nonneg.mpr hpa'.le) hj
  simp only [last_outside_envelope, cutoffQuadraticLagGaussian, indicator_of_mem hi',
    indicator_of_mem hq', indicator_of_mem hj']
  repeat rw [← ofReal_mul (by positivity)]
  congr 1
  dsimp only [M, c]
  ring

private theorem last_outside_two_integrals_norm_le {t M B : ℝ} {F : Z → Z → ℝ}
    {G : Z → Z → ℝ≥0∞} (hG : Measurable (Function.uncurry G))
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hBound : (∫⁻ a, ∫⁻ p, G a p) ≤ ofReal B)
    (hDom : ∀ a p : Z, p.1 ∈ Ioo 0 a.1 → a.1 ∈ Ioo 0 t → ‖F a p‖ₑ ≤ ofReal M * G a p) :
    ‖∫ a in Ioo 0 t ×ˢ (univ : Set Torus2), ∫ p in Prod.fst ⁻¹' Ioc 0 a.1, F a p‖ ≤ M * B := by
  let E := Ioo 0 t ×ˢ (univ : Set Torus2)
  let f (a : Z) := ∫ p in Prod.fst ⁻¹' Ioc 0 a.1, F a p
  have hEl : ∀ a ∈ E, ‖f a‖ₑ ≤ ofReal M * ∫⁻ p, G a p := by
    intro a ha
    have hGa : Measurable (G a) := hG.comp measurable_prodMk_left
    unfold f
    rw [← last_outside_restrict_Ioo_Ioc]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine (lintegral_mono_ae ((ae_restrict_mem (μ := volume)
      (s := Ioo 0 a.1 ×ˢ (univ : Set Torus2))
      (measurableSet_Ioo.prod MeasurableSet.univ)).mono
        fun p hp => hDom a p hp.1 ha.1)).trans ?_
    rw [lintegral_const_mul _ hGa]
    exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
  have hE : MeasurableSet E := measurableSet_Ioo.prod MeasurableSet.univ
  have h := (enorm_integral_le_lintegral_enorm (μ := volume.restrict E) f).trans
      (lintegral_mono_ae ((ae_restrict_mem (μ := volume) hE).mono hEl))
  have hG' : Measurable (fun a : Z => ∫⁻ p : Z, G a p) := hG.lintegral_prod_right'
  rw [lintegral_const_mul _ hG'] at h
  have h' := h.trans (mul_le_mul_right
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hBound) (ofReal M))
  rw [← ofReal_norm, ← ofReal_mul hM] at h'
  exact (ofReal_le_ofReal_iff (mul_nonneg hM hB)).mp h'

/-- Internal. The actual tested derivative-outside covariance is bounded by the
integrated three-leg Gaussian, including both mollified noise rows. -/
theorem eventually_cutoffLastOutsideEntry_integral_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {ϰ T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        ∀ (m i j q : ℕ) (k l : Fin 2) (z : ℝ × (Fin 2 → ℝ)), z.1 ∈ Ioc 0 I.T →
          ∀ u v : Y,
            ‖∫ a in Ioo 0 z.1 ×ˢ (univ : Set Torus2),
              paraCutoffMeanCovarianceEntry I m i q j k l z u v a‖ ≤
              C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * (d j / max (d i) (max (d j) (d q))) *
                ‖u‖ * ‖v‖ := by
  obtain ⟨b, hb, _, hRows⟩ := exists_paraNoiseRows_le_gaussian S
  filter_upwards [hRows] with C₀ hRows
  obtain ⟨D, hD, hRows⟩ := hRows
  let c := b / 16
  let B := (4 : ℝ) ^ (8 : ℕ) * D ^ 3
  let A := 4096 * (32 * Real.pi / c) ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨B * A, by dsimp only [B, A]; positivity, ?_⟩
  intro Ω _ I ϰ T₀ hT₀ hI hκ m i j q k l z hz u v
  let t : Z := (z.1, torusProj z.2)
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let G := last_outside_envelope c (d i) (d j) (d q) t
  let F := paraCutoffMeanCovarianceIntegrand I m i q j k l z u v
  let E := Ioo 0 t.1 ×ˢ (univ : Set Torus2)
  let M := (4 : ℝ) ^ (8 : ℕ) * (D * Λ) ^ 3 * ‖u‖ * ‖v‖
  have hT := hI.2.2.1.1
  have hT₁ := hT₀.trans (by norm_num : (1 / 128 : ℝ) ≤ 1)
  have hM : 0 ≤ M := by dsimp only [M, Λ]; positivity
  have hGM : Measurable (Function.uncurry G) := by
    exact ((measurable_const.mul ((measurable_cutoffQuadraticLagGaussian c (d i)).comp
      (measurable_const.prodMk measurable_fst))).mul
      (measurable_const.mul (measurable_cutoffQuadraticLagGaussian c (d q)))).mul
      (measurable_const.mul ((measurable_cutoffQuadraticLagGaussian c (d j)).comp
        (measurable_const.prodMk measurable_snd)))
  have hDom (a p : Z) (hpa : p.1 ∈ Ioo 0 a.1) (ha : a.1 ∈ Ioo 0 t.1) :
      ‖F a p‖ₑ ≤ ofReal M * G a p := by
    have hpa' := hpa.2.trans ha.2
    have hA := (hRows I hI hT₁ hκ ha.1 ha.2 hz.2 [k] (by simp) t.2 a.2).1
    have hB := (hRows I hI hT₁ hκ hpa.1 hpa.2 (ha.2.le.trans hz.2) [] (by decide) a.2 p.2).2
    have hC := (hRows I hI hT₁ hκ hpa.1 hpa' hz.2 [l] (by simp) t.2 p.2).2
    exact last_test_covariance_envelope I hχ hI hb (Λ := D * Λ) (by positivity)
      m i j q k l z hz u v a p hpa ha.2 hA hB hC
  have hE : MeasurableSet E := measurableSet_Ioo.prod MeasurableSet.univ
  by_cases hs : d j ≤ 16 * d i ∧ d j ≤ 16 * d q
  swap
  · have he : ∀ a ∈ E, paraCutoffMeanCovarianceEntry I m i q j k l z u v a = 0 :=
      fun a ha => cutoffLastOutsideEntry_eq_zero_off_support I hχ hI m i j q k l z hz u v a ha.1 hs
    have hz₀ : (∫ a in E, paraCutoffMeanCovarianceEntry I m i q j k l z u v a) = 0 :=
      (setIntegral_congr_fun hE he).trans (integral_zero _ _)
    change ‖∫ a in E, paraCutoffMeanCovarianceEntry I m i q j k l z u v a‖ ≤ _
    rw [hz₀, norm_zero]
    positivity
  have hBound : (∫⁻ a, ∫⁻ p, G a p) ≤ ofReal (A * (d j / max (d i) (max (d j) (d q)))) :=
    (cutoffLast_outsideGaussian_lintegral_le hc (by positivity) (by positivity)
      (by positivity) hs.1 hs.2 t).trans_eq (by congr 1; dsimp only [A]; ring)
  exact (last_outside_two_integrals_norm_le (t := t.1) hGM hM (by dsimp only [A]; positivity)
    hBound hDom).trans_eq (by dsimp only [M, Λ, B]; ring)

private theorem last_tensor_test_norm_le (w : Y₂) {C : ℝ}
    (hC : ∀ u v : Y, ‖inner ℝ (u ⊗ₜ[ℝ] v) w‖ ≤ C * ‖u‖ * ‖v‖) :
    ‖w‖ ≤ (Module.finrank ℝ Y : ℝ) ^ 2 * C := by
  let e := stdOrthonormalBasis ℝ Y
  let b := e.tensorProduct e
  rw [← b.sum_repr' w]
  refine (norm_sum_le _ _).trans ?_
  have hw (i : Fin (Module.finrank ℝ Y) × Fin (Module.finrank ℝ Y)) :
      ‖inner ℝ (b i) w • b i‖ ≤ C := by
    rw [norm_smul, b.norm_eq_one, mul_one, OrthonormalBasis.tensorProduct_apply']
    simpa only [e.norm_eq_one, mul_one] using hC (e i.1) (e i.2)
  exact (Finset.sum_le_sum fun i _ => hw i).trans_eq (by simp [sq, Finset.sum_const])

private theorem last_tensor_covariance_band_apply (I : Inputs S χ Ω) (ϰ : ℝ)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m i j p q : ℕ)
    (ω : Ω) (t : ℝ) (x : Torus2)
    (h : Integrable (fun η => covD (yAct S) (I.B t) k
      (dyadicDuhamel (yKernel I.p' I.p) χ (d i) ((I.D ϰ η m).ansatz.linear q) t) x ⊗ₜ[ℝ]
      covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x) I.P) :
    Integrable (fun η => cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x) I.P ∧
      (∫ η, cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x ∂I.P) =
        cutoffLastCoefficient Q (cutoffLastOutsideTensor I ϰ k l m i j q t x)
          ((I.D ϰ ω m).ansatz.linear p t x) := by
  let u := (I.D ϰ ω m).ansatz.linear p t x
  let A := (ContinuousLinearMap.apply ℝ Y₂ u).comp (cutoffLastCoefficient Q)
  have he (η : Ω) : cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x =
      A (covD (yAct S) (I.B t) k
        (dyadicDuhamel (yKernel I.p' I.p) χ (d i) ((I.D ϰ η m).ansatz.linear q) t) x ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ η m).ansatz.linear j t) x) :=
    (cutoffLastCoefficient_tmul Q u _ _).symm
  simp_rw [he]
  exact ⟨A.integrable_comp h, A.integral_comp_comm h⟩

/-- Internal. The differentiated exterior contraction is the remaining linear band
multiplied by a measurable coefficient with the three-row covariance bound. -/
theorem eventually_cutoffLastOutsideMultiplier (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → I.Admissible C₀ ϰ T₀ → 0 < kappaOf ϰ → kappaOf ϰ ≤ 1 / 2 →
        ∀ (k l : Fin 2) (m i j q : ℕ), lowDyadicScale I.T ≤ d i →
          ∃ G : Z → Y →L[ℝ] Y₂, StronglyMeasurable G ∧
            ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
              (¬ (d j ≤ 16 * d i ∧ d j ≤ 16 * d q) → G (t, x) = 0) ∧
              ‖G (t, x)‖ ≤ C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
                (d j / max (d i) (max (d j) (d q))) ∧
              ∀ (ω : Ω) (p : ℕ),
                Integrable (fun η => cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x) I.P ∧
                (∫ η, cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x ∂I.P) =
                  G (t, x) ((I.D ϰ ω m).ansatz.linear p t x) := by
  let : NormedAddCommGroup (Y →L[ℝ] Y₂) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let : NormedSpace ℝ (Y →L[ℝ] Y₂) :=
    ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)
  let A := cutoffLastCoefficient Q
  filter_upwards [eventually_cutoffLastOutsideTensor_covariance S hχ,
    eventually_cutoffLastOutsideEntry_integral_le S hχ] with C₀ hCov hBd
  obtain ⟨B, hB, hBd⟩ := hBd
  let C := (‖A‖ + 1) * ((Module.finrank ℝ Y : ℝ) ^ 2 + 1) * B
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hCov] with ϰ hCov
  intro Ω _ I T₀ hT₀ hI hκ hκ₁ k l m i j q hi
  obtain ⟨E, hE, hCov⟩ := hCov I hT₀ hκ (hκ₁.trans_lt (by norm_num)) hI k l m i j q hi
  refine ⟨fun z => A (E z), A.continuous.comp_stronglyMeasurable hE, fun t ht x => ?_⟩
  obtain ⟨ξ, hξ⟩ := torusProj_surjective x
  obtain ⟨hInt, hEq, hTest⟩ := hCov t ht x
  let B' := B * (I.T ^ (-deltaLossOf ϰ)) ^ 3 * (d j / max (d i) (max (d j) (d q)))
  have hT := hI.2.2.1.1
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  refine ⟨?_, ?_, fun ω p => ?_⟩
  · intro hs
    have h0 (u v : Y) : ‖inner ℝ (u ⊗ₜ[ℝ] v) (E (t, x))‖ ≤ 0 * ‖u‖ * ‖v‖ := by
      rw [hTest ξ hξ u v]
      have he : ∀ a ∈ Ioo 0 t ×ˢ (univ : Set Torus2),
          paraCutoffMeanCovarianceEntry I m i q j k l (t, ξ) u v a = 0 := fun a ha =>
        cutoffLastOutsideEntry_eq_zero_off_support I hχ hI m i j q k l (t, ξ) ht u v a ha.1 hs
      rw [setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) he, integral_zero]
      simp
    have hE₀ : E (t, x) = 0 := norm_eq_zero.mp
      (le_antisymm ((last_tensor_test_norm_le _ h0).trans_eq (mul_zero _)) (norm_nonneg _))
    change A (E (t, x)) = 0
    rw [hE₀, map_zero]
  · have hE' := last_tensor_test_norm_le (E (t, x)) (C := B') (fun u v => by
        rw [hTest ξ hξ u v]
        exact hBd I hT₀ hI ⟨hκ.le, hκ₁⟩ m i j q k l (t, ξ) ht u v)
    calc
      _ ≤ ‖A‖ * ((Module.finrank ℝ Y : ℝ) ^ 2 * B') :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hE' (norm_nonneg A))
      _ ≤ (‖A‖ + 1) * (((Module.finrank ℝ Y : ℝ) ^ 2 + 1) * B') :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB')
          (by positivity) (by positivity)
      _ = _ := by dsimp only [C, B']; ring
  · dsimp only
    rw [hEq]
    exact last_tensor_covariance_band_apply I ϰ Q k l m i j p q ω t x hInt

private theorem last_outside_bandwidth_gain {K L M N α g : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hM : 1 ≤ M) (hα : 0 ≤ α) (hg : 0 ≤ g) (hg₁ : g ≤ 1)
    (hgα : g * α ≤ 1) (hLK : L ≤ 16 * K) (hLN : L ≤ 16 * N) (hHigh : (min K N) ^ g ≤ M) :
    (32 * (M ^ (2 : ℕ))⁻¹) ^ α * (L / max K (max L N)) ≤
      (32 : ℝ) ^ α * (16 : ℝ) ^ (g * α) * (max K (max L (max M N))) ^ (-(g * α)) := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have he : 2 * α / 2 = α := by ring
  have h := cutoffLast_largeInner_outside_gain hK hL hM (a := 2 * α) (by positivity)
    hg hg₁ (by rwa [he]) hLK hLN hHigh
  dsimp only at h
  rw [he, show max M (max K (max L N)) = max K (max L (max M N)) by ac_rfl] at h
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_neg (by positivity), ← Real.rpow_mul hM₀.le]
  convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (32 : ℝ) ^ α) using 1
  · push_cast
    rw [← mul_assoc, show -(2 : ℝ) * α = -(2 * α) by ring]
  · ring

/-- Internal. At `q = 8 / κ`, Job 5 transfers the actual differentiated exterior
covariance to a first-chaos temporal moment with gain in the highest band. -/
theorem eventually_cutoffLastOutsideBand_timeNorm_le (S : YMHSetting n 𝔤 V)
    {χ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ), ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (I : Inputs S χ Ω) {T₀ : ℝ},
        T₀ ≤ 1 / 128 → 0 < kappaOf ϰ → kappaOf ϰ ≤ 1 / 2 →
        0 < thetaOf ϰ → thetaOf ϰ ≤ 1 / 2 → 1 ≤ rOf ϰ → I.Admissible C₀ ϰ T₀ →
        ∀ (k l : Fin 2) (m : ℕ) (v : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
          {α g r : ℝ},
            0 ≤ α → α ≤ (1 - 1 / (8 / kappaOf ϰ)) / 2 → 0 ≤ g → g ≤ 1 → g * α ≤ 1 →
            2 ≤ r → rOf ϰ ≤ r → r⁻¹ < thetaOf ϰ - 1 / (8 / kappaOf ϰ) - α →
            let i := v.1.1.1
            let j := v.1.1.2
            let p := v.2.1
            let q := v.2.2
            let H := max (d i) (max (d j) (max (d p) (d q)))
            d j ≤ 16 * d i → d j ≤ 16 * d q → (min (d i) (d q)) ^ g ≤ d p →
            let N (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
              ∫ η, cutoffLastOutsideBand I ϰ Q k l m i j p q ω η t x ∂I.P)
            let V := (volume (univ : Set Torus2)) ^ (rOf ϰ)⁻¹
            let B := C * Real.sqrt (r + 2) * (32 : ℝ) ^ α * (16 : ℝ) ^ (g * α) *
              (I.T ^ (-deltaLossOf ϰ)) ^ 4 * H ^ (-(g * α))
            AEMeasurable N I.P ∧ eLpNorm N (ofReal r) I.P ≤ 12 * (V * ofReal B) *
              (1 - ((2 : ℝ≥0∞)⁻¹) ^ (thetaOf ϰ - 1 / (8 / kappaOf ϰ) - α - r⁻¹))⁻¹ := by
  obtain ⟨A, hA, hM⟩ := exists_cutoffLinearMultiplier_band_timeNorm S Y₂
  filter_upwards [eventually_cutoffLastOutsideMultiplier S hχ Q,
    eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hG hC₀
  obtain ⟨D, hD, hG⟩ := hG
  refine ⟨A * D, mul_pos hA hD, ?_⟩
  filter_upwards [hG] with ϰ hG
  intro Ω _ I T₀ hT₀ hκ hκ₂ hθ hθ₁ hr' hI k l m v α g r hα hα₁ hg hg₁ hgα hr hrr hgap
    i j p q H hLK hLN hHigh N V B
  let : NormedAddCommGroup (Y →L[ℝ] Y₂) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
  let s := 8 / kappaOf ϰ
  let Λ := I.T ^ (-deltaLossOf ϰ)
  let F := D * Λ ^ 3 * (d j / max (d i) (max (d j) (d q)))
  let W := 32 * ((d p) ^ 2)⁻¹
  let K := A * Real.sqrt (r + 2) * Λ
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.trans (by norm_num : (1 / 128 : ℝ) ≤ 1))
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans_lt (by norm_num)
  have hs : 1 < s := (lt_div_iff₀ hκ).2 (by linarith)
  have hF : 0 ≤ F := by dsimp only [F, Λ]; positivity
  obtain ⟨G, hGm, hG⟩ := hG I hT₀ hI hκ hκ₂ k l m i j q v.1.2.1
  let G' (t : ℝ) (x : Torus2) := G (t, x)
  have hMixed := para_mixed_le_scaled hT (zero_lt_one.trans hs) hF G' hGm.aestronglyMeasurable
    (fun t ht x => (mul_le_of_le_one_left (norm_nonneg (G (t, x)))
      (Real.rpow_le_one hT.le hT₁ (by positivity : 0 ≤ 1 / s))).trans (hG t ht x).2.1)
  have hγ : 0 < 1 - thetaOf ϰ := by linarith
  have hγ₁ : 1 - thetaOf ϰ < 1 := by linarith
  have hgap' : r⁻¹ < (1 - 1 / s - α) - (1 - thetaOf ϰ) := by dsimp only [s] at *; linarith
  have hEst := hM hχ I hC₀ hT₀ hκ hκ₁ hI hs G' hGm.aestronglyMeasurable
    (hMixed.trans_lt ofReal_lt_top) hγ hγ₁ hα hα₁ hr hgap'
    (one_le_ofReal.2 hr') (ofReal_le_ofReal hrr) m p
  dsimp only at hEst
  rw [show 1 - thetaOf ϰ - 1 = -thetaOf ϰ by ring,
    show 1 - 1 / s - α - (1 - thetaOf ϰ) = thetaOf ϰ - 1 / s - α by ring,
    toReal_ofReal (zero_le_one.trans hr'), one_div] at hEst
  have hN : (fun ω => timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
      G (t, x) ((I.D ϰ ω m).ansatz.linear p t x))) = N := by
    funext ω
    exact timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ) fun t ht =>
      funext fun x => ((hG t ht x).2.2 ω p).2.symm
  refine ⟨hN ▸ hEst.1, ?_⟩
  have hW := last_outside_bandwidth_gain (K := d i) (L := d j) (M := d p) (N := d q)
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    hα hg hg₁ hgα hLK hLN hHigh
  have hKF : 0 ≤ K * W ^ α := by dsimp only [K, W, Λ]; positivity
  have he : ofReal (K * W ^ α) * ofReal F ≤ ofReal B := by
    rw [← ofReal_mul hKF]
    apply ofReal_le_ofReal
    calc
      _ = (A * D * Real.sqrt (r + 2) * Λ ^ 4) * (W ^ α * (d j / max (d i) (max (d j) (d q)))) := by
        dsimp only [K, F]
        ring
      _ ≤ (A * D * Real.sqrt (r + 2) * Λ ^ 4) * ((32 : ℝ) ^ α * (16 : ℝ) ^ (g * α) *
          H ^ (-(g * α))) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by dsimp only [B]; ring
  refine (hN ▸ hEst.2).trans ?_
  apply mul_le_mul_left
  apply mul_le_mul_right
  rw [mul_comm V]
  exact mul_le_mul_left ((mul_le_mul_right hMixed _).trans he) _

private theorem last_high_time_budget {T ϰ : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hϰ : 0 ≤ ϰ) (hϰ₁ : ϰ ≤ 1 / 2) :
    (T ^ (-deltaLossOf ϰ)) ^ 4 ≤ T ^ (-(3 * lambda1Of ϰ / 2)) := by
  have hsmall : ϰ ^ (254 : ℕ) ≤ (1 / 4 : ℝ) :=
    (pow_le_pow_of_le_one hϰ (by linarith) (by decide : 2 ≤ 254)).trans (by nlinarith)
  have h := mul_le_mul_of_nonneg_left hsmall (sq_nonneg ϰ)
  have hδ : 4 * deltaLossOf ϰ ≤ 3 * lambda1Of ϰ / 2 := by
    unfold deltaLossOf lambda1Of
    rw [show (256 : ℕ) = 2 + 254 by decide, pow_add]
    nlinarith [sq_nonneg ϰ]
  rw [← Real.rpow_mul_natCast hT.le]
  exact Real.rpow_le_rpow_of_exponent_ge hT hT₁ (by norm_num; linarith)

private theorem last_high_small_parameters {ϰ : ℝ} (hϰ : 0 < ϰ) (hϰ₁ : ϰ < 1 / 2) :
    let θ := thetaOf ϰ
    let κ := kappaOf ϰ
    0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < κ ∧ κ ≤ θ / 8 ∧ 0 < reg1Of ϰ ∧ reg1Of ϰ ≤ 1 ∧ 1 ≤ rOf ϰ := by
  intro θ κ
  have hϰ' : ϰ ≤ 1 := by linarith
  have hθ : 0 < θ := pow_pos hϰ _
  have hθ₁ : θ ≤ 1 / 2 := ((pow_le_pow_of_le_one hϰ.le hϰ' (by decide : 1 ≤ 16)).trans_eq
    (pow_one _)).trans hϰ₁.le
  have hκ : 0 < κ := pow_pos hϰ _
  have he : κ = θ ^ 4 := by dsimp only [κ, θ]; rw [kappaOf, thetaOf, ← pow_mul]
  have h3 : θ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hθ.le hθ₁ _
  have hk : κ ≤ θ / 8 := by
    rw [he, show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h3 hθ.le]
  have hg : reg1Of ϰ ≤ 1 := pow_le_one₀ hϰ.le hϰ'
  exact ⟨hθ, hθ₁, hκ, hk, pow_pos hϰ _, hg, one_le_rOf hϰ hϰ'⟩

private theorem last_high_band_split (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (m : ℕ) (v : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
    (ω : Ω) (t : ℝ) (x : Torus2)
    (hF : Integrable (fun η => cutoffDerivativeTripleBand I ϰ Q k l m
      v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η η t x) I.P)
    (hG : Integrable (fun η => cutoffLastOutsideBand I ϰ Q k l m
      v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η t x) I.P) :
    cutoffLastContractedBand I ϰ Q k l m v ω t x =
      (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2
        ω η η t x ∂I.P) -
      ∫ η, cutoffLastOutsideBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η t x ∂I.P := by
  rw [← integral_sub hF hG]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by
    simp only [cutoffLastCommutatorBand, cutoffDerivativeTripleBand,
      cutoffLastOutsideBand, TensorProduct.sub_tmul]

private theorem last_high_timeNorm_sub (I : Inputs S χ Ω) (ϰ : ℝ) (hr : 1 ≤ rOf ϰ)
    (F G : ℝ → Torus2 → Y₂) :
    timeNorm I ϰ (-thetaOf ϰ) (F - G) ≤
      timeNorm I ϰ (-thetaOf ϰ) F + timeNorm I ϰ (-thetaOf ϰ) G := by
  have h := timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ)) (-1 : ℝ) G
  have he : timeNorm I ϰ (-thetaOf ϰ) (-G) = timeNorm I ϰ (-thetaOf ϰ) G := by
    simpa [timeNorm] using h
  rw [sub_eq_add_neg]
  calc
    _ ≤ timeNorm I ϰ (-thetaOf ϰ) F + timeNorm I ϰ (-thetaOf ϰ) (-G) :=
      timeRegLrENorm_add_le I.T _ (one_le_ofReal.2 hr) F (-G)
    _ = _ := by rw [he]

private theorem last_high_gap_factor {a b : ℝ} (h : a ≤ b) :
    (1 - ((2 : ℝ≥0∞)⁻¹) ^ b)⁻¹ ≤ (1 - ((2 : ℝ≥0∞)⁻¹) ^ a)⁻¹ :=
  ENNReal.inv_le_inv.2 (tsub_le_tsub_left (ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) h) _)

private theorem last_high_moment_factor {A D : ℝ≥0∞} {B R p H u a b : ℝ}
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hp : 2 ≤ p) (hH : 1 ≤ H)
    (hu : 0 ≤ u) (hab : b ≤ a) :
    12 * (A * ofReal (B * Real.sqrt (R * p + 2) * u * H ^ (-a))) * D ≤
      (12 * (A * ofReal (B * Real.sqrt (R + 1))) * D) *
        ofReal (Real.sqrt p * u * H ^ (-b)) := by
  have hp₀ : 0 ≤ p := by linarith
  have hP : Real.sqrt (R * p + 2) ≤ Real.sqrt (R + 1) * Real.sqrt p := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ R + 1)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hU : 0 ≤ Real.sqrt p * u * H ^ (-b) := by positivity
  have he : ofReal (B * Real.sqrt (R * p + 2) * u * H ^ (-a)) ≤
      ofReal (B * Real.sqrt (R + 1)) * ofReal (Real.sqrt p * u * H ^ (-b)) := by
    rw [← ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    calc
      _ ≤ (B * (Real.sqrt (R + 1) * Real.sqrt p) * u) * H ^ (-b) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hB) hu)
          (Real.rpow_le_rpow_of_exponent_le hH (neg_le_neg hab)) (by positivity) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right he A) 12) D).trans_eq (by ac_rfl)

private theorem last_high_dyadic_weight (j : ℕ) (b : ℝ) :
    ofReal ((d j) ^ (-b)) = (ofReal (((2 : ℝ)⁻¹) ^ (b / 4)) ^ (4 : ℕ)) ^ j := by
  have he : (((2 : ℝ)⁻¹) ^ (b / 4)) ^ (4 : ℕ) = (2 : ℝ) ^ (-b) := by
    rw [← Real.rpow_mul_natCast (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  rw [← ofReal_pow (by positivity), ← ofReal_pow (by positivity), he,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_mul_natCast (by norm_num)]
  congr 2
  ring

private theorem last_high_raise_moment (I : Inputs S χ Ω)
    [IsProbabilityMeasure I.P] {F G N : Ω → ℝ≥0∞} (hN : AEMeasurable N I.P)
    (hAdd : ∀ᵐ ω ∂I.P, N ω ≤ F ω + G ω) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) :
    eLpNorm N (ofReal p) I.P ≤ eLpNorm F (ofReal r) I.P + eLpNorm G (ofReal r) I.P := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ofReal_le_ofReal hpr)).trans ?_
  refine (eLpNorm_mono_enorm_ae (g := F + G) hN.aestronglyMeasurable ?_).trans ?_
  · simpa only [enorm_eq_self, Pi.add_apply] using hAdd
  · exact eLpNorm_add_le (one_le_ofReal.2 (by linarith))

private theorem last_high_norm_meas (I : Inputs S χ Ω) {ϰ : ℝ}
    [IsProbabilityMeasure I.P]
    (hT : 0 < I.T) (hT₁ : I.T ≤ 1) (hθ : 0 < thetaOf ϰ) (hθ₁ : thetaOf ϰ ≤ 1 / 2)
    (hr : 1 ≤ rOf ϰ) {f : Ω → ℝ → Torus2 → Y₂} {F : Z × Ω → Y₂}
    (hF : StronglyMeasurable F)
    (he : ∀ᵐ ω ∂I.P, ∀ z : Z, z.1 ∈ Ioc 0 I.T → F (z, ω) = f ω z.1 z.2) :
    AEMeasurable (fun ω => timeNorm I ϰ (-thetaOf ϰ) (f ω)) I.P := by
  let : MeasurableSpace Y₂ := borel Y₂
  let : BorelSpace Y₂ := ⟨rfl⟩
  let : SecondCountableTopology Y₂ :=
    (Module.finBasis ℝ Y₂).equivFunL.toHomeomorph.secondCountableTopology
  exact (cutoffLast_timeNorm_aemeasurable_of_joint hT hT₁ (by linarith) (neg_neg_of_pos hθ)
    (one_le_ofReal.2 hr) ofReal_ne_top hF).congr (he.mono fun ω hω =>
      timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ) fun t ht =>
        funext fun x => hω (t, x) ht)

private theorem last_high_band_moments_at_input (I : Inputs S χ Ω) {ϰ : ℝ}
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k l : Fin 2) (m : ℕ)
    (v : ParacontrolledResonantPairs I.T (thetaOf ϰ) × ℕ × ℕ)
    [IsProbabilityMeasure I.P] (hθ : 0 < thetaOf ϰ) (hr : 1 ≤ rOf ϰ)
    (Z₁ Z₂ N : Ω → ℝ≥0∞) (hN : AEMeasurable N I.P)
    (hNdef : N = fun ω => timeNorm I ϰ (-thetaOf ϰ) (cutoffLastContractedBand I ϰ Q k l m v ω))
    (hZ₁ : Z₁ = fun ω => timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
      ∫ η, cutoffDerivativeTripleBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η η t x ∂I.P))
    (hZ₂ : Z₂ = fun ω => timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
      ∫ η, cutoffLastOutsideBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η t x ∂I.P))
    (hSplit : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
      cutoffLastContractedBand I ϰ Q k l m v ω t x =
        (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η η t x ∂I.P) -
        ∫ η, cutoffLastOutsideBand I ϰ Q k l m v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η t x ∂I.P)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) :
    eLpNorm N (ofReal p) I.P ≤ eLpNorm Z₁ (ofReal r) I.P + eLpNorm Z₂ (ofReal r) I.P := by
  refine last_high_raise_moment I hN ?_ hp hpr
  rw [hNdef, hZ₁, hZ₂]
  filter_upwards [hSplit] with ω hω
  let U (t : ℝ) (x : Torus2) := ∫ η, cutoffDerivativeTripleBand I ϰ Q k l m
    v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η η t x ∂I.P
  let V (t : ℝ) (x : Torus2) := ∫ η, cutoffLastOutsideBand I ϰ Q k l m
    v.1.1.1 v.1.1.2 v.2.1 v.2.2 ω η t x ∂I.P
  have he : timeNorm I ϰ (-thetaOf ϰ) (cutoffLastContractedBand I ϰ Q k l m v ω) =
      timeNorm I ϰ (-thetaOf ϰ) (U - V) :=
    timeRegLrENorm_congr_of_neg _ (neg_neg_of_pos hθ) fun t ht => funext (hω t ht)
  calc
    _ = timeNorm I ϰ (-thetaOf ϰ) (U - V) := he
    _ ≤ timeNorm I ϰ (-thetaOf ϰ) U + timeNorm I ϰ (-thetaOf ϰ) V :=
      last_high_timeNorm_sub I ϰ hr U V

/-- Internal. The high-inner sum has a first-chaos cutoff supremum and
an almost-sure two-cutoff limit at the cubic time scale. -/
theorem cutoffLastHighSum_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
    UniformBound.{uΩ} S χ (fun I ϰ C => ∀ k l : Fin 2,
      Control I.P (cutoffLastHighSum I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  classical
  have hMeas := cutoffLastHighSum_renorm23_timeNorm_aemeasurable S hχ Q
  unfold UniformBound at hMeas ⊢
  filter_upwards [hMeas, eventually_cutoffLastOutsideMultiplier S hχ Q,
    eventually_cutoffLastInside_expand S hχ Q, eventually_cutoffLastInsideBand_eq_zero_off_support
      S hχ Q, eventually_cutoffLastInsideBand_timeNorm_le S hχ Q,
    eventually_cutoffLastOutsideBand_timeNorm_le S hχ Q,
    eventually_exists_joint_cutoffLastContractedBand S hχ Q]
    with C₀ hMeas hMult hExp hZero hInside hOutside hJoint
  obtain ⟨_, _, hMult⟩ := hMult
  obtain ⟨A₁, hA₁, hInside⟩ := hInside
  obtain ⟨A₂, hA₂, hOutside⟩ := hOutside
  have hsmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ϰ h₀ h₁
    exact ⟨h₀, h₁⟩
  filter_upwards [hMeas, hMult, hInside, hOutside, hJoint, hsmall]
    with ϰ hMeas hMult hInside hOutside hJoint hϰ
  obtain ⟨T₀, hT₀, _, _, hMeas⟩ := hMeas
  obtain ⟨hθ, hθ₁, hκ, hκ', hg, hg₁, hr⟩ := last_high_small_parameters hϰ.1 hϰ.2
  have hκ₂ : kappaOf ϰ ≤ 1 / 2 := by linarith
  have hκ₁ : kappaOf ϰ < 1 := hκ₂.trans_lt (by norm_num)
  let θ := thetaOf ϰ
  let α := θ / 4
  let g := reg1Of ϰ
  let b := g * α
  let R := rOf ϰ + 8 / θ
  let ζ := ofReal (((2 : ℝ)⁻¹) ^ (b / 4))
  let J := (1 - ((2 : ℝ≥0∞)⁻¹) ^ (θ / 2))⁻¹
  let V := (volume (univ : Set Torus2)) ^ (rOf ϰ)⁻¹
  let L₁ := 12 * (V * (Module.finrank ℝ Y₂ : ℝ≥0∞) *
    ofReal (A₁ * (64 : ℝ) ^ α * Real.sqrt (R + 1))) * J
  let L₂ := 12 * (V * ofReal (A₂ * (32 : ℝ) ^ α * (16 : ℝ) ^ b * Real.sqrt (R + 1))) * J
  let E := (L₁ + L₂).toReal + 1
  let D := ((1 - ζ)⁻¹ ^ (4 : ℕ)).toReal
  have hζ : ζ < 1 := (ofReal_lt_one.2 (Real.rpow_lt_one (by norm_num) (by norm_num)
    (by dsimp only [b, α, g, θ]; positivity)))
  have hJ : J ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt
    (ENNReal.rpow_lt_one (by norm_num) (by dsimp only [θ]; positivity))).ne'
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hL₁ : L₁ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hV (ENNReal.natCast_ne_top _)) ofReal_ne_top)) hJ
  have hL₂ : L₂ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.mul_ne_top hV ofReal_ne_top)) hJ
  have hE : L₁ + L₂ ≤ ofReal E := by
    dsimp only [E]
    rw [ofReal_add ENNReal.toReal_nonneg zero_le_one, ofReal_toReal (add_ne_top.2 ⟨hL₁, hL₂⟩),
      ofReal_one]
    exact le_self_add
  refine ⟨T₀, hT₀, 5 * D * E + 1, by positivity, ?_⟩
  intro Ω _ I hI k l
  let : IsProbabilityMeasure I.P := hI.1
  have hT := hI.2.2.1.1
  have hT₁ := hI.2.2.1.2.trans (hT₀.2.trans (by norm_num : (1 : ℝ) / 128 ≤ 1))
  let C := rawScale I.T ϰ E 3
  have hC : 0 ≤ C := by dsimp only [C, rawScale]; positivity
  have hMeas := fun m => (hMeas I hI k l m).1
  have hControl := cutoffLastHighSum_control_of_geometric_band_moments I ϰ Q k l hχ hI.2.2.2.1
    hθ₁ hr hζ hC hMeas
  have hK : Control I.P (cutoffLastHighSum I ϰ Q k l) (timeNorm I ϰ (-thetaOf ϰ)) 1
      (5 * D * C) := hControl (by
    intro m v hv
    let i := v.1.1.1
    let j := v.1.1.2
    let u := v.2.1
    let w := v.2.2
    let H := max (d i) (max (d j) (max (d u) (d w)))
    let Z₁ (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
      ∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i j u w ω η η t x ∂I.P)
    let Z₂ (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (fun t x =>
      ∫ η, cutoffLastOutsideBand I ϰ Q k l m i j u w ω η t x ∂I.P)
    let N (ω : Ω) := timeNorm I ϰ (-thetaOf ϰ) (cutoffLastContractedBand I ϰ Q k l m v ω)
    change AEMeasurable N I.P ∧ ∀ p : ℝ, 2 ≤ p → _
    obtain ⟨G, hG, he⟩ := hJoint I hT₀.2 hκ hκ₁ hI k l m v
    have hN : AEMeasurable N I.P := last_high_norm_meas I hT hT₁ hθ hθ₁ hr hG he
    obtain ⟨M, _, hM⟩ := hMult I hT₀.2 hI hκ hκ₂ k l m i j w v.1.2.1
    have hSplit : ∀ᵐ ω ∂I.P, ∀ t ∈ Ioc 0 I.T, ∀ x : Torus2,
        cutoffLastContractedBand I ϰ Q k l m v ω t x =
          (∫ η, cutoffDerivativeTripleBand I ϰ Q k l m i j u w ω η η t x ∂I.P) -
          ∫ η, cutoffLastOutsideBand I ϰ Q k l m i j u w ω η t x ∂I.P :=
      (hExp I hT₀.2 hκ hκ₁ hθ₁ hI k l m).mono fun ω hω t ht x =>
        last_high_band_split I ϰ Q k l m v ω t x ((hω t ht x).2.1 v).1
          ((hM t ht x).2.2 ω u).1
    refine ⟨hN, fun p hp => ?_⟩
    by_cases hs : d j ≤ 16 * d i ∧ d j ≤ 16 * d w
    swap
    · have hOff : N =ᵐ[I.P] (0 : Ω → ℝ≥0∞) := by
        filter_upwards [hSplit, hZero I hT₀.2 hκ hκ₁ hθ₁ hI k l m] with ω hω hEq
        have hZero (t : ℝ) (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
            cutoffLastContractedBand I ϰ Q k l m v ω t x = 0 := by
          rw [hω t ht x, hEq t ht x v hs, ((hM t ht x).2.2 ω u).2, (hM t ht x).1 hs]
          simp
        have hCongr := timeRegLrENorm_congr_of_neg (ofReal (rOf ϰ)) (neg_neg_of_pos hθ)
          (f := cutoffLastContractedBand I ϰ Q k l m v ω) (g := 0)
          (fun t ht => funext (hZero t ht))
        change N ω = 0
        rw [show N ω = timeNorm (F := Y₂) I ϰ (-thetaOf ϰ) 0 from hCongr]
        simpa only [timeNorm, zero_smul, enorm_zero, zero_mul] using
          timeRegLrENorm_smul I.T (-thetaOf ϰ) (ofReal (rOf ϰ)) (0 : ℝ) (0 : ℝ → Torus2 → Y₂)
      rw [eLpNorm_congr_ae hOff, eLpNorm_zero]
      exact bot_le
    let r := R * p
    have hR : 1 ≤ R := hr.trans (le_add_of_nonneg_right (by dsimp only [θ]; positivity))
    have hp' : p ≤ r := le_mul_of_one_le_left (by linarith) hR
    have hrr : rOf ϰ ≤ r := le_trans (le_add_of_nonneg_right (by dsimp only [θ]; positivity))
      (le_mul_of_one_le_right (zero_le_one.trans hR) (by linarith))
    have hr₂ : 2 ≤ r := hp.trans hp'
    have hα : 0 ≤ α := by dsimp only [α, θ]; positivity
    have hα₁ : α ≤ 1 / 2 := by dsimp only [α, θ]; linarith
    have hb : 0 ≤ b := mul_nonneg hg.le hα
    have h_inv : r⁻¹ ≤ θ / 8 := by
      apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < r)).2
      have h₁ : 8 / θ ≤ r := (le_add_of_nonneg_left (zero_le_one.trans hr)).trans
        (le_mul_of_one_le_right (zero_le_one.trans hR) (by linarith))
      have hh := mul_le_mul_of_nonneg_left h₁ (by dsimp only [θ]; positivity : 0 ≤ θ / 8)
      have he : θ / 8 * (8 / θ) = 1 := by
        rw [show θ / 8 * (8 / θ) = θ / θ by ring, div_self hθ.ne']
      rwa [he] at hh
    have hq : 1 / (8 / kappaOf ϰ) = kappaOf ϰ / 8 := by field_simp
    have hgap₁ : θ / 2 ≤ θ - α - r⁻¹ := by dsimp only [α]; linarith [h_inv]
    have hgap₂ : θ / 2 ≤ θ - 1 / (8 / kappaOf ϰ) - α - r⁻¹ := by
      rw [hq]
      dsimp only [α, θ] at *
      linarith
    have hα₂ : α ≤ (1 - 1 / (8 / kappaOf ϰ)) / 2 := by rw [hq]; dsimp only [α, θ]; linarith
    have hga : g * α ≤ 1 := (mul_le_of_le_one_left hα hg₁).trans (hα₁.trans (by norm_num))
    have hHigh : (min (d i) (d w)) ^ g ≤ d u := le_of_lt (lt_of_not_ge (Finset.mem_filter.1 hv).2)
    obtain ⟨_, h₁⟩ := hInside I hT₀.2 hκ hκ₁ hθ hθ₁ hr hI k l m v hα hα₁ hg.le hg₁
      hr₂ hrr (by dsimp only [θ] at hgap₁; linarith) hs.1 hs.2 hHigh
    obtain ⟨_, h₂⟩ := hOutside I hT₀.2 hκ hκ₂ hθ hθ₁ hr hI k l m v hα hα₂ hg.le hg₁ hga
      hr₂ hrr (by dsimp only [θ] at hgap₂; linarith) hs.1 hs.2 hHigh
    have hH : 1 ≤ H := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
    let X := (I.T ^ (-deltaLossOf ϰ)) ^ (4 : ℕ)
    let Jw := ofReal (Real.sqrt p * X * H ^ (-b))
    have hX : 0 ≤ X := by dsimp only [X]; positivity
    have h₁' : eLpNorm Z₁ (ofReal r) I.P ≤ L₁ * Jw := by
      refine h₁.trans ((mul_le_mul_right (last_high_gap_factor hgap₁) _).trans ?_)
      have h := last_high_moment_factor (A := V * (Module.finrank ℝ Y₂ : ℝ≥0∞)) (D := J)
        (B := A₁ * (64 : ℝ) ^ α) (a := g * (2 * α)) (b := b)
        (by positivity) hR hp hH hX (by dsimp only [b]; nlinarith [mul_nonneg hg.le hα])
      let f := H ^ (-(g * (2 * α)))
      change 12 * ((V * (Module.finrank ℝ Y₂ : ℝ≥0∞)) *
        ofReal (A₁ * Real.sqrt (r + 2) * (64 : ℝ) ^ α * X * f)) * J ≤ _
      rw [show A₁ * Real.sqrt (r + 2) * (64 : ℝ) ^ α * X * f =
        (A₁ * (64 : ℝ) ^ α) * Real.sqrt (r + 2) * X * f by ring]
      exact h
    have h₂' : eLpNorm Z₂ (ofReal r) I.P ≤ L₂ * Jw := by
      refine h₂.trans ((mul_le_mul_right (last_high_gap_factor hgap₂) _).trans ?_)
      have h := last_high_moment_factor (A := V) (D := J)
        (B := A₂ * (32 : ℝ) ^ α * (16 : ℝ) ^ b) (a := b) (b := b)
        (by positivity) hR hp hH hX le_rfl
      let f := H ^ (-b)
      change 12 * (V * ofReal (A₂ * Real.sqrt (r + 2) * (32 : ℝ) ^ α *
        (16 : ℝ) ^ b * X * f)) * J ≤ _
      rw [show A₂ * Real.sqrt (r + 2) * (32 : ℝ) ^ α * (16 : ℝ) ^ b * X * f =
        (A₂ * (32 : ℝ) ^ α * (16 : ℝ) ^ b) * Real.sqrt (r + 2) * X * f by ring]
      exact h
    have hBound := last_high_band_moments_at_input I Q k l m v hθ hr Z₁ Z₂ N hN rfl rfl rfl
      hSplit hp hp'
    refine hBound.trans ((add_le_add h₁' h₂').trans ?_)
    rw [← add_mul]
    refine (mul_le_mul_left hE Jw).trans ?_
    have hY : ofReal E * Jw ≤ ofReal (C * p ^ (1 / 2 : ℝ)) * ofReal (H ^ (-b)) := by
      dsimp only [Jw]
      rw [← ofReal_mul (by positivity : 0 ≤ E), ← ofReal_mul (by positivity)]
      apply ofReal_le_ofReal
      have hx := last_high_time_budget hT hT₁ hϰ.1.le hϰ.2.le
      calc
        _ = (E * Real.sqrt p) * X * H ^ (-b) := by ring
        _ ≤ (E * Real.sqrt p) * I.T ^ (-(3 * lambda1Of ϰ / 2)) * H ^ (-b) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity))
            (by positivity)
        _ = _ := by simp only [C, rawScale, Nat.cast_ofNat, Real.sqrt_eq_rpow]; ring
    refine hY.trans_eq ?_
    have he : H = d (max i (max j (max u w))) := by
      simp only [H, ← Monotone.map_max (pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2))]
    rw [he, last_high_dyadic_weight])
  refine ⟨⟨hK.1.1, fun p hp => (hK.1.2 p hp).trans ?_⟩, hK.2⟩
  apply ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp only [C, rawScale]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num))
    (by positivity)

/-- Internal (#106; L12213–12343). For `Q` equivariant with zero basis trace, the subtracted slot
contraction (23) is controlled in the negative temporal norm at chaos degree 1, at the cubic
scale. -/
theorem cutoffDerivativeContraction23_control (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (_hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (_hQ : IsYEquivariant S Q)
    (_hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k l : Fin 2, Control I.P (renorm23 I ϰ Q k l)
        (timeNorm I ϰ (-thetaOf ϰ)) 1 (rawScale I.T ϰ C 3)) := by
  exact renorm23_control_of_cutoffLastHighSum_control S _hχ Q _hQ
    (cutoffLastHighSum_control S _hχ Q)

end YangMillsGlobal.Proofs.CutoffEnhancement

end
