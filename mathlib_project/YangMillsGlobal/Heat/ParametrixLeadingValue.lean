/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.Heat.ParametrixDuhamelInterior

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.ParametrixLeadingGradient
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Leading value of the scalar covariant parametrix -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace YangMillsGlobal

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Zeroth-order scalar estimate of TeX L5160–5172 for a positive source time,
using the localized flat torus kernel and the actual Yang–Mills ray transport.
The stronger weighted curvature norm gives the numerator `𝒩(B, L, s, t)`. -/
theorem exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {c : ℝ} (hc : 0 < c) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ δ, ‖δ‖ < c → χ δ = 1) (hχ₁ : ∀ δ, |χ δ| ≤ 1) (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
      (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
      (_hBracket : ∀ X Y, act.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
          (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X))
      {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
      {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (hYM : IsYMFlowOn S (Ioc 0 T) B)
      (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
        curvNorm S B (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j) 0 T 1) ^ 2 ≤
          ENNReal.ofReal L)
      {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (_hp : IsCovHeatKernel act T B p)
      (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z : Fin 2 → ℝ | ∀ i, |z i| ≤ ρ})
      (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
      let hsub : Icc s T ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2⟩
      let hB := hYM.1.continuousOn.mono (prod_mono hsub Subset.rfl)
      let τ := t - s
      let U := (torusHeatKernel τ (x - torusProj y) * χ (centredCellLift y x - y)) •
        localizedRayTransportOperator act hSkew hB ψ y τ x
      let A := ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
      let F := Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
      let NL := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + F) * Real.sqrt τ
      ‖p s (torusProj y) t x - U‖ ≤
        C * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 *
          Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (NL / τ) := by
  obtain ⟨C₀, hC₀, hRaw⟩ :=
    exists_norm_covHeatKernel_apply_sub_localizedRayParametrix_le_of_isYMFlowOn
      (n := n) (𝔤 := 𝔤) (V := V) (E := E) hc hχs hχ hNear hχ₁
  obtain ⟨Cₐ, hCₐ, hTime⟩ := Proofs.exists_timeConnection_L1_le_strongerCurvNorm_internal S
  refine ⟨C₀ * ((Cₐ + 1) ^ 2 + 2), mul_pos hC₀ (by positivity), ?_⟩
  intro act hSkew hBracket s t T hs hst ht hT1 α L hα hL B hYM hNorm p hp y ψ hψ ρ hρ hψρ
    hψχ x hsub hB τ U A F NL
  have hlag : t - s ≤ 1 := by linarith
  have hτ : 0 < τ := sub_pos.2 hst
  have hs1 : s ≤ 1 := by linarith
  have hT : 0 < T := hs.trans (hst.trans_le ht)
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hst.le
    (fun r => Real.iSup_nonneg fun _ => norm_nonneg _)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hσ0 : 0 ≤ s ^ (-α / 2) := Real.rpow_nonneg hs.le _
  have hwpos : 0 < T ^ ((1 - α) / 2) := Real.rpow_pos_of_pos hT _
  -- The stronger norm as a finite real number `m = Mst.toReal`.
  obtain ⟨Mst, hMst_def⟩ : ∃ X, X = curvNorm S B
      (fun r x i j => r ^ (-(1 - α) / 2) • curvature S (B r) x i j) 0 T 1 := ⟨_, rfl⟩
  rw [← hMst_def] at hNorm
  have hX : ENNReal.ofReal (T ^ ((1 - α) / 2)) * Mst ≠ ⊤ := by
    intro hTop
    rw [sq, hTop, ENNReal.mul_top ENNReal.top_ne_zero] at hNorm
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hNorm)
  have hMst : Mst ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hwpos).ne'] at hX
    exact hX rfl
  have hLm : (T ^ ((1 - α) / 2) * Mst.toReal) ^ 2 ≤ L := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hwpos.le,
      ENNReal.toReal_ofReal (zero_le_one.trans hL)] at h
  -- L4307–4310: the time-connection integral.
  have hAm : A ≤ Cₐ * s ^ (-α / 2) * Mst.toReal := by
    have h1 : ENNReal.ofReal A ≤
        ∫⁻ r in Icc s t, ⨆ z : Torus2, ENNReal.ofReal ‖covDivCurvature S (B r) z‖ :=
      (ofReal_intervalIntegral_le_lintegral
        (φ := fun r => ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖) hst.le
        fun r _ => Real.iSup_nonneg fun _ => norm_nonneg _).trans
        (lintegral_mono fun r => ofReal_iSup_le_iSup_ofReal _)
    have h2 := hTime hs hst.le ht hα hYM
    rw [← hMst_def] at h2
    have hK : 0 ≤ Cₐ * s ^ (-α / 2) := mul_nonneg hCₐ.le hσ0
    have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal (Cₐ * s ^ (-α / 2) * Mst.toReal) := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hMst]
      exact h1.trans h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK ENNReal.toReal_nonneg)).1 h3
  -- L4311–4312: the curvature `L²` integral.
  have hFm : F ≤ s ^ (-α / 2) * Mst.toReal := by
    have hI0 : 0 ≤ ∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _
    have hFeq : ENNReal.ofReal F = ENNReal.ofReal
        (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) ^ (1 / 2 : ℝ) := by
      change ENNReal.ofReal (Real.sqrt _) = _
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num)]
    have h2 : ENNReal.ofReal (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) ≤
        ∫⁻ r in Icc s t,
          (⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B r) z))) ^ (2 : ℝ) := by
      refine (ofReal_intervalIntegral_le_lintegral
        (φ := fun r => (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2) hst.le
        fun r _ => sq_nonneg _).trans (lintegral_mono fun r => ?_)
      rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun _ => norm_nonneg _), ENNReal.rpow_two]
      exact pow_le_pow_left' (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B r)) 2
    have h3 := Proofs.curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα B
    rw [← hMst_def] at h3
    have h4 : ENNReal.ofReal F ≤ ENNReal.ofReal (s ^ (-α / 2) * Mst.toReal) := by
      rw [ENNReal.ofReal_mul hσ0, ENNReal.ofReal_toReal hMst, hFeq]
      exact (ENNReal.rpow_le_rpow h2 (by norm_num)).trans h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hσ0 ENNReal.toReal_nonneg)).1 h4
  have hN := parametrixNumerator_le_stronger_internal hs hs1 hτ hlag hT hT1 hα hL hA0 hF0
    hAm hFm hLm
  have hRawNumerator :
      (Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F) ≤
        ((Cₐ + 1) ^ 2 + 2) * NL := by
    have hTimeTerm := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hF0 : A ≤ A + F)
      (Real.sqrt_nonneg τ)
    exact (add_le_add (add_le_add le_rfl hTimeTerm) le_rfl).trans hN
  have hNL : 0 ≤ NL := by
    dsimp only [NL]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  let W := C₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 2 * ‖e‖ *
    Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ))
  have hW : 0 ≤ W := by positivity
  have hErr : ‖p s (torusProj y) t x e -
      localizedRayParametrix act hSkew hB ψ χ y e t x‖ ≤ W *
      (((Real.sqrt τ * (A + F)) ^ 2 + Real.sqrt τ * A + τ ^ 10 * (1 + F)) / τ) :=
    hRaw S act hSkew hBracket hs hst ht hlag (hYM.mono hsub) hp y e hψ hρ hψρ hψχ x
  simp only [sub_apply, U, smul_apply, localizedRayTransportOperator]
  simp only [localizedRayParametrix, localizedRayTransportField] at hErr
  refine hErr.trans ?_
  calc _ ≤ W * (((Cₐ + 1) ^ 2 + 2) * NL / τ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRawNumerator hτ.le) hW
    _ = _ := by dsimp only [W]; ring

end YangMillsGlobal
