/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Heat.KernelCurvatureDifference
public import YangMillsGlobal.Heat.ParametrixLeadingValue
public import YangMillsGlobal.YMFlow.Bracket

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity

/-! # Leading value of the curvature parametrix -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Control of the exact potential integral by the zeroth-word L¹ summand. -/
private theorem ofReal_curvaturePotentialIntegral_le_curvNorm_of_action
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal (∫ r in s..t, curvatureKernelPotentialSup S act B r) ≤
      ENNReal.ofReal (2 * ‖act.toContinuousBilinearMap‖) *
        curvNorm S B (fun r => curvature S (B r)) s t 1 := by
  let K := 2 * ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hPotential (r : ℝ) : 0 ≤ curvatureKernelPotentialSup S act B r := by
    unfold curvatureKernelPotentialSup
    exact Real.iSup_nonneg fun z : Torus2 => norm_nonneg (curvatureHeatPotential S act (B r) z)
  refine (ofReal_intervalIntegral_le_lintegral hst (fun r _ => hPotential r)).trans ?_
  calc
    _ ≤ ENNReal.ofReal K * twoFormL1LinfNorm (fun r => curvature S (B r)) s t := by
      rw [twoFormL1LinfNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun r =>
        (ofReal_iSup_le_iSup_ofReal (fun z : Torus2 =>
          ‖curvatureHeatPotential S act (B r) z‖)).trans ?_
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun z => ?_
      rw [twoFormNorm_curvature_eq_norm, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal
        (norm_curvatureHeatPotential_le_component S act (B r) z)
    _ ≤ _ := mul_le_mul_right
      (twoFormL1LinfNorm_le_curvNorm S B _ s t 1) _

/-- Generic finite-dimensional skew-action version of the positive-source curvature
parametrix value estimate. -/
theorem exists_eventually_norm_curvatureParametrix_terminalValue_le_of_skewAction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℝ} (hr : 0 < r) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < r → χ z = 1) (hχ₁ : ∀ z, |χ z| ≤ 1)
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hBracket : ∀ X Y, act.toContinuousBilinearMap
        (S.bracket.toContinuousBilinearMap X Y) =
      (act.toContinuousBilinearMap X).comp (act.toContinuousBilinearMap Y) -
        (act.toContinuousBilinearMap Y).comp (act.toContinuousBilinearMap X)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
        {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
        {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
          curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
        (_hp : IsCovHeatKernel act T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
        (_hq : IsCovHeatKernelCurv S act T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi)
        (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
        let hsub : Icc s T ⊆ Ioc 0 T := fun _ hz => ⟨hs.trans_le hz.1, hz.2⟩
        let hBc := hB.1.continuousOn.mono (prod_mono hsub Subset.rfl)
        let τ := t - s
        let R := localizedRayTransportOperator act hSkew hBc ψ y τ x
        let k := torusHeatKernel τ (x - torusProj y) * χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
        let V := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α +
          (A + V) * Real.sqrt τ
        ENNReal.ofReal ‖q s (torusProj y) t x - k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F s t *
            (ENNReal.ofReal N * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) *
            ENNReal.ofReal (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / τ) := by
  obtain ⟨Cp, hCp, hScalar⟩ :=
    exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm
      (E := E) hr hχs hχ hNear hχ₁ S
  obtain ⟨H, hH, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let K := 2 * ‖act.toContinuousBilinearMap‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let Cₛ := Cp * (1 + ‖act.toContinuousBilinearMap‖) ^ 2
  have hCₛ : 0 < Cₛ := by dsimp only [Cₛ]; positivity
  let Cd := H * K
  have hCd : 0 ≤ Cd := mul_nonneg hH.le hK
  refine ⟨1 / 64, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop K] with C₀ hC₀
  let C := Cₛ + Cd
  refine ⟨C, add_pos_of_pos_of_nonneg hCₛ hCd, ?_⟩
  intro s t T hs hst ht hT α L hα hL B hB hNorm p hp q hq y ψ hψ ρ hρ hψρ hψχ x
    hsub hBc τ R k F A V N
  let P := p s (torusProj y) t x
  let Q := q s (torusProj y) t x
  let A₀ := curvNorm S B F s t 0
  let A₁ := curvNorm S B F s t 1
  let G := Real.exp (-((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ)) / τ
  let Gr := gronwallFactor C₀ F s t
  have hτ : 0 < τ := sub_pos.2 hst
  have hτ₁ : τ ≤ 1 := by dsimp only [τ]; linarith
  have hG : 0 ≤ G := div_nonneg (Real.exp_nonneg _) hτ.le
  have hGr : 1 ≤ Gr := one_le_gronwallFactor (hK.trans hC₀) F s t
  have hExponent (a : ℝ) :
      -‖x - torusProj y‖ ^ 2 / (a * τ) =
        -(a⁻¹ * dist x (torusProj y) ^ 2 / τ) := by
    rw [dist_eq_norm, div_mul_eq_div_div]
    ring
  have hScalarValue : ‖P - k • R‖ ≤ Cₛ * N * G := by
    have h := hScalar act hSkew hBracket hs hst ht hT hα hL hB hNorm hp y hψ hρ hψρ hψχ x
    change ‖P - k • R‖ ≤ Cₛ *
      Real.exp (-‖x - torusProj y‖ ^ 2 / (64 * τ)) * (N / τ) at h
    refine h.trans_eq ?_
    rw [hExponent 64]
    change Cₛ * Real.exp (-((64 : ℝ)⁻¹ * dist x (torusProj y) ^ 2 / τ)) * (N / τ) =
      Cₛ * N * (Real.exp (-((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ)) / τ)
    rw [inv_eq_one_div]
    ring
  have hScalarOneForm : ENNReal.ofReal ‖oneFormHeatKernel (P - k • R)‖ ≤
      ENNReal.ofReal Cₛ * (ENNReal.ofReal N * (1 + A₀)) * ENNReal.ofReal G := by
    refine (ENNReal.ofReal_le_ofReal ((norm_oneFormHeatKernel_le _).trans hScalarValue)).trans ?_
    rw [ENNReal.ofReal_mul' hG, ENNReal.ofReal_mul hCₛ.le]
    have hNum : ENNReal.ofReal N ≤ ENNReal.ofReal N * (1 + A₀) :=
      le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)
    exact mul_le_mul' (mul_le_mul' le_rfl hNum) le_rfl
  have hFlatGauss : torusHeatKernel τ (x - torusProj y) ≤ H * G := by
    refine (hFlat hτ hτ₁ _).trans ?_
    rw [hExponent 8, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hτ.le
    apply neg_le_neg
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hτ.le
  let I := ∫ u in s..t, curvatureKernelPotentialSup S act B u
  have hI : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hst.le
    intro r _
    unfold curvatureKernelPotentialSup
    exact Real.iSup_nonneg fun z : Torus2 => norm_nonneg (curvatureHeatPotential S act (B r) z)
  have hIGronwall : ENNReal.ofReal (Real.exp I) ≤ Gr := by
    have h := ofReal_exp_curvatureHeatPotential_act_le_gronwallFactor S act B
      (c := 1) zero_le_one hst.le
    rw [one_mul, one_mul] at h
    exact h.trans (gronwallFactor_mono_const hC₀ F s t)
  have hDifference : ENNReal.ofReal ‖Q - oneFormHeatKernel P‖ ≤
      ENNReal.ofReal Cd * Gr * A₁ * ENNReal.ofReal G := by
    have h := norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le S act hSkew
      hs hst ht hB hp hq (torusProj y) x
    change ‖Q - oneFormHeatKernel P‖ ≤ I * Real.exp I *
      torusHeatKernel τ (x - torusProj y) at h
    refine (ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left hFlatGauss
      (mul_nonneg hI (Real.exp_nonneg _))))).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hI (Real.exp_nonneg _)),
      ENNReal.ofReal_mul hI, ENNReal.ofReal_mul hH.le]
    refine (mul_le_mul' (mul_le_mul'
      (ofReal_curvaturePotentialIntegral_le_curvNorm_of_action S act B hst.le)
      hIGronwall) le_rfl).trans_eq ?_
    dsimp only [Cd]
    rw [ENNReal.ofReal_mul hH.le]
    change (ENNReal.ofReal K * A₁) * Gr *
      (ENNReal.ofReal H * ENNReal.ofReal G) =
        ENNReal.ofReal H * ENNReal.ofReal K * Gr * A₁ * ENNReal.ofReal G
    ac_rfl
  have hSplit : Q - k • oneFormHeatKernel R =
      (Q - oneFormHeatKernel P) + oneFormHeatKernel (P - k • R) := by
    rw [map_sub, map_smul]
    abel
  change ENNReal.ofReal ‖Q - k • oneFormHeatKernel R‖ ≤
    ENNReal.ofReal C * Gr *
      (ENNReal.ofReal N * (1 + A₀) + A₁) * ENNReal.ofReal G
  rw [hSplit]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  have hScalarConstant : ENNReal.ofReal Cₛ ≤ ENNReal.ofReal C * Gr :=
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCd)).trans (le_mul_of_one_le_right' hGr)
  have hDifferenceConstant : ENNReal.ofReal Cd ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hCₛ.le)
  calc
    _ ≤ ENNReal.ofReal C * Gr * A₁ * ENNReal.ofReal G +
        ENNReal.ofReal C * Gr * (ENNReal.ofReal N * (1 + A₀)) * ENNReal.ofReal G :=
      add_le_add (hDifference.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
        hDifferenceConstant le_rfl) le_rfl) le_rfl))
        (hScalarOneForm.trans (mul_le_mul' (mul_le_mul' hScalarConstant le_rfl) le_rfl))
    _ = _ := by rw [← add_mul, ← mul_add, add_comm A₁]

/-- The zeroth-order estimate of TeX L5175–5182 for the curvature kernel with
Lie algebra coefficients. The flat term uses the actual one-form ray
transport and the flat periodized heat kernel. -/
theorem exists_eventually_norm_curvatureParametrix_terminalValue_le
    {r : ℝ} (hr : 0 < r) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hNear : ∀ z, ‖z‖ < r → χ z = 1) (hχ₁ : ∀ z, |χ z| ≤ 1) (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ {s t T : ℝ} (hs : 0 < s) (_hst : s < t) (_ht : t ≤ T) (_hT : T ≤ 1)
        {α L : ℝ} (_hα : α ∈ Icc (0 : ℝ) 1) (_hL : 1 ≤ L)
        {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
        (_hNorm : (ENNReal.ofReal (T ^ ((1 - α) / 2)) *
          curvNorm S B (fun u x i j => u ^ (-(1 - α) / 2) • curvature S (B u) x i j)
            0 T 1) ^ 2 ≤ ENNReal.ofReal L)
        {p : ℝ → Torus2 → ℝ → Torus2 → 𝔤 →L[ℝ] 𝔤} (_hp : IsCovHeatKernel S.bracket T B p)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
        (_hq : IsCovHeatKernelCurv S S.bracket T B q)
        (y : Fin 2 → ℝ) {ψ : (Fin 2 → ℝ) → ℝ} (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
        {ρ : ℝ} (_hρ : ρ < Real.pi) (_hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
        (_hψχ : ∀ᶠ z in 𝓝ˢ (tsupport χ), ψ z = 1) (x : Torus2),
        let hsub : Icc s T ⊆ Ioc 0 T := fun _ hz => ⟨hs.trans_le hz.1, hz.2⟩
        let hBc := hB.1.continuousOn.mono (prod_mono hsub Subset.rfl)
        let τ := t - s
        let R := localizedRayTransportOperator S.bracket S.inner_bracket_left hBc ψ y τ x
        let k := torusHeatKernel τ (x - torusProj y) * χ (centredCellLift y x - y)
        let F := fun u => curvature S (B u)
        let A := ∫ u in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B u) z‖
        let V := Real.sqrt (∫ u in s..t, (⨆ z : Torus2, ‖F u z 0 1‖) ^ 2)
        let N := L * (T⁻¹ * τ) ^ (1 - α) * s ^ (-α) * τ ^ α + (A + V) * Real.sqrt τ
        ENNReal.ofReal ‖q s (torusProj y) t x - k • oneFormHeatKernel R‖ ≤
          ENNReal.ofReal C * gronwallFactor C₀ F s t *
            (ENNReal.ofReal N * (1 + curvNorm S B F s t 0) + curvNorm S B F s t 1) *
            ENNReal.ofReal (Real.exp (-(c * dist x (torusProj y) ^ 2 / τ)) / τ) := by
  have hBracket (X Y : 𝔤) :
      S.bracket.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap X Y) =
        (S.bracket.toContinuousBilinearMap X).comp (S.bracket.toContinuousBilinearMap Y) -
          (S.bracket.toContinuousBilinearMap Y).comp (S.bracket.toContinuousBilinearMap X) := by
    ext e
    exact S.bracket_act X Y e
  exact exists_eventually_norm_curvatureParametrix_terminalValue_le_of_skewAction
    hr hχs hχ hNear hχ₁ S S.bracket S.inner_bracket_left hBracket

end YangMillsGlobal.Proofs
