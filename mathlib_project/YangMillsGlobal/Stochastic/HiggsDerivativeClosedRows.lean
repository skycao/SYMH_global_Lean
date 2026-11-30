/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantGradientLocalization
public import YangMillsGlobal.Heat.MixedFirstKernelGradients
public import YangMillsGlobal.Stochastic.CylindricalScalarTimeIntegral
public import YangMillsGlobal.Stochastic.DerivativeDuhamelBandMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The first derivative of a Higgs heat band -/

public section

open ENNReal Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

open Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- One terminal covariant derivative of the plain Higgs heat kernel. -/
@[expose] noncomputable def higgsTerminalGradientKernel (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (j : Fin 2) (s : ℝ) (y : Torus2) (t : ℝ) (x : Torus2) : V →L[ℝ] V :=
  covDTerminalKernel (kernelConnection ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) j)
    j (p s y t) x

/-- The Higgs block of the differentiated Duhamel kernel, with the regulator
on the inner lag only. Both operators act on the representation space. -/
@[expose] noncomputable def derivativeDuhamelHiggsKernel (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (j : Fin 2) (ρ χ : ℝ → ℝ) (ε M N s₁ : ℝ) (y₁ : Torus2) (t : ℝ) (x : Torus2) :
    V →L[ℝ] V :=
  ∫ s in Ioc s₁ t, ∫ y : Torus2,
    (χ (M ^ 2 * (t - s)) • higgsTerminalGradientKernel S B p j s y t x).comp
      (lagLocalizedCovariantHeatKernel p ρ χ ε N s y s₁ y₁)

theorem higgsTerminalGradientKernel_apply (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (j : Fin 2) (y x : Torus2) (v : V) :
    higgsTerminalGradientKernel S B p j s y t x v =
      covariantGradient ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t)
        (fun z => p s y t z v) x j := by
  have hP : ContDiff ℝ 1 (p s y t ∘ torusProj) := by
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hp.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  let A := ContinuousLinearMap.apply ℝ V v
  have hApply : torusPartial j (fun z => p s y t z v) x = torusPartial j (p s y t) x v := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := (hP.differentiable (by simp) ξ).hasFDerivAt
    have h := A.hasFDerivAt.comp ξ hD
    change HasFDerivAt ((A ∘ p s y t) ∘ torusProj) _ ξ at h
    change torusPartial j (A ∘ p s y t) (torusProj ξ) = _
    rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj hD.differentiableAt,
      h.fderiv]
    rfl
  rw [higgsTerminalGradientKernel, covDTerminalKernel, add_apply,
    ContinuousLinearMap.comp_apply, ← hApply]
  rfl

/-- A squared operator-norm bound with the actual weighted curvature mass
and the orthogonal Higgs representation norm. -/
theorem exists_norm_sq_higgsTerminalGradientKernel_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V)
      {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V},
        IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (j : Fin 2) (y x : Torus2),
      ‖higgsTerminalGradientKernel S B p j s y t x‖ ^ 2 ≤
        C * (1 + (2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖) ^ 2 *
          weightedCurvature01L2Sq S B s t) * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2 := by
  obtain ⟨C, hC, hGrad⟩ :=
    exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq
      (𝔨 := 𝔤) (E := V) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S B T s t hB p hp hs hst ht hlag j y x
  let A := C *
    (1 + (2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖) ^ 2 *
      weightedCurvature01L2Sq S B s t) * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2
  have hMass : 0 ≤ weightedCurvature01L2Sq S B s t := by
    exact intervalIntegral.integral_nonneg hst.le (fun _ hr =>
      mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))
  have hA : 0 ≤ A := by
    have hK := (torusHeatKernel_pos (sub_pos.2 hst) (x - y)).le
    dsimp only [A]
    positivity
  change ‖higgsTerminalGradientKernel S B p j s y t x‖ ^ 2 ≤ A
  rw [← Real.sq_sqrt hA]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt hA, higgsTerminalGradientKernel_apply S hp hs hst ht]
  refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2).trans ?_
  apply (hGrad S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) S.ρStar_act S.inner_rhoStar_left
    hB hp hs hst ht hlag y x v).trans_eq
  dsimp only [A]
  ring

section HiggsDuhamel

variable (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → OneFormVal 𝔤)
  (p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)

/-- Restrict the actual Higgs Duhamel integral to the overlap of its two lag bands. -/
theorem derivativeDuhamelHiggsKernel_eq_setIntegral
    (j : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (s₁ : ℝ) (y₁ : Torus2) (t : ℝ) (x : Torus2) :
    derivativeDuhamelHiggsKernel S B p j ρ χ ε M N s₁ y₁ t x =
      ∫ s in duhamelLagWindow M N s₁ t, ∫ y : Torus2,
        (χ (M ^ 2 * (t - s)) • higgsTerminalGradientKernel S B p j s y t x).comp
          (lagLocalizedCovariantHeatKernel p ρ χ ε N s y s₁ y₁) := by
  rw [derivativeDuhamelHiggsKernel, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator (measurableSet_duhamelLagWindow M N s₁ t)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ duhamelLagWindow M N s₁ t
  · rw [indicator_of_mem (duhamelLagWindow_subset_Ioc hM hN hs), indicator_of_mem hs]
  · have hz : (∫ y : Torus2,
        (χ (M ^ 2 * (t - s)) • higgsTerminalGradientKernel S B p j s y t x).comp
          (lagLocalizedCovariantHeatKernel p ρ χ ε N s y s₁ y₁)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with y
      by_cases hOuter : M ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
      · have hInner : N ^ 2 * (s - s₁) ∉ Icc (1 / 16 : ℝ) 16 :=
          fun hInner => hs ⟨hOuter, hInner⟩
        rw [lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem p hSupp ρ ε N s y s₁ y₁ hInner,
          ContinuousLinearMap.comp_zero]
        rfl
      · have hχ₀ : χ (M ^ 2 * (t - s)) = 0 :=
          not_not.mp (fun h => hOuter (hSupp h))
        rw [hχ₀, zero_smul, ContinuousLinearMap.zero_comp]
        rfl
    rw [indicator_of_notMem hs]
    by_cases h : s ∈ Ioc s₁ t
    · rw [indicator_of_mem h, hz]
    · rw [indicator_of_notMem h]

/-- The composed kernel vanishes outside the sum of the two physical lag bands. -/
theorem derivativeDuhamelHiggsKernel_eq_zero_outside_lag
    (j : Fin 2) (ρ : ℝ → ℝ) {χ : ℝ → ℝ}
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    {s₁ t : ℝ} (y₁ x : Torus2)
    (h : t - s₁ ∉ Icc (((M ^ 2)⁻¹ + (N ^ 2)⁻¹) / 16)
      (16 * ((M ^ 2)⁻¹ + (N ^ 2)⁻¹))) :
    derivativeDuhamelHiggsKernel S B p j ρ χ ε M N s₁ y₁ t x = 0 := by
  rw [derivativeDuhamelHiggsKernel_eq_setIntegral S B p j ρ hSupp ε hM hN s₁ y₁ t x]
  have hEmpty : duhamelLagWindow M N s₁ t = ∅ :=
    eq_empty_iff_forall_notMem.2 (fun _ hs => h (totalLag_of_mem_duhamelLagWindow hM hN hs))
  rw [hEmpty, setIntegral_empty]

end HiggsDuhamel

/-- Both cutoff factors are contractions on nonnegative lags. -/
theorem norm_lagLocalizedCovariantHeatKernel_le
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1) (ε N t s : ℝ) (hst : s ≤ t) (x y : Torus2) :
    ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ ‖K s y t x‖ := by
  have hr : rhoEps ρ ε (t - s) ∈ Icc (0 : ℝ) 1 :=
    hρ.2.1 _ (by
      rw [zpow_neg, zpow_ofNat]
      exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sub_nonneg.2 hst))
  have hc := hχ (N ^ 2 * (t - s)) (mul_nonneg (sq_nonneg N) (sub_nonneg.2 hst))
  rw [lagLocalizedCovariantHeatKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr.1 hc.1)]
  have hmul : rhoEps ρ ε (t - s) * χ (N ^ 2 * (t - s)) ≤ 1 := calc
    _ ≤ 1 * χ (N ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hr.2 hc.1
    _ ≤ 1 := by simpa only [one_mul] using hc.2
  exact mul_le_of_le_one_left (norm_nonneg _) hmul

private abbrev KernelCover := ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)

private def positiveKernelSlab (T : ℝ) : Set KernelCover :=
  {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T}

private theorem uniqueDiffOn_positiveKernelSlab {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (positiveKernelSlab T) := by
  let X := Fin 2 → ℝ
  let a : KernelCover →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (X × ℝ × X)
  let b : KernelCover →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ X).comp
    ((LinearMap.snd ℝ X (ℝ × X)).comp (LinearMap.snd ℝ ℝ (X × ℝ × X)))
  have hConv : Convex ℝ (positiveKernelSlab T) := by
    rw [show positiveKernelSlab T = ({p | 0 < a p} ∩ {p | 0 < (b - a) p}) ∩
        {p | b p ≤ T} by
      ext p
      change (0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T) ↔
        (0 < p.1 ∧ 0 < p.2.2.1 - p.1) ∧ p.2.2.1 ≤ T
      simp only [sub_pos, and_assoc]]
    have h := (convex_halfSpace_gt a.isLinear (0 : ℝ)).inter
      (convex_halfSpace_gt (b - a).isLinear (0 : ℝ))
    exact h.inter (convex_halfSpace_le b.isLinear T)
  let O : Set KernelCover := {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 < T}
  have hb : Continuous (fun p : KernelCover => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hOpen : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst hb).inter (isOpen_lt hb continuous_const))
  have hSub : O ⊆ positiveKernelSlab T := fun _ p => ⟨p.1, p.2.1, p.2.2.le⟩
  let p : KernelCover := (T / 3, 0, 2 * T / 3, 0)
  have hp : p ∈ O := ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith,
    by dsimp only [p]; linarith⟩
  exact uniqueDiffOn_convex hConv ⟨p, interior_maximal hSub hOpen hp⟩

/-- The first Higgs kernel derivative is jointly smooth on the positive-lag slab. -/
theorem contDiffOn_higgsTerminalGradientKernel
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hq : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B q) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) => higgsTerminalGradientKernel S B q j
        p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2))
      {p | 0 < p.1 ∧ p.1 < p.2.2.1 ∧ p.2.2.1 ≤ T} := by
  let X := Fin 2 → ℝ
  let Y := V
  let D := positiveKernelSlab T
  let Q (p : KernelCover) := q p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)
  let w : KernelCover := (0, 0, 0, Pi.single j 1)
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q D := hq.1
  have hFd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ Q D) D :=
    hQ.fderivWithin (uniqueDiffOn_positiveKernelSlab hT) (by simp)
  have hPartial : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      torusPartial j (q p.1 (torusProj p.2.1) p.2.2.1) (torusProj p.2.2.2)) D := by
    refine ((ContinuousLinearMap.apply ℝ (Y →L[ℝ] Y) w).contDiff.comp_contDiffOn hFd).congr ?_
    rintro ⟨s, η, t, ξ⟩ hp
    let p : KernelCover := (s, η, t, ξ)
    let g (v : X) : KernelCover := (s, η, t, v)
    let L : X →L[ℝ] KernelCover := (0 : X →L[ℝ] ℝ).prod
      ((0 : X →L[ℝ] X).prod ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)))
    have hg : HasFDerivAt g L ξ := (hasFDerivAt_const s ξ).prodMk
      ((hasFDerivAt_const η ξ).prodMk ((hasFDerivAt_const t ξ).prodMk (hasFDerivAt_id ξ)))
    have hD : HasFDerivWithinAt Q (fderivWithin ℝ Q D p) D p :=
      (hQ.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hSlice := hD.comp_hasFDerivAt ξ hg
      (Eventually.of_forall (fun v => show g v ∈ D from hp))
    change HasFDerivAt (q s (torusProj η) t ∘ torusProj) _ ξ at hSlice
    change torusPartial j (q s (torusProj η) t) (torusProj ξ) = fderivWithin ℝ Q D p w
    rw [torusPartial_torusProj hSlice.differentiableAt, hSlice.fderiv]
    rfl
  have htx : ContDiff ℝ (⊤ : ℕ∞) (fun p : KernelCover => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      B p.2.2.1 (torusProj p.2.2.2)) D :=
    hB.1.comp htx.contDiffOn (fun p hp =>
      ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, mem_univ _⟩)
  have hBj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      B p.2.2.1 (torusProj p.2.2.2) j) D :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hB'
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      kernelConnection ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (B p.2.2.1) j (torusProj p.2.2.2)) D :=
    S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn hBj
  exact hPartial.add (hA.clm_comp hQ)

section RealizedRows

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
private theorem kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel
    {T : ℝ}
    {K : ℝ → Torus2 → ℝ → Torus2 → Y →L[ℝ] Y}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : KernelCover =>
      K p.1 (torusProj p.2.1) p.2.2.1 (torusProj p.2.2.2)) (positiveKernelSlab T))
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) (x : Torus2) :
    KernelSmoothOnPositiveTails (lagLocalizedCovariantHeatKernel K ρ χ ε N t x) t := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  let X := Fin 2 → ℝ
  let δ := (N ^ 2)⁻¹ / 32
  let A : Set (ℝ × X) := Ioo 0 (t : ℝ) ×ˢ univ
  let B : Set (ℝ × X) := Ioi ((t : ℝ) - δ) ×ˢ univ
  let J (z : ℝ × X) := lagLocalizedCovariantHeatKernel K ρ χ ε N t
    (torusProj ξ) z.1 (torusProj z.2)
  have hn : 0 < N ^ 2 := pow_pos hN _
  have hδ : 0 < δ := div_pos (inv_pos.2 hn) (by norm_num)
  have hS : Ioi (0 : ℝ) ×ˢ (univ : Set X) ⊆ A ∪ B := by
    intro z hz
    by_cases h : z.1 < (t : ℝ)
    · exact Or.inl ⟨⟨hz.1, h⟩, mem_univ _⟩
    · exact Or.inr ⟨(sub_lt_self _ hδ).trans_le (le_of_not_gt h), mem_univ _⟩
  have htρ : ContDiff ℝ (⊤ : ℕ∞) (rhoEps ρ ε) :=
    hρ.1.comp (contDiff_const.mul contDiff_id)
  have hlag : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X => (t : ℝ) - z.1) :=
    contDiff_const.sub contDiff_fst
  have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × X =>
      rhoEps ρ ε ((t : ℝ) - z.1) * χ (N ^ 2 * ((t : ℝ) - z.1))) :=
    (htρ.comp hlag).mul (hχ.comp (contDiff_const.mul hlag))
  let g (z : ℝ × X) : ℝ × X × ℝ × X := (z.1, z.2, t, ξ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hraw := hK.comp (s := A) hg.contDiffOn
    (fun _ hz => ⟨hz.1.1, hz.1.2, ht⟩)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) J A := hcoeff.contDiffOn.smul hraw
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) J B := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ × X => (0 : Y →L[ℝ] Y)) B :=
      contDiffOn_const
    refine hc.congr ?_
    intro z hz
    have hδ' : N ^ 2 * δ = 1 / 32 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_inv_cancel₀ hn.ne']
    have hs : (t : ℝ) - z.1 < δ := by
      have hl : (t : ℝ) - δ < z.1 := hz.1
      linarith
    have hsmall : N ^ 2 * ((t : ℝ) - z.1) < 1 / 16 := by
      calc
        _ < N ^ 2 * δ := mul_lt_mul_of_pos_left hs hn
        _ < _ := by rw [hδ']; norm_num
    exact lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t (torusProj ξ)
      z.1 (torusProj z.2) fun h => (not_le_of_gt hsmall) h.1
  intro r hr
  exact ⟨Ioi 0, isOpen_Ioi, fun _ hu => hr.1.trans_le hu.1,
    (hA.union_of_isOpen hB (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioi.prod isOpen_univ)).mono hS⟩

end RealizedRows

/-- A fixed lag band gives a uniform operator bound on the admitted slab. -/
theorem exists_norm_lagLocalizedHiggsGradient_le
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16) (ε N : ℝ) :
    ∃ M : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t, ∀ x y,
      ‖lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j)
        ρ χ ε N t x s y‖ ≤ (M : ℝ) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_sq_higgsTerminalGradientKernel_le
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨c, hW⟩ := hI.exists_weightedCurvature01L2Sq_le hκ
  obtain ⟨D, hD, hFlat⟩ := exists_norm_torusHeatKernel_le_small
  let L := 2 * ‖((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).toContinuousBilinearMap‖
  let W := (c : ℝ) ^ 2 * T ^ (1 - κ) / (1 - κ)
  let A := C * (1 + L ^ 2 * W)
  let K := higgsTerminalGradientKernel S B p j
  let M₂ := (A * D) * (16 * N ^ 2) ^ 3
  have hA : 0 ≤ A := by
    have hT₀ : 0 ≤ T := hI.1.1.le
    have hκ' : 0 < 1 - κ := sub_pos.2 hκ
    dsimp only [A, W]
    positivity
  refine ⟨⟨Real.sqrt M₂, Real.sqrt_nonneg _⟩, fun t ht s hs x y => ?_⟩
  by_cases hband : N ^ 2 * (t - s) ∈ Icc (1 / 16 : ℝ) 16
  · have hLag : 0 < t - s := by
      by_contra! h
      exact (not_le_of_gt (by norm_num : 0 < (1 / 16 : ℝ)))
        (hband.1.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N) h))
    have hslt := sub_pos.1 hLag
    have hOne : t - s ≤ 1 := (sub_le_self _ hs.1.le).trans (ht.2.trans hT)
    have hInv : 1 / (t - s) ≤ 16 * N ^ 2 :=
      (div_le_iff₀ hLag).2 (by nlinarith only [hband.1])
    have hCoeff : C * (1 + L ^ 2 * weightedCurvature01L2Sq S B s t) ≤ A :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hW hs.1 hslt ht.2) (sq_nonneg _))) hC.le
    have hHeat0 := (torusHeatKernel_pos hLag (x - y)).le
    have hHeat : torusHeatKernel (t - s) (x - y) ≤ D / (t - s) := by
      rw [div_eq_mul_inv]
      exact (le_abs_self _).trans (hFlat _ hLag hOne (x - y))
    apply Real.le_sqrt_of_sq_le
    calc
      _ ≤ ‖K s y t x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_lagLocalizedCovariantHeatKernel_le K hρ hχ ε N t s hs.2 x y) 2
      _ ≤ _ := hGrad S hI.1.2.1 hp hs.1 hslt ht.2 hOne j y x
      _ ≤ A * (D / (t - s)) / (t - s) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hCoeff hHeat hHeat0 hA) (sq_nonneg _)
      _ = (A * D) * (1 / (t - s)) ^ 3 := by
        field_simp [ne_of_gt hLag]
      _ ≤ M₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hInv 3) (mul_nonneg hA hD)
  · have hZero := lagLocalizedCovariantHeatKernel_eq_zero_of_not_mem K hSupp ρ ε N t x s y hband
    change ‖lagLocalizedCovariantHeatKernel K ρ χ ε N t x s y‖ ≤ Real.sqrt M₂
    rw [hZero, norm_zero]
    exact Real.sqrt_nonneg _

/-- At a fixed positive terminal time, the actual differentiated Higgs band
is realized by the closed rows for the Higgs projection of the same noise. -/
theorem IsInitialClassFlow.exists_lagLocalizedHiggsGradient_closedRows
    [MeasurableSpace V] [BorelSpace V]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)}
    (hW : IsCylindricalWiener 𝓕 P w)
    {S : YMHSetting n 𝔤 V} {κ T : ℝ} {A₀ : TestDual (OneFormVal 𝔤)}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hI : IsInitialClassFlow S κ T A₀ B)
    (hκ : κ < 1) (hT : T ≤ 1)
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
    (hp : IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) T B p) (j : Fin 2)
    {ρ χ : ℝ → ℝ} (hρ : ρ ∈ mollifierClass) (hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχ : ∀ u ≥ 0, χ u ∈ Icc (0 : ℝ) 1)
    (hSupp : Function.support χ ⊆ Icc (1 / 16 : ℝ) 16)
    (ε : ℝ) {N : ℝ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : Torus2) :
    let K := lagLocalizedCovariantHeatKernel (higgsTerminalGradientKernel S B p j) ρ χ ε N t x
    ∃ F : Fin (Module.finrank ℝ V) → cylindricalIntervalClosure V,
      (∀ i, (F i : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn K i 0 t) ∧
      (∀ᵐ ω₀ ∂P, Tendsto
        (fun r => noisePathIntegral (fun s => YangMillsGlobal.noiseHiggs (w ω₀ s)) K r t)
        (𝓝[>] (0 : ℝ)) (𝓝 (hW.noiseHiggs.cylindricalVectorIntegral F ω₀))) := by
  intro K
  let u : ℝ≥0 := ⟨t, ht.1.le⟩
  have hu : 0 < u := NNReal.coe_pos.1 ht.1
  have hK := contDiffOn_higgsTerminalGradientKernel S hI.1.1 hI.1.2.1 hp j
  obtain ⟨M, hM⟩ := exists_norm_lagLocalizedHiggsGradient_le hI hκ hT hp j hρ hχ hSupp ε N
  have hSmooth : KernelSmoothOnPositiveTails K u :=
    kernelSmoothOnPositiveTails_lagLocalizedCovariantHeatKernel hK hρ hχsmooth
      hSupp ε hN (t := u) ht.2 x
  have hEnv (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (u : ℝ)) (y : Torus2) :
      ‖K s y‖ ≤ (M : ℝ) * s ^ (-(0 : ℝ)) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hM t ⟨ht.1.le, ht.2⟩ s hs x y
  let hLp (i : Fin (Module.finrank ℝ V)) := memLp_cylindricalKernelInitialRow_of_power hu hSmooth i
    (γ := 0) le_rfl (by norm_num) M hEnv
  let F (i : Fin (Module.finrank ℝ V)) := cylindricalKernelInitialInput hu hSmooth (hLp i)
  refine ⟨F, fun i => (hLp i).coeFn_toLp, ?_⟩
  obtain ⟨_, _, _, _, _, hLim⟩ :=
    hW.noiseHiggs.exists_continuous_lowerCutoff_noisePathIntegral_of_power hu hSmooth
      (γ := 0) le_rfl (by norm_num) M hEnv
  exact hLim.mono (fun _ hω => hω.2)

end YangMillsGlobal
