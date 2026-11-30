/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.CovariantRegularity
public import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeYangMills
public import YangMillsGlobal.YMFlow.RoughComparison

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughBackgroundSmoothMild
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Curvature bounds for the prescribed rough Yang–Mills trajectory -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval NNReal Matrix.Norms.Elementwise Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem norm_oneForm_le_of_component_norm_le_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : OneFormVal E) {e : ℝ} (he : 0 ≤ e) (h : ∀ i, ‖a i‖ ≤ ‖b i‖ + e) :
    ‖a‖ ≤ ‖b‖ + 2 * e := by
  let c : OneFormVal ℝ := WithLp.toLp 2 (fun i => ‖b i‖)
  let d : OneFormVal ℝ := WithLp.toLp 2 (fun _ => e)
  have hc : ‖c‖ = ‖b‖ := by
    rw [PiLp.norm_eq_of_L2 c, PiLp.norm_eq_of_L2 b]
    simp only [c, Real.norm_of_nonneg (norm_nonneg _)]
  have hd : ‖d‖ ≤ 2 * e := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) he)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [d, Real.norm_of_nonneg he]
    nlinarith
  have hSum : ‖a‖ ≤ ‖c + d‖ := by
    rw [PiLp.norm_eq_of_L2 a, PiLp.norm_eq_of_L2 (c + d)]
    apply Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have hie : 0 ≤ ‖b i‖ + e := add_nonneg (norm_nonneg _) he
    simpa only [c, d, PiLp.add_apply, PiLp.toLp_apply, Real.norm_of_nonneg hie] using
      pow_le_pow_left₀ (norm_nonneg (a i)) (h i) 2
  exact hSum.trans ((norm_add_le c d).trans (add_le_add (le_of_eq hc) hd))

/-- The weighted perturbation estimate controls both the curvature and the
full covariant gradient norm, with the background norm on each right-hand side. -/
theorem weighted_curvature_gradient_add_comparison (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) {t κ K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1) {x : Torus2}
    (h₀ : t ^ (κ / 2) * ‖u x‖ ≤ K)
    (h₁ : ∀ i j, t ^ ((1 + κ) / 2) * ‖covD S.bracket B i (fun y => u y j) x‖ ≤ K)
    (h₂ : ∀ i j k, t ^ ((2 + κ) / 2) *
      ‖covD S.bracket B i (covD S.bracket B j (fun y => u y k)) x‖ ≤ K) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    let M := B + u
    twoFormNorm (curvature S M x) ≤
      twoFormNorm (curvature S B x) + (2 + C) * (K * t ^ (-((1 + κ) / 2))) ∧
    ‖covariantGradient S.bracket M (fun y => curvature S M y 0 1) x‖ ≤
      ‖covariantGradient S.bracket B (fun y => curvature S B y 0 1) x‖ +
        2 * ((2 + 4 * C + C ^ 2) * (K * t ^ (-((2 + κ) / 2))) +
          C * (K * t ^ (-(κ / 2))) * twoFormNorm (curvature S B x)) := by
  intro C M
  obtain ⟨hCurv, hGrad⟩ := weighted_curvature_add_comparison S hB hu ht hK hSmall h₀ h₁ h₂
  refine ⟨hCurv, norm_oneForm_le_of_component_norm_le_add _ _ ?_ (fun i => ?_)⟩
  · dsimp [C]
    unfold twoFormNorm
    positivity
  · have h := hGrad i
    rw [twoFormNorm_covDTwoForm_curvature_eq_norm, twoFormNorm_covDTwoForm_curvature_eq_norm,
      add_assoc] at h
    exact h

/-- Smooth gauge transport preserves the full covariant gradient norm of
curvature in the two-dimensional curvature carrier. -/
theorem YMHSetting.norm_covariantGradient_curvature_matrixGaugeActionConn
    (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G) (hg : IsSmoothGauge S g)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj)) (x : Torus2) :
    let M := S.matrixGaugeActionConn g A
    ‖covariantGradient S.bracket M (fun y => curvature S M y 0 1) x‖ =
      ‖covariantGradient S.bracket A (fun y => curvature S A y 0 1) x‖ := by
  intro M
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (congrFun (S.covDTwoForm_curvature_matrixGaugeActionConn g hg hA i x) 0) 1
  change covD S.bracket M i (fun y => curvature S M y 0 1) x =
    S.matrixAdjointOperator (g x) (covD S.bracket A i (fun y => curvature S A y 0 1) x) at h
  change ‖covD S.bracket M i (fun y => curvature S M y 0 1) x‖ ^ 2 =
    ‖covD S.bracket A i (fun y => curvature S A y 0 1) x‖ ^ 2
  rw [h, S.norm_matrixAdjointOperator_apply]

/-- The prescribed-horizon smallness assumption also bounds the doubled
linear size used in the curvature comparison. -/
theorem two_mul_roughSize_rpow_le_one
    (S : YMHSetting n 𝔤 V) {T Cstar C₀ κ K : ℝ} (hκ : κ < 1) (hCstar : 0 ≤ Cstar)
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
    (hSmall : (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal *
      T ^ ((1 - κ) / 2) * K ≤ 1 / 10000)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    t ^ ((1 - κ) / 2) * (2 * K) ≤ 1 := by
  have hFinite := gronwallPertLoss_ne_top_of_isYMFlowOn S (C₀ := C₀) hT hB
  have hOne : 1 ≤ gronwallPertLoss S C₀ T B 2 :=
    (one_le_gronwallFactor hC₀ (fun t => curvature S (B t)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 2)
  have hM : 1 ≤ (gronwallPertLoss S C₀ T B 2).toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hFinite hOne
  have hC : 1 ≤ (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal :=
    hM.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg (by linarith))
  have hExp : 0 ≤ (1 - κ) / 2 := by linarith
  have hPow := Real.rpow_le_rpow ht.1.le ht.2 hExp
  have hScaled : t ^ ((1 - κ) / 2) * K ≤ 1 / 10000 := calc
    _ ≤ T ^ ((1 - κ) / 2) * K := mul_le_mul_of_nonneg_right hPow hK
    _ ≤ (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal *
        T ^ ((1 - κ) / 2) * K :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (Real.rpow_nonneg hT.le _) hC) hK
    _ ≤ _ := hSmall
  calc
    t ^ ((1 - κ) / 2) * (2 * K) = 2 * (t ^ ((1 - κ) / 2) * K) := by ring
    _ ≤ 1 := by linarith

/-- The actual running weighted jets give the pointwise curvature and full
covariant gradient comparison for the same connection after its terminal gauge. -/
theorem YMHSetting.pointwise_curvature_bounds_of_running_weighted_jets
    (S : YMHSetting n 𝔤 V) {T Cstar C₀ κ K : ℝ}
    (hT : 0 < T) (hκ : κ < 1) (hCstar : 0 ≤ Cstar) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    {B u : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hg : ∀ t ∈ Ioc 0 T, IsSmoothGauge S (g t))
    (A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))))
    (H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))))
    (hRun : ∀ s, ‖(A s, D s, H s)‖ ≤ 2 * K)
    (hJets : ∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
      A s x = (s : ℝ) ^ (κ / 2) • u s x ∧
      (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
        covD S.bracket (B s) j (fun y => u s y i) x) ∧
      ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
        covariantHessianOneForm S.bracket (B s) (u s) x i j k)
    (hSmall : (Cstar + 1) * (gronwallPertLoss S C₀ T B 2).toReal *
      T ^ ((1 - κ) / 2) * K ≤ 1 / 10000) :
    ∀ t ∈ Ioc 0 T, ∀ x,
      let C := ‖S.bracket.toContinuousBilinearMap‖
      let B_g := S.matrixGaugeActionConn (g t) (B t + u t)
      twoFormNorm (curvature S B_g x) ≤
        twoFormNorm (curvature S (B t) x) + (2 + C) * ((2 * K) * t ^ (-((1 + κ) / 2))) ∧
      ‖covariantGradient S.bracket B_g (fun y => curvature S B_g y 0 1) x‖ ≤
        ‖covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x‖ +
          2 * ((2 + 4 * C + C ^ 2) * ((2 * K) * t ^ (-((2 + κ) / 2))) +
            C * ((2 * K) * t ^ (-(κ / 2))) * twoFormNorm (curvature S (B t) x)) := by
  intro t ht x C B_g
  let s : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2⟩
  obtain ⟨hA, hD, hH⟩ := hJets s ht.1 x
  have h₀ : t ^ (κ / 2) * ‖u t x‖ ≤ 2 * K := by
    have h := ((A s).norm_coe_le_norm x).trans ((norm_fst_le (A s, D s, H s)).trans (hRun s))
    rwa [hA, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
  have h₁ (i j : Fin 2) :
      t ^ ((1 + κ) / 2) * ‖covD S.bracket (B t) i (fun y => u t y j) x‖ ≤ 2 * K := by
    have hx := (PiLp.norm_apply_le (D s x j) i).trans (PiLp.norm_apply_le (D s x) j)
    have h := hx.trans (((D s).norm_coe_le_norm x).trans
      ((norm_fst_le (D s, H s)).trans ((norm_snd_le (A s, D s, H s)).trans (hRun s))))
    rwa [hD j i, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
  have h₂ (i j k : Fin 2) : t ^ ((2 + κ) / 2) *
      ‖covD S.bracket (B t) i (covD S.bracket (B t) j (fun y => u t y k)) x‖ ≤ 2 * K := by
    have hx := (PiLp.norm_apply_le (H s x k j) i).trans
      ((PiLp.norm_apply_le (H s x k) j).trans (PiLp.norm_apply_le (H s x) k))
    have h := hx.trans (((H s).norm_coe_le_norm x).trans
      ((norm_snd_le (D s, H s)).trans ((norm_snd_le (A s, D s, H s)).trans (hRun s))))
    rw [hH k j i, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
    have hExp : (2 + κ) / 2 = 1 + κ / 2 := by ring
    rw [hExp]
    exact h
  have hBs : ContDiff ℝ 2 (B t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
  have hus : ContDiff ℝ 2 (u t ∘ torusProj) := (contDiff_torusLift_slice hu ht).of_le (by simp)
  have hsum : ContDiff ℝ 2 ((B t + u t) ∘ torusProj) := hBs.add hus
  have hPos := two_mul_roughSize_rpow_le_one S hκ hCstar hC₀ hK hT hB hSmall ht
  obtain ⟨hCurv, hGrad⟩ := weighted_curvature_gradient_add_comparison S hBs hus ht.1
    (mul_nonneg (by norm_num) hK) hPos h₀ h₁ h₂
  refine ⟨?_, ?_⟩
  · change twoFormNorm (curvature S (S.matrixGaugeActionConn (g t) (B t + u t)) x) ≤ _
    rw [S.twoFormNorm_curvature_matrixGaugeActionConn (g t) (hg t ht)
      (hsum.differentiable (by simp))]
    exact hCurv
  · change ‖covariantGradient S.bracket (S.matrixGaugeActionConn (g t) (B t + u t))
      (fun y => curvature S (S.matrixGaugeActionConn (g t) (B t + u t)) y 0 1) x‖ ≤ _
    rw [S.norm_covariantGradient_curvature_matrixGaugeActionConn (g t) (hg t ht) hsum]
    exact hGrad

private theorem continuous_curvature_and_gradient (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj)) :
    Continuous (fun x => curvature S A x 0 1) ∧
      Continuous (covariantGradient S.bracket A (fun x => curvature S A x 0 1)) := by
  have hF := contDiff_curvature S (m := 1) hA 0 1
  refine ⟨continuous_of_continuous_comp_torusProj hF.continuous, ?_⟩
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
  refine continuous_pi fun i => continuous_of_continuous_comp_torusProj ?_
  exact (contDiff_covD_comp_torusProj S.bracket (m := 0) (hA.of_le (by simp))
    (by simpa only [zero_add] using hF) i).continuous

private theorem eLpNorm_le_add_const_add_mul
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : Torus2 → E} {g : Torus2 → F} {h : Torus2 → G}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hBound : ∀ x, ‖f x‖ ≤ ‖g x‖ + a + b * ‖h x‖) :
    eLpNorm f p volume ≤ eLpNorm g p volume +
      ENNReal.ofReal a * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
      ENNReal.ofReal b * eLpNorm h p volume := by
  let gNorm (x : Torus2) := ‖g x‖
  let hNorm (x : Torus2) := ‖h x‖
  let c : Torus2 → ℝ := a • (fun _ => (1 : ℝ))
  have hMajor : eLpNorm f p volume ≤ eLpNorm (gNorm + c + b • hNorm) p volume :=
    eLpNorm_mono_real hf.aestronglyMeasurable fun x => by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, c, gNorm, hNorm] using hBound x
  have hTri := (eLpNorm_add_le (f := gNorm + c) (g := b • hNorm) (μ := volume) hp).trans
    (add_le_add (eLpNorm_add_le (f := gNorm) (g := c) (μ := volume) hp) le_rfl)
  apply hMajor.trans (hTri.trans_eq ?_)
  dsimp only [gNorm, hNorm, c]
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hg.aestronglyMeasurable,
    eLpNorm_norm _ hh.aestronglyMeasurable, ← ofReal_norm, ← ofReal_norm,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- The pointwise comparison implies the spatial curvature norm bounds,
including both (L^2) and (L^infty). The norm of the constant function
accounts for the torus volume. -/
theorem eLpNorm_curvature_bounds_of_pointwise (S : YMHSetting n 𝔤 V)
    {B M : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hM : ContDiff ℝ 2 (M ∘ torusProj)) {e₀ e₁ e₂ : ℝ}
    (h₀ : 0 ≤ e₀) (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (hCurv : ∀ x, twoFormNorm (curvature S M x) ≤ twoFormNorm (curvature S B x) + e₀)
    (hGrad : ∀ x,
      ‖covariantGradient S.bracket M (fun y => curvature S M y 0 1) x‖ ≤
        ‖covariantGradient S.bracket B (fun y => curvature S B y 0 1) x‖ +
          e₁ + e₂ * twoFormNorm (curvature S B x)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let F_B (x : Torus2) := curvature S B x 0 1
    let F_M (x : Torus2) := curvature S M x 0 1
    let c := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
    eLpNorm F_M p volume ≤ eLpNorm F_B p volume + ENNReal.ofReal e₀ * c ∧
    eLpNorm (covariantGradient S.bracket M F_M) p volume ≤
      eLpNorm (covariantGradient S.bracket B F_B) p volume +
        ENNReal.ofReal e₁ * c + ENNReal.ofReal e₂ * eLpNorm F_B p volume := by
  intro F_B F_M c
  obtain ⟨hFB, hDB⟩ := continuous_curvature_and_gradient S hB
  obtain ⟨hFM, hDM⟩ := continuous_curvature_and_gradient S hM
  refine ⟨?_, ?_⟩
  · have h := eLpNorm_le_add_const_add_mul hFM hFB hFB hp h₀ (le_refl (0 : ℝ)) fun x => by
      simpa only [twoFormNorm_curvature_eq_norm, zero_mul, add_zero] using hCurv x
    simpa only [ENNReal.ofReal_zero, zero_mul, add_zero] using h
  · exact eLpNorm_le_add_const_add_mul hDM hDB hFB hp h₁ h₂ fun x => by
      simpa only [twoFormNorm_curvature_eq_norm] using hGrad x

/-- Compare the spatial norms of the differentiated curvature separately
in each direction and then sum, preserving the coefficient of the background. -/
theorem sum_eLpNorm_covariantCurvatureDirections_le_of_weighted_jets (S : YMHSetting n 𝔤 V)
    {B u : Torus2 → OneFormVal 𝔤} (hB : ContDiff ℝ 2 (B ∘ torusProj))
    (hu : ContDiff ℝ 2 (u ∘ torusProj)) {g : Torus2 → S.G} (hg : IsSmoothGauge S g)
    (hM : ContDiff ℝ 2 ((S.matrixGaugeActionConn g (B + u)) ∘ torusProj))
    {t κ K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hSmall : t ^ ((1 - κ) / 2) * K ≤ 1)
    (h₀ : ∀ x, t ^ (κ / 2) * ‖u x‖ ≤ K)
    (h₁ : ∀ x i j, t ^ ((1 + κ) / 2) * ‖covD S.bracket B i (fun y => u y j) x‖ ≤ K)
    (h₂ : ∀ x i j k, t ^ ((2 + κ) / 2) *
      ‖covD S.bracket B i (covD S.bracket B j (fun y => u y k)) x‖ ≤ K)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let C := ‖S.bracket.toContinuousBilinearMap‖
    let M := S.matrixGaugeActionConn g (B + u)
    let F_B (x : Torus2) := curvature S B x 0 1
    let F_M (x : Torus2) := curvature S M x 0 1
    let d₁ := (2 + 4 * C + C ^ 2) * (K * t ^ (-((2 + κ) / 2)))
    let d₂ := C * (K * t ^ (-(κ / 2)))
    ∑ i : Fin 2, eLpNorm (covD S.bracket M i F_M) p volume ≤
      (∑ i : Fin 2, eLpNorm (covD S.bracket B i F_B) p volume) +
        2 * (ENNReal.ofReal d₁ * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
          ENNReal.ofReal d₂ * eLpNorm F_B p volume) := by
  intro C M F_B F_M d₁ d₂
  obtain ⟨hFB, hDB⟩ := continuous_curvature_and_gradient S hB
  obtain ⟨_, hDM⟩ := continuous_curvature_and_gradient S hM
  have hC : 0 ≤ C := norm_nonneg S.bracket.toContinuousBilinearMap
  have hBs : ContDiff ℝ 2 ((B + u) ∘ torusProj) := hB.add hu
  let E := ENNReal.ofReal d₁ * eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume +
    ENNReal.ofReal d₂ * eLpNorm F_B p volume
  have hP (i : Fin 2) : eLpNorm (covD S.bracket M i F_M) p volume ≤
      eLpNorm (covD S.bracket B i F_B) p volume + E := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    have hm : Continuous (covD S.bracket M i F_M) := P.continuous.comp hDM
    have hb : Continuous (covD S.bracket B i F_B) := P.continuous.comp hDB
    have h := eLpNorm_le_add_const_add_mul hm hb hFB hp
      (a := d₁) (b := d₂) (by positivity) (by positivity) (fun x => by
        have hw := (weighted_curvature_add_comparison S hB hu ht hK hSmall
          (h₀ x) (h₁ x) (h₂ x)).2 i
        have hg' := S.twoFormNorm_covDTwoForm_curvature_matrixGaugeActionConn g hg hBs i x
        rw [twoFormNorm_covDTwoForm_curvature_eq_norm,
          twoFormNorm_covDTwoForm_curvature_eq_norm] at hg'
        rw [twoFormNorm_covDTwoForm_curvature_eq_norm,
          twoFormNorm_covDTwoForm_curvature_eq_norm, twoFormNorm_curvature_eq_norm] at hw
        change ‖covD S.bracket M i F_M x‖ = _ at hg'
        rw [hg']
        exact hw)
    simpa only [E, ← add_assoc] using h
  calc
    _ ≤ ∑ i : Fin 2, (eLpNorm (covD S.bracket B i F_B) p volume + E) :=
      Finset.sum_le_sum fun i _ => hP i
    _ = _ := by
      change (∑ i : Fin 2, (eLpNorm (covD S.bracket B i F_B) p volume + E)) = _ + 2 * E
      simp only [Fin.sum_univ_two]
      ring

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

namespace YMHSetting

/-- Internal (#100; H7 measurable preparation). Retain the flat mild history and represented
perturbation trace for the trajectory used in the curvature bounds. -/
theorem exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon_with_flatMildJet_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ} (hT₀ : 0 < T₀), T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤},
      IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal *
      T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤),
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        HasBackgroundRoughFlatMildJet_internal S κ T₀ hT₀ B u₀ (fun t => u t) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        IsContNegHolderOn (-κ) (Icc 0 T₀) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 T₀) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T₀ ∧
        (∀ s ∈ Ioc 0 T₀, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 T₀, IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ T₀ B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        (∀ x, g T₀ x = 1) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
          (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T₀) t) ∧
        (∀ t ∈ Icc 0 T₀, IsHolderGauge S (1 - κ) (g t)) ∧
        (∀ t ∈ Icc 0 T₀, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T₀] t) (𝓝 0)) ∧
        IsYMFlowOn S (Ioc 0 T₀) B_g ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, HasDerivWithinAt (fun s => B_g s x)
          (-covDivCurvature S (B_g t) x) (Ioc 0 T₀) t) ∧
        ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T₀) Z ∧
        IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
        (∀ t ∈ Ioc 0 T₀, IsRepresentedBy (Z t) (B_g t)) ∧
        ∀ t ∈ Ioc 0 T₀,
          let c := ‖S.bracket.toContinuousBilinearMap‖
          let e₀ := (2 + c) * ((2 * Kv) * t ^ (-((1 + κ) / 2)))
          let e₁ := 2 * ((2 + 4 * c + c ^ 2) * ((2 * Kv) * t ^ (-((2 + κ) / 2))))
          let e₂ := 2 * (c * ((2 * Kv) * t ^ (-(κ / 2))))
          let F₀ (x : Torus2) := curvature S (B t) x 0 1
          let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
          let D₀ := covariantGradient S.bracket (B t) F₀
          let D₁ := covariantGradient S.bracket (B_g t) F₁
          (∀ x, ‖F₁ x‖ ≤ ‖F₀ x‖ + e₀ ∧ ‖D₁ x‖ ≤ ‖D₀ x‖ + e₁ + e₂ * ‖F₀ x‖) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            let vₚ := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
            eLpNorm F₁ p volume ≤ eLpNorm F₀ p volume + ENNReal.ofReal e₀ * vₚ ∧
            eLpNorm D₁ p volume ≤ eLpNorm D₀ p volume +
              ENNReal.ofReal e₁ * vₚ + ENNReal.ofReal e₂ * eLpNorm F₀ p volume := by
  obtain ⟨Cstar, hCstar, hSolve⟩ :=
    runningJet_classical_firstExit_on_prescribed_horizon_with_flatMildJet_internal S hκ hκ'
  refine ⟨Cstar, hCstar, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨u, W, G, A, D, H, X, hFlat, hu, hPDE, hX₀, _, hRun, _, hJets, hW, hW₀, hG, hInt,
    hForce, hMild, hRemainder, hRunning⟩ :=
    hSolve hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨g, hg, hEnd, hODE, hHolder, hCont⟩ :=
    S.exists_backgroundTerminalGauge_with_littleHolderTrace hT₀ hT₁ hκ hκ'
      (B := B) (u := fun t => u t) hB.1 hu A D H X hX₀
      (fun s => hRun s s ⟨s.2.1, le_rfl⟩) (fun s hs x => (hJets s hs x).2)
  have hYM := S.isYMFlowOn_matrixGaugeActionConn_of_background_ode
    (B := B) (u := fun t => u t) (g := g) hB.1 hu hg hPDE hODE
  have h0 : (0 : ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hT₀.le⟩
  obtain ⟨B₀, hB₀, Z, hZ, hInitial, hRepZ⟩ := S.exists_backgroundGaugeAction_negHolderTrace
    (B := B) (u := fun t => u t) (g := g) hT₀ hκ hB.1 hu hg (hHolder 0 h0) (hCont 0 h0)
      hW (fun t ht => (hMild t ht).1)
  rw [hW₀] at hInitial
  have hSize (s : Icc (0 : ℝ) T₀) : ‖(A s, D s, H s)‖ ≤ 2 * Kv :=
    (hRun s s ⟨s.2.1, le_rfl⟩).trans (hRunning s s.2).1.le
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T₀) : IsSmoothGauge S (g t) :=
    contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hg ht
  have hPointwise := S.pointwise_curvature_bounds_of_running_weighted_jets hT₀
    (hκ'.trans (by norm_num)) hCstar ((by positivity : 0 ≤
      108 * ‖S.bracket.toContinuousBilinearMap‖).trans hC₀) hKv.le
    (B := B) (u := fun t => u t) (g := g) hB hu hSmooth A D H hSize hJets hSmall
  refine ⟨u, W, G, g, B₀, Z, hFlat, hu, hW, hW₀, hG, hInt, hForce, hMild, hRemainder, hg,
    hEnd, hODE, hHolder, hCont, hYM, (fun t ht x => hasDerivWithinAt_YMFlow_Ioc S hYM ht x),
    hB₀, hZ, hInitial, hRepZ, ?_⟩
  intro t ht c e₀ e₁ e₂ F₀ F₁ D₀ D₁
  have hCurv (x : Torus2) :
      twoFormNorm (curvature S (S.matrixGaugeActionConn (g t) (B t + ⇑(u t))) x) ≤
        twoFormNorm (curvature S (B t) x) + e₀ := (hPointwise t ht x).1
  have hGrad (x : Torus2) : ‖D₁ x‖ ≤
      ‖D₀ x‖ + e₁ + e₂ * twoFormNorm (curvature S (B t) x) := by
    simpa only [D₁, D₀, e₁, e₂, F₁, F₀, c, mul_add, mul_assoc, add_assoc]
      using (hPointwise t ht x).2
  refine ⟨fun x => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · simpa only [twoFormNorm_curvature_eq_norm] using hCurv x
  · simpa only [twoFormNorm_curvature_eq_norm] using hGrad x
  · have hBslice : ContDiff ℝ 2 (B t ∘ torusProj) :=
      (contDiff_torusLift_slice hB.1 (Ioc_subset_Icc_self ht)).of_le (by simp)
    have hGs : ContDiff ℝ 2
        (S.matrixGaugeActionConn (g t) (B t + ⇑(u t)) ∘ torusProj) :=
      (contDiff_torusLift_slice (f := fun s => S.matrixGaugeActionConn (g s) (B s + ⇑(u s)))
        (m := (⊤ : ℕ∞)) hYM.1 ht).of_le (by simp)
    have htPos : 0 < t := ht.1
    exact eLpNorm_curvature_bounds_of_pointwise S hBslice hGs
      (by dsimp [e₀, c]; positivity) (by dsimp [e₁, c]; positivity)
      (by dsimp [e₂, c]; positivity) hCurv hGrad hp

end YMHSetting

/-- The prescribed Yang–Mills trajectory carries the pointwise and spatial
norm comparisons for curvature and its first covariant derivative. -/
theorem YMHSetting.exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon
    (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤},
      IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal *
      T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ g : ℝ → Torus2 → S.G,
      ∃ B₀ : C(Torus2, OneFormVal 𝔤),
      ∃ Z : ℝ → TestDual (OneFormVal 𝔤),
        let B_g (t : ℝ) := S.matrixGaugeActionConn (g t) (B t + ⇑(u t))
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        IsContNegHolderOn (-κ) (Icc 0 T₀) W ∧ W 0 = u₀ ∧
        ContinuousOn G (Ioc 0 T₀) ∧ IntervalIntegrable (fun s => ‖G s‖) volume 0 T₀ ∧
        (∀ s ∈ Ioc 0 T₀, ∀ x, G s x = backgroundDeturckForce S (B s) (u s) x) ∧
        (∀ t ∈ Ioc 0 T₀, IsRepresentedBy (W t) (u t) ∧
          ContDiff ℝ 2 (u t ∘ torusProj) ∧ ∀ x,
            u t x - v t x = ∫ s in 0..t, ∫ y, q s y t x (G s y)) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x : Torus2,
          let R := 12 * (Cstar * (gronwallPertLoss S C₀ T₀ B 2).toReal) *
            t ^ ((1 - κ) / 2) * Kv ^ 2
          t ^ (κ / 2) * ‖u t x - v t x‖ ≤ R ∧
          t ^ ((1 + κ) / 2) *
            ‖covariantGradientOneForm S.bracket (B t) (fun y => u t y - v t y) x‖ ≤ R ∧
          t ^ (κ / 2) * (t *
            ‖covariantHessianOneForm S.bracket (B t) (fun y => u t y - v t y) x‖) ≤ R) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
          (Ioc 0 T₀ ×ˢ univ) ∧
        (∀ x, g T₀ x = 1) ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
          (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T₀) t) ∧
        (∀ t ∈ Icc 0 T₀, IsHolderGauge S (1 - κ) (g t)) ∧
        (∀ t ∈ Icc 0 T₀, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T₀] t) (𝓝 0)) ∧
        IsYMFlowOn S (Ioc 0 T₀) B_g ∧
        (∀ t ∈ Ioc 0 T₀, ∀ x, HasDerivWithinAt (fun s => B_g s x)
          (-covDivCurvature S (B_g t) x) (Ioc 0 T₀) t) ∧
        ⇑B₀ = B 0 ∧ IsContNegHolderOn (-κ) (Icc 0 T₀) Z ∧
        IsGaugeActionConn S κ (g 0) (torusContinuousTestDual B₀ + u₀) (Z 0) ∧
        (∀ t ∈ Ioc 0 T₀, IsRepresentedBy (Z t) (B_g t)) ∧
        ∀ t ∈ Ioc 0 T₀,
          let c := ‖S.bracket.toContinuousBilinearMap‖
          let e₀ := (2 + c) * ((2 * Kv) * t ^ (-((1 + κ) / 2)))
          let e₁ := 2 * ((2 + 4 * c + c ^ 2) * ((2 * Kv) * t ^ (-((2 + κ) / 2))))
          let e₂ := 2 * (c * ((2 * Kv) * t ^ (-(κ / 2))))
          let F₀ (x : Torus2) := curvature S (B t) x 0 1
          let F₁ (x : Torus2) := curvature S (B_g t) x 0 1
          let D₀ := covariantGradient S.bracket (B t) F₀
          let D₁ := covariantGradient S.bracket (B_g t) F₁
          (∀ x, ‖F₁ x‖ ≤ ‖F₀ x‖ + e₀ ∧ ‖D₁ x‖ ≤ ‖D₀ x‖ + e₁ + e₂ * ‖F₀ x‖) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p →
            let vₚ := eLpNorm (fun _ : Torus2 => (1 : ℝ)) p volume
            eLpNorm F₁ p volume ≤ eLpNorm F₀ p volume + ENNReal.ofReal e₀ * vₚ ∧
            eLpNorm D₁ p volume ≤ eLpNorm D₀ p volume +
              ENNReal.ofReal e₁ * vₚ + ENNReal.ofReal e₂ * eLpNorm F₀ p volume := by
  obtain ⟨Cstar, hCstar, hSolve⟩ :=
    S.exists_rough_yangMills_with_curvature_bounds_on_prescribed_horizon_with_flatMildJet_internal
      hκ hκ'
  refine ⟨Cstar, hCstar, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨u, W, G, g, B₀, Z, _, h⟩ :=
    hSolve hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  exact ⟨u, W, G, g, B₀, Z, h⟩

end YangMillsGlobal

end
