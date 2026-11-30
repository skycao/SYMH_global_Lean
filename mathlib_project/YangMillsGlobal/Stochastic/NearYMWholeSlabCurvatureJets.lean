/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatKernelCurv
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.ContinuationBounds
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Heat.CurvatureHeatEvolution
import YangMillsGlobal.Heat.CovariantRegularity
import YangMillsGlobal.Heat.HigherCovariantKernelGradients
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.CurvatureGradientLocalization
import YangMillsGlobal.Heat.CovariantIntegralCalculus
import YangMillsGlobal.Heat.StationaryMehlerQuadraticError
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.Heat.CovariantDuhamelIBP
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.BackwardKernelEquation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartCurvatureSup
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.LocalTheory.CurvaturePointwise
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Real

/-! # Local smoothing of the curvature derivative of a Yang–Mills flow -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology ContDiff

namespace YangMillsGlobal

universe u

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Kern" => ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn

open Proofs

/-- Internal (#98; TeX L2209). The spacetime Hilbert norm of the curvature derivative,
written using the two-dimensional codifferential identity. -/
@[expose] noncomputable def nearYMWholeSlab_dissipation
    (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn) (a b : ℝ) : ℝ :=
  Real.sqrt (∫ s in Ioc a b, ∫ x : Torus2, ‖covDivCurvature S (B s) x‖ ^ 2)

private theorem curvature_le_on_slab (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {T a M : ℝ} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ha : 0 ≤ a) (haT : a < T) (hM : 0 ≤ M)
    (hF : ∀ x : Torus2, ‖curvature S (B a) x 0 1‖ ≤ M) :
    ∀ r ∈ Icc a T, ∀ x : Torus2, ‖curvature S (B r) x 0 1‖ ≤ M := by
  have hShift : IsYMFlowOn S (Icc 0 (T - a)) (fun r => B (a + r)) :=
    (hB.comp_const_add a).mono fun r hr =>
      show a + r ∈ Icc 0 T from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hSq := hShift.norm_sq_curvature_le S (sub_pos.mpr haT) (M := M ^ 2)
    (fun x => by simpa only [add_zero] using pow_le_pow_left₀ (norm_nonneg _) (hF x) 2)
  intro r hr x
  have h := hSq (r - a) ⟨sub_nonneg.mpr hr.1, sub_le_sub_right hr.2 a⟩ x
  rw [show a + (r - a) = r by ring] at h
  exact (sq_le_sq₀ (norm_nonneg _) hM).mp h

private theorem curvature_integrated_sup_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {T s t M : ℝ}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hM : ∀ r ∈ Icc s t, ∀ x : Torus2, ‖curvature S (B r) x 0 1‖ ≤ M) :
    (∫ r in s..t, ⨆ x : Torus2, ‖curvature S (B r) x 0 1‖) ≤ M * (t - s) := by
  have hF := (isClassicalSolOn_curvature01 S hs hst ht hB).1
  let H : C(Icc s t × Torus2, 𝔤) :=
    ⟨fun p => curvature S (B p.1) p.2 0 1, continuous_torusLift_slab
      (f := fun r x => curvature S (B r) x 0 1) hF.continuousOn⟩
  have hc : ContinuousOn (fun r => ⨆ x : Torus2, ‖curvature S (B r) x 0 1‖) (Icc s t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact H.curry.continuous.norm.congr fun r => ContinuousMap.norm_eq_iSup_norm (H.curry r)
  calc
    _ ≤ ∫ _ in s..t, M := intervalIntegral.integral_mono_on hst.le
      (hc.intervalIntegrable_of_Icc hst.le) (intervalIntegrable_const)
      (fun r hr => ciSup_le (hM r hr))
    _ = _ := by simp [smul_eq_mul, mul_comm]

private theorem sqrt_integral_sq_eq_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {f : Torus2 → E} (hf : Continuous f) :
    ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2)) = eLpNorm f 2 volume := by
  have hf₂ : MemLp f 2 volume := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [hf₂.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two]

private theorem kernel_spatialL2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ℝ} (hs : 0 < s) {L : ℝ} (hL : 0 < L)
    {k : Torus2 → Torus2 → E →L[ℝ] E}
    (hk : Continuous (fun z : Torus2 × Torus2 => k z.1 z.2))
    (hkle : ∀ y x, ‖k y x‖ ≤ L * torusHeatKernel s (x - y))
    {f g : Torus2 → E} (hf : Continuous f) (hg : Continuous g)
    (hrep : ∀ x, g x = ∫ y, k y x (f y)) :
    Real.sqrt (∫ x, ‖g x‖ ^ 2) ≤ L * Real.sqrt (∫ y, ‖f y‖ ^ 2) := by
  let k' (y x : Torus2) := L⁻¹ • k y x
  have hk' : Continuous (fun z : Torus2 × Torus2 => k' z.1 z.2) :=
    (continuous_const : Continuous (fun _ : Torus2 × Torus2 => L⁻¹)).smul hk
  have hbound (y x : Torus2) : ‖k' y x‖ ≤ torusHeatKernel s (x - y) := by
    dsimp only [k']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact (mul_le_mul_of_nonneg_left (hkle y x) (inv_nonneg.mpr hL.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul])
  have h := eLpNorm_integral_le_of_norm_le_torusHeatKernel hs hk' hbound
    (⟨f, hf⟩ : C(Torus2, E)) (q := 2) (by norm_num)
  have hEq : (fun x => ∫ y, k' y x (f y)) = L⁻¹ • g := by
    funext x
    change (∫ y, k' y x (f y)) = L⁻¹ • g x
    rw [hrep x]
    simp only [k', smul_apply, integral_smul]
  change eLpNorm (fun x => ∫ y, k' y x (f y)) 2 volume ≤ eLpNorm f 2 volume at h
  rw [hEq, eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hL.le)] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hL.le, sqrt_integral_sq_eq_eLpNorm hf, sqrt_integral_sq_eq_eLpNorm hg]
  calc
    _ = ENNReal.ofReal L * (ENNReal.ofReal L⁻¹ * eLpNorm g 2 volume) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h

private theorem curvature_shortSlab_zeroth_bounds (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) {s t M : ℝ} (hst : s < t) (hM : 0 ≤ M)
    (hF : ∀ r ∈ Ioc s t, ∀ x : Torus2, ‖curvature S (B r) x 0 1‖ ≤ M) :
    let F := fun r => curvature S (B r)
    twoFormL1LinfNorm F s t ≤ ENNReal.ofReal ((t - s) * M) ∧
      curvNorm S B F s t 0 ≤ ENNReal.ofReal (2 * ((t - s) * M)) := by
  intro F
  let δ := t - s
  let f (r : ℝ) := ⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (F r x))
  have hδ : 0 < δ := sub_pos.mpr hst
  have hf (r : ℝ) (hr : r ∈ Ioc s t) : f r ≤ ENNReal.ofReal M :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (by
      simpa only [F, twoFormNorm_curvature_eq_norm] using hF r hr x)
  have hInt {g : ℝ → ℝ≥0∞} {L : ℝ} (hL : 0 ≤ L)
      (hg : ∀ r ∈ Ioc s t, g r ≤ ENNReal.ofReal L) :
      (∫⁻ r in Ioc s t, g r) ≤ ENNReal.ofReal (L * δ) := calc
    _ ≤ ∫⁻ _ in Ioc s t, ENNReal.ofReal L := setLIntegral_mono' measurableSet_Ioc hg
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul hL]
  have hOne : (∫⁻ r in Ioc s t, f r) ≤ ENNReal.ofReal (δ * M) := by
    simpa only [mul_comm M] using hInt hM hf
  refine ⟨by simpa only [twoFormL1LinfNorm_eq_Ioc, f] using hOne, ?_⟩
  have hWords : covariantDerivativeWords 0 = [[]] := rfl
  rw [curvNorm_eq_Ioc, Finset.sum_range_one, hWords]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_zero, zero_add, zero_div, weightedTwoFormSup, Real.rpow_zero, ENNReal.ofReal_one,
    one_mul]
  change ((∫⁻ r in Ioc s t, (ENNReal.ofReal ((r - s) ^ (1 / 2 : ℝ)) * f r) ^ (2 : ℝ)) ^
    (1 / 2 : ℝ)) + (∫⁻ r in Ioc s t, f r) ≤ _
  simp only [← Real.sqrt_eq_rpow]
  let L := Real.sqrt δ * M
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hM
  have hTwo : (∫⁻ r in Ioc s t, (ENNReal.ofReal (Real.sqrt (r - s)) * f r) ^ (2 : ℝ)) ≤
      ENNReal.ofReal (L ^ 2 * δ) := by
    apply hInt (sq_nonneg L)
    intro r hr
    rw [ENNReal.ofReal_pow hL, ← ENNReal.rpow_two, ENNReal.ofReal_mul (Real.sqrt_nonneg δ)]
    exact ENNReal.rpow_le_rpow (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (sub_le_sub_right hr.2 s))) (hf r hr))
      (by norm_num)
  have hRoot : (ENNReal.ofReal (L ^ 2 * δ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (δ * M) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg L) hδ.le) (by norm_num),
      ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    congr 1
    dsimp only [L]
    calc
      Real.sqrt δ * M * Real.sqrt δ = (Real.sqrt δ) ^ 2 * M := by ring
      _ = _ := by rw [Real.sq_sqrt hδ.le]
  exact (add_le_add ((ENNReal.rpow_le_rpow hTwo (by norm_num)).trans_eq hRoot) hOne).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul])

private theorem curvature_word_component
    (act : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤) {A : Torus2 → Conn}
    (hA : ContDiff ℝ ∞ (A ∘ torusProj))
    {f : Torus2 → Conn} (hf : ContDiff ℝ ∞ (f ∘ torusProj))
    (w : List (Fin 2)) (i : Fin 2) (x : Torus2) :
    covariantDerivativeWord (oneFormAct act) A f w x i =
      covariantDerivativeWord act A (fun z => f z i) w x := by
  have hSmooth (w' : List (Fin 2)) :
      ContDiff ℝ ∞ (covariantDerivativeWord (oneFormAct act) A f w' ∘ torusProj) := by
    induction w' with
    | nil => exact hf
    | cons j w' ih => exact contDiff_covD_comp_torusProj _ hA (by simpa using ih) j
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    let g := covariantDerivativeWord (oneFormAct act) A f w
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
    change torusPartial j g x i + act (A x j) (g x i) =
      covD act A j (covariantDerivativeWord act A (fun z => f z i) w) x
    rw [← funext ih]
    change P (torusPartial j g x) + _ = torusPartial j (fun z => P (g z)) x + _
    rw [torusPartial_clm_comp P ((hSmooth w).of_le (by simp))]

private theorem curvature_word_integral (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → Conn} {q : Kern} {T s t : ℝ}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (hB : ContDiff ℝ ∞ (B t ∘ torusProj)) {f : Torus2 → Conn}
    (hf : ContDiff ℝ ∞ (f ∘ torusProj)) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord (oneFormAct S.bracket) (B t) (fun z => ∫ y, q s y t z (f y)) w x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x (f y) := by
  have hSq : IsPositiveGapSmooth q T := hq.1
  have hJoint : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q s (torusProj p.1) t (torusProj p.2) (f (torusProj p.1))) :=
    (hSq.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hs, hst, ht⟩)).clm_apply (hf.comp contDiff_fst)
  rw [covariantDerivativeWord_integral_of_joint_contDiff _ hB hJoint w x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hSlice : ContDiff ℝ ∞ (q s y t ∘ torusProj) := by
    obtain ⟨v, rfl⟩ := torusProj_surjective y
    exact hSq.comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (fun _ => ⟨hs, hst, ht⟩)
  exact (covariantDerivativeKernelWord_apply_of_contDiff _ hB hSlice w x (f y)).symm

private theorem gaussian_row_L2_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {δ c L : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hL : 0 ≤ L) (j : ℕ) (x : Torus2)
    {f : Torus2 → E} (hf : Continuous f) {k : Torus2 → E →L[ℝ] E}
    (hk : ∀ y, ‖k y‖ ≤ L * (δ ^ (-((j : ℝ) + 2) / 2) *
      Real.exp (-(c * dist x y ^ 2 / δ)))) :
    ‖∫ y, k y (f y)‖ ≤
      (L * Real.sqrt (Real.pi / c)) * δ ^ (-((j : ℝ) + 1) / 2) *
        Real.sqrt (∫ y, ‖f y‖ ^ 2) := by
  let G (y : Torus2) := Real.exp (-(c * dist x y ^ 2 / δ)) / δ
  let F (y : Torus2) := ‖f y‖
  let b := L * δ ^ (-(j : ℝ) / 2)
  have hb : 0 ≤ b := mul_nonneg hL (Real.rpow_nonneg hδ.le _)
  have hGc : Continuous G :=
    (Real.continuous_exp.comp
      (((continuous_const.dist continuous_id).pow 2 |>.const_mul c).div_const δ).neg).div_const δ
  have hFc : Continuous F := hf.norm
  have hG (y : Torus2) : 0 ≤ G y := by dsimp [G]; positivity
  have hG₂ : MemLp G (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact hGc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hF₂ : MemLp F (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact hFc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hCS : (∫ y, G y * F y) ≤
      Real.sqrt (∫ y, G y ^ 2) * Real.sqrt (∫ y, F y ^ 2) := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ hG) (ae_of_all _ fun y => norm_nonneg (f y)) hG₂ hF₂
  have hScale : δ ^ (-((j : ℝ) + 2) / 2) = δ ^ (-(j : ℝ) / 2) / δ := by
    rw [show -((j : ℝ) + 2) / 2 = -(j : ℝ) / 2 - 1 by ring,
      Real.rpow_sub hδ, Real.rpow_one]
  calc
    _ ≤ ∫ y, b * (G y * F y) := by
      apply norm_integral_le_of_norm_le
        (((hGc.mul hFc).const_mul b).integrable_of_hasCompactSupport (.of_compactSpace _))
      exact ae_of_all _ fun y => calc
        _ ≤ ‖k y‖ * F y := (k y).le_opNorm _
        _ ≤ (L * (δ ^ (-((j : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / δ)))) * F y :=
          mul_le_mul_of_nonneg_right (hk y) (norm_nonneg _)
        _ = b * (G y * F y) := by rw [hScale]; dsimp only [b, G]; ring
    _ = b * ∫ y, G y * F y := integral_const_mul _ _
    _ ≤ b * (Real.sqrt (∫ y, G y ^ 2) * Real.sqrt (∫ y, F y ^ 2)) :=
      mul_le_mul_of_nonneg_left hCS hb
    _ ≤ b * (Real.sqrt (Real.pi / (c * δ)) * Real.sqrt (∫ y, F y ^ 2)) := by
      gcongr
      exact integral_sq_mehlerTorusGaussian_le hc hδ x
    _ = _ := by
      dsimp only [b, F]
      rw [show Real.pi / (c * δ) = (Real.pi / c) / δ by ring, Real.sqrt_div (by positivity),
        Real.sqrt_eq_rpow δ, show -((j : ℝ) + 1) / 2 = -(j : ℝ) / 2 - (1 / 2) by ring,
        Real.rpow_sub hδ]
      ring

private theorem exists_local_curvature_kernel_row_bound (S : YMHSetting n 𝔤 V)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {B : ℝ → Torus2 → Conn} {T s t M : ℝ} {q : Kern},
        IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernelCurv S S.bracket T B q →
        0 < s → s < t → t ≤ T → t - s ≤ 1 → 0 ≤ M → (t - s) * M ≤ A →
        (∀ r ∈ Ioc s t, ∀ z : Torus2, ‖curvature S (B r) z 0 1‖ ≤ M) →
        ∀ (w : List (Fin 2)), w.length ≤ 2 → ∀ x y : Torus2,
          ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B t) (q s y t) w x‖ ≤
            C * ((t - s) ^ (-((w.length : ℝ) + 2) / 2) *
              Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
  have hLie (X Y v : 𝔤) :
      S.bracket (S.bracket X Y) v = S.bracket X (S.bracket Y v) - S.bracket Y (S.bracket X v) :=
    eq_sub_iff_add_eq.mpr (S.bracket_leibniz X Y v).symm
  obtain ⟨C₀, hC₀, c, hc, hGaussian⟩ :=
    (exists_isCovHeatKernelCurv_terminalWord_gaussian_local S S.bracket
      hLie S.inner_bracket_left).exists
  choose C hC hGaussian using hGaussian
  obtain ⟨H, hH, hHigher⟩ := exists_curvNorm_curvature_le_factorial_on_slab S 2
  let P := H * (2 * A + (2 * A) ^ (6 : ℕ))
  let L := C 0 + C 1 + C 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hL : 0 < L := add_pos (add_pos (hC 0) (hC 1)) (hC 2)
  refine ⟨L * Real.exp (C₀ * A) * (1 + P) ^ 2, c, by positivity, hc, ?_⟩
  intro B T s t M q hB hq hs hst ht hlag hM hsize hF w hw x y
  let F := fun r => curvature S (B r)
  let G := (t - s) ^ (-((w.length : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / (t - s)))
  have hZ := curvature_shortSlab_zeroth_bounds S B hst hM hF
  have hInt : twoFormL1LinfNorm F s t ≤ ENNReal.ofReal A :=
    hZ.1.trans (ENNReal.ofReal_le_ofReal hsize)
  have hZero : curvNorm S B F s t 0 ≤ ENNReal.ofReal (2 * A) :=
    hZ.2.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hGr : gronwallFactor C₀ F s t ≤ ENNReal.ofReal (Real.exp (C₀ * A)) := by
    exact (ennrealExpMul_mono_right hC₀ hInt).trans_eq (by
      rw [ennrealExpMul_of_ne_top C₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hA])
  have hSlab : IsYMFlowOn S (Ioc s t) B := hB.mono fun r hr => ⟨hs.trans hr.1, hr.2.trans ht⟩
  -- The translated regularity estimate uses only the curvature norm on the kernel's slab.
  have hReg : curvNorm S B F s t 2 ≤ ENNReal.ofReal P := calc
    _ ≤ ENNReal.ofReal H * (curvNorm S B F s t 0 + curvNorm S B F s t 0 ^ (6 : ℕ)) :=
      hHigher hst hlag hSlab
    _ ≤ ENNReal.ofReal H * (ENNReal.ofReal (2 * A) + ENNReal.ofReal (2 * A) ^ (6 : ℕ)) :=
      mul_le_mul' le_rfl (add_le_add hZero (pow_le_pow_left' hZero 6))
    _ = _ := by
      dsimp only [P]
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hH.le]
  have hPow : (1 + curvNorm S B F s t 2) ^ w.length ≤ ENNReal.ofReal ((1 + P) ^ 2) := calc
    _ ≤ (1 + ENNReal.ofReal P) ^ w.length := pow_le_pow_left' (add_le_add le_rfl hReg) _
    _ ≤ (1 + ENNReal.ofReal P) ^ (2 : ℕ) := pow_le_pow_right₀ (by simp) hw
    _ = _ := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hP, ENNReal.ofReal_one]
  have hBound : C w.length ≤ L := by
    have h : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 := by omega
    rcases h with h | h | h <;> rw [h] <;> dsimp [L] <;> linarith [hC 0, hC 1, hC 2]
  have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _) (Real.exp_nonneg _)
  change _ ≤ (L * Real.exp (C₀ * A) * (1 + P) ^ 2) * G
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  calc
    _ ≤ ENNReal.ofReal (C w.length) * gronwallFactor C₀ F s t *
        (1 + curvNorm S B F s t w.length) ^ w.length * ENNReal.ofReal G :=
      hGaussian w.length hB hq hs hst ht hlag w rfl y x
    _ ≤ ENNReal.ofReal L * ENNReal.ofReal (Real.exp (C₀ * A)) *
        ENNReal.ofReal ((1 + P) ^ 2) * ENNReal.ofReal G := by
      refine mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hBound) hGr) ?_) le_rfl
      exact (pow_le_pow_left' (add_le_add le_rfl (curvNorm_mono_k S B F s t hw)) _).trans hPow
    _ = _ := by
      rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]

/-- Internal (#98; TeX L12854–12873). Positive-time smoothing of the curvature derivative
from its spatial L² norm at the chosen pole. -/
theorem nearYMWholeSlab_curvatureDerivativeJets (S : YMHSetting n 𝔤 V) :
    ∀ A : ℝ, 0 ≤ A → ∃ K : ℝ, 0 < K ∧
      ∀ {T a d M : ℝ} {B : ℝ → Torus2 → Conn},
        IsYMFlowOn S (Icc 0 T) B → 0 < a → 0 < d → d ≤ 1 → a + d ≤ T →
        0 ≤ M → d * M ≤ A →
        (∀ x : Torus2, ‖curvature S (B a) x 0 1‖ ≤ M) →
        let F := fun r x => curvature S (B r) x 0 1
        let D := fun r => Real.sqrt (∫ x : Torus2, ‖covDivCurvature S (B r) x‖ ^ 2)
        (∀ r ∈ Icc a T, D r ≤ K * Real.exp (K * M * (r - a)) * D a) ∧
        ∀ r ∈ Icc (a + d) T, ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ 3 →
          ∀ x : Torus2, ‖covariantDerivativeWord S.bracket (B r) (F r) w x‖ ≤
            K * Real.exp (K * M * (r - a)) * d ^ (-(w.length : ℝ) / 2) * D a := by
  intro A hA
  obtain ⟨C, c, hC, hc, hRow⟩ := exists_local_curvature_kernel_row_bound S A hA
  let L := 2 * ‖S.bracket.toContinuousBilinearMap‖
  let E := C * Real.sqrt (Real.pi / c)
  let K := 1 + L + 16 * E
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : 0 < E := mul_pos hC (Real.sqrt_pos.2 (div_pos Real.pi_pos hc))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hLK : L ≤ K := by dsimp [K]; linarith
  have hEK : 16 * E ≤ K := by dsimp [K]; linarith
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro T a d M B hB ha hd hd₁ haT hM hAM hF F D
  have haT' : a < T := by linarith
  have hBpos := hB.mono Ioc_subset_Icc_self
  have hSup := curvature_le_on_slab S hB ha.le haT' hM hF
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv S (ha.trans haT') hBpos).1
  let U (r : ℝ) := covariantGradient S.bracket (B r) (F r)
  have hClass : IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc a T) F :=
    isClassicalSolOn_curvature01 S ha haT' le_rfl hBpos
  have hLie (X Y v : 𝔤) :
      S.bracket (S.bracket X Y) v = S.bracket X (S.bracket Y v) - S.bracket Y (S.bracket X v) :=
    eq_sub_iff_add_eq.mpr (S.bracket_leibniz X Y v).symm
  have hU : IsClassicalSolOn (fun r => covLapCurv S S.bracket (B r)) (Icc a T) U :=
    isClassicalSolOn_covariantGradient_of_isYMFlowOn S S.bracket hLie ha haT' le_rfl hBpos hClass
  have hSpatial {r : ℝ} (hr : r ∈ Icc a T) : ContDiff ℝ ∞ (U r ∘ torusProj) :=
    contDiff_torusLift_slice (f := U) hU.1 hr
  have hRep {s r : ℝ} (hs : a ≤ s) (hsr : s < r) (hr : r ≤ T) (x : Torus2) :
      U r x = ∫ y, q s y r x (U s y) :=
    (integral_covHeatKernelCurv_apply_classical_eq S S.bracket S.inner_bracket_left hq hs
      (ha.trans_le hs) hsr hr (hB.1.mono (prod_mono_left (Icc_subset_Icc (ha.le.trans hs) le_rfl)))
      hU x).symm
  have hUD (r : ℝ) : Real.sqrt (∫ x, ‖U r x‖ ^ 2) = D r := by
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ‖U r x‖ ^ 2 = ‖covDivCurvature S (B r) x‖ ^ 2
      rw [norm_covDivCurvature_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      rfl
  have hGrowth (r : ℝ) (hr : r ∈ Icc a T) : D r ≤ Real.exp (L * M * (r - a)) * D a := by
    rcases hr.1.eq_or_lt with h | h
    · simp [← h]
    have hInt := curvature_integrated_sup_le S hBpos ha h hr.2
      (fun t ht => hSup t ⟨ht.1, ht.2.trans hr.2⟩)
    have hKernel (y x : Torus2) : ‖q a y r x‖ ≤
        Real.exp (L * M * (r - a)) * torusHeatKernel (r - a) (x - y) := by
      refine (norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S hBpos hq ha h hr.2 y x).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (torusHeatKernel_pos (sub_pos.mpr h) (x - y)).le
      simpa only [L, mul_assoc] using mul_le_mul_of_nonneg_left hInt hL
    rw [← hUD r, ← hUD a]
    exact kernel_spatialL2_le (sub_pos.mpr h) (Real.exp_pos _)
      (continuous_fundamentalSol_spatial_pair_lp (show IsFundamentalSolOn _ _ _ from hq) ha h hr.2)
      hKernel (continuous_of_continuous_comp_torusProj (hSpatial ⟨le_rfl, haT'.le⟩).continuous)
      (continuous_of_continuous_comp_torusProj (hSpatial hr).continuous) (hRep le_rfl h hr.2)
  have hExp {s r : ℝ} (hs : a ≤ s) (hsr : s ≤ r) :
      Real.exp (L * M * (s - a)) ≤ Real.exp (K * M * (r - a)) := by
    exact Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_left (sub_le_sub_right hsr a)
      (mul_nonneg hL hM)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLK hM) (sub_nonneg.mpr (hs.trans hsr)))
  have hD₀ : 0 ≤ D a := Real.sqrt_nonneg _
  refine ⟨fun r hr => (hGrowth r hr).trans ?_, ?_⟩
  · calc
      _ ≤ Real.exp (K * M * (r - a)) * D a :=
        mul_le_mul_of_nonneg_right (hExp hr.1 le_rfl) hD₀
      _ ≤ K * (Real.exp (K * M * (r - a)) * D a) :=
        le_mul_of_one_le_left (mul_nonneg (Real.exp_nonneg _) hD₀) hK
      _ = _ := (mul_assoc K _ _).symm
  intro r hr w hw₁ hw₃ x
  -- Only the final kernel uses derivative estimates on its coefficients.
  let s := r - d / 4
  have has : a ≤ s := by dsimp [s]; linarith [hr.1]
  have hsr : s < r := by dsimp [s]; linarith
  have hsT : s ≤ T := hsr.le.trans hr.2
  have hs : 0 < s := ha.trans_le has
  have hLag : r - s = d / 4 := by dsimp [s]; ring
  have hlag₁ : r - s ≤ 1 := by rw [hLag]; linarith
  have hlagM : (r - s) * M ≤ A := by
    rw [hLag]
    exact (mul_le_mul_of_nonneg_right (by linarith : d / 4 ≤ d) hM).trans hAM
  have hBr : ContDiff ℝ ∞ (B r ∘ torusProj) :=
    contDiff_torusLift_slice (f := B) hB.1 ⟨hs.le.trans hsr.le, hr.2⟩
  let v := w.dropLast
  have hne : w ≠ [] := by intro h; simp [h] at hw₁
  let i := w.getLast hne
  have hw : v ++ [i] = w := List.dropLast_append_getLast hne
  have hLen : v.length + 1 = w.length := by
    simpa only [List.length_append, List.length_singleton] using congrArg List.length hw
  have hv : v.length ≤ 2 := by omega
  have hAppend (l : List (Fin 2)) :
      covariantDerivativeWord S.bracket (B r) (F r) (l ++ [i]) =
        covariantDerivativeWord S.bracket (B r) (fun z => U r z i) l := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.cons_append, covariantDerivativeWord]
      rw [ih]
  have hComponent : covariantDerivativeWord S.bracket (B r) (F r) w x =
      covariantDerivativeWord (oneFormAct S.bracket) (B r) (U r) v x i := by
    rw [← hw, hAppend]
    exact (curvature_word_component S.bracket hBr (hSpatial ⟨has.trans hsr.le, hr.2⟩) v i x).symm
  have hIntegration : covariantDerivativeWord (oneFormAct S.bracket) (B r) (U r) v x =
      ∫ y, covariantDerivativeKernelWord (oneFormAct S.bracket) (B r)
        (q s y r) v x (U s y) := by
    rw [funext (hRep has hsr hr.2)]
    exact curvature_word_integral S hq hs hsr hr.2 hBr (hSpatial ⟨has, hsT⟩) v x
  have hJet : ‖covariantDerivativeWord S.bracket (B r) (F r) w x‖ ≤
      E * (r - s) ^ (-(w.length : ℝ) / 2) * D s := by
    have hRow' (y : Torus2) := hRow hBpos hq hs hsr hr.2 hlag₁ hM hlagM
      (fun t ht => hSup t ⟨has.trans ht.1.le, ht.2.trans hr.2⟩) v hv x y
    have hEstimate := gaussian_row_L2_le (sub_pos.mpr hsr) hc hC.le v.length x
      (continuous_of_continuous_comp_torusProj (hSpatial ⟨has, hsT⟩).continuous) hRow'
    have hLen' : (v.length : ℝ) + 1 = (w.length : ℝ) := by exact_mod_cast hLen
    rw [hLen', hUD s] at hEstimate
    rw [hComponent]
    exact (PiLp.norm_apply_le _ i).trans (hIntegration.symm ▸ hEstimate)
  let p : ℝ := (w.length : ℝ) / 2
  have hp : p ≤ 2 := by
    have h : (w.length : ℝ) ≤ 3 := by exact_mod_cast hw₃
    dsimp [p]
    linarith
  have hScale : (r - s) ^ (-p) ≤ 16 * d ^ (-p) := by
    rw [hLag, Real.div_rpow hd.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [div_inv_eq_mul, mul_comm (d ^ (-p))]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp).trans_eq
      (by norm_num [Real.rpow_natCast])
  calc
    _ ≤ E * (r - s) ^ (-p) * D s := by simpa only [p, neg_div] using hJet
    _ ≤ E * (16 * d ^ (-p)) * (Real.exp (K * M * (r - a)) * D a) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hScale hE.le)
        ((hGrowth s ⟨has, hsT⟩).trans (mul_le_mul_of_nonneg_right (hExp has hsr.le) hD₀))
        (Real.sqrt_nonneg _) (by positivity)
    _ = (16 * E) * Real.exp (K * M * (r - a)) * d ^ (-p) * D a := by ring
    _ ≤ _ := by
      simp only [p, neg_div]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEK (Real.exp_nonneg _))
          (Real.rpow_nonneg hd.le _)) hD₀

end YangMillsGlobal

end
