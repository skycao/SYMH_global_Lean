/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import YangMillsGlobal.Heat.CovariantRegularity

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Fourier

/-! # Polynomial curvature loss for the first terminal covariant kernel derivative -/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {𝔨 E V : Type*} {n : ℕ}
    [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The square of the weighted (L^2_t L^∞_x) curvature term from the
order-zero curvature norm, using the single independent two-dimensional
component (F_{01}). The time weight is relative to the source. -/
@[expose] noncomputable def weightedCurvature01L2Sq (S : YMHSetting n 𝔨 V)
    (B : ℝ → Torus2 → OneFormVal 𝔨) (s t : ℝ) : ℝ :=
  ∫ r in s..t, (r - s) * (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2

namespace Proofs

private theorem young_for_terminal_window {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    a ≤ 1 / (2 * δ) + (δ / 2) * a ^ 2 := by
  have hEq : 1 / (2 * δ) + (δ / 2) * a ^ 2 - a = (δ * a - 1) ^ 2 / (2 * δ) := by
    field_simp [ne_of_gt hδ]
    ring
  exact sub_nonneg.mp (hEq.symm ▸ div_nonneg (sq_nonneg _) (by positivity))

private theorem exists_terminal_window_of_weighted_sq {s t : ℝ} (hst : s < t)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc s t)) :
    let M := ∫ r in s..t, (r - s) * F r ^ 2
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + M)) ∧ (∫ r in a..t, F r) ≤ 1 := by
  let L := t - s
  let H (r : ℝ) := (r - s) * F r ^ 2
  let M := ∫ r in s..t, H r
  let δ := L / (2 * (1 + M))
  let a := t - δ
  have hL : 0 < L := sub_pos.mpr hst
  have hH : ContinuousOn H (Icc s t) := (continuous_id.sub continuous_const).continuousOn.mul
    (hF.pow 2)
  have hHn (r : ℝ) (hr : r ∈ Icc s t) : 0 ≤ H r :=
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hst.le hHn
  have hden : 0 < 2 * (1 + M) := by positivity
  have hδ : 0 < δ := div_pos hL hden
  have hδhalf : δ ≤ L / 2 := by
    exact div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith)
  have hmid : (s + t) / 2 ≤ a := by dsimp [a, L] at *; linarith
  have hsa : s ≤ a := by linarith
  have hat : a < t := by dsimp [a]; linarith
  have hLen : t - a = δ := by dsimp only [a]; ring
  refine ⟨a, hmid, hat, hLen, ?_⟩
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hF' := hF.mono hsub
  have hNint : IntervalIntegrable (fun r => F r ^ 2) volume a t :=
    (hF'.pow 2).intervalIntegrable_of_Icc hat.le
  let N := ∫ r in a..t, F r ^ 2
  have hN : (L / 2) * N ≤ M := by
    calc
      _ = ∫ r in a..t, (L / 2) * F r ^ 2 := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ r in a..t, H r := by
        refine intervalIntegral.integral_mono_on hat.le (hNint.const_mul _)
          ((hH.mono hsub).intervalIntegrable_of_Icc hat.le) (fun r hr => ?_)
        have hr' : L / 2 ≤ r - s := by dsimp [L]; linarith [hr.1]
        exact mul_le_mul_of_nonneg_right hr' (sq_nonneg _)
      _ ≤ M := by
        have hHearly : IntervalIntegrable H volume s a :=
          (hH.mono (Icc_subset_Icc_right hat.le)).intervalIntegrable_of_Icc hsa
        have hHlate : IntervalIntegrable H volume a t :=
          (hH.mono hsub).intervalIntegrable_of_Icc hat.le
        have h := intervalIntegral.integral_add_adjacent_intervals hHearly hHlate
        have hn : 0 ≤ ∫ r in s..a, H r :=
          intervalIntegral.integral_nonneg hsa (fun r hr => hHn r
            (Icc_subset_Icc_right hat.le hr))
        change _ ≤ ∫ r in s..t, H r
        linarith only [h, hn]
  have hJ : (δ / 2) * N ≤ M / (2 * (1 + M)) := by
    have h := div_le_div_of_nonneg_right hN hden.le
    convert h using 1
    dsimp only [δ]
    ring
  have hM' : M / (2 * (1 + M)) ≤ 1 / 2 :=
    (div_le_iff₀ hden).mpr (by linarith)
  calc
    _ ≤ ∫ r in a..t, 1 / (2 * δ) + (δ / 2) * F r ^ 2 := by
      refine intervalIntegral.integral_mono_on hat.le (hF'.intervalIntegrable_of_Icc hat.le)
        (intervalIntegrable_const.add (hNint.const_mul _)) (fun r _ => ?_)
      exact young_for_terminal_window hδ (F r)
    _ = 1 / 2 + (δ / 2) * N := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hNint.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hLen]
      change δ * (1 / (2 * δ)) + (δ / 2) * N = _
      field_simp [ne_of_gt hδ]
    _ ≤ 1 := by linarith only [hJ, hM']

private theorem continuous_localization_curvature (S : YMHSetting n 𝔨 V) {s t : ℝ}
    (hst : s < t) {B : ℝ → Torus2 → OneFormVal 𝔨}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ)) :
    Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2) := by
  have hF (i j : Fin 2) : Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2 i j) := by
    apply continuous_torusLift_slab (f := fun r x => curvature S (B r) x i j)
    have hc (k : Fin 2) : ContDiffOn ℝ 1
        (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2) k) (Icc s t ×ˢ univ) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔨) k).contDiff.comp_contDiffOn hB
    have hp (i j : Fin 2) := contDiffOn_torusPartial_lift (f := fun r x => B r x j)
      hst (m := 0) (by simpa only [zero_add] using hc j) i
    exact ((hp i j).continuousOn.sub (hp j i).continuousOn).add
      ((S.bracket.toContinuousBilinearMap.continuous.comp_continuousOn
        (hc i).continuousOn).clm_apply (hc j).continuousOn)
  exact continuous_pi fun i => continuous_pi (hF i)

theorem norm_curvatureHeatPotential_le_component (S : YMHSetting n 𝔨 V)
    (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔨) (x : Torus2) :
    ‖curvatureHeatPotential S act A x‖ ≤ 2 * ‖act.toContinuousBilinearMap‖ *
      ‖curvature S A x 0 1‖ := by
  let C := ‖act.toContinuousBilinearMap‖
  let F := curvature S A x 0 1
  have hC : 0 ≤ C * ‖F‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hC' : 0 ≤ 2 * C * ‖F‖ := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC'
  intro v
  have h₀ : curvAct S act A x v 0 = act F (v 1) := by
    change (∑ j, act (curvature S A x 0 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, map_zero, LinearMap.zero_apply, zero_add]
  have h₁ : curvAct S act A x v 1 = -act F (v 0) := by
    change (∑ j, act (curvature S A x 1 j) (v j)) = _
    rw [Fin.sum_univ_two, curvature_self, curvature_swap S A x 0 1,
      map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, add_zero]
  have hsq : ‖curvAct S act A x v‖ ^ 2 ≤ (C * ‖F‖ * ‖v‖) ^ 2 := calc
    _ = ‖act F (v 1)‖ ^ 2 + ‖act F (v 0)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, h₀, h₁, norm_neg]
    _ ≤ (C * ‖F‖ * ‖v 1‖) ^ 2 + (C * ‖F‖ * ‖v 0‖) ^ 2 :=
      add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ F (v 1)) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (act.toContinuousBilinearMap.le_opNorm₂ F (v 0)) 2)
    _ = _ := by
      rw [mul_pow _ ‖v‖, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      ring
  have hnorm := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp hsq
  rw [curvatureHeatPotential_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    2 * ‖curvAct S act A x v‖ ≤ 2 * (C * ‖F‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by ring

private theorem continuousOn_sup_norm_localization
    {W : Type*} [NormedAddCommGroup W] {f : ℝ → Torus2 → W} {s t : ℝ}
    (hf : Continuous (fun q : Icc s t × Torus2 => f q.1 q.2)) :
    ContinuousOn (fun r => ⨆ z : Torus2, ‖f r z‖) (Icc s t) := by
  let F : C(Icc s t × Torus2, W) := ⟨_, hf⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert F.curry.continuous.norm using 1
  funext r
  exact (ContinuousMap.norm_eq_iSup_norm (F.curry r)).symm

/-- A terminal interval on which the integrated differentiated curvature
potential costs at most one. Its length is determined by the square of the
source-relative weighted (L^2_tL^∞_x) curvature term. -/
theorem exists_terminal_window_integral_curvatureHeatPotential_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    ∃ a : ℝ, (s + t) / 2 ≤ a ∧ a < t ∧
      t - a = (t - s) / (2 * (1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 *
        weightedCurvature01L2Sq S B s t)) ∧
      (∫ r in a..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) ≤ 1 := by
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let f (r : ℝ) := ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let R (r : ℝ) (z : Torus2) := curvatureHeatPotential S act (B r) z
  let κ (r : ℝ) := ⨆ z : Torus2, ‖R r z‖
  have hB' : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc s t ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono (fun _ h => ⟨⟨hs.trans_le h.1.1, h.1.2.trans ht⟩, h.2⟩)
  have hF := continuous_localization_curvature S hst hB'
  have hF01 : Continuous (fun q : Icc s t × Torus2 => curvature S (B q.1) q.2 0 1) :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hF)
  have hf : ContinuousOn f (Icc s t) := continuousOn_sup_norm_localization
    (f := fun r z => curvature S (B r) z 0 1) hF01
  have hR : Continuous (fun q : Icc s t × Torus2 => R q.1 q.2) := by
    change Continuous (fun q : Icc s t × Torus2 =>
      (2 : ℝ) • curvatureHeatAction act (curvature S (B q.1) q.2))
    exact ((curvatureHeatAction act).continuous.comp hF).const_smul (2 : ℝ)
  have hκ : ContinuousOn κ (Icc s t) := continuousOn_sup_norm_localization hR
  have hLed (r : ℝ) (hr : r ∈ Icc s t) : κ r ≤ L * f r := by
    let c : C(Torus2, 𝔨) := ⟨_, hF01.comp
      (continuous_const (y := (⟨r, hr⟩ : Icc s t)) |>.prodMk continuous_id)⟩
    have hsup : f r = ‖c‖ := (ContinuousMap.norm_eq_iSup_norm c).symm
    rw [hsup]
    apply ciSup_le
    intro z
    exact (norm_curvatureHeatPotential_le_component S act (B r) z).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm c z) (by positivity))
  obtain ⟨a, hmid, hat, hLen, hInt⟩ :=
    exists_terminal_window_of_weighted_sq hst (hf.const_mul L)
  have hM : (∫ r in s..t, (r - s) * (L * f r) ^ 2) =
      L ^ 2 * weightedCurvature01L2Sq S B s t := by
    rw [weightedCurvature01L2Sq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change (r - s) * (L * f r) ^ 2 = L ^ 2 * ((r - s) * f r ^ 2)
    ring
  change t - a = (t - s) / (2 * (1 + ∫ r in s..t, (r - s) * (L * f r) ^ 2)) at hLen
  rw [hM] at hLen
  have hsa : s ≤ a := by linarith
  have hsub : Icc a t ⊆ Icc s t := Icc_subset_Icc_left hsa
  have hI := intervalIntegral.integral_mono_on hat.le
    ((hκ.mono hsub).intervalIntegrable_of_Icc (μ := volume) hat.le)
    (((hf.const_mul L).mono hsub).intervalIntegrable_of_Icc hat.le)
    (fun r hr => hLed r (hsub hr))
  exact ⟨a, hmid, hat, hLen, hI.trans hInt⟩

private theorem flat_heat_comp_translate {d e : ℝ} (hd : 0 < d) (he : 0 < e) (x y : Torus2) :
    (∫ z, torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) =
      torusHeatKernel (d + e) (x - y) := by
  rw [← integral_add_right_eq_self
    (fun z : Torus2 => torusHeatKernel e (x - z) * torusHeatKernel d (z - y)) y]
  calc
    _ = ∫ z, torusHeatKernel d z * torusHeatKernel e ((x - y) - z) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [add_sub_cancel_right, mul_comm]
      congr 1
      abel_nf
    _ = _ := integral_torusHeatKernel_mul_sub hd he (x - y)

private theorem flat_heat_le_diagonal {d : ℝ} (hd : 0 < d) (x : Torus2) :
    torusHeatKernel d x ≤ torusHeatKernel d 0 := by
  let c := d / 2
  have hc : 0 < c := half_pos hd
  have hdc : 2 * c = d := by dsimp [c]; ring
  let f (z : Torus2) := torusHeatKernel c (x - z)
  let g (z : Torus2) := torusHeatKernel c z
  have hf : Continuous f := (continuous_torusHeatKernel hc).comp
    (continuous_const.sub continuous_id)
  have hg : Continuous g := continuous_torusHeatKernel hc
  have hfI : Integrable (fun z => f z ^ 2) volume :=
    (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgI : Integrable (fun z => g z ^ 2) volume :=
    (hg.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfg : Integrable (fun z => f z * g z) volume :=
    (hf.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_mono (hfg.const_mul 2) (hfI.add hgI)
    (fun z => show 2 * (f z * g z) ≤ f z ^ 2 + g z ^ 2 by nlinarith [sq_nonneg (f z - g z)])
  change (∫ z, 2 * (f z * g z)) ≤ ∫ z, f z ^ 2 + g z ^ 2 at h
  rw [integral_const_mul, integral_add hfI hgI] at h
  have hfEq : (∫ z, f z ^ 2) = torusHeatKernel (2 * c) 0 :=
    integral_torusHeatKernel_sub_sq hc x
  have hgEq : (∫ z, g z ^ 2) = torusHeatKernel (2 * c) 0 := by
    change (∫ z, torusHeatKernel c z ^ 2) = _
    rw [← integral_neg_eq_self (fun z : Torus2 => torusHeatKernel c z ^ 2) volume]
    simpa only [zero_sub] using integral_torusHeatKernel_sub_sq hc (0 : Torus2)
  have hprod : (∫ z, f z * g z) = torusHeatKernel (2 * c) x := by
    simpa only [f, g, sub_zero, two_mul] using flat_heat_comp_translate hc hc x 0
  rw [hfEq, hgEq, hprod, hdc] at h
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_early_column_gaussian_sq_le {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) {f : Torus2 → E} (hf : Continuous f)
    (x y : Torus2) (w : E) (h : ∀ z, ‖f z‖ ≤ torusHeatKernel d (z - y) * ‖w‖) :
    (∫ z, torusHeatKernel e (x - z) * ‖f z‖ ^ 2) ≤
      ‖w‖ ^ 2 * torusHeatKernel d 0 * torusHeatKernel (d + e) (x - y) := by
  let K (z : Torus2) := torusHeatKernel e (x - z)
  let J (z : Torus2) := torusHeatKernel d (z - y)
  let C := ‖w‖ ^ 2 * torusHeatKernel d 0
  have hK : Continuous K := (continuous_torusHeatKernel he).comp
    (continuous_const.sub continuous_id)
  have hJ : Continuous J := (continuous_torusHeatKernel hd).comp
    (continuous_id.sub continuous_const)
  calc
    _ ≤ ∫ z, C * (K z * J z) := by
      refine integral_mono
        ((hK.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hK.mul hJ).const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      have hKn : 0 ≤ K z := (torusHeatKernel_pos he (x - z)).le
      have hJn : 0 ≤ J z := (torusHeatKernel_pos hd (z - y)).le
      have hJd : J z ^ 2 ≤ torusHeatKernel d 0 * J z := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (flat_heat_le_diagonal hd (z - y)) hJn
      have hsq : ‖f z‖ ^ 2 ≤ J z ^ 2 * ‖w‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2
      calc
        _ ≤ K z * (J z ^ 2 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hKn
        _ ≤ K z * ((torusHeatKernel d 0 * J z) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJd (sq_nonneg _)) hKn
        _ = _ := by dsimp [C]; ring
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (C * ·) (flat_heat_comp_translate hd he x y)

private theorem continuous_split_kernel_pair
    {L : ℝ → (Torus2 → E) → Torus2 → E} {T s t : ℝ}
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}
    (hp : IsFundamentalSolOn L T p) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    Continuous (fun z : Torus2 × Torus2 => p s z.1 t z.2) := by
  apply (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
  exact continuousOn_univ.mp (hp.1.continuousOn.comp (continuous_const.prodMk
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
    (fun _ _ => ⟨hs, hst, ht⟩))

/-- Pointwise gradient comparison at any strictly intermediate time. The flat
diagonal accounts for the square of the earlier kernel column, and convolution
keeps the spatial profile at exactly the full elapsed time. -/
theorem two_mul_lateLag_mul_norm_covariantGradient_isCovHeatKernel_sq_le
    (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hact : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s a t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E} (hp : IsCovHeatKernel act T B p)
    (hs : 0 < s) (hsa : s < a) (hat : a < t) (ht : t ≤ T) (y x : Torus2) (w : E) :
    2 * (t - a) * ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
      Real.exp (2 * ∫ r in a..t, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
        (‖w‖ ^ 2 * torusHeatKernel (a - s) 0 * torusHeatKernel (t - s) (x - y)) := by
  have hp' : IsFundamentalSolOn (fun r => covLap act (B r)) T p := hp
  have hBa : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Icc a T ×ˢ univ) :=
    hB.1.mono (fun _ h => ⟨⟨(hs.trans hsa).trans_le h.1.1, h.1.2⟩, h.2⟩)
  let f (z : Torus2) := p s y a z w
  have hf : ContDiff ℝ (⊤ : ℕ∞) (f ∘ torusProj) := by
    obtain ⟨η, hη⟩ := torusProj_surjective y
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => p s y a (torusProj z) w)
    rw [← hη]
    exact (ContinuousLinearMap.apply ℝ E w).contDiff.comp
      (hp'.1.comp_contDiff
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
        (fun _ => ⟨hs, hsa, hat.le.trans ht⟩))
  obtain ⟨u, hu, hua, hRep⟩ := hp'.2 a ⟨hs.trans hsa, hat.trans_le ht⟩ f hf
  have hu' : IsClassicalSolOn (fun r => covLap act (B r)) (Icc a t) u :=
    ⟨hu.1.mono (fun _ h => ⟨Icc_subset_Icc_right ht h.1, h.2⟩),
      fun r hr => hu.2 r (interior_mono (Icc_subset_Icc_right ht) hr)⟩
  have hright : Continuous (fun z => p s y a z) :=
    (continuous_split_kernel_pair hp' hs hsa (hat.le.trans ht)).comp
      (continuous_const.prodMk continuous_id)
  have hut : u t = fun z => p s y t z w := by
    funext z
    rw [hRep t ⟨hat, ht⟩ z, isCovHeatKernel_comp act hskew hp hs hsa hat ht hBa y z]
    have hleft : Continuous (fun v => p a v t z) :=
      (continuous_split_kernel_pair hp' (hs.trans hsa) hat ht).comp
        (continuous_id.prodMk continuous_const)
    have hInt : Integrable (fun v => (p a v t z).comp (p s y a v)) volume :=
      (hleft.clm_comp hright).integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa only [f, ContinuousLinearMap.comp_apply] using
      (ContinuousLinearMap.integral_apply hInt w).symm
  have hloc := two_mul_lag_mul_norm_covariantGradient_sq_le S act hact hskew
    (hs.trans hsa) hat ht hB hu' x
  rw [hut, hua] at hloc
  have hBslice (r : ℝ) (hr : r ∈ Ioo s a) : ContDiff ℝ 1 (B r ∘ torusProj) :=
    contDiff_torusLift_slice (hB.1.of_le (by simp))
      ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩
  have hFlat (z : Torus2) : ‖f z‖ ≤ torusHeatKernel (a - s) (z - y) * ‖w‖ := by
    have hpt := norm_isCovHeatKernel_le_torusHeatKernel_of_skew
      act hskew hp hs hsa (hat.le.trans ht) hBslice y z
    exact ((p s y a z).le_opNorm w).trans (mul_le_mul_of_nonneg_right hpt (norm_nonneg _))
  have hh := integral_early_column_gaussian_sq_le (sub_pos.mpr hsa) (sub_pos.mpr hat)
    (hright.clm_apply continuous_const) x y w hFlat
  rw [show a - s + (t - a) = t - s by ring] at hh
  exact hloc.trans (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _))

private theorem weightedCurvature01L2Sq_nonneg (S : YMHSetting n 𝔨 V)
    (B : ℝ → Torus2 → OneFormVal 𝔨) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ weightedCurvature01L2Sq S B s t :=
  intervalIntegral.integral_nonneg hst (fun _ hr =>
    mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _))

/-- The first terminal derivative of the actual scalar covariant heat
kernel with polynomial curvature loss. The squared loss uses only the
weighted (L^2_tL^∞_x) term, and the spatial profile is the full-lag flat
torus kernel. -/
theorem exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ^ 2 ≤
        C * (1 + (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s t) *
          ‖w‖ ^ 2 * torusHeatKernel (t - s) (x - y) / (t - s) ^ 2 := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨4 * Real.exp 2 * C, by positivity, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let τ := t - s
  let M := (2 * ‖act.toContinuousBilinearMap‖) ^ 2 * weightedCurvature01L2Sq S B s t
  have hτ : 0 < τ := sub_pos.mpr hst
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (weightedCurvature01L2Sq_nonneg S B hst.le)
  have hM' : 0 < 1 + M := by positivity
  obtain ⟨a, hmid, hat, hLen, hSmall⟩ :=
    exists_terminal_window_integral_curvatureHeatPotential_le S act hB hs hst ht
  have hsa : s < a := by linarith
  have hlen : 2 * (t - a) = τ / (1 + M) := by
    rw [hLen]
    change 2 * (τ / (2 * (1 + M))) = τ / (1 + M)
    field_simp [ne_of_gt hM']
  have hDiag : torusHeatKernel (a - s) 0 ≤ 4 * C / τ := calc
    _ ≤ C / ((a - s) / 2) := by
      simpa only [show 2 * ((a - s) / 2) = a - s by ring] using
        hFlat ((a - s) / 2) (by linarith) (by linarith)
    _ ≤ C / (τ / 4) :=
      div_le_div_of_nonneg_left hC.le (by positivity) (by dsimp [τ]; linarith)
    _ = _ := by field_simp [ne_of_gt hτ]
  let K := torusHeatKernel τ (x - y)
  let G := ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ^ 2
  have hK : 0 ≤ K := (torusHeatKernel_pos hτ _).le
  have hExp : Real.exp (2 * ∫ r in a..t, ⨆ z : Torus2,
      ‖curvatureHeatPotential S act (B r) z‖) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (by linarith)
  have hLocal := two_mul_lateLag_mul_norm_covariantGradient_isCovHeatKernel_sq_le
    S act hact hskew hB hp hs hsa hat ht y x w
  rw [hlen] at hLocal
  have hProd : ‖w‖ ^ 2 * torusHeatKernel (a - s) 0 * K ≤ ‖w‖ ^ 2 * (4 * C / τ) * K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiag (sq_nonneg _)) hK
  have hGrad : τ / (1 + M) * G ≤ Real.exp 2 * (‖w‖ ^ 2 * (4 * C / τ) * K) :=
    hLocal.trans (mul_le_mul hExp hProd
      (mul_nonneg (mul_nonneg (sq_nonneg _) (torusHeatKernel_pos (sub_pos.mpr hsa) 0).le) hK)
      (Real.exp_nonneg _))
  change G ≤ 4 * Real.exp 2 * C * (1 + M) * ‖w‖ ^ 2 * K / τ ^ 2
  apply (le_div_iff₀ (pow_pos hτ 2)).mpr
  calc
    G * τ ^ 2 = τ * (1 + M) * (τ / (1 + M) * G) := by field_simp [ne_of_gt hM']
    _ ≤ τ * (1 + M) * (Real.exp 2 * (‖w‖ ^ 2 * (4 * C / τ) * K)) :=
      mul_le_mul_of_nonneg_left hGrad (mul_nonneg hτ.le hM'.le)
    _ = _ := by field_simp [ne_of_gt hτ]

/-- The unsquared first derivative bound, with linear dependence on the
weighted (L^2_tL^∞_x) curvature term. -/
theorem exists_norm_covariantGradient_isCovHeatKernel_le_weightedCurvature01L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ≤
        C * (1 + (2 * ‖act.toContinuousBilinearMap‖) *
          Real.sqrt (weightedCurvature01L2Sq S B s t)) *
          ‖w‖ * Real.sqrt (torusHeatKernel (t - s) (x - y)) / (t - s) := by
  obtain ⟨C, hC, h⟩ := exists_norm_covariantGradient_isCovHeatKernel_sq_le_weightedCurvature01L2Sq
    (𝔨 := 𝔨) (V := V) (E := E) (n := n)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let L := 2 * ‖act.toContinuousBilinearMap‖
  let M := weightedCurvature01L2Sq S B s t
  let K := torusHeatKernel (t - s) (x - y)
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hM : 0 ≤ M := weightedCurvature01L2Sq_nonneg S B hst.le
  have hK : 0 ≤ K := (torusHeatKernel_pos hτ _).le
  have hL : 0 ≤ L := by positivity
  have hfactor : 1 + L ^ 2 * M ≤ (1 + L * Real.sqrt M) ^ 2 := calc
    _ = 1 + (L * Real.sqrt M) ^ 2 := by
      rw [show (L * Real.sqrt M) ^ 2 = L ^ 2 * (Real.sqrt M) ^ 2 from mul_pow _ _ _,
        Real.sq_sqrt hM]
    _ ≤ _ := by nlinarith only [mul_nonneg hL (Real.sqrt_nonneg M)]
  have hsq := h S act hact hskew hB hp hs hst ht hone y x w
  have h' := hsq.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor hC.le) (sq_nonneg ‖w‖)) hK) (sq_nonneg _))
  have heq : C * (1 + L * Real.sqrt M) ^ 2 * ‖w‖ ^ 2 * K / (t - s) ^ 2 =
      (Real.sqrt C * (1 + L * Real.sqrt M) * ‖w‖ * Real.sqrt K / (t - s)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hK]
  rw [heq] at h'
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h'

private theorem circle_heat_le_double_time {d : ℝ} (hd : 0 < d)
    (z : AddCircle (2 * Real.pi)) :
    circleHeatKernel d z ≤ Real.sqrt 2 * Real.exp (-‖z‖ ^ 2 / (8 * d)) *
      circleHeatKernel (2 * d) z := by
  induction z using QuotientAddGroup.induction_on with
  | H ξ =>
    let z := (ξ : AddCircle (2 * Real.pi))
    let X (k : ℤ) := ξ + (k : ℝ) * (2 * Real.pi)
    let f (k : ℤ) := Real.exp (-(X k) ^ 2 / (4 * d))
    let g (k : ℤ) := Real.exp (-(X k) ^ 2 / (4 * (2 * d)))
    let A := Real.exp (-‖z‖ ^ 2 / (8 * d))
    have hd₂ : 0 < 2 * d := by positivity
    have hg : Summable g := by
      by_contra h
      have hpos := circleHeatKernel_pos (2 * d) hd₂ z
      rw [circleHeatKernel_coe (2 * d) ξ hd₂] at hpos
      change 0 < (Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' k, g k at hpos
      rw [tsum_eq_zero_of_not_summable h, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    have hle (k : ℤ) : f k ≤ A * g k := by
      have hcast : (X k : AddCircle (2 * Real.pi)) = z := by
        dsimp only [X, z]
        rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, smul_zero, add_zero]
      have hnorm : ‖z‖ ≤ ‖X k‖ := by
        rw [← hcast]
        exact QuotientAddGroup.norm_mk_le_norm
      have hsq : ‖z‖ ^ 2 ≤ (X k) ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg z) hnorm 2
      have hdiv : -(X k) ^ 2 / (8 * d) ≤ -‖z‖ ^ 2 / (8 * d) := by
        simpa only [neg_div] using
          neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * d))
      dsimp only [f, g, A]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show 4 * (2 * d) = 8 * d by ring,
        show -(X k) ^ 2 / (4 * d) = -(X k) ^ 2 / (8 * d) + -(X k) ^ 2 / (8 * d) by
          field_simp [ne_of_gt hd]
          ring]
      exact add_le_add hdiv le_rfl
    have hf : Summable f := (hg.mul_left A).of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle
    have hSum := hf.tsum_le_tsum hle (hg.mul_left A)
    rw [tsum_mul_left] at hSum
    have hPre : (Real.sqrt (4 * Real.pi * d))⁻¹ =
        Real.sqrt 2 * (Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ := by
      rw [show 4 * Real.pi * (2 * d) = 2 * (4 * Real.pi * d) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [show Real.sqrt (4 * Real.pi * d) ≠ 0 by positivity,
        show Real.sqrt (2 : ℝ) ≠ 0 by positivity]
    change circleHeatKernel d z ≤ Real.sqrt 2 * A * circleHeatKernel (2 * d) z
    rw [circleHeatKernel_coe d ξ hd, circleHeatKernel_coe (2 * d) ξ hd₂]
    change (Real.sqrt (4 * Real.pi * d))⁻¹ * (∑' k, f k) ≤
      Real.sqrt 2 * A * ((Real.sqrt (4 * Real.pi * (2 * d)))⁻¹ * ∑' k, g k)
    calc
      _ ≤ (Real.sqrt (4 * Real.pi * d))⁻¹ * (A * ∑' k, g k) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = _ := by rw [hPre]; ring

/-- A small-time Gaussian bound in the intrinsic product torus distance
to zero. The volume is the unnormalized product quotient volume. -/
theorem exists_torusHeatKernel_le_gaussian_of_le_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ z : Torus2,
      torusHeatKernel d z ≤ C * Real.exp (-‖z‖ ^ 2 / (8 * d)) / d := by
  obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_two_mul_zero_le_div
  refine ⟨2 * C, by positivity, ?_⟩
  intro d hd hone z
  let S := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2
  have hn : ‖z‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).mpr
    intro j
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mp
    rw [Real.sq_sqrt (show 0 ≤ S by dsimp only [S]; positivity)]
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hs : ‖z‖ ^ 2 ≤ S := by
    simpa only [Real.sq_sqrt (show 0 ≤ S by dsimp only [S]; positivity)] using
      pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hExp : Real.exp (-S / (8 * d)) ≤ Real.exp (-‖z‖ ^ 2 / (8 * d)) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using
      neg_le_neg (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 8 * d))
  have hd₂ : 0 < 2 * d := by positivity
  have hK := (flat_heat_le_diagonal hd₂ z).trans (hFlat d hd hone)
  calc
    _ = circleHeatKernel d (z 0) * circleHeatKernel d (z 1) := by
      rw [torusHeatKernel, Fin.prod_univ_two]
    _ ≤ (Real.sqrt 2 * Real.exp (-‖z 0‖ ^ 2 / (8 * d)) * circleHeatKernel (2 * d) (z 0)) *
        (Real.sqrt 2 * Real.exp (-‖z 1‖ ^ 2 / (8 * d)) * circleHeatKernel (2 * d) (z 1)) :=
      mul_le_mul (circle_heat_le_double_time hd _) (circle_heat_le_double_time hd _)
        (circleHeatKernel_pos d hd _).le
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))
          (circleHeatKernel_pos (2 * d) hd₂ (z 0)).le)
    _ = 2 * Real.exp (-S / (8 * d)) * torusHeatKernel (2 * d) z := by
      rw [torusHeatKernel, Fin.prod_univ_two]
      calc
        _ = (Real.sqrt 2) ^ 2 *
            (Real.exp (-‖z 0‖ ^ 2 / (8 * d)) * Real.exp (-‖z 1‖ ^ 2 / (8 * d))) *
            (circleHeatKernel (2 * d) (z 0) * circleHeatKernel (2 * d) (z 1)) := by ring
        _ = _ := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_add]
          have hsum : -‖z 0‖ ^ 2 / (8 * d) + -‖z 1‖ ^ 2 / (8 * d) = -S / (8 * d) := by
            dsimp only [S]
            ring
          rw [hsum]
    _ ≤ 2 * Real.exp (-‖z‖ ^ 2 / (8 * d)) * (C / d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp (by norm_num)) hK
        (torusHeatKernel_pos hd₂ _).le (by positivity)
    _ = _ := by ring

/-- The pointwise (k=1) terminal derivative bound in Gaussian form.
The denominator (d\sqrt d) is the two-dimensional order-one heat
scaling, with (d=t-s). -/
theorem exists_norm_covariantGradient_isCovHeatKernel_le_gaussian_weightedCurvature01L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Ioc 0 T) B →
      ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 → ∀ (y x : Torus2) (w : E),
      ‖covariantGradient act (B t) (fun z => p s y t z w) x‖ ≤
        C * (1 + 2 * ‖act.toContinuousBilinearMap‖ * Real.sqrt (weightedCurvature01L2Sq S B s t)) *
          ‖w‖ * Real.exp (-(dist x y) ^ 2 / (16 * (t - s))) / ((t - s) * Real.sqrt (t - s)) := by
  obtain ⟨C, hC, hGrad⟩ := exists_norm_covariantGradient_isCovHeatKernel_le_weightedCurvature01L2
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  obtain ⟨D, hD, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨C * Real.sqrt D, mul_pos hC (Real.sqrt_pos.2 hD), ?_⟩
  intro S act hact hskew s t T B hB p hp hs hst ht hone y x w
  let d := t - s
  let P := 1 + 2 * ‖act.toContinuousBilinearMap‖ * Real.sqrt (weightedCurvature01L2Sq S B s t)
  have hd : 0 < d := sub_pos.mpr hst
  have hCoeff : 0 ≤ C * P * ‖w‖ := by
    dsimp only [P]
    positivity
  have hpnt := hGrad S act hact hskew hB hp hs hst ht hone y x w
  have hG := Real.sqrt_le_sqrt (hFlat hd hone (x - y))
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hD.le, ← Real.exp_half] at hG
  rw [show -‖x - y‖ ^ 2 / (8 * d) / 2 = -(dist x y) ^ 2 / (16 * d) by
    rw [dist_eq_norm]
    field_simp [ne_of_gt hd]
    ring] at hG
  calc
    _ ≤ C * P * ‖w‖ * Real.sqrt (torusHeatKernel d (x - y)) / d := hpnt
    _ ≤ C * P * ‖w‖ *
        (Real.sqrt D * Real.exp (-(dist x y) ^ 2 / (16 * d)) / Real.sqrt d) / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG hCoeff) hd.le
    _ = _ := by
      have h₁ : t - s ≠ 0 := ne_of_gt hd
      have h₂ : Real.sqrt (t - s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
      dsimp only [d, P]
      field_simp [h₁, h₂]

end Proofs
end YangMillsGlobal
