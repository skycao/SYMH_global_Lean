/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.RoughBackgroundLateHessianLimit

import YangMillsGlobal.YMFlow.RoughBackgroundTerminalHessianEnergy
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernel

/-! # Weighted terminal Hessian estimates for the late curvature Duhamel window -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace YangMillsGlobal

section LateWindowResponse

open Proofs

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For the late Duhamel response the value and first covariant derivative
have distinct curvature factors. A uniform approximation error in the
force adds only its raw and inverse-root time integrals. -/
theorem exists_covariantCurvatureDuhamel_window_firstJet_le_of_force_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {a t b T : ℝ}, 0 ≤ a → a < t → t ≤ b → b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ (G H : ℝ → C(Torus2, OneFormVal E)), Continuous G → Continuous H →
        ∀ {δ A₀ A₁ : ℝ}, 0 ≤ δ → (∀ s ∈ Icc a t, ‖H s - G s‖ ≤ δ) →
        (∫ s in a..t, ‖G s‖) ≤ A₀ →
        (∫ s in a..t, ‖G s‖ / Real.sqrt (t - s)) ≤ A₁ →
        ∃ J : torusC1Submodule (OneFormVal E), ∀ x,
          J.1.1 x = (∫ s in a..t, ∫ y, q s y t x (H s y)) ∧
          ‖J.1.1 x‖ ≤
            Real.exp (∫ r in 0..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) *
              (A₀ + (b - a) * δ) ∧
          ‖covariantGradientOneForm act (B t) J.1.1 x‖ ≤
            C * curvatureHeatGradientFactor S act B 0 b *
              (A₁ + 2 * Real.sqrt (b - a) * δ) := by
  obtain ⟨C, hC, hK⟩ := exists_covariantCurvatureDuhamel_window_firstJet
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew a t b T ha hat htb hbT hb₁ B hB hPc hFc q hq G H hG hH δ A₀ A₁
    hδ hE hA₀ hA₁
  have ht := ha.trans_lt hat
  have hb := ht.trans_le htb
  have htT := htb.trans hbT
  let z (s : ℝ) := ‖G s‖
  let w (s : ℝ) := ‖H s‖
  let ρ (s : ℝ) := (Real.sqrt (t - s))⁻¹
  have hz : ContinuousOn z (Icc a t) := hG.norm.continuousOn
  have hw : ContinuousOn w (Icc a t) := hH.norm.continuousOn
  have hρ : IntervalIntegrable ρ volume a t := intervalIntegrable_invSqrt_window hat.le
  have hzi : IntervalIntegrable z volume a t := hz.intervalIntegrable_of_Icc hat.le
  have hwi : IntervalIntegrable w volume a t := hw.intervalIntegrable_of_Icc hat.le
  have hzρ : IntervalIntegrable (fun s => z s * ρ s) volume a t := by
    have hz' : ContinuousOn z (uIcc a t) := by rwa [uIcc_of_le hat.le]
    exact hρ.continuousOn_mul hz'
  have hwρ : IntervalIntegrable (fun s => w s * ρ s) volume a t := by
    have hw' : ContinuousOn w (uIcc a t) := by rwa [uIcc_of_le hat.le]
    exact hρ.continuousOn_mul hw'
  have hwz (s : ℝ) (hs : s ∈ Icc a t) : w s ≤ z s + δ := by
    dsimp only [w, z]
    have hEq : H s = G s + (H s - G s) := by abel
    calc
      ‖H s‖ = ‖G s + (H s - G s)‖ := congrArg norm hEq
      _ ≤ ‖G s‖ + ‖H s - G s‖ := norm_add_le (G s) (H s - G s)
      _ ≤ ‖G s‖ + δ := add_le_add le_rfl (hE s hs)
  have hIntW : (∫ s in a..t, w s) ≤ A₀ + (b - a) * δ := by
    have hIδ : IntervalIntegrable (fun _ : ℝ => δ) volume a t := intervalIntegrable_const
    calc
      _ ≤ ∫ s in a..t, z s + δ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hat.le hwi (hzi.add hIδ)
          (fun s hs => hwz s (Ioo_subset_Icc_self hs))
      _ = (∫ s in a..t, z s) + (t - a) * δ := by
        rw [intervalIntegral.integral_add hzi hIδ, intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := add_le_add hA₀ (mul_le_mul_of_nonneg_right (sub_le_sub_right htb _) hδ)
  have hIntWρ : (∫ s in a..t, w s / Real.sqrt (t - s)) ≤ A₁ + 2 * Real.sqrt (b - a) * δ := by
    simp only [div_eq_mul_inv]
    change (∫ s in a..t, w s * ρ s) ≤ _
    calc
      _ ≤ ∫ s in a..t, z s * ρ s + δ * ρ s :=
        intervalIntegral.integral_mono_on_of_le_Ioo hat.le hwρ (hzρ.add (hρ.const_mul δ))
          (fun s hs => ((mul_le_mul_of_nonneg_right (hwz s (Ioo_subset_Icc_self hs))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (add_mul _ _ _)))
      _ = (∫ s in a..t, z s / Real.sqrt (t - s)) + 2 * Real.sqrt (t - a) * δ := by
        rw [intervalIntegral.integral_add hzρ (hρ.const_mul δ),
          intervalIntegral.integral_const_mul δ ρ]
        have hρEq : (∫ s in a..t, ρ s) = 2 * Real.sqrt (t - a) := integral_invSqrt_window hat.le
        rw [hρEq]
        simp only [div_eq_mul_inv, ρ]
        ring
      _ ≤ _ := add_le_add hA₁ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right htb _)) zero_le_two) hδ)
  have hLagW : IntervalIntegrable (fun s => ‖H s‖ / Real.sqrt (t - s)) volume a t :=
    by simpa only [w, ρ, div_eq_mul_inv] using hwρ
  obtain ⟨J, hJ⟩ := hK S act hAct hSkew hB hq ha hat htT (htb.trans hb₁) H hH.continuousOn hwi hLagW
  let P (r : ℝ) := ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖
  have hPt : IntervalIntegrable P volume 0 t :=
    (hPc.mono (Icc_subset_Icc_right htb)).intervalIntegrable_of_Icc ht.le
  have hPmono : (∫ r in 0..t, P r) ≤ ∫ r in 0..b, P r :=
    intervalIntegral.integral_mono_interval le_rfl ht.le htb
      (Eventually.of_forall fun _ =>
        Real.iSup_nonneg (fun _ => ContinuousLinearMap.opNorm_nonneg _))
      (hPc.intervalIntegrable_of_Icc hb.le)
  have hMmono := curvatureHeatGradientFactor_le_final_of_continuousOn S act ht.le htb hPc hFc
  have hM := curvatureHeatGradientFactor_nonneg S act B hb.le
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  refine ⟨J, fun x => ⟨(hJ x).1, ?_, ?_⟩⟩
  · rw [(hJ x).1]
    exact (norm_covariantCurvatureDuhamel_window_value_le S act hSkew ha hat htT hB' hq hPt H
      hwi x).trans
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hPmono)
        (intervalIntegral.integral_nonneg hat.le fun _ _ => norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hIntW (Real.exp_nonneg _)))
  · exact (hJ x).2.2.2.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMmono hC.le)
        (intervalIntegral.integral_nonneg hat.le fun _ _ => by positivity)).trans
        (mul_le_mul_of_nonneg_left hIntWρ (mul_nonneg hC.le hM)))

end LateWindowResponse

section TerminalIntegralBound

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Nonuniform time-integral bounds for the genuine late forced
Hessian, with separate zeroth- and first-jet curvature terms. -/
theorem norm_terminalCovariantHessian_forced_zero_le_of_integral_bounds
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℝ → Torus2 → OneFormVal E}
    (hu : ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hu₀ : ∀ y, u a y = 0)
    (hG : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (hEq : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun r => u r y)
      (covLapCurv S act (B s) (u s) y + G s y) s)
    {m₀ m₁ m₂ g : ℝ → ℝ} (hm₀ : ContinuousOn m₀ (Icc a b))
    (hm₁ : ContinuousOn m₁ (Icc a b)) (hm₂ : ContinuousOn m₂ (Icc a b))
    (hg : ContinuousOn g (Icc a b)) {U₀ U₁ : ℝ}
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s)
    (hU₀ : ∀ s ∈ Icc a b, ∀ y, ‖u s y‖ ≤ U₀)
    (hU₁ : ∀ s ∈ Icc a b, ∀ y, ‖covariantGradientOneForm act (B s) (u s) y‖ ≤ U₁)
    (hG₁ : ∀ s ∈ Icc a b, ∀ y, ‖covariantGradientOneForm act (B s) (G s) y‖ ≤ g s)
    (x : Torus2) :
    ‖covariantHessianOneForm act (B b) (u b) x‖ ≤
      Real.exp (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * m₀ s) *
        (128 * ‖act.toContinuousBilinearMap‖ *
            (∫ s in a..b, 3 * m₁ s * U₁ + m₂ s * U₀) +
          4 * Real.sqrt (∫ s in a..b, g s ^ 2) + 8 * (∫ s in a..b, g s / Real.sqrt (b - s))) := by
  obtain ⟨F, R, H, hPaths, hEnergy⟩ :=
    exists_terminalCovariantHessian_bound_forced_zero S act hAct hSkew ha hab hb hB hu hu₀ hG hEq
  let N (s : ℝ) : ℝ := ∑ j : Fin 2, ‖H j s‖
  let L (s : ℝ) := ‖R s‖ + N s / Real.sqrt (2 * (b - s))
  let c (s : ℝ) := 96 * ‖act.toContinuousBilinearMap‖ * m₀ s
  let r (s : ℝ) := 32 * ‖act.toContinuousBilinearMap‖ * (3 * m₁ s * U₁ + m₂ s * U₀)
  let d (s : ℝ) := g s / Real.sqrt (b - s)
  let y₀ : Torus2 := torusProj 0
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hU₀' := (norm_nonneg _).trans (hU₀ a haI y₀)
  have hU₁' := (norm_nonneg _).trans (hU₁ a haI y₀)
  have hr₀ (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ r s := by
    have h₁ := (norm_nonneg _).trans (hF₁ s hs y₀ 0 1 0)
    have h₂ := (norm_nonneg _).trans (hF₂ s hs y₀ 0 1 0 0)
    dsimp only [r]
    positivity
  have hF (s : ℝ) (hs : s ∈ Icc a b) : ‖F s‖ ≤ m₀ s := by
    apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hF₀ s hs y₀))).2
    intro y
    rw [(hPaths s hs y).1]
    exact hF₀ s hs y
  have hR (s : ℝ) (hs : s ∈ Icc a b) : ‖R s‖ ≤ r s := by
    have h₁ := (norm_nonneg _).trans (hF₁ s hs y₀ 0 1 0)
    have h₂ := (norm_nonneg _).trans (hF₂ s hs y₀ 0 1 0 0)
    apply (ContinuousMap.norm_le _ (hr₀ s hs)).2
    intro y
    rw [(hPaths s hs y).2.1]
    refine (norm_covariantHessianCurvatureForce_le S act (B s) (u s) y
      (hF₁ s hs y) (hF₂ s hs y)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hU₁ s hs y) (by positivity))
        (mul_le_mul_of_nonneg_left (hU₀ s hs y) h₂)) (by positivity)
  have hN₀ (s : ℝ) : 0 ≤ N s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN (s : ℝ) (hs : s ∈ Icc a b) : N s ≤ 2 * g s := by
    have hH (j : Fin 2) : ‖H j s‖ ≤ g s := by
      apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hG₁ s hs y₀))).2
      intro y
      rw [(hPaths s hs y).2.2 j, norm_covariantHessianForceFlux_eq]
      exact hG₁ s hs y
    dsimp only [N]
    rw [Fin.sum_univ_two]
    exact (add_le_add (hH 0) (hH 1)).trans_eq (by ring)
  have hcI : IntervalIntegrable c volume a b := (hm₀.const_mul _).intervalIntegrable_of_Icc hab.le
  have hrC : ContinuousOn r (Icc a b) :=
    (((hm₁.const_mul (3 : ℝ)).mul_const U₁).add (hm₂.mul_const U₀)).const_mul _
  have hrI : IntervalIntegrable r volume a b := hrC.intervalIntegrable_of_Icc hab.le
  have hLag := intervalIntegrable_invSqrt_window hab.le
  have hdI : IntervalIntegrable d volume a b := by
    have hg' : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hab.le]
    have h := hLag.mul_continuousOn hg'
    simpa only [d, div_eq_mul_inv, mul_comm] using h
  have hIC : (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) ≤ ∫ s in a..b, c s := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le _ hcI
    filter_upwards with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hF s (Ioc_subset_Icc_self hs)) (by positivity)
  have hIN : (∫ s in a..b, N s ^ 2) ≤ 4 * (∫ s in a..b, g s ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le _
      (((hg.pow 2).const_mul (4 : ℝ)).intervalIntegrable_of_Icc hab.le)
    filter_upwards with s hs
    change ‖N s ^ 2‖ ≤ 4 * g s ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (hN₀ s) (hN s (Ioc_subset_Icc_self hs)) 2).trans_eq (by ring)
  have hIL : ‖∫ s in a..b, L s‖ ≤ (∫ s in a..b, r s) + 2 * (∫ s in a..b, d s) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hrI (hdI.const_mul 2)]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le _ (hrI.add (hdI.const_mul 2))
    filter_upwards with s hs
    have hInv : (Real.sqrt (2 * (b - s)))⁻¹ ≤ (Real.sqrt (b - s))⁻¹ := by
      by_cases heq : s = b
      · simp [heq]
      have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 heq)
      exact (inv_le_inv₀ (Real.sqrt_pos.2 (mul_pos (by norm_num) hpos))
        (Real.sqrt_pos.2 hpos)).2 (Real.sqrt_le_sqrt (by linarith))
    rw [Real.norm_of_nonneg (by dsimp only [L]; positivity)]
    dsimp only [L, d]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    exact add_le_add (hR s (Ioc_subset_Icc_self hs))
      (mul_le_mul (hN s (Ioc_subset_Icc_self hs)) hInv (inv_nonneg.mpr (Real.sqrt_nonneg _))
        ((hN₀ s).trans (hN s (Ioc_subset_Icc_self hs))))
  let X := Real.sqrt (∫ s in a..b, g s ^ 2)
  let Y := (∫ s in a..b, r s) + 2 * (∫ s in a..b, d s)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := (norm_nonneg _).trans hIL
  have hXX : X ^ 2 = ∫ s in a..b, g s ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _))
  have hILsq : (∫ s in a..b, L s) ^ 2 ≤ Y ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hIL 2
  have hCore : 4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2 ≤ (4 * X + 4 * Y) ^ 2 := calc
    _ ≤ 4 * (4 * X ^ 2) + 8 * Y ^ 2 := by
      rw [hXX]
      exact add_le_add (mul_le_mul_of_nonneg_left hIN (by norm_num))
        (mul_le_mul_of_nonneg_left hILsq (by norm_num))
    _ ≤ _ := by nlinarith only [sq_nonneg Y, mul_nonneg hX hY]
  have hEnd := hEnergy x
  change ‖covariantHessianOneForm act (B b) (u b) x‖ ^ 2 ≤
    Real.exp (2 * ∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) *
      (4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2) at hEnd
  have hExp : Real.exp (2 * ∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * ‖F s‖) ≤
      Real.exp (∫ s in a..b, c s) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hIC])
  have hCore₀ : 0 ≤ 4 * (∫ s in a..b, N s ^ 2) + 8 * (∫ s in a..b, L s) ^ 2 :=
    add_nonneg (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _))) (by positivity)
  have hSq := hEnd.trans (mul_le_mul hExp hCore hCore₀ (sq_nonneg _))
  rw [← mul_pow] at hSq
  have hLe := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ Real.exp (∫ s in a..b, c s) *
      (4 * X + 4 * Y) by positivity)).mp hSq
  have hrEq : (∫ s in a..b, r s) = (32 * ‖act.toContinuousBilinearMap‖) *
      (∫ s in a..b, 3 * m₁ s * U₁ + m₂ s * U₀) := intervalIntegral.integral_const_mul _ _
  refine hLe.trans_eq ?_
  dsimp only [c, X, Y, d]
  rw [hrEq]
  ring

end TerminalIntegralBound

/-- Removing the source-time factor on the late half costs at most
the inverse factor at the midpoint. Both integrals use the same
actual nonnegative quantity. -/
theorem halfTime_mul_late_integral_le_weighted {b : ℝ} (hb : 0 < b)
    {f w : ℝ → ℝ} (h : IntervalIntegrable f volume (b / 2) b)
    (hw : IntervalIntegrable (fun s => w s * f s) volume 0 b)
    (hf₀ : ∀ s ∈ Icc 0 b, 0 ≤ f s) (hw₀ : ∀ s ∈ Icc 0 b, 0 ≤ w s)
    (hwm : ∀ s ∈ Ioo (b / 2) b, w (b / 2) ≤ w s) :
    w (b / 2) * (∫ s in (b / 2)..b, f s) ≤ ∫ s in 0..b, w s * f s := by
  have ha : 0 ≤ b / 2 := by positivity
  have hab : b / 2 ≤ b := by linarith only [hb]
  have hsub : uIcc (b / 2) b ⊆ uIcc (0 : ℝ) b := by
    rw [uIcc_of_le hab, uIcc_of_le hb.le]
    exact Icc_subset_Icc_left ha
  calc
    _ = ∫ s in (b / 2)..b, w (b / 2) * f s := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (b / 2)..b, w s * f s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab (h.const_mul _) (hw.mono_set hsub)
        (fun s hs => mul_le_mul_of_nonneg_right (hwm s hs) (hf₀ s ⟨ha.trans hs.1.le, hs.2.le⟩))
    _ ≤ _ := by
      have hsub₀ : uIcc (0 : ℝ) (b / 2) ⊆ uIcc (0 : ℝ) b := by
        rw [uIcc_of_le ha, uIcc_of_le hb.le]
        exact Icc_subset_Icc_right hab
      rw [← intervalIntegral.integral_add_adjacent_intervals (hw.mono_set hsub₀) (hw.mono_set hsub)]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg ha fun s hs =>
        mul_nonneg (hw₀ s ⟨hs.1, hs.2.trans hab⟩) (hf₀ s ⟨hs.1, hs.2.trans hab⟩))

/-- The late-half L² force norm is controlled by the genuine (s g(s))
weighted norm, including the actual terminal face. -/
theorem halfTime_mul_late_L2_le_weighted {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s => g s ^ 2) volume (b / 2) b)
    (hgw : IntervalIntegrable (fun s => (s * g s) ^ 2) volume 0 b) :
    (b / 2) * Real.sqrt (∫ s in (b / 2)..b, g s ^ 2) ≤
      Real.sqrt (∫ s in 0..b, (s * g s) ^ 2) := by
  have hpos : 0 ≤ b / 2 := by positivity
  have hab : b / 2 ≤ b := by linarith only [hb]
  let w (s : ℝ) := s ^ 2
  have hwi : IntervalIntegrable (fun s => w s * g s ^ 2) volume 0 b := by
    simpa only [w, mul_pow] using hgw
  have hs := halfTime_mul_late_integral_le_weighted hb hg hwi
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun s hs => pow_le_pow_left₀ hpos hs.1.le 2)
  have hI : 0 ≤ ∫ s in (b / 2)..b, g s ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hI' : 0 ≤ ∫ s in 0..b, (s * g s) ^ 2 :=
    intervalIntegral.integral_nonneg hb.le fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (mul_nonneg hpos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt hI, Real.sq_sqrt hI']
  simpa only [w, mul_pow] using hs


private theorem integral_shifted_square {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (ε : ℝ) :
    (∫ s in a..b, (g s + ε) ^ 2) =
      (∫ s in a..b, g s ^ 2) + (2 * ε) * (∫ s in a..b, g s) + (b - a) * ε ^ 2 := by
  have hI := hg.intervalIntegrable_of_Icc (μ := volume) hab
  have hI₂ : IntervalIntegrable (fun s => g s ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hI₀ : IntervalIntegrable (fun _ : ℝ => ε ^ 2) volume a b := intervalIntegrable_const
  calc
    _ = ∫ s in a..b, (g s ^ 2 + (2 * ε) * g s) + ε ^ 2 :=
      intervalIntegral.integral_congr (fun s _ => by ring)
    _ = _ := by
      rw [intervalIntegral.integral_add (hI₂.add (hI.const_mul (2 * ε))) hI₀,
        intervalIntegral.integral_add hI₂ (hI.const_mul (2 * ε)),
        intervalIntegral.integral_const_mul (2 * ε), intervalIntegral.integral_const, smul_eq_mul]

/-- Uniform additive force errors tend to zero in the two late-window
norms appearing in the terminal Hessian estimate. -/
theorem tendsto_terminal_force_terms_of_constant_error {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n =>
      4 * Real.sqrt (∫ s in a..b, (g s + ε n) ^ 2) +
        8 * (∫ s in a..b, (g s + ε n) / Real.sqrt (b - s))) atTop
      (𝓝 (4 * Real.sqrt (∫ s in a..b, g s ^ 2) +
        8 * (∫ s in a..b, g s / Real.sqrt (b - s)))) := by
  let q := ∫ s in a..b, g s ^ 2
  let I := ∫ s in a..b, g s
  let d := ∫ s in a..b, g s / Real.sqrt (b - s)
  have hLag := intervalIntegrable_invSqrt_window hab
  have hd : IntervalIntegrable (fun s => g s / Real.sqrt (b - s)) volume a b := by
    have hg' : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hab]
    simpa only [div_eq_mul_inv, mul_comm] using
      hLag.mul_continuousOn hg'
  have hShift (c : ℝ) : (∫ s in a..b, (g s + c) / Real.sqrt (b - s)) =
      d + c * (2 * Real.sqrt (b - a)) := by
    simp only [add_div]
    have hci : IntervalIntegrable (fun s => c / Real.sqrt (b - s)) volume a b := by
      simpa only [div_eq_mul_inv] using hLag.const_mul c
    rw [intervalIntegral.integral_add hd hci]
    change d + (∫ s in a..b, c * (Real.sqrt (b - s))⁻¹) = _
    rw [intervalIntegral.integral_const_mul, integral_invSqrt_window hab]
  let A (x : ℝ) := 4 * Real.sqrt (q + (2 * x) * I + (b - a) * x ^ 2) +
    8 * (d + x * (2 * Real.sqrt (b - a)))
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  have hT := (hAc.tendsto 0).comp hε
  have hEq : (fun n => 4 * Real.sqrt (∫ s in a..b, (g s + ε n) ^ 2) +
      8 * (∫ s in a..b, (g s + ε n) / Real.sqrt (b - s))) = A ∘ ε := by
    funext n
    rw [integral_shifted_square hab hg (ε n), hShift (ε n)]
    rfl
  rw [hEq]
  simpa [A] using hT

section TerminalIntegralLimit

open Proofs

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The nonuniform late energy estimate passes through uniform convergence
of the genuine smooth Hessians. This keeps the actual time integrals of
the force and curvature, with no supremum-in-time loss. -/
theorem norm_terminalCovariantHessian_limit_le_of_smooth_forced
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hAct : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {u G : ℕ → ℝ → Torus2 → OneFormVal E}
    (hu : ∀ k, ContDiffOn ℝ 4 (fun p : ℝ × (Fin 2 → ℝ) => u k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hu₀ : ∀ k y, u k a y = 0)
    (hG : ∀ k, ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => G k p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hEq : ∀ k s, s ∈ Ioo a b → ∀ y, HasDerivAt (fun r => u k r y)
      (covLapCurv S act (B s) (u k s) y + G k s y) s)
    {m₀ m₁ m₂ g : ℝ → ℝ} (hm₀ : ContinuousOn m₀ (Icc a b))
    (hm₁ : ContinuousOn m₁ (Icc a b)) (hm₂ : ContinuousOn m₂ (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hF₀ : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s)
    (hF₁ : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s)
    (hF₂ : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s)
    {v₀ v₁ ε : ℕ → ℝ} {V₀ V₁ : ℝ}
    (hv₀ : Tendsto v₀ atTop (𝓝 V₀)) (hv₁ : Tendsto v₁ atTop (𝓝 V₁))
    (hε : Tendsto ε atTop (𝓝 0))
    (hU₀ : ∀ k s, s ∈ Icc a b → ∀ y, ‖u k s y‖ ≤ v₀ k)
    (hU₁ : ∀ k s, s ∈ Icc a b → ∀ y, ‖covariantGradientOneForm act (B s) (u k s) y‖ ≤ v₁ k)
    (hG₁ : ∀ k s, s ∈ Icc a b → ∀ y,
      ‖covariantGradientOneForm act (B s) (G k s) y‖ ≤ g s + ε k)
    {Q : ℕ → C(Torus2, OneFormVal (OneFormVal (OneFormVal E)))}
    {Q₀ : C(Torus2, OneFormVal (OneFormVal (OneFormVal E)))}
    (hQ : ∀ k x, Q k x = covariantHessianOneForm act (B b) (u k b) x)
    (hQL : Tendsto Q atTop (𝓝 Q₀)) (x : Torus2) :
    ‖Q₀ x‖ ≤
      Real.exp (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * m₀ s) *
        (128 * ‖act.toContinuousBilinearMap‖ *
            (∫ s in a..b, 3 * m₁ s * V₁ + m₂ s * V₀) +
          4 * Real.sqrt (∫ s in a..b, g s ^ 2) + 8 * (∫ s in a..b, g s / Real.sqrt (b - s))) := by
  let c := Real.exp (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * m₀ s)
  let L := 128 * ‖act.toContinuousBilinearMap‖
  have hIL (x y : ℝ) : (∫ s in a..b, 3 * m₁ s * x + m₂ s * y) =
      3 * (∫ s in a..b, m₁ s) * x + (∫ s in a..b, m₂ s) * y := by
    have h₁ := hm₁.intervalIntegrable_of_Icc (μ := volume) hab.le
    have h₂ := hm₂.intervalIntegrable_of_Icc (μ := volume) hab.le
    rw [intervalIntegral.integral_add ((h₁.const_mul 3).mul_const x) (h₂.mul_const y),
      intervalIntegral.integral_mul_const x (fun s => 3 * m₁ s),
      intervalIntegral.integral_mul_const y m₂,
      intervalIntegral.integral_const_mul 3 m₁]
  have hRLim : Tendsto (fun k => L * (∫ s in a..b, 3 * m₁ s * v₁ k + m₂ s * v₀ k))
      atTop (𝓝 (L * (∫ s in a..b, 3 * m₁ s * V₁ + m₂ s * V₀))) := by
    simp only [hIL]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hv₁).add (tendsto_const_nhds.mul hv₀))
  have hGLim := tendsto_terminal_force_terms_of_constant_error hab.le hg hε
  have hC : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hLim := hC.mul (hRLim.add hGLim)
  let ev := ContinuousMap.evalCLM (R := ℝ) (M := OneFormVal (OneFormVal (OneFormVal E))) x
  have hEL : Tendsto (fun k => ‖Q k x‖) atTop (𝓝 ‖Q₀ x‖) :=
    (ev.continuous.norm.tendsto Q₀).comp hQL
  rw [add_assoc]
  apply le_of_tendsto_of_tendsto hEL hLim
  filter_upwards with k
  rw [hQ k x]
  have h := norm_terminalCovariantHessian_forced_zero_le_of_integral_bounds S act hAct hSkew
    ha hab hb hB (hu k) (hu₀ k) (hG k) (hEq k)
    hm₀ hm₁ hm₂ (hg.add continuousOn_const) hF₀ hF₁ hF₂ (hU₀ k) (hU₁ k) (hG₁ k) x
  simpa only [Pi.add_apply, add_assoc, c, L] using h

end TerminalIntegralLimit

section LateHessianWindowBound

open Proofs

variable {n : ℕ} {𝔨 E V : Type*}
  [NormedAddCommGroup 𝔨] [InnerProductSpace ℝ 𝔨] [FiniteDimensional ℝ 𝔨]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Quantitative terminal Hessian of the genuine late curvature-Duhamel window. -/
theorem exists_covariantCurvatureDuhamel_window_hessian_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {a b T : ℝ} (_ha : 0 < a) (hab : a < b), b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      ∀ {m₀ m₁ m₂ : ℝ → ℝ},
        ContinuousOn m₀ (Icc a b) → ContinuousOn m₁ (Icc a b) → ContinuousOn m₂ (Icc a b) →
        (∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s) →
        (∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
          ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s) →
        (∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
          ‖covD S.bracket (B s) e (covD S.bracket (B s) d
            (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s) →
      ∀ (G : C(Icc a b, torusC1Submodule (OneFormVal E))) {g : ℝ → ℝ} {A₁ : ℝ},
        ContinuousOn g (Icc a b) →
        (∀ s : Icc a b, ∀ y, ‖covariantGradientOneForm act (B s) (G s).1.1 y‖ ≤ g s) →
        (∀ t ∈ Ioc a b, (∫ s in a..t,
          ‖IccExtend hab.le (fun r : Icc a b => (G r).1.1) s‖ / Real.sqrt (t - s)) ≤ A₁) →
        ∃ J : torusC1Submodule (OneFormVal E),
        ∃ Q : C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
          (∀ x, J.1.1 x = ∫ s in a..b, ∫ y,
            q s y b x ((IccExtend hab.le (fun r : Icc a b => (G r).1.1) s) y)) ∧
          (∀ x, Q x = covariantHessianOneForm act (B b) J.1.1 x) ∧
          ∀ x, ‖Q x‖ ≤
            Real.exp (∫ s in a..b, 96 * ‖act.toContinuousBilinearMap‖ * m₀ s) *
              (128 * ‖act.toContinuousBilinearMap‖ *
                  (∫ s in a..b, 3 * m₁ s * (C * curvatureHeatGradientFactor S act B 0 b * A₁) +
                    m₂ s * (Real.exp (∫ r in 0..b, ⨆ z : Torus2,
                        ‖curvatureHeatPotential S act (B r) z‖) *
                      ∫ s in a..b, ‖IccExtend hab.le (fun r : Icc a b => (G r).1.1) s‖)) +
                4 * Real.sqrt (∫ s in a..b, g s ^ 2) +
                8 * (∫ s in a..b, g s / Real.sqrt (b - s))) := by
  obtain ⟨C', hC', hFE⟩ := exists_covariantCurvatureDuhamel_window_firstJet_le_of_force_error
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C', hC', ?_⟩
  intro S act hAct hSkew a b T ha hab hbT hb₁ B hB hPc hFc q hq m₀ m₁ m₂ hm₀ hm₁ hm₂
    hF₀ hF₁ hF₂ G g A₁ hg hG₁ hA₁
  -- The approximating Hessians converge using uniform bounds on this compact slab.
  obtain ⟨c₀, hc₀⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hm₀
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hm₁
  obtain ⟨c₂, hc₂⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hm₂
  have hF₀c : ∀ s ∈ Icc a b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ c₀ := fun s hs y =>
    (hF₀ s hs y).trans ((le_abs_self (m₀ s)).trans (hc₀ s hs))
  have hF₁c : ∀ s ∈ Icc a b, ∀ y (i j d : Fin 2),
      ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ c₁ := fun s hs y i j d =>
    (hF₁ s hs y i j d).trans ((le_abs_self (m₁ s)).trans (hc₁ s hs))
  have hF₂c : ∀ s ∈ Icc a b, ∀ y (i j d e : Fin 2),
      ‖covD S.bracket (B s) e (covD S.bracket (B s) d
        (fun z => curvature S (B s) z i j)) y‖ ≤ c₂ := fun s hs y i j d e =>
    (hF₂ s hs y i j d e).trans ((le_abs_self (m₂ s)).trans (hc₂ s hs))
  -- verbatim from `exists_covariantCurvatureDuhamel_window_hessian_limit`
  -- (renamed C→Cs, A→Aj, A₁→A₁j)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp only [ε]; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεM {k N : ℕ} (hk : N ≤ k) : ε k ≤ ε N := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1)
  choose F u hFs hFG hus hu₀ hEq hUK using (fun k =>
    exists_smooth_forcedCovLapCurvSlab_kernel_approx S act hSkew ha hab hbT hB hq G (hε k))
  let AF (k : ℕ) (r : ℝ) : C(Torus2, OneFormVal E) :=
    IccExtend hab.le (fun s : Icc a b => (F k s).1.1) r
  let AG (r : ℝ) : C(Torus2, OneFormVal E) :=
    IccExtend hab.le (fun s : Icc a b => (G s).1.1) r
  have hAF (k : ℕ) : Continuous (AF k) :=
    (continuousOn_torusValuePath_of_lift (u := fun r => (F k r).1.1)
      (a := a) (b := b) (hFs k).continuous.continuousOn).domRestrict.Icc_extend'
  have hAG : Continuous AG :=
    ((continuous_fst.comp continuous_subtype_val).comp G.continuous).Icc_extend'
  have hAFe (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : AF k s = (F k s).1.1 :=
    IccExtend_of_mem hab.le _ hs
  have hAGe (s : Icc a b) : AG s = (G s).1.1 := IccExtend_of_mem hab.le _ s.property
  have hFGe (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : ‖AF k s - AG s‖ ≤ ε k := by
    rw [hAFe k s hs, hAGe ⟨s, hs⟩]
    exact (norm_torusJetValue_sub_le _ _).trans (hFG k ⟨s, hs⟩).le
  have hUK' (k : ℕ) (t : ℝ) (ht : t ∈ Ioc a b) (x : Torus2) :
      u k t x = ∫ s in a..t, ∫ y, q s y t x (AF k s y) := by
    rw [hUK k t ht x]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1.le
    intro s hs
    exact congrArg (fun g : C(Torus2, OneFormVal E) => ∫ y, q s y t x (g y))
      (hAFe k s ⟨hs.1.le, hs.2.le.trans ht.2⟩).symm
  have hu₁ (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) : ContDiff ℝ 1 (u k s ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun r x => u k r x) ((hus k).of_le (by simp)) hs
  let JF (k : ℕ) (s : Icc a b) := torusFirstJet (u k s) (hu₁ k s s.property)
  obtain ⟨Cs, hCs, hStab⟩ := exists_covariantCurvatureDuhamel_window_stability
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  let P := Real.exp (∫ r in 0..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖)
  let M := curvatureHeatGradientFactor S act B 0 b
  let C₀ := P * (b - a)
  let C₁ := 2 * Cs * M * Real.sqrt (b - a)
  have hM : 0 ≤ M := curvatureHeatGradientFactor_nonneg S act B (ha.trans hab).le
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, P]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hB' : IsYMFlowOn S (Ioc 0 T) B :=
    ⟨hB.1.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl),
      fun r hr => hB.2 r (interior_mono Ioc_subset_Icc_self hr)⟩
  have hBS : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    (hB.1.of_le (by simp)).mono
      (Set.prod_mono (fun _ hs => ⟨ha.le.trans hs.1, hs.2.trans hbT⟩) Subset.rfl)
  obtain ⟨A, hA, hBA⟩ := exists_bound_torusLift_slab hBS.continuousOn
  let Cg := 4 * (1 + ‖act.toContinuousBilinearMap‖ * A)
  let D := C₀ + C₁ + Cg
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  have hη : Tendsto (fun N => D * (2 * ε N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hεL)
  have hFGsub (k l N : ℕ) (hk : N ≤ k) (hl : N ≤ l) (s : Icc a b) :
      ‖F k s - F l s‖ ≤ 2 * ε N := by
    calc
      _ ≤ ‖F k s - G s‖ + ‖G s - F l s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε N + ε N :=
        add_le_add ((hFG k s).le.trans (hεM hk))
          ((norm_sub_rev (G s) (F l s)).trans_le ((hFG l s).le.trans (hεM hl)))
      _ = _ := (two_mul _).symm
  have hError (k l N : ℕ) (hk : N ≤ k) (hl : N ≤ l) (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖u k s y - u l s y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) (u k s) y -
          covariantGradientOneForm act (B s) (u l s) y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) ((F k s).1.1) y -
          covariantGradientOneForm act (B s) ((F l s).1.1) y‖ ≤ D * (2 * ε N) := by
    have hε₀ : 0 ≤ 2 * ε N := by positivity
    have hfg : ‖covariantGradientOneForm act (B s) (F k s).1.1 y -
        covariantGradientOneForm act (B s) (F l s).1.1 y‖ ≤ Cg * (2 * ε N) :=
      (norm_covariantGradientAtJet_sub_le act (B s) y (F k s) (F l s)).trans
        (mul_le_mul (by dsimp only [Cg]; gcongr; exact hBA s hs y)
          (hFGsub k l N hk hl ⟨s, hs⟩) (norm_nonneg _) hCg)
    suffices h : ‖u k s y - u l s y‖ ≤ D * (2 * ε N) ∧
        ‖covariantGradientOneForm act (B s) (u k s) y -
          covariantGradientOneForm act (B s) (u l s) y‖ ≤ D * (2 * ε N) from
      ⟨h.1, h.2, hfg.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀)⟩
    rcases eq_or_lt_of_le hs.1 with heq | hlt
    · subst s
      simp only [hu₀, sub_self, norm_zero, and_self]
      exact mul_nonneg (by dsimp only [D]; positivity) hε₀
    · have hs' : s ∈ Ioc a b := ⟨hlt, hs.2⟩
      have h := hStab S act hAct hSkew ha.le hlt hs.2 hbT hb₁ hB hPc hFc hq
        (AF k) (AF l) (hAF k) (hAF l) hε₀
        (fun r hr => by
          rw [hAFe k r hr, hAFe l r hr]
          exact (norm_torusJetValue_sub_le _ _).trans (hFGsub k l N hk hl ⟨r, hr⟩))
        (JF k ⟨s, hs⟩) (JF l ⟨s, hs⟩) (hUK' k s hs') (hUK' l s hs') y
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀),
        h.2.trans (mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) hε₀)⟩
  obtain ⟨Q, Q₀, hQ, hQL⟩ := exists_terminalCovariantHessian_tendsto_of_smooth_forced
    S act hAct hSkew ha hab hbT hB'
    (u := fun k s y => u k s y) (G := fun k s y => (F k s).1.1 y)
    (fun k => (hus k).of_le (by simp))
    (fun k y => by simp [hu₀])
    (fun k => ((hFs k).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn)
    hEq hF₀c hF₁c hF₂c hη hError
  obtain ⟨_, _, hJet⟩ := exists_covariantCurvatureDuhamel_window_firstJet
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  have hAGi : IntervalIntegrable (fun s => ‖AG s‖) volume a b :=
    hAG.norm.continuousOn.intervalIntegrable_of_Icc hab.le
  obtain ⟨A₀, hA₀n⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hAG.norm.continuousOn
  obtain ⟨_, _, hAGi', _⟩ := intervalIntegrable_force_window_and_invSqrt_le hab.le
    hAG.norm.continuousOn
    (fun s hs => (le_abs_self ‖AG s‖).trans (hA₀n s hs))
  obtain ⟨J, hJ⟩ := hJet S act hAct hSkew hB hq ha.le hab hbT hb₁ AG hAG.continuousOn hAGi hAGi'
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hB₁ := contDiff_torusLift_slice (f := B) hBS hbb
  let B₁ : C(Torus2, OneFormVal 𝔨) := ⟨B b, continuous_of_continuous_comp_torusProj hB₁.continuous⟩
  let Aj (k : ℕ) : C(Torus2, OneFormVal (OneFormVal E)) :=
    ⟨_, continuous_covariantGradientOneForm_of_lift act B₁.continuous (hu₁ k b hbb)⟩
  let A₁j : C(Torus2, OneFormVal (OneFormVal E)) :=
    ⟨_, continuous_covariantGradientOneForm_of_lift act B₁.continuous (contDiff_torusC1Value J)⟩
  have hAD (k : ℕ) : dist (Aj k) A₁j ≤ C₁ * ε k := by
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hC₁ (hε k).le)).mpr
    intro x
    exact (hStab S act hAct hSkew ha.le hab le_rfl hbT hb₁ hB hPc hFc hq
      (AF k) AG (hAF k) hAG (hε k).le (hFGe k)
      (JF k ⟨b, hbb⟩) J (hUK' k b ⟨hab, le_rfl⟩) (fun y => (hJ y).1) x).2
  have hAL : Tendsto Aj atTop (𝓝 A₁j) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    have hLe : Tendsto (fun k => C₁ * ε k) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hεL
    exact (hLe.eventually (gt_mem_nhds hδ)).mono fun k hk => (hAD k).trans_lt hk
  -- NEW: uniform approximant bounds fed to the integral limit estimate
  let Iw := ∫ s in a..b, ‖AG s‖
  have hIw : 0 ≤ Iw := intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  have hA₁₀ : 0 ≤ A₁ :=
    (intervalIntegral.integral_nonneg hab.le fun _ _ => by positivity).trans
      (hA₁ b ⟨hab, le_rfl⟩)
  let v₀ (k : ℕ) : ℝ := P * (Iw + (b - a) * ε k)
  let v₁ (k : ℕ) : ℝ := C' * M * (A₁ + 2 * Real.sqrt (b - a) * ε k)
  have hv₀ : Tendsto v₀ atTop (𝓝 (P * Iw)) := by
    have h : Tendsto (fun k => P * (Iw + (b - a) * ε k)) atTop
        (𝓝 (P * (Iw + (b - a) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hεL))
    simpa only [mul_zero, add_zero] using h
  have hv₁ : Tendsto v₁ atTop (𝓝 (C' * M * A₁)) := by
    have h : Tendsto (fun k => C' * M * (A₁ + 2 * Real.sqrt (b - a) * ε k)) atTop
        (𝓝 (C' * M * (A₁ + 2 * Real.sqrt (b - a) * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hεL))
    simpa only [mul_zero, add_zero] using h
  have hεg : Tendsto (fun k => Cg * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hεL
  have hResp (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖u k s y‖ ≤ v₀ k ∧ ‖covariantGradientOneForm act (B s) (u k s) y‖ ≤ v₁ k := by
    have hv₀k : 0 ≤ v₀ k :=
      mul_nonneg (Real.exp_nonneg _) (add_nonneg hIw (mul_nonneg (sub_nonneg.2 hab.le) (hε k).le))
    have hv₁k : 0 ≤ v₁ k :=
      mul_nonneg (mul_nonneg hC'.le hM)
        (add_nonneg hA₁₀ (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (hε k).le))
    rcases eq_or_lt_of_le hs.1 with heq | hlt
    · subst s
      have hz : (fun z => u k a z - u k a z) = ⇑(u k a) :=
        funext fun z => by simp only [sub_self, hu₀ k, ContinuousMap.zero_apply]
      have h0 := covariantGradientOneForm_sub_of_contDiff act (B a) (hu₁ k a hs) (hu₁ k a hs) y
      rw [hz, sub_self] at h0
      rw [h0, hu₀ k, ContinuousMap.zero_apply]
      simp only [norm_zero]
      exact ⟨hv₀k, hv₁k⟩
    · have hs' : s ∈ Ioc a b := ⟨hlt, hs.2⟩
      have hInt : (∫ r in a..s, ‖AG r‖) ≤ Iw :=
        intervalIntegral.integral_mono_interval le_rfl hlt.le hs.2
          (Eventually.of_forall fun _ => norm_nonneg _) hAGi
      obtain ⟨K, hK⟩ := hFE S act hAct hSkew ha.le hlt hs.2 hbT hb₁ hB hPc hFc hq
        AG (AF k) hAG (hAF k) (hε k).le
        (fun r hr => hFGe k r ⟨hr.1, hr.2.trans hs.2⟩) hInt (hA₁ s hs')
      have hval : u k s y = K.1.1 y := (hUK' k s hs' y).trans (hK y).1.symm
      have hfun : (fun z => u k s z) = fun z => K.1.1 z :=
        funext fun z => (hUK' k s hs' z).trans (hK z).1.symm
      exact ⟨(congrArg norm hval).trans_le (hK y).2.1,
        (congrArg (fun f : Torus2 → OneFormVal E =>
          ‖covariantGradientOneForm act (B s) f y‖) hfun).trans_le (hK y).2.2⟩
  have hGk (k : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (y : Torus2) :
      ‖covariantGradientOneForm act (B s) (F k s).1.1 y‖ ≤ g s + Cg * ε k := by
    have hd : ‖covariantGradientOneForm act (B s) (F k s).1.1 y -
        covariantGradientOneForm act (B s) (G ⟨s, hs⟩).1.1 y‖ ≤ Cg * ε k :=
      (norm_covariantGradientAtJet_sub_le act (B s) y (F k s) (G ⟨s, hs⟩)).trans
        (mul_le_mul (by dsimp only [Cg]; gcongr; exact hBA s hs y)
          (hFG k ⟨s, hs⟩).le (norm_nonneg _) hCg)
    have hg' : ‖covariantGradientOneForm act (B s) (G ⟨s, hs⟩).1.1 y‖ ≤ g s := hG₁ ⟨s, hs⟩ y
    calc
      _ = ‖(covariantGradientOneForm act (B s) (F k s).1.1 y -
            covariantGradientOneForm act (B s) (G ⟨s, hs⟩).1.1 y) +
          covariantGradientOneForm act (B s) (G ⟨s, hs⟩).1.1 y‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ Cg * ε k + g s := add_le_add hd hg'
      _ = _ := add_comm _ _
  have hBound := norm_terminalCovariantHessian_limit_le_of_smooth_forced S act hAct hSkew
    ha hab hbT hB'
    (u := fun k s y => u k s y) (G := fun k s y => (F k s).1.1 y)
    (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (g := g)
    (fun k => (hus k).of_le (by simp))
    (fun k y => by simp [hu₀])
    (fun k => ((hFs k).of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn)
    hEq hm₀ hm₁ hm₂ hg hF₀ hF₁ hF₂
    hv₀ hv₁ hεg
    (fun k s hs y => (hResp k s hs y).1) (fun k s hs y => (hResp k s hs y).2)
    hGk hQ hQL
  refine ⟨J, Q₀, fun x => (hJ x).1, ?_, fun x => hBound x⟩
  exact covariantHessianOneForm_eq_of_tendsto_firstJet act (B := B₁) hB₁ (fun k => u k b)
    (fun k => contDiff_torusLift_slice (f := fun r x => u k r x) ((hus k).of_le (by simp)) hbb)
    Aj Q (fun _ _ => rfl) hQ (fun _ => rfl) hAL hQL

/-- A pointwise lower bound `c ≤ w` on the window moves a constant weight inside. -/
private theorem const_mul_integral_le_weighted_of_le {a b c : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hwf : IntervalIntegrable (fun s => w s * f s) volume a b)
    (hf₀ : ∀ s ∈ Ioo a b, 0 ≤ f s) (hcw : ∀ s ∈ Ioo a b, c ≤ w s) :
    c * (∫ s in a..b, f s) ≤ ∫ s in a..b, w s * f s := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab (hf.const_mul c) hwf
    fun s hs => mul_le_mul_of_nonneg_right (hcw s hs) (hf₀ s hs)

private theorem midpoint_lateHessian_scalar_le
    {b K Ex C M P I I₁ I₂ W₁ W₂ N₀ N₁ S₂ T₂ L₁ T₁ H : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (hEx : 0 ≤ Ex) (hCM : 0 ≤ C * M) (hP : 0 ≤ P)
    (hI : 0 ≤ I) (hIN : I ≤ N₀) (hN₁ : 0 ≤ N₁) (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂)
    (h₁ : Real.sqrt (b / 2) * I₁ ≤ W₁) (h₂ : (b / 2) * I₂ ≤ W₂)
    (hS : (b / 2) * S₂ ≤ T₂) (hL : (b / 2) * L₁ ≤ T₁)
    (hH : H ≤ Ex * (128 * K * (3 * I₁ * (C * M * (N₁ / Real.sqrt (b / 2))) + I₂ * (P * I)) +
        4 * S₂ + 8 * L₁)) :
    b * H ≤ Ex * (768 * K * ((P + C * M) * (W₁ + W₂) * (N₀ + N₁)) + 8 * T₂ + 16 * T₁) := by
  set d := Real.sqrt (b / 2) with hd_def
  have hd : 0 < d := Real.sqrt_pos.2 (half_pos hb)
  have hdd : d * d = b / 2 := Real.mul_self_sqrt (half_pos hb).le
  have hdI : 0 ≤ d * I₁ := mul_nonneg hd.le hI₁
  have hbI : 0 ≤ (b / 2) * I₂ := mul_nonneg (half_pos hb).le hI₂
  have hW₁ : 0 ≤ W₁ := hdI.trans h₁
  have hW₂ : 0 ≤ W₂ := hbI.trans h₂
  have hPC : 0 ≤ P + C * M := add_nonneg hP hCM
  have hN₀ : 0 ≤ N₀ := hI.trans hIN
  have hId : b * (3 * I₁ * (C * M * (N₁ / d)) + I₂ * (P * I)) =
      6 * (C * M) * (d * I₁) * N₁ + 2 * P * ((b / 2) * I₂) * I := by
    have hb2 : b = 2 * (d * d) := by rw [hdd]; ring
    rw [hb2]; field_simp; ring
  have e₁ : (C * M) * (d * I₁) * N₁ ≤ (P + C * M) * W₁ * N₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left hP) h₁ hdI hPC) hN₁
  have e₂ : P * ((b / 2) * I₂) * I ≤ (P + C * M) * W₂ * N₀ :=
    mul_le_mul (mul_le_mul (le_add_of_nonneg_right hCM) h₂ hbI hPC) hIN hI (mul_nonneg hPC hW₂)
  have hR : 6 * (C * M) * (d * I₁) * N₁ + 2 * P * ((b / 2) * I₂) * I ≤
      6 * ((P + C * M) * (W₁ + W₂) * (N₀ + N₁)) := by
    nlinarith [e₁, e₂, mul_nonneg (mul_nonneg hPC hW₁) hN₀,
      mul_nonneg (mul_nonneg hPC hW₂) hN₀, mul_nonneg (mul_nonneg hPC hW₂) hN₁]
  have hK' : 0 ≤ 128 * K := mul_nonneg (by norm_num) hK
  calc b * H ≤ b * (Ex * (128 * K * (3 * I₁ * (C * M * (N₁ / d)) + I₂ * (P * I)) +
        4 * S₂ + 8 * L₁)) := mul_le_mul_of_nonneg_left hH hb.le
    _ = Ex * (128 * K * (b * (3 * I₁ * (C * M * (N₁ / d)) + I₂ * (P * I))) +
        8 * ((b / 2) * S₂) + 16 * ((b / 2) * L₁)) := by ring
    _ ≤ Ex * (128 * K * (6 * ((P + C * M) * (W₁ + W₂) * (N₀ + N₁))) + 8 * T₂ + 16 * T₁) := by
      rw [hId]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hR hK') (mul_le_mul_of_nonneg_left hS (by norm_num)))
        (mul_le_mul_of_nonneg_left hL (by norm_num))) hEx
    _ = _ := by ring

/-- Midpoint late window `[b/2, b]`, weighted by `b`. -/
theorem exists_midpoint_lateCovariantHessian_weighted_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔨 V) (act : 𝔨 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {b T : ℝ} (hb : 0 < b), b ≤ T → b ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔨}, IsYMFlowOn S (Icc 0 T) B →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) (Icc 0 b) →
      ContinuousOn (fun r => ⨆ z : Torus2, ‖covariantGradient S.bracket (B r)
        (fun y => curvature S (B r) y 0 1) z‖) (Icc 0 b) →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
      ∀ {m₀ m₁ m₂ : ℝ → ℝ} {W₁ W₂ : ℝ},
        ContinuousOn m₀ (Icc (b / 2) b) → ContinuousOn m₁ (Icc (b / 2) b) →
        ContinuousOn m₂ (Icc (b / 2) b) →
        (∀ s ∈ Icc (b / 2) b, ∀ y, ‖curvature S (B s) y 0 1‖ ≤ m₀ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d : Fin 2),
          ‖covD S.bracket (B s) d (fun z => curvature S (B s) z i j) y‖ ≤ m₁ s) →
        (∀ s ∈ Icc (b / 2) b, ∀ y (i j d e : Fin 2),
          ‖covD S.bracket (B s) e (covD S.bracket (B s) d
            (fun z => curvature S (B s) z i j)) y‖ ≤ m₂ s) →
        (∫ s in (b / 2)..b, Real.sqrt s * m₁ s) ≤ W₁ →
        (∫ s in (b / 2)..b, s * m₂ s) ≤ W₂ →
      ∀ (G : C(Icc (b / 2) b, torusC1Submodule (OneFormVal E))) {g : ℝ → ℝ} {N₀ N₁ : ℝ},
        ContinuousOn g (Icc (b / 2) b) → (∀ s ∈ Icc 0 b, 0 ≤ g s) →
        IntervalIntegrable (fun s => (s * g s) ^ 2) volume 0 b →
        IntervalIntegrable (fun s => s * (g s / Real.sqrt (b - s))) volume 0 b →
        (∀ s : Icc (b / 2) b, ∀ y, ‖covariantGradientOneForm act (B s) (G s).1.1 y‖ ≤ g s) →
        (∫ s in (b / 2)..b,
          ‖IccExtend (half_lt_self hb).le (fun r : Icc (b / 2) b => (G r).1.1) s‖) ≤ N₀ →
        (∀ t ∈ Ioc (b / 2) b, Real.sqrt (b / 2) * (∫ s in (b / 2)..t,
          ‖IccExtend (half_lt_self hb).le (fun r : Icc (b / 2) b => (G r).1.1) s‖ /
            Real.sqrt (t - s)) ≤ N₁) →
        ∃ J : torusC1Submodule (OneFormVal E),
        ∃ Q : C(Torus2, OneFormVal (OneFormVal (OneFormVal E))),
          (∀ x, J.1.1 x = ∫ s in (b / 2)..b, ∫ y,
            q s y b x ((IccExtend (half_lt_self hb).le
              (fun r : Icc (b / 2) b => (G r).1.1) s) y)) ∧
          (∀ x, Q x = covariantHessianOneForm act (B b) J.1.1 x) ∧
          ∀ x, b * ‖Q x‖ ≤
            Real.exp (∫ s in (b / 2)..b, 96 * ‖act.toContinuousBilinearMap‖ * m₀ s) *
              (768 * ‖act.toContinuousBilinearMap‖ *
                  ((Real.exp (∫ r in 0..b, ⨆ z : Torus2, ‖curvatureHeatPotential S act (B r) z‖) +
                      C * curvatureHeatGradientFactor S act B 0 b) *
                    (W₁ + W₂) * (N₀ + N₁)) +
                8 * Real.sqrt (∫ s in 0..b, (s * g s) ^ 2) +
                16 * (∫ s in 0..b, s * (g s / Real.sqrt (b - s)))) := by
  obtain ⟨C, hC, hW⟩ := exists_covariantCurvatureDuhamel_window_hessian_le
    (𝔨 := 𝔨) (E := E) (V := V) (n := n)
  refine ⟨C, hC, ?_⟩
  intro S act hAct hSkew b T hb hbT hb₁ B hB hPc hFc q hq m₀ m₁ m₂ W₁ W₂ hm₀ hm₁ hm₂
    hF₀ hF₁ hF₂ hW₁ hW₂ G g N₀ N₁ hg hg₀ hgw hgL hG₁ hN₀ hN₁
  have hab : b / 2 < b := half_lt_self hb
  have hd : 0 < Real.sqrt (b / 2) := Real.sqrt_pos.2 (half_pos hb)
  have hA₁ : ∀ t ∈ Ioc (b / 2) b, (∫ s in (b / 2)..t,
      ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G r).1.1) s‖ / Real.sqrt (t - s)) ≤
        N₁ / Real.sqrt (b / 2) := fun t ht =>
    (le_div_iff₀ hd).2 ((mul_comm _ _).trans_le (hN₁ t ht))
  obtain ⟨J, Q, hJ, hQ, hQb⟩ := hW S act hAct hSkew (half_pos hb) hab hbT hb₁ hB hPc hFc hq
    hm₀ hm₁ hm₂ hF₀ hF₁ hF₂ G hg hG₁ hA₁
  refine ⟨J, Q, hJ, hQ, fun x => ?_⟩
  have hX := hQb x
  have hgI : IntervalIntegrable (fun s => g s ^ 2) volume (b / 2) b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  have hS := halfTime_mul_late_L2_le_weighted hb hgI hgw
  have hf : IntervalIntegrable (fun s => g s / Real.sqrt (b - s)) volume (b / 2) b := by
    have hg' : ContinuousOn g (uIcc (b / 2) b) := by rwa [uIcc_of_le hab.le]
    have h := (intervalIntegrable_invSqrt_window hab.le).mul_continuousOn hg'
    simpa only [div_eq_mul_inv, mul_comm] using h
  have hL : (b / 2) * (∫ s in (b / 2)..b, g s / Real.sqrt (b - s)) ≤
      ∫ s in 0..b, s * (g s / Real.sqrt (b - s)) :=
    halfTime_mul_late_integral_le_weighted (f := fun s => g s / Real.sqrt (b - s))
      (w := fun s => s) hb hf hgL (fun s hs => div_nonneg (hg₀ s hs) (Real.sqrt_nonneg _))
      (fun s hs => hs.1) (fun s hs => hs.1.le)
  have hI : 0 ≤ ∫ s in (b / 2)..b,
      ‖IccExtend hab.le (fun r : Icc (b / 2) b => (G r).1.1) s‖ :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  have hN₁₀ : 0 ≤ N₁ := (mul_nonneg hd.le (intervalIntegral.integral_nonneg hab.le
    fun _ _ => by positivity)).trans (hN₁ b ⟨hab, le_rfl⟩)
  have hm₁I := hm₁.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hm₂I := hm₂.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hLin (X Y : ℝ) : (∫ s in (b / 2)..b, 3 * m₁ s * X + m₂ s * Y) =
      3 * (∫ s in (b / 2)..b, m₁ s) * X + (∫ s in (b / 2)..b, m₂ s) * Y := by
    rw [intervalIntegral.integral_add ((hm₁I.const_mul 3).mul_const X) (hm₂I.mul_const Y),
      intervalIntegral.integral_mul_const X (fun s => 3 * m₁ s),
      intervalIntegral.integral_mul_const Y m₂, intervalIntegral.integral_const_mul 3 m₁]
  rw [hLin] at hX
  have hm₁₀ (s : ℝ) (hs : s ∈ Icc (b / 2) b) : 0 ≤ m₁ s :=
    (norm_nonneg _).trans (hF₁ s hs (torusProj 0) 0 1 0)
  have hm₂₀ (s : ℝ) (hs : s ∈ Icc (b / 2) b) : 0 ≤ m₂ s :=
    (norm_nonneg _).trans (hF₂ s hs (torusProj 0) 0 1 0 0)
  have hI₁W : Real.sqrt (b / 2) * (∫ s in (b / 2)..b, m₁ s) ≤ W₁ :=
    (const_mul_integral_le_weighted_of_le hab.le hm₁I
      ((Real.continuous_sqrt.continuousOn.mul hm₁).intervalIntegrable_of_Icc hab.le)
      (fun s hs => hm₁₀ s (Ioo_subset_Icc_self hs))
      (fun s hs => Real.sqrt_le_sqrt hs.1.le)).trans hW₁
  have hI₂W : (b / 2) * (∫ s in (b / 2)..b, m₂ s) ≤ W₂ :=
    (const_mul_integral_le_weighted_of_le hab.le hm₂I
      ((continuousOn_id.mul hm₂).intervalIntegrable_of_Icc hab.le)
      (fun s hs => hm₂₀ s (Ioo_subset_Icc_self hs)) (fun s hs => hs.1.le)).trans hW₂
  exact midpoint_lateHessian_scalar_le hb (norm_nonneg _) (Real.exp_nonneg _)
    (mul_nonneg hC.le (curvatureHeatGradientFactor_nonneg S act B hb.le))
    (Real.exp_nonneg _) hI hN₀ hN₁₀
    (intervalIntegral.integral_nonneg hab.le hm₁₀) (intervalIntegral.integral_nonneg hab.le hm₂₀)
    hI₁W hI₂W hS hL hX

end LateHessianWindowBound

end YangMillsGlobal

end
