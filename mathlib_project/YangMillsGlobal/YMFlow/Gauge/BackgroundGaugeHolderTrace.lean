/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.YMFlow.Gauge.BackgroundGaugeSpatialDerivative
public import YangMillsGlobal.YMFlow.RoughBackgroundJetRecurrence

import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import YangMillsGlobal.YMFlow.FlatHeat.TorusJet
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Little Hölder convergence from the terminal gauge's parabolic bounds -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E]

private theorem holderNormLtOne_le_of_pointwise_bounds {α A K : ℝ}
    (hα : 0 < α ∧ α < 1) (hA : 0 ≤ A) (hK : 0 ≤ K) {f : Torus2 → E}
    (hSup : ∀ x, ‖f x‖ ≤ A) (hDiff : ∀ x y, ‖f x - f y‖ ≤ K * dist x y ^ α) :
    holderNormLtOne α f ≤ ENNReal.ofReal (A + K) := by
  have hCoe : ENNReal.ofReal K = (K.toNNReal : ℝ≥0∞) := rfl
  have hH : HolderWith K.toNNReal α.toNNReal f := by
    intro x y
    have h := ENNReal.ofReal_le_ofReal (hDiff x y)
    rw [ENNReal.ofReal_mul hK, hCoe,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.1.le] at h
    simpa only [edist_dist, dist_eq_norm (f x) (f y),
      Real.coe_toNNReal α hα.1.le] using h
  rw [holderNormLtOne, ite_eq_left hα, ENNReal.ofReal_add hA hK]
  refine add_le_add (iSup_le fun x => ?_) (hH.eHolderNorm_le.trans_eq ?_)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hSup x)
  · exact hCoe.symm

private theorem exists_pos_mul_rpow_le (L : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ L * c ^ a ≤ ε := by
  have hCont : Continuous (fun c : ℝ => L * c ^ a) :=
    continuous_const.mul (Real.continuous_rpow_const ha.le)
  have hPow : Tendsto (fun c : ℝ => L * c ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne', mul_zero] using
      (hCont.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hPos : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  exact (hPos.and (hPow.eventually (Iic_mem_nhds hε))).exists

private theorem sq_rpow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    (x ^ (2 : ℕ)) ^ p = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rpow_half_rpow {t c a : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) :
    (c * t ^ (1 / 2 : ℝ)) ^ a = c ^ a * t ^ (a / 2) := by
  rw [Real.mul_rpow hc (Real.rpow_nonneg ht _), ← Real.rpow_mul ht]
  congr 2
  ring

private theorem scaled_pair_at_time {r c κ : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ((r / c) ^ (2 : ℕ)) ^ ((1 - κ) / 2) = r ^ (1 - κ) / c ^ (1 - κ) ∧
      ((r / c) ^ (2 : ℕ)) ^ (-(κ / 2)) * r = c ^ κ * r ^ (1 - κ) := by
  constructor
  · rw [sq_rpow_of_nonneg (div_nonneg hr.le hc.le),
      show 2 * ((1 - κ) / 2) = 1 - κ by ring, Real.div_rpow hr.le hc.le]
  · rw [sq_rpow_of_nonneg (div_nonneg hr.le hc.le), show 2 * (-(κ / 2)) = -κ by ring,
      Real.div_rpow hr.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul]
    calc
      (r ^ (-κ) * c ^ κ) * r = c ^ κ * (r ^ (-κ) * r ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = c ^ κ * r ^ (1 - κ) := by
        rw [← Real.rpow_add hr, neg_add_eq_sub]

private theorem exists_near_zero_holder_bound {T κ L : ℝ} (hT : 0 < T)
    (hκ : 0 < κ) {f : ℝ → Torus2 → E}
    (hLip : ∀ t ∈ Ioc 0 T, ∀ x y, ‖f t x - f t y‖ ≤ L * t ^ (-(κ / 2)) * dist x y)
    (hTime : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      ‖f t x - f 0 x‖ ≤ ε * t ^ ((1 - κ) / 2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ →
      ‖f 0 x - f 0 y‖ ≤ ε * dist x y ^ (1 - κ) := by
  intro ε hε
  obtain ⟨c, hc, hLc⟩ := exists_pos_mul_rpow_le L hκ (half_pos hε)
  let η := (ε / 4) * c ^ (1 - κ)
  have hη : 0 < η := mul_pos (div_pos hε (by norm_num)) (Real.rpow_pos_of_pos hc _)
  obtain ⟨b, hb, hTime'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hTime η hη)
  let δ := c * min 1 (min b T)
  have hδ : 0 < δ := mul_pos hc (lt_min (by norm_num) (lt_min hb hT))
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  by_cases h : x = y
  · subst y
    simpa only [sub_self, norm_zero] using
      mul_nonneg hε.le (Real.rpow_nonneg (dist_nonneg (x := x) (y := x)) (1 - κ))
  let r := dist x y
  have hr : 0 < r := dist_pos.mpr h
  have hr' : r / c < min 1 (min b T) := by
    apply (div_lt_iff₀ hc).mpr
    simpa only [δ, mul_comm] using hxy
  have hq : 0 < r / c := div_pos hr hc
  let t := (r / c) ^ (2 : ℕ)
  have ht' : t < r / c := by
    have hrone := hr'.trans_le (min_le_left _ _)
    dsimp [t]
    nlinarith [mul_lt_mul_of_pos_left hrone hq]
  have ht0 : 0 < t := pow_pos hq _
  have htb : t < b := (ht'.trans hr').trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htT : t ≤ T := ht'.le.trans (hr'.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hTbound := hTime' (show t ∈ Ioo 0 b from ⟨ht0, htb⟩)
  obtain ⟨htpow, htr⟩ := scaled_pair_at_time (κ := κ) hr hc
  have hS₁ (z : Torus2) : ‖f t z - f 0 z‖ ≤ (ε / 4) * r ^ (1 - κ) := by
    refine (hTbound z).trans_eq ?_
    change η * ((r / c) ^ (2 : ℕ)) ^ ((1 - κ) / 2) = _
    rw [htpow]
    dsimp [η]
    field_simp [(Real.rpow_pos_of_pos hc (1 - κ)).ne']
  have hS₂ : ‖f t x - f t y‖ ≤ (ε / 2) * r ^ (1 - κ) := by
    refine (hLip t ⟨ht0, htT⟩ x y).trans ?_
    change L * (((r / c) ^ (2 : ℕ)) ^ (-(κ / 2))) * r ≤ _
    rw [mul_assoc, htr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLc (Real.rpow_nonneg hr.le _)
  have hTri : ‖f 0 x - f 0 y‖ ≤
      ‖f t x - f 0 x‖ + ‖f t x - f t y‖ + ‖f t y - f 0 y‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (f 0 x) (f t x)] using
      dist_triangle4 (f 0 x) (f t x) (f t y) (f 0 y)
  calc
    ‖f 0 x - f 0 y‖ ≤ _ := hTri
    _ ≤ (ε / 4) * r ^ (1 - κ) + (ε / 2) * r ^ (1 - κ) + (ε / 4) * r ^ (1 - κ) :=
      add_le_add (add_le_add (hS₁ x) hS₂) (hS₁ y)
    _ = ε * dist x y ^ (1 - κ) := by change _ = ε * r ^ (1 - κ); ring

/-- A vanishing time-increment coefficient, with the parabolic spatial Lipschitz
bound, gives convergence in the endpoint spatial Hölder norm. -/
theorem tendsto_holderNormLtOne_sub_of_parabolic_bounds {T κ L : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hκ' : κ < 1) (hL : 0 ≤ L) {f : ℝ → Torus2 → E}
    (hLip : ∀ t ∈ Ioc 0 T, ∀ x y, ‖f t x - f t y‖ ≤ L * t ^ (-(κ / 2)) * dist x y)
    (hTime : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      ‖f t x - f 0 x‖ ≤ ε * t ^ ((1 - κ) / 2)) :
    Tendsto (fun t => holderNormLtOne (1 - κ) (f t - f 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hα : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨sub_pos.mpr hκ', by linarith⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have he' : 0 < (e : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp he)
  obtain ⟨d₀, hd₀, hSmall⟩ := exists_near_zero_holder_bound hT hκ hLip hTime
    ((e : ℝ) / 4) (div_pos he' (by norm_num))
  obtain ⟨c, hc, hLc⟩ := exists_pos_mul_rpow_le L hκ (div_pos he' (by norm_num : (0 : ℝ) < 4))
  let η : ℝ := min ((e : ℝ) / 4) ((e : ℝ) / 4 * c ^ (1 - κ))
  have hη : 0 < η := lt_min (div_pos he' (by norm_num))
    (mul_pos (div_pos he' (by norm_num)) (Real.rpow_pos_of_pos hc _))
  have hScaleCont : Continuous (fun t : ℝ => c * t ^ (1 / 2 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hScale : Tendsto (fun t : ℝ => c * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] using
      (hScaleCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (min T 1) :=
    Ioc_mem_nhdsGT (lt_min hT zero_lt_one)
  filter_upwards [hNear, hTime η hη, hScale.eventually (gt_mem_nhds hd₀)] with t ht hTime' hScale'
  have htT : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htp : 0 ≤ t ^ ((1 - κ) / 2) := Real.rpow_nonneg ht.1.le _
  have hSup (x : Torus2) : ‖f t x - f 0 x‖ ≤ (e : ℝ) / 2 := by
    have ht1 : t ^ ((1 - κ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow ht.1.le (ht.2.trans (min_le_right _ _)) (half_pos hα.1).le).trans_eq
        (Real.one_rpow _)
    exact (hTime' x).trans ((mul_le_of_le_one_right hη.le ht1).trans
      ((min_le_left _ _).trans (by linarith)))
  have hDiff (x y : Torus2) :
      ‖(f t x - f 0 x) - (f t y - f 0 y)‖ ≤ ((e : ℝ) / 2) * dist x y ^ (1 - κ) := by
    by_cases hxy : x = y
    · subst y
      simpa only [sub_self, norm_zero] using
        mul_nonneg (half_pos he').le (Real.rpow_nonneg (dist_nonneg (x := x) (y := x)) (1 - κ))
    let r := dist x y
    have hr : 0 < r := dist_pos.mpr hxy
    by_cases hs : r ≤ c * t ^ (1 / 2 : ℝ)
    · have hSmall' := hSmall x y (hs.trans_lt hScale')
      have hR : r ^ κ ≤ c ^ κ * t ^ (κ / 2) :=
        (Real.rpow_le_rpow hr.le hs hκ.le).trans_eq (rpow_half_rpow ht.1.le hc.le)
      have hProd : t ^ (-(κ / 2)) * r ^ κ ≤ c ^ κ := by
        refine (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, mul_one]
      have hLip' : ‖f t x - f t y‖ ≤ ((e : ℝ) / 4) * r ^ (1 - κ) := by
        apply (hLip t htT x y).trans
        have hExpo : r = r ^ κ * r ^ (1 - κ) := by
          rw [← Real.rpow_add hr, show κ + (1 - κ) = 1 by ring, Real.rpow_one]
        calc
          L * t ^ (-(κ / 2)) * dist x y = (L * (t ^ (-(κ / 2)) * r ^ κ)) * r ^ (1 - κ) := by
            change L * t ^ (-(κ / 2)) * r = _
            conv_lhs => rw [hExpo]
            ring
          _ ≤ ((e : ℝ) / 4) * r ^ (1 - κ) := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hProd hL).trans hLc) (Real.rpow_nonneg hr.le _)
      rw [show (f t x - f 0 x) - (f t y - f 0 y) =
        (f t x - f t y) - (f 0 x - f 0 y) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add hLip' hSmall').trans_eq (by ring))
    · have hR : c ^ (1 - κ) * t ^ ((1 - κ) / 2) ≤ r ^ (1 - κ) :=
        (rpow_half_rpow ht.1.le hc.le).symm.trans_le
          (Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _))
            (le_of_not_ge hs) hα.1.le)
      calc
        ‖(f t x - f 0 x) - (f t y - f 0 y)‖ ≤
            ‖f t x - f 0 x‖ + ‖f t y - f 0 y‖ := norm_sub_le _ _
        _ ≤ ((e : ℝ) / 2) * (c ^ (1 - κ) * t ^ ((1 - κ) / 2)) := by
          have hη' : η ≤ (e : ℝ) / 4 * c ^ (1 - κ) := min_le_right _ _
          have hLe := mul_le_mul_of_nonneg_right hη' htp
          calc
            _ ≤ (η * t ^ ((1 - κ) / 2)) + (η * t ^ ((1 - κ) / 2)) :=
              add_le_add (hTime' x) (hTime' y)
            _ ≤ _ := (add_le_add hLe hLe).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left hR (half_pos he').le
  refine (holderNormLtOne_le_of_pointwise_bounds hα (half_pos he').le (half_pos he').le
    (f := f t - f 0) hSup hDiff).trans ?_
  rw [add_halves, ENNReal.ofReal_coe_nnreal]
  exact heε.le

private theorem holderNormLtOne_torusC1Value_le_three [NormedSpace ℝ E] {α : ℝ}
    (hα : 0 < α ∧ α < 1) (J : torusC1Submodule E) :
    holderNormLtOne α (torusC1ValueCLM J) ≤ ENNReal.ofReal (3 * ‖J‖) := by
  have hSup (x : Torus2) : ‖torusC1ValueCLM J x‖ ≤ ‖J‖ := by
    rw [torusC1ValueCLM_apply]
    exact (J.1.1.norm_coe_le_norm x).trans (norm_fst_le J.1)
  have hDiff (x y : Torus2) :
      ‖torusC1ValueCLM J x - torusC1ValueCLM J y‖ ≤ (2 * ‖J‖) * dist x y ^ α := by
    by_cases hxy : dist x y ≤ 1
    · have hL := (lipschitzWith_torusC1Value J).dist_le_mul x y
      rw [dist_eq_norm, coe_nnnorm] at hL
      have hPow := Real.self_le_rpow_of_le_one dist_nonneg hxy hα.2.le
      have hDouble : ‖J‖ ≤ 2 * ‖J‖ := le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
      exact hL.trans ((mul_le_mul_of_nonneg_left hPow (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg dist_nonneg _)))
    · have hPow : 1 ≤ dist x y ^ α := by
        rw [← Real.one_rpow α]
        exact Real.rpow_le_rpow zero_le_one (le_of_not_ge hxy) hα.1.le
      exact (norm_sub_le _ _).trans ((add_le_add (hSup x) (hSup y)).trans
        (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) hPow))
  rw [show (3 : ℝ) * ‖J‖ = ‖J‖ + 2 * ‖J‖ by ring]
  exact holderNormLtOne_le_of_pointwise_bounds hα (norm_nonneg _) (by positivity) hSup hDiff

private theorem tendsto_holderNormLtOne_sub_of_contDiffOn_Ioc [NormedSpace ℝ E]
    {α T : ℝ} (hα : 0 < α ∧ α < 1) {f : ℝ → Torus2 → E}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Tendsto (fun s => holderNormLtOne α (f s - f t)) (𝓝[Ioc 0 T] t) (𝓝 0) := by
  obtain ⟨J, hJ⟩ := exists_torusFirstJetPath_of_contDiffOn_Ioc hf
  let a : Ioc (0 : ℝ) T := ⟨t, ht⟩
  have hCont : Continuous (fun s => ‖J s - J a‖) :=
    (J.continuous.sub continuous_const).norm
  have hLim : Tendsto (fun s => ‖J s - J a‖) (𝓝 a) (𝓝 0) := by
    have hZero : ‖(0 : torusC1Submodule E)‖ = 0 := norm_zero
    simpa only [sub_self, hZero] using hCont.tendsto a
  have hBound : Tendsto (fun s => ENNReal.ofReal (3 * ‖J s - J a‖)) (𝓝 a) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hLim.const_mul 3)
  change Tendsto (fun s => holderNormLtOne α (f s - f t)) (𝓝[Ioc 0 T] (a : ℝ)) (𝓝 0)
  rw [← map_nhds_subtype_val a, tendsto_map'_iff]
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
    (ENNReal.tendsto_nhds_zero.mp hBound ε hε).mono fun s hs => ?_
  have hVal : ⇑(torusC1ValueCLM (J s - J a)) = f s - f t := by
    funext x
    rw [torusC1ValueCLM_apply]
    change (J s).1.1 x - (J a).1.1 x = f s x - f t x
    exact congrArg₂ Sub.sub (hJ s x) (hJ a x)
  change holderNormLtOne α (f s - f t) ≤ ε
  rw [← hVal]
  exact (holderNormLtOne_torusC1Value_le_three hα (J s - J a)).trans hs

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

open scoped Matrix.Norms.Elementwise in
/-- Positive smooth gauges give smooth group-valued approximants to the time-zero
gauge in the frozen little Hölder norm under the parabolic bounds. -/
theorem isHolderGauge_zero_of_parabolic_bounds {T κ L : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hL : 0 ≤ L) {g : ℝ → Torus2 → S.G}
    (hSmooth : ∀ t ∈ Ioc 0 T, IsSmoothGauge S (g t))
    (hLip : ∀ t ∈ Ioc 0 T, ∀ x y,
      ‖gaugeMatrix S (g t) x - gaugeMatrix S (g t) y‖ ≤ L * t ^ (-(κ / 2)) * dist x y)
    (hTime : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      ‖gaugeMatrix S (g t) x - gaugeMatrix S (g 0) x‖ ≤ ε * t ^ ((1 - κ) / 2)) :
    IsHolderGauge S (1 - κ) (g 0) ∧
      Tendsto (fun t => holderNormLtOne (1 - κ) (gaugeMatrix S (g t) - gaugeMatrix S (g 0)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hα₀ : 1 / 2 < 1 - κ := by linarith
  have hα : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨by linarith, by linarith⟩
  have hLim := tendsto_holderNormLtOne_sub_of_parabolic_bounds hT hκ (by linarith) hL hLip hTime
  let τ (j : ℕ) := T / ((j : ℝ) + 1)
  have hτ (j : ℕ) : τ j ∈ Ioc 0 T := by
    have hj : 1 ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    exact ⟨div_pos hT (zero_lt_one.trans_le hj), div_le_self hT.le hj⟩
  have hτlim : Tendsto τ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun j => (hτ j).1)⟩
    have hDen : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [τ, div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hDen).const_mul T
  have hRev (t : ℝ) :
      holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g t)) =
        holderNormLtOne (1 - κ) (gaugeMatrix S (g t) - gaugeMatrix S (g 0)) := by
    rw [← holderNormLtOne_neg hα (gaugeMatrix S (g t) - gaugeMatrix S (g 0)), neg_sub]
  have hSeq : Tendsto
      (fun j => holderNormLtOne (1 - κ) (gaugeMatrix S (g 0) - gaugeMatrix S (g (τ j))))
      atTop (𝓝 0) := (hLim.comp hτlim).congr fun j => (hRev (τ j)).symm
  have hFinite : holderNormLtOne (1 - κ) (gaugeMatrix S (g 0)) < ⊤ := by
    obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp hSeq 1 zero_lt_one).exists
    have hSmoothFinite := (S.isHolderGauge_of_isSmoothGauge hα₀ hα.2
      (hSmooth (τ j) (hτ j))).2.2.1
    have hAdd := holderNormLtOne_add_le hα
      (gaugeMatrix S (g 0) - gaugeMatrix S (g (τ j))) (gaugeMatrix S (g (τ j)))
    rw [sub_add_cancel] at hAdd
    exact hAdd.trans_lt (ENNReal.add_lt_top.mpr ⟨hj.trans_lt ENNReal.one_lt_top, hSmoothFinite⟩)
  exact ⟨⟨hα₀, hα.2, hFinite, fun j => g (τ j), fun j => hSmooth (τ j) (hτ j), hSeq⟩, hLim⟩

local notation "GaugeMatrixDerivWithinAt" =>
  @HasDerivWithinAt ℝ _ (GaugeMatrixSpace _)
    Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
    (@UniformSpace.toTopologicalSpace _
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace) _

section OperatorNorm

open scoped Matrix.Norms.Operator

private noncomputable local instance {m : ℕ} : TopologicalSpace (GaugeMatrixSpace m) :=
  let metric : MetricSpace (GaugeMatrixSpace m) := inferInstance
  metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_backgroundTerminalGauge_holder_inputs {T κ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hκ : 0 < κ) (hκ' : κ < 1)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (X : C(Icc (0 : ℝ) T, ℝ)) (hX₀ : X ⟨0, le_rfl, hT.le⟩ = 0)
    (hGrad : ∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) → ∀ x,
      (s : ℝ) ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B s) (u s) x‖ ≤ X s)
    (hHess : ∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) → ∀ x,
      (s : ℝ) ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B s) (u s) x‖ ≤ X s) :
    ∃ (g : ℝ → Torus2 → S.G) (L : ℝ), 0 ≤ L ∧
      (∀ i j, ContDiffOn ℝ ∞
        (fun z : ℝ × (Fin 2 → ℝ) => S.matrixOf (g z.1 (torusProj z.2)) i j)
        (Ioc 0 T ×ˢ univ)) ∧
      (∀ x, g T x = 1) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ x y,
        ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g t y)‖ ≤
          L * t ^ (-(κ / 2)) * dist x y) ∧
      (∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
        ‖(S.matrixOf (g t x) : GaugeMatrixSpace n) - S.matrixOf (g 0 x)‖ ≤
          ε * t ^ ((1 - κ) / 2)) := by
  let K := ‖X‖
  have hK : 0 ≤ K := norm_nonneg _
  have hGradK (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B t) (u t) x‖ ≤ K := by
    let s : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
    exact (hGrad s ht.1 x).trans ((le_abs_self (X s)).trans (X.norm_coe_le_norm s))
  have hHessK (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B t) (u t) x‖ ≤ K := by
    let s : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
    exact (hHess s ht.1 x).trans ((le_abs_self (X s)).trans (X.norm_coe_le_norm s))
  have hBpos := hB.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)
  obtain ⟨g, _, _, hg, hCont, hEnd, hDeriv, _, _⟩ :=
    S.exists_backgroundTerminalGauge_with_uniformTrace hT hκ' hK hBpos hu hGradK
  obtain ⟨C, hC, hSpace⟩ := S.exists_weighted_spatial_bound_backgroundTerminalGauge
    hT₁ hκ hK hK hB hu hGradK hHessK hg hEnd hDeriv
  let L := (n : ℝ) + C * n
  have hL : 0 ≤ L := by positivity
  refine ⟨g, 2 * L, mul_nonneg zero_le_two hL, ?_, hEnd, hDeriv, ?_, ?_⟩
  · intro i j
    let P : GaugeMatrixSpace n →ₗ[ℝ] ℝ :=
      ⟨⟨fun A => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact P.toContinuousLinearMap.contDiff.comp_contDiffOn hg
  · intro t ht x y
    let f (z : Torus2) : GaugeMatrixSpace n := S.matrixOf (g t z)
    have hSlice : ContDiff ℝ ∞ (f ∘ torusProj) :=
      contDiff_torus_slice (f := fun s z => S.matrixOf (g s z)) hg ht
    have hf : ContDiff ℝ 1 (f ∘ torusProj) :=
      hSlice.of_le (by simp)
    have hp : 0 ≤ t ^ (-(κ / 2)) := Real.rpow_nonneg ht.1.le _
    have hp₁ : 1 ≤ t ^ (-(κ / 2)) := by
      rw [← Real.rpow_zero t]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
    have hVal (z : Torus2) : ‖f z‖ ≤ L * t ^ (-(κ / 2)) := by
      exact (S.norm_matrixOf_le_card (g t z)).trans
        ((le_mul_of_one_le_right (Nat.cast_nonneg _) hp₁).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp))
    have hD (z : Torus2) (i : Fin 2) : ‖torusPartial i f z‖ ≤ L * t ^ (-(κ / 2)) := by
      have hBound : ‖torusPartial i f z‖ ≤ C * (n : ℝ) * t ^ (-(κ / 2)) := by
        rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
          (by simpa only [mul_comm] using (hSpace t ht z i).2)
      exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hp)
    have hJet := norm_torusFirstJet_le hf (mul_nonneg hL hp) hVal hD
    have hLip := (lipschitzWith_torusC1Value (torusFirstJet f hf)).dist_le_mul x y
    rw [torusC1ValueCLM_apply, coe_nnnorm, dist_eq_norm] at hLip
    exact hLip.trans ((mul_le_mul_of_nonneg_right hJet dist_nonneg).trans_eq (by ring))
  · exact S.eventually_norm_matrixOf_sub_zero_le_of_running_gradient
      hT hκ' hBpos hu X hX₀ hGrad hCont hDeriv

end OperatorNorm

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

local notation "GaugeOperatorNorm" =>
  @norm (GaugeMatrixSpace _) Matrix.linftyOpNormedAddCommGroup.toNorm

private theorem norm_matrix_le_gaugeOperatorNorm {m : ℕ} (A : GaugeMatrixSpace m) :
    ‖A‖ ≤ GaugeOperatorNorm A := by
  have hA : 0 ≤ GaugeOperatorNorm A := by
    rw [Matrix.linfty_opNorm_def]
    exact NNReal.coe_nonneg _
  exact (Matrix.norm_le_iff hA).mpr fun i j => Matrix.norm_apply_le_linfty_opNorm A i j

/-- The background terminal equation has a smooth positive-time gauge that is
continuous in the little Hölder gauge norm on the closed slab. The continuous
weighted envelope of the perturbation vanishes at the initial time. -/
theorem exists_backgroundTerminalGauge_with_littleHolderTrace {T κ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (A : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (D : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal 𝔤))))
    (H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))))
    (X : C(Icc (0 : ℝ) T, ℝ)) (hX₀ : X ⟨0, le_rfl, hT.le⟩ = 0)
    (hRun : ∀ s, ‖(A s, D s, H s)‖ ≤ X s)
    (hJets : ∀ (s : Icc (0 : ℝ) T), 0 < (s : ℝ) → ∀ x,
      (∀ i j, D s x i j = (s : ℝ) ^ ((1 + κ) / 2) •
        covD S.bracket (B s) j (fun y => u s y i) x) ∧
      ∀ i j k, H s x i j k = (s : ℝ) ^ (1 + κ / 2) •
        covariantHessianOneForm S.bracket (B s) (u s) x i j k) :
    ∃ g : ℝ → Torus2 → S.G,
      ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
        (Ioc 0 T ×ˢ univ) ∧
      (∀ x, g T x = 1) ∧
      (∀ t ∈ Ioc 0 T, ∀ x, GaugeMatrixDerivWithinAt (fun s => S.matrixOf (g s x))
        (S.matrixOf (g t x) * S.ι (backgroundCovDivergence S (B t) (u t) x)) (Ioc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, IsHolderGauge S (1 - κ) (g t)) ∧
      ∀ t ∈ Icc 0 T, Tendsto
        (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hGrad (s : Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) (x : Torus2) :
      (s : ℝ) ^ ((1 + κ) / 2) * ‖covariantGradientOneForm S.bracket (B s) (u s) x‖ ≤ X s := by
    have hD : D s x = (s : ℝ) ^ ((1 + κ) / 2) •
        covariantGradientOneForm S.bracket (B s) (u s) x := by
      ext i j
      exact (hJets s hs x).1 i j
    have hBound := ((D s).norm_coe_le_norm x).trans
      ((norm_fst_le (D s, H s)).trans ((norm_snd_le (A s, D s, H s)).trans (hRun s)))
    rwa [hD, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)] at hBound
  have hHess (s : Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) (x : Torus2) :
      (s : ℝ) ^ (1 + κ / 2) * ‖covariantHessianOneForm S.bracket (B s) (u s) x‖ ≤ X s := by
    have hH : H s x = (s : ℝ) ^ (1 + κ / 2) •
        covariantHessianOneForm S.bracket (B s) (u s) x := by
      ext i j k
      exact (hJets s hs x).2 i j k
    have hBound := ((H s).norm_coe_le_norm x).trans
      ((norm_snd_le (D s, H s)).trans ((norm_snd_le (A s, D s, H s)).trans (hRun s)))
    rwa [hH, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)] at hBound
  obtain ⟨g, L, hL, hEntry, hEnd, hDeriv, hLipOp, hTimeOp⟩ :=
    S.exists_backgroundTerminalGauge_holder_inputs hT hT₁ hκ (by linarith) hB hu X hX₀ hGrad hHess
  have hLift : ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 2 → ℝ) => gaugeMatrix S (g z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hEntry i j
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : IsSmoothGauge S (g t) := by
    change ContDiff ℝ ∞ (gaugeMatrix S (g t) ∘ torusProj)
    exact contDiff_torus_slice (f := fun s => gaugeMatrix S (g s)) hLift ht
  have hLip (t : ℝ) (ht : t ∈ Ioc 0 T) (x y : Torus2) :
      ‖gaugeMatrix S (g t) x - gaugeMatrix S (g t) y‖ ≤ L * t ^ (-(κ / 2)) * dist x y :=
    (norm_matrix_le_gaugeOperatorNorm _).trans (hLipOp t ht x y)
  have hTime (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
        ‖gaugeMatrix S (g t) x - gaugeMatrix S (g 0) x‖ ≤ ε * t ^ ((1 - κ) / 2) :=
    (hTimeOp ε hε).mono fun _ hz x => (norm_matrix_le_gaugeOperatorNorm _).trans (hz x)
  obtain ⟨hHolder₀, hLim₀⟩ :=
    S.isHolderGauge_zero_of_parabolic_bounds hT hκ hκ' hL hSmooth hLip hTime
  have hα₀ : 1 / 2 < 1 - κ := by linarith
  have hα : 0 < 1 - κ ∧ 1 - κ < 1 := ⟨by linarith, by linarith⟩
  refine ⟨g, hLift, hEnd, hDeriv, ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · simpa only [← h] using hHolder₀
    · exact S.isHolderGauge_of_isSmoothGauge hα₀ hα.2 (hSmooth t ⟨h, ht.2⟩)
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      let F (s : ℝ) := holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g 0))
      have hF₀ : F 0 = 0 := by simp [F, holderNormLtOne, hα]
      have hIn : ContinuousWithinAt F (Ioc 0 T) 0 := by
        unfold ContinuousWithinAt
        rw [hF₀, nhdsWithin_Ioc_eq_nhdsGT hT]
        exact hLim₀
      have hEq : insert 0 (Ioc (0 : ℝ) T) = Icc 0 T := by
        ext s
        constructor
        · rintro (rfl | hs)
          · exact ⟨le_rfl, hT.le⟩
          · exact Ioc_subset_Icc_self hs
        · intro hs
          rcases hs.1.eq_or_lt with he | hp
          · exact Or.inl he.symm
          · exact Or.inr ⟨hp, hs.2⟩
      have hClosed := hIn.insert
      rw [hEq] at hClosed
      simpa only [ContinuousWithinAt, hF₀] using hClosed
    · have heq : 𝓝[Icc (0 : ℝ) T] t = 𝓝[Ioc (0 : ℝ) T] t := by
        apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact propext ⟨fun ha => ⟨hs, ha.2⟩, fun ha => ⟨ha.1.le, ha.2⟩⟩
      rw [heq]
      exact tendsto_holderNormLtOne_sub_of_contDiffOn_Ioc hα (hLift.of_le (by simp)) ⟨h, ht.2⟩

/-- The prescribed-horizon rough DeTurck trajectory and its little Hölder terminal gauge.
The same perturbation retains its initial trace, covariant Duhamel identity, and remainder bound. -/
theorem exists_rough_background_with_terminalGauge_on_prescribed_horizon {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ {T₀ : ℝ}, 0 < T₀ → T₀ ≤ 1 →
    ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T₀) B →
    ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket T₀ B q →
    ∀ {u₀ : TestDual (OneFormVal 𝔤)}, u₀ ∈ negHolderSpace (-κ) →
    ∀ {v : ℝ → Torus2 → OneFormVal 𝔤}, IsCovHeatPropagationCurv S S.bracket κ T₀ B u₀ v →
    ∀ {C₀ Kv : ℝ}, 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀ → 0 < Kv →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (κ / 2) * ‖v t x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ ((1 + κ) / 2) *
      ‖covariantGradientOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (∀ t ∈ Ioc 0 T₀, ∀ x, t ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B t) (v t) x‖ ≤ Kv) →
    (Cstar + 1) * (gronwallPertLoss S C₀ T₀ B 2).toReal * T₀ ^ ((1 - κ) / 2) * Kv ≤ 1 / 10000 →
      ∃ u : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ W : ℝ → TestDual (OneFormVal 𝔤),
      ∃ G : ℝ → C(Torus2, OneFormVal 𝔤),
      ∃ g : ℝ → Torus2 → S.G,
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
        ∀ t ∈ Icc 0 T₀, Tendsto
          (fun s => holderNormLtOne (1 - κ) (gaugeMatrix S (g s) - gaugeMatrix S (g t)))
          (𝓝[Icc 0 T₀] t) (𝓝 0) := by
  obtain ⟨Cstar, hCstar, hSolve⟩ := runningJet_smooth_firstExit_on_prescribed_horizon S hκ hκ'
  refine ⟨Cstar, hCstar, ?_⟩
  intro T₀ hT₀ hT₁ B hB q hq u₀ hu₀ v hv C₀ Kv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨u, W, G, A, D, H, X, hu, hX₀, _, hRun, _, hJets, hW, hW₀, hG, hInt, hForce,
    hMild, hRemainder, _⟩ := hSolve hT₀ hT₁ hB hq hu₀ hv hC₀ hKv hv₀ hv₁ hv₂ hSmall
  obtain ⟨g, hg, hEnd, hODE, hHolder, hCont⟩ :=
    S.exists_backgroundTerminalGauge_with_littleHolderTrace hT₀ hT₁ hκ hκ'
      (B := B) (u := fun t => u t) hB.1 hu A D H X hX₀
      (fun s => hRun s s ⟨s.2.1, le_rfl⟩) (fun s hs x => (hJets s hs x).2)
  exact ⟨u, W, G, g, hu, hW, hW₀, hG, hInt, hForce, hMild, hRemainder, hg, hEnd, hODE,
    hHolder, hCont⟩

end ElementwiseNorm

end YMHSetting

end YangMillsGlobal
