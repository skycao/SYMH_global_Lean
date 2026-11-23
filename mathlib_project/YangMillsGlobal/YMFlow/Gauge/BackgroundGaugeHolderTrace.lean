module

public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge

import YangMillsGlobal.InvNorm.HolderGaugeOperations
import YangMillsGlobal.InvNorm.RelativeGaugeChartInitial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Little Hölder convergence from the terminal gauge's parabolic bounds -/

public section

open Filter Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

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

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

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

end YMHSetting

end YangMillsGlobal
