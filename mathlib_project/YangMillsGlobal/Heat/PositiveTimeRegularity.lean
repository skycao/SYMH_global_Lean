/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeKernel
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Spatial smoothing for the positive-time mild evolution

The square-root time weight controls one spatial derivative of continuous initial
data. A short-slab estimate gives the weighted graph evolution by dense extension,
and restarting extends its regularity through the final endpoint of any closed slab.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

private theorem inv_sqrt_eq_half_rpow {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r)⁻¹ = r ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hr, Real.sqrt_eq_rpow]

private theorem intervalIntegrable_invSqrt {d : ℝ} (hd : 0 ≤ d) :
    IntervalIntegrable (fun r : ℝ => (Real.sqrt r)⁻¹) volume 0 d := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).congr
  intro r hr
  rw [uIoc_of_le hd] at hr
  exact (inv_sqrt_eq_half_rpow hr.1.le).symm

private theorem integral_invSqrt {d : ℝ} (hd : 0 ≤ d) :
    (∫ r in 0..d, (Real.sqrt r)⁻¹) = 2 * Real.sqrt d := by
  have half : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  calc
    (∫ r in 0..d, (Real.sqrt r)⁻¹) = ∫ r in 0..d, r ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr (fun r hr => by
        rw [uIcc_of_le hd] at hr
        exact inv_sqrt_eq_half_rpow hr.1)
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num)), half, Real.zero_rpow (by norm_num),
        sub_zero, Real.sqrt_eq_rpow]
      ring

private theorem intervalIntegrable_invSqrt_sub_right {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt (s - a))⁻¹) volume a b := by
  simpa only [zero_add, sub_add_cancel] using
    (intervalIntegrable_invSqrt (sub_nonneg.mpr hab)).comp_sub_right a

private theorem intervalIntegrable_invSqrt_sub_left {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ => (Real.sqrt (b - s))⁻¹) volume a b := by
  simpa only [sub_zero, sub_sub_cancel] using
    ((intervalIntegrable_invSqrt (sub_nonneg.mpr hab)).comp_sub_left b).symm

private theorem integral_invSqrt_sub_right {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, (Real.sqrt (s - a))⁻¹) = 2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_right (fun r => (Real.sqrt r)⁻¹), sub_self]
  exact integral_invSqrt (sub_nonneg.mpr hab)

private theorem integral_invSqrt_sub_left {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, (Real.sqrt (b - s))⁻¹) = 2 * Real.sqrt (b - a) := by
  rw [intervalIntegral.integral_comp_sub_left (fun r => (Real.sqrt r)⁻¹), sub_self]
  exact integral_invSqrt (sub_nonneg.mpr hab)

/-- The two endpoint singularities of order (1/2) have an integrable product,
with a bound uniform in the slab length. -/
theorem intervalIntegrable_integral_invSqrt_delay_mul_invSqrt_elapsed {a t : ℝ}
    (hat : a ≤ t) :
    IntervalIntegrable (fun s => (Real.sqrt (t - s))⁻¹ * (Real.sqrt (s - a))⁻¹) volume a t ∧
      (∫ s in a..t, (Real.sqrt (t - s))⁻¹ * (Real.sqrt (s - a))⁻¹) ≤ 4 := by
  rcases hat.eq_or_lt with rfl | hat
  · simp
  let m := (a + t) / 2
  let g (s : ℝ) := (Real.sqrt (t - s))⁻¹ * (Real.sqrt (s - a))⁻¹
  have ham : a < m := by dsimp [m]; linarith only [hat]
  have hmt : m < t := by dsimp [m]; linarith only [hat]
  have hhalf : t - m = m - a := by dsimp [m]; ring
  let q := (Real.sqrt (m - a))⁻¹
  have hSqrt : 0 < Real.sqrt (m - a) := Real.sqrt_pos_of_pos (sub_pos.mpr ham)
  have hq : 0 ≤ q := inv_nonneg.mpr hSqrt.le
  have hg₀ (s : ℝ) : 0 ≤ g s :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hmeas : Measurable g :=
    (((continuous_const (y := t)).sub continuous_id).sqrt.measurable.inv).mul
      ((continuous_id.sub (continuous_const (y := a))).sqrt.measurable.inv)
  have hLeft (s : ℝ) (hs : s ∈ Icc a m) : g s ≤ q * (Real.sqrt (s - a))⁻¹ := by
    have hDist : m - a ≤ t - s := hhalf ▸ sub_le_sub_left hs.2 t
    have h := (inv_le_inv₀ (hSqrt.trans_le (Real.sqrt_le_sqrt hDist)) hSqrt).mpr
      (Real.sqrt_le_sqrt hDist)
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hRight (s : ℝ) (hs : s ∈ Icc m t) : g s ≤ q * (Real.sqrt (t - s))⁻¹ := by
    have hDist := sub_le_sub_right hs.1 a
    have h := (inv_le_inv₀ (hSqrt.trans_le (Real.sqrt_le_sqrt hDist)) hSqrt).mpr
      (Real.sqrt_le_sqrt hDist)
    rw [mul_comm q]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hILeft := (intervalIntegrable_invSqrt_sub_right ham.le).const_mul q
  have hIRight := (intervalIntegrable_invSqrt_sub_left hmt.le).const_mul q
  have hLeftI : IntervalIntegrable g volume a m := hILeft.mono_fun'
    hmeas.aestronglyMeasurable (by
      rw [uIoc_of_le ham.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hg₀ s)]
      exact hLeft s ⟨hs.1.le, hs.2⟩)
  have hRightI : IntervalIntegrable g volume m t := hIRight.mono_fun'
    hmeas.aestronglyMeasurable (by
      rw [uIoc_of_le hmt.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (hg₀ s)]
      exact hRight s ⟨hs.1.le, hs.2⟩)
  have hIntLeft : (∫ s in a..m, g s) ≤ 2 := by
    refine (intervalIntegral.integral_mono_on ham.le hLeftI hILeft hLeft).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_invSqrt_sub_right ham.le]
    dsimp only [q]
    rw [mul_left_comm, inv_mul_cancel₀ hSqrt.ne', mul_one]
  have hIntRight : (∫ s in m..t, g s) ≤ 2 := by
    refine (intervalIntegral.integral_mono_on hmt.le hRightI hIRight hRight).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_invSqrt_sub_left hmt.le, hhalf]
    dsimp only [q]
    rw [mul_left_comm, inv_mul_cancel₀ hSqrt.ne', mul_one]
  refine ⟨hLeftI.trans hRightI, ?_⟩
  change (∫ s in a..t, g s) ≤ 4
  rw [← intervalIntegral.integral_add_adjacent_intervals hLeftI hRightI]
  linarith only [hIntLeft, hIntRight]

section Volterra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A weakly singular kernel acting on a function bounded in the initial square-root
weight is integrable. The weighted bound vanishes as the final time approaches the
initial time. -/
theorem sqrtWeight_heatVolterraIntegral_le
    {K : ℝ → V →L[ℝ] V} (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {C M a t : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hat : a ≤ t)
    (hBound : ∀ r, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    {f : ℝ → V} (hf : Continuous f)
    (hSize : ∀ s ∈ Ioo a t, Real.sqrt (s - a) * ‖f s‖ ≤ M) :
    IntervalIntegrable (fun s => K (t - s) (f s)) volume a t ∧
      Real.sqrt (t - a) * ‖weightedHeatVolterraIntegral K 0 a f t‖ ≤
        C * M * (2 * (t - a) + 4 * Real.sqrt (t - a)) := by
  let g (s : ℝ) := K (t - s) (f s)
  let p (s : ℝ) := (Real.sqrt (s - a))⁻¹
  let q (s : ℝ) := (Real.sqrt (t - s))⁻¹ * p s
  let B (s : ℝ) := (C * M) * (p s + q s)
  have hP : IntervalIntegrable p volume a t := intervalIntegrable_invSqrt_sub_right hat
  obtain ⟨hQ, hQle⟩ := intervalIntegrable_integral_invSqrt_delay_mul_invSqrt_elapsed hat
  change IntervalIntegrable q volume a t at hQ
  change (∫ s in a..t, q s) ≤ 4 at hQle
  have hB : IntervalIntegrable B volume a t := (hP.add hQ).const_mul (C * M)
  have hDom (s : ℝ) (hs : s ∈ Ioo a t) : ‖g s‖ ≤ B s := by
    have hElapsed := Real.sqrt_pos_of_pos (sub_pos.mpr hs.1)
    have hDelay := sub_pos.mpr hs.2
    have hVal : ‖f s‖ ≤ p s * M := (le_inv_mul_iff₀ hElapsed).mpr (hSize s hs)
    have hKop : ‖K (t - s)‖ ≤ C * (1 + (Real.sqrt (t - s))⁻¹) := by
      rw [inv_sqrt_eq_half_rpow hDelay.le]
      exact hBound (t - s) hDelay
    have h₀ : 0 ≤ C * (1 + (Real.sqrt (t - s))⁻¹) :=
      mul_nonneg hC (add_nonneg zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    calc
      ‖g s‖ ≤ ‖K (t - s)‖ * ‖f s‖ := (K (t - s)).le_opNorm (f s)
      _ ≤ (C * (1 + (Real.sqrt (t - s))⁻¹)) * (p s * M) :=
        mul_le_mul hKop hVal (norm_nonneg _) h₀
      _ = B s := by dsimp [B, q]; ring
  have hMeas : AEStronglyMeasurable g (volume.restrict (Ioc a t)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    rw [continuousOn_iff_continuous_domRestrict]
    have hDelay : Continuous (fun s : Ioo a t => t - (s : ℝ)) :=
      continuous_const.sub continuous_subtype_val
    have hPos (s : Ioo a t) : 0 < t - (s : ℝ) := sub_pos.mpr s.property.2
    exact hK.comp ((hDelay.subtype_mk hPos).prodMk (hf.comp continuous_subtype_val))
  have hAe : ∀ᵐ s : ℝ ∂volume, s ∈ Ioc a t → ‖g s‖ ≤ B s := by
    filter_upwards [(volume : Measure ℝ).ae_ne t] with s hs hmem
    exact hDom s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  have hI : IntervalIntegrable g volume a t := hB.mono_fun' (by
    rwa [uIoc_of_le hat]) (by
    rw [uIoc_of_le hat]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr hAe)
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in a..t, B s) ≤ C * M * (2 * Real.sqrt (t - a) + 4) := by
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hP hQ]
    change C * M * ((∫ s in a..t, (Real.sqrt (s - a))⁻¹) + _) ≤ _
    rw [integral_invSqrt_sub_right hat]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hQle) (mul_nonneg hC hM)
  have hVol : ‖weightedHeatVolterraIntegral K 0 a f t‖ ≤
      C * M * (2 * Real.sqrt (t - a) + 4) := by
    simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
    exact (intervalIntegral.norm_integral_le_of_norm_le hat hAe hB).trans hInt
  refine (mul_le_mul_of_nonneg_left hVol (Real.sqrt_nonneg _)).trans_eq ?_
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hat)
  calc
    _ = C * M * (2 * (Real.sqrt (t - a)) ^ 2 + 4 * Real.sqrt (t - a)) := by ring
    _ = _ := by rw [hsq]

/-- The square-root time weight, with value zero at the initial face. -/
@[expose] noncomputable def sqrtWeightedPath {a b : ℝ} (u : C(Icc a b, V)) : C(Icc a b, V) :=
  ⟨fun t => Real.sqrt ((t : ℝ) - a) • u t,
    (continuous_subtype_val.sub continuous_const).sqrt.smul u.continuous⟩

theorem sqrtWeightedPath_apply {a b : ℝ} (u : C(Icc a b, V)) (t : Icc a b) :
    sqrtWeightedPath u t = Real.sqrt ((t : ℝ) - a) • u t := rfl

private theorem sqrt_mul_norm_le_norm_sqrtWeightedPath {a b : ℝ} (u : C(Icc a b, V))
    (t : Icc a b) : Real.sqrt ((t : ℝ) - a) * ‖u t‖ ≤ ‖sqrtWeightedPath u‖ := by
  simpa only [sqrtWeightedPath_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using
    (sqrtWeightedPath u).norm_coe_le_norm t

private theorem mul_norm_inv_smul {d : ℝ} (hd : 0 < d) (x : V) :
    d * ‖d⁻¹ • x‖ = ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← mul_assoc,
    mul_inv_cancel₀ hd.ne', one_mul]

/-- The pointwise action of a path of bounded linear maps on a continuous path. -/
@[expose] noncomputable def heatSlabCoefficientProduct {a b : ℝ} (P : C(Icc a b, V →L[ℝ] V))
    (u : C(Icc a b, V)) : C(Icc a b, V) :=
  ⟨fun t => P t (u t), P.continuous.clm_apply u.continuous⟩

theorem heatSlabCoefficientProduct_apply {a b : ℝ} (P : C(Icc a b, V →L[ℝ] V))
    (u : C(Icc a b, V)) (t : Icc a b) : heatSlabCoefficientProduct P u t = P t (u t) := rfl

/-- On a short slab the weighted norm of a continuous mild path is controlled by the
weighted norm of the free path. -/
theorem norm_sqrtWeightedPath_le_of_mild {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ≤ b) (K : ι → ℝ → V →L[ℝ] V)
    (hK : ∀ i, Continuous (fun z : Ioi (0 : ℝ) × V => K i z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ i r, 0 < r → ‖K i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    (P : ι → C(Icc a b, V →L[ℝ] V))
    (hShort : (C * ∑ i, ‖P i‖) * (2 * (b - a) + 4 * Real.sqrt (b - a)) ≤ 1 / 2)
    (F u : C(Icc a b, V))
    (hu : ∀ t : Icc a b, u t = F t + ∑ i, weightedHeatVolterraIntegral (K i) 0 a
      (IccExtend hab (heatSlabCoefficientProduct (P i) u)) t) :
    ‖sqrtWeightedPath u‖ ≤ 2 * ‖sqrtWeightedPath F‖ := by
  let N := ‖sqrtWeightedPath u‖
  let N₀ := ‖sqrtWeightedPath F‖
  have hN : 0 ≤ N := norm_nonneg _
  have hN₀ : 0 ≤ N₀ := norm_nonneg _
  have hTerm (t : Icc a b) (i : ι) :
      Real.sqrt ((t : ℝ) - a) * ‖weightedHeatVolterraIntegral (K i) 0 a
        (IccExtend hab (heatSlabCoefficientProduct (P i) u)) t‖ ≤
      ((C * ‖P i‖) * N) * (2 * (b - a) + 4 * Real.sqrt (b - a)) := by
    have hSize (s : ℝ) (hs : s ∈ Ioo a (t : ℝ)) :
        Real.sqrt (s - a) * ‖IccExtend hab (heatSlabCoefficientProduct (P i) u) s‖ ≤
          ‖P i‖ * N := by
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
      rw [IccExtend_of_mem hab _ hs', heatSlabCoefficientProduct_apply]
      let v : Icc a b := ⟨s, hs'⟩
      change Real.sqrt (s - a) * ‖P i v (u v)‖ ≤ _
      have hOp := ((P i v).le_opNorm (u v)).trans
        (mul_le_mul_of_nonneg_right ((P i).norm_coe_le_norm v) (norm_nonneg (u v)))
      calc
        _ ≤ Real.sqrt (s - a) * (‖P i‖ * ‖u v‖) :=
          mul_le_mul_of_nonneg_left hOp (Real.sqrt_nonneg _)
        _ = ‖P i‖ * (Real.sqrt (s - a) * ‖u v‖) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (sqrt_mul_norm_le_norm_sqrtWeightedPath u v) (norm_nonneg (P i))
    have hEst := (sqrtWeight_heatVolterraIntegral_le (hK i) hC
      (mul_nonneg (norm_nonneg (P i)) hN) t.property.1 (hBound i)
      (heatSlabCoefficientProduct (P i) u).continuous.Icc_extend' hSize).2
    have hT : (t : ℝ) - a ≤ b - a := sub_le_sub_right t.property.2 a
    have hL := add_le_add (mul_le_mul_of_nonneg_left hT zero_le_two)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT) (by norm_num : (0 : ℝ) ≤ 4))
    exact hEst.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg hC (norm_nonneg (P i))) hN))
  have hPoint (t : Icc a b) : ‖sqrtWeightedPath u t‖ ≤ N₀ + (1 / 2 : ℝ) * N := by
    let d := Real.sqrt ((t : ℝ) - a)
    let T (i : ι) := weightedHeatVolterraIntegral (K i) 0 a
      (IccExtend hab (heatSlabCoefficientProduct (P i) u)) t
    have hTri : ‖u t‖ ≤ ‖F t‖ + ∑ i, ‖T i‖ := by
      rw [hu t]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hSum : (∑ i, ((C * ‖P i‖) * N) * (2 * (b - a) + 4 * Real.sqrt (b - a))) ≤
        (1 / 2 : ℝ) * N := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_right_comm _ N]
      exact mul_le_mul_of_nonneg_right hShort hN
    rw [sqrtWeightedPath_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      d * ‖u t‖ ≤ d * (‖F t‖ + ∑ i, ‖T i‖) :=
        mul_le_mul_of_nonneg_left hTri (Real.sqrt_nonneg _)
      _ = d * ‖F t‖ + ∑ i, d * ‖T i‖ := by rw [mul_add, Finset.mul_sum]
      _ ≤ _ := add_le_add (sqrt_mul_norm_le_norm_sqrtWeightedPath F t)
        ((Finset.sum_le_sum fun i _ => hTerm t i).trans hSum)
  have h := (ContinuousMap.norm_le _ (add_nonneg hN₀ (mul_nonneg (by norm_num) hN))).mpr hPoint
  linarith only [h]

private theorem intervalIntegrable_kernelOnSlab {K : ℝ → V →L[ℝ] V}
    (hK : Continuous (fun z : Ioi (0 : ℝ) × V => K z.1 z.2))
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ r, 0 < r → ‖K r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))))
    {a b : ℝ} (hab : a ≤ b) (g : C(Icc a b, V)) (t : Icc a b) :
    IntervalIntegrable (fun s => K ((t : ℝ) - s) (IccExtend hab g s)) volume a t := by
  have hSize (s : ℝ) (hs : s ∈ Ioo a (t : ℝ)) :
      Real.sqrt (s - a) * ‖IccExtend hab g s‖ ≤ Real.sqrt ((t : ℝ) - a) * ‖g‖ :=
    mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hs.2.le a))
      (g.norm_coe_le_norm (projIcc a b hab s)) (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (sqrtWeight_heatVolterraIntegral_le hK hC
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)) t.property.1 hB
    g.continuous.Icc_extend' hSize).1

end Volterra

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Reuse the canonical instance for the generic weighted path operations.
omit [CompleteSpace E] in
noncomputable local instance graphNormedSpace : NormedSpace ℝ (torusC1Submodule E) :=
  instNormedSpaceTorusC1Submodule (E := E)

private noncomputable def graphKernel (i : Option (Fin 2)) (r : ℝ) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  i.elim (flatHeatEvolutionOnTorusC1 (Real.toNNReal r))
    (fun j => flatHeatEvolutionPartialOnTorusC1 j r)

private noncomputable def valueKernel (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r))
    (fun j => flatHeatEvolutionPartial j r)

private theorem graphKernel_continuous (i : Option (Fin 2)) :
    Continuous (fun z : Ioi (0 : ℝ) × torusC1Submodule E => graphKernel i z.1 z.2) := by
  cases i with
  | none =>
      have ht : Continuous
          (fun z : Ioi (0 : ℝ) × torusC1Submodule E => Real.toNNReal (z.1 : ℝ)) :=
        continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
      exact (continuous_flatHeatEvolutionOnTorusC1_apply (E := E)).comp
        (ht.prodMk continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartialOnTorusC1_apply (E := E) j

private theorem graphKernel_value (i : Option (Fin 2)) {r : ℝ} (hr : 0 < r)
    (f : torusC1Submodule E) :
    torusC1ValueCLM (graphKernel i r f) = valueKernel i r (torusC1ValueCLM f) := by
  simp only [torusC1ValueCLM_apply]
  cases i with
  | none => exact congrArg Prod.fst (flatHeatEvolutionOnTorusC1_apply _ f)
  | some j => exact congrArg Prod.fst (flatHeatEvolutionPartialOnTorusC1_apply j hr f)

private theorem exists_graphKernel_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Option (Fin 2)) r, 0 < r →
      ‖graphKernel (E := E) i r‖ ≤ C * (1 + r ^ (-(1 / 2 : ℝ))) := by
  choose κ hκ hDeriv using exists_norm_flatHeatEvolutionPartialOnTorusC1_le (E := E)
  let C := 1 + ∑ j : Fin 2, κ j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hκ j)
  have hκC (j : Fin 2) : κ j ≤ C :=
    (Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, zero_le_one.trans hC, fun i r hr => ?_⟩
  have hp := Real.rpow_nonneg hr.le (-(1 / 2 : ℝ))
  cases i with
  | none =>
      refine (norm_flatHeatEvolutionOnTorusC1_le_one (E := E) _).trans ?_
      simpa only [one_mul] using mul_le_mul hC (le_add_of_nonneg_right hp)
        zero_le_one (zero_le_one.trans hC)
  | some j =>
      exact (hDeriv j r hr).trans
        (mul_le_mul (hκC j) (le_add_of_nonneg_left zero_le_one) hp (zero_le_one.trans hC))

omit [CompleteSpace E] in
private noncomputable def graphCoefficient {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    C(Icc a b, torusC1Submodule E →L[ℝ] torusC1Submodule E) :=
  ⟨fun t => torusC1CoefficientCLM (B t),
    (torusC1CoefficientCLM (E := E)).continuous.comp B.continuous⟩

private noncomputable def graphFreePath (a b : ℝ) (f : torusC1Submodule E) :
    C(Icc a b, torusC1Submodule E) :=
  ⟨fun t => flatHeatEvolutionOnTorusC1 (Real.toNNReal ((t : ℝ) - a)) f,
    continuous_flatHeatEvolutionOnTorusC1_apply.comp
      ((continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)).prodMk
        continuous_const)⟩

private theorem graphFreePath_apply {a b : ℝ} (f : torusC1Submodule E) (t : Icc a b) :
    graphFreePath a b f t = flatHeatEvolutionOnTorusC1 (Real.toNNReal ((t : ℝ) - a)) f := rfl

private theorem graphVolterra_project {a b : ℝ} (hab : a ≤ b)
    (i : Option (Fin 2)) (g : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1ValueCLM (weightedHeatVolterraIntegral (graphKernel i) 0 a (IccExtend hab g) t) =
      weightedHeatVolterraIntegral (valueKernel i) 0 a
        (fun s => torusC1ValueCLM (IccExtend hab g s)) t := by
  obtain ⟨C, hC, hBound⟩ := exists_graphKernel_norm_bound (E := E)
  have hI := intervalIntegrable_kernelOnSlab (V := torusC1Submodule E)
    (graphKernel_continuous (E := E) i) hC (hBound i) hab g t
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
  rw [← (torusC1ValueCLM (E := E)).intervalIntegral_comp_comm hI]
  exact intervalIntegral.integral_congr_Ioo_of_le t.property.1 fun s hs =>
    graphKernel_value i (sub_pos.mpr hs.2) (IccExtend hab g s)

omit [CompleteSpace E] in
private theorem graphCoefficient_project {a b : ℝ} (hab : a ≤ b)
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) (v : C(Icc a b, torusC1Submodule E)) :
    (fun s => torusC1ValueCLM
        (IccExtend hab (heatSlabCoefficientProduct (graphCoefficient B) v) s)) =
      IccExtend hab
        (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B) (torusC1SlabValue v)) := by
  funext s
  simp only [IccExtend, Function.comp_apply, heatSlabCoefficientProduct_apply,
    torusC1ValueCLM_apply]
  ext x
  simp only [graphCoefficient, ContinuousMap.coe_mk, torusC1CoefficientCLM_apply,
    heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply, torusC1SlabValue_apply]

private theorem graphMild_eq_of_valueMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : torusC1Submodule E) (v : C(Icc a b, torusC1Submodule E))
    (h : ∀ t, torusC1SlabValue v t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
        0 f.1.1 (torusC1SlabValue v) t) (t : Icc a b) :
    v t = graphFreePath a b f t + ∑ i : Option (Fin 2), weightedHeatVolterraIntegral
      (graphKernel i) 0 a
        (IccExtend hab (heatSlabCoefficientProduct (graphCoefficient (i.elim c B)) v)) t := by
  apply torusC1ValueCLM_injective
  simp only [map_add, map_sum, graphVolterra_project, graphCoefficient_project]
  simp only [graphFreePath_apply, torusC1ValueCLM_apply, flatHeatEvolutionOnTorusC1_apply]
  have hNone : valueKernel (E := E) none =
      (fun r => flatHeatEvolution (Real.toNNReal r)) := rfl
  have hSome (j : Fin 2) : valueKernel (E := E) (some j) = flatHeatEvolutionPartial j := rfl
  simpa only [weightedHeatSlabRhs, torusC1SlabValue_apply, Fintype.sum_option, Option.elim_none,
    Option.elim_some, hNone, hSome, zero_mul, neg_zero, Real.exp_zero, one_smul, add_assoc]
    using h t

private theorem exists_graphFreePath_weighted_bound {a b : ℝ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : torusC1Submodule E,
      ‖sqrtWeightedPath (graphFreePath a b f)‖ ≤ M * ‖torusC1ValueCLM f‖ := by
  obtain ⟨A, hA, hFree⟩ := exists_norm_flatHeatEvolutionC1_le (E := E)
  let M := Real.sqrt (b - a) + A
  have hM : 0 ≤ M := add_nonneg (Real.sqrt_nonneg _) hA
  refine ⟨M, hM, fun f => (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg _))).mpr ?_⟩
  intro t
  let r := (t : ℝ) - a
  let τ := Real.toNNReal r
  have hr : 0 ≤ r := sub_nonneg.mpr t.property.1
  rw [sqrtWeightedPath_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt r * ‖graphFreePath a b f t‖ ≤ _
  rcases hr.eq_or_lt with hZero | hPos
  · rw [← hZero, Real.sqrt_zero, zero_mul]
    exact mul_nonneg hM (norm_nonneg _)
  have hτ : (τ : ℝ) = r := by
    rw [Real.coe_toNNReal', max_eq_left hr]
  have hτpos : (0 : ℝ) < τ := hτ.symm ▸ hPos
  have hEq : graphFreePath a b f t = flatHeatEvolutionC1 τ hτpos (torusC1ValueCLM f) := by
    apply torusC1ValueCLM_injective
    simp only [torusC1ValueCLM_apply, graphFreePath_apply, flatHeatEvolutionOnTorusC1_apply,
      flatHeatEvolutionC1_fst]
    rfl
  have hu := hFree τ hτpos (torusC1ValueCLM f)
  rw [hτ, ← inv_sqrt_eq_half_rpow hr] at hu
  have hs := Real.sqrt_pos_of_pos hPos
  calc
    Real.sqrt r * ‖graphFreePath a b f t‖ ≤
        Real.sqrt r * ((1 + A * (Real.sqrt r)⁻¹) * ‖torusC1ValueCLM f‖) := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hu hs.le
    _ = (Real.sqrt r + A) * ‖torusC1ValueCLM f‖ := by
      rw [← mul_assoc, mul_add, mul_one, mul_left_comm (Real.sqrt r),
        mul_inv_cancel₀ hs.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (Real.sqrt_le_sqrt (sub_le_sub_right t.property.2 a)) le_rfl) (norm_nonneg _)

omit [CompleteSpace E] in
private theorem norm_graphCoefficient_le {a b : ℝ}
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E))) :
    ‖graphCoefficient B‖ ≤ 2 * ‖B‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg zero_le_two (norm_nonneg B))).mpr fun t => ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg B))
  intro f
  change ‖torusC1CoefficientCLM (B t) f‖ ≤ _
  exact (norm_torusC1CoefficientCLM_apply_le (B t) f).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B.norm_coe_le_norm t) zero_le_two) (norm_nonneg f))

/-- Continuous \(C^1\) mild paths on a sufficiently short slab obey a square-root
weighted \(C^1\) estimate in terms of the \(C^0\) norm of their data. The slab
length is uniform for bounded sets of coefficients. -/
theorem exists_norm_sqrtWeightedPath_torusC1_le (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a b : ℝ} (hab : a ≤ b)
        (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
        (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))),
      ‖c‖ + ∑ j, ‖B j‖ ≤ M → b - a ≤ d →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : torusC1Submodule E) (v : C(Icc a b, torusC1Submodule E)),
        (∀ t, torusC1SlabValue v t = weightedHeatSlabRhs hab
          (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
            0 f.1.1 (torusC1SlabValue v) t) →
        ‖sqrtWeightedPath v‖ ≤ A * ‖f.1.1‖ := by
  obtain ⟨C, hC, hBound⟩ := exists_graphKernel_norm_bound (E := E)
  let g (r : ℝ) := (C * (2 * M)) * (2 * r + 4 * Real.sqrt r)
  have hg : Continuous g :=
    continuous_const.mul ((continuous_const.mul continuous_id).add
      (continuous_const.mul Real.continuous_sqrt))
  have hg₀ : g 0 = 0 := by simp [g]
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hg.continuousAt (1 / 2) (by norm_num)
  refine ⟨δ / 2, half_pos hδ, fun {a b} hab B c hCoeff hLength => ?_⟩
  let P (i : Option (Fin 2)) := graphCoefficient (i.elim c B)
  have hOp : (∑ i, ‖P i‖) ≤ 2 * M := calc
    _ ≤ ∑ i : Option (Fin 2), 2 * ‖i.elim c B‖ :=
      Finset.sum_le_sum fun i _ => norm_graphCoefficient_le (i.elim c B)
    _ = 2 * (‖c‖ + ∑ j, ‖B j‖) := by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_add, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCoeff zero_le_two
  have hDist : dist (b - a) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hLength.trans_lt (half_lt_self hδ)
  have hSmall := hNear hDist
  rw [hg₀, Real.dist_eq, sub_zero] at hSmall
  have hShort : (C * ∑ i, ‖P i‖) * (2 * (b - a) + 4 * Real.sqrt (b - a)) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOp hC) ?_).trans
      ((le_abs_self (g (b - a))).trans hSmall.le)
    exact add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hab))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  obtain ⟨A, hA, hFree⟩ := exists_graphFreePath_weighted_bound (E := E) (a := a) (b := b)
  refine ⟨2 * A, mul_nonneg zero_le_two hA, fun f v hv => ?_⟩
  have h := norm_sqrtWeightedPath_le_of_mild (V := torusC1Submodule E)
    hab (graphKernel (E := E)) graphKernel_continuous hC hBound P hShort (graphFreePath a b f) v
    (graphMild_eq_of_valueMild hab B c f v hv)
  exact h.trans (by
    rw [mul_assoc, ← torusC1ValueCLM_apply]
    exact mul_le_mul_of_nonneg_left (hFree f) zero_le_two)

private theorem intervalIntegrable_flatHeat_value {a b : ℝ} (hab : a ≤ b)
    (g : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    IntervalIntegrable (fun s => flatHeatEvolution (Real.toNNReal ((t : ℝ) - s))
      (IccExtend hab g s)) volume a t := by
  refine intervalIntegrable_kernelOnSlab (K := fun r => flatHeatEvolution (Real.toNNReal r))
    ?_ zero_le_one ?_ hab g t
  · have ht : Continuous (fun z : Ioi (0 : ℝ) × C(Torus2, E) => Real.toNNReal (z.1 : ℝ)) :=
      continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_flatHeatEvolution_apply (E := E)).comp (ht.prodMk continuous_snd)
  · intro r hr
    simpa only [one_mul] using (norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))

private theorem intervalIntegrable_flatHeatPartial_value (j : Fin 2) {a b : ℝ}
    (hab : a ≤ b) (g : C(Icc a b, C(Torus2, E))) (t : Icc a b) :
    IntervalIntegrable (fun s => flatHeatEvolutionPartial j ((t : ℝ) - s)
      (IccExtend hab g s)) volume a t := by
  obtain ⟨C, hC, hB⟩ := exists_norm_flatHeatEvolutionPartial_le (E := E) j
  refine intervalIntegrable_kernelOnSlab (continuous_flatHeatEvolutionPartial_apply (E := E) j)
    hC ?_ hab g t
  exact fun r hr => (hB r hr).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC)

private theorem heatVolterraIntegral_smul_add {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : ℝ → V →L[ℝ] V)
    {a t : ℝ} {f g : ℝ → V}
    (hf : IntervalIntegrable (fun s => K (t - s) (f s)) volume a t)
    (hg : IntervalIntegrable (fun s => K (t - s) (g s)) volume a t) (r : ℝ) :
    weightedHeatVolterraIntegral K 0 a (fun s => r • f s + g s) t =
      r • weightedHeatVolterraIntegral K 0 a f t + weightedHeatVolterraIntegral K 0 a g t := by
  simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul,
    map_add, map_smul]
  have hsf : IntervalIntegrable (fun s => r • K (t - s) (f s)) volume a t := hf.smul r
  rw [intervalIntegral.integral_add hsf hg, intervalIntegral.integral_smul]

private theorem heatSlabRhs_smul_add {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (f g : C(Torus2, E)) (u v : C(Icc a b, C(Torus2, E))) (r : ℝ) (t : Icc a b) :
    weightedHeatSlabRhs hab B c 0 (r • f + g) (r • u + v) t =
      r • weightedHeatSlabRhs hab B c 0 f u t + weightedHeatSlabRhs hab B c 0 g v t := by
  have hExt (P : C(Icc a b × Torus2, E →L[ℝ] E)) :
      IccExtend hab (r • heatSlabCoefficientCLM P u + heatSlabCoefficientCLM P v) =
        fun s => r • IccExtend hab (heatSlabCoefficientCLM P u) s +
          IccExtend hab (heatSlabCoefficientCLM P v) s := by
    funext s
    simp only [IccExtend, Function.comp_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply]
  have hC := heatVolterraIntegral_smul_add (fun d => flatHeatEvolution (Real.toNNReal d))
    (a := a) (t := (t : ℝ)) (f := IccExtend hab (heatSlabCoefficientCLM c u))
    (g := IccExtend hab (heatSlabCoefficientCLM c v))
    (intervalIntegrable_flatHeat_value hab (heatSlabCoefficientCLM c u) t)
    (intervalIntegrable_flatHeat_value hab (heatSlabCoefficientCLM c v) t) r
  have hB (j : Fin 2) := heatVolterraIntegral_smul_add (flatHeatEvolutionPartial j)
    (a := a) (t := (t : ℝ)) (f := IccExtend hab (heatSlabCoefficientCLM (B j) u))
    (g := IccExtend hab (heatSlabCoefficientCLM (B j) v))
    (intervalIntegrable_flatHeatPartial_value j hab (heatSlabCoefficientCLM (B j) u) t)
    (intervalIntegrable_flatHeatPartial_value j hab (heatSlabCoefficientCLM (B j) v) t) r
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul, map_add, map_smul,
    hExt, hC, hB, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

private theorem heatSlabRhs_zero {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E))
    (t : Icc a b) :
    weightedHeatSlabRhs hab B c 0 0 0 t = 0 := by
  simp [weightedHeatSlabRhs, weightedHeatVolterraIntegral, IccExtend]

/-- The continuous mild path depends boundedly and linearly on its initial field. -/
theorem exists_valueEvolutionCLM {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b × Torus2, E →L[ℝ] E)) (c : C(Icc a b × Torus2, E →L[ℝ] E)) :
    ∃ S : C(Torus2, E) →L[ℝ] C(Icc a b, C(Torus2, E)),
      ∀ f t, S f t = weightedHeatSlabRhs hab B c 0 f (S f) t := by
  obtain ⟨rate, hRate, h⟩ := exists_heatSlabMild hab B c
  choose u _ hu using h
  have hEq (f : C(Torus2, E)) (t : Icc a b) := (hu f t).2
  let L : C(Torus2, E) →ₗ[ℝ] C(Icc a b, C(Torus2, E)) :=
    { toFun := u
      map_add' := fun f g => heatSlabMild_unique hab B c (f + g) (hEq _) (by
        intro t
        simpa only [one_smul, ← hEq, ContinuousMap.add_apply] using
          (heatSlabRhs_smul_add hab B c f g (u f) (u g) 1 t).symm)
      map_smul' := fun r f => heatSlabMild_unique hab B c (r • f) (hEq _) (by
        intro t
        simpa only [add_zero, heatSlabRhs_zero, ← hEq, ContinuousMap.smul_apply, RingHom.id_apply]
          using (heatSlabRhs_smul_add hab B c f 0 (u f) 0 r t).symm) }
  let D := 2 * Real.exp (rate * (b - a))
  have hD : 0 ≤ D := mul_nonneg zero_le_two (Real.exp_pos _).le
  refine ⟨L.mkContinuous D (fun f => ?_), hEq⟩
  change ‖u f‖ ≤ D * ‖f‖
  refine (ContinuousMap.norm_le _ (mul_nonneg hD (norm_nonneg f))).mpr fun t => (hu f t).1.trans ?_
  have hExp : Real.exp (rate * ((t : ℝ) - a)) ≤ Real.exp (rate * (b - a)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 a) hRate.le)
  calc
    _ ≤ Real.exp (rate * (b - a)) * (2 * ‖f‖) :=
      mul_le_mul_of_nonneg_right hExp (mul_nonneg zero_le_two (norm_nonneg f))
    _ = D * ‖f‖ := by dsimp only [D]; ring

omit [CompleteSpace E] in
private theorem weighted_graphValue {a b : ℝ}
    (v : C(Icc a b, torusC1Submodule E)) (t : Icc a b) :
    torusC1ValueCLM (sqrtWeightedPath v t) =
      Real.sqrt ((t : ℝ) - a) • torusC1SlabValue v t := by
  rw [sqrtWeightedPath_apply, map_smul, torusC1ValueCLM_apply, torusC1SlabValue_apply]

private theorem denseRange_torusC1ValueCLM :
    DenseRange (torusC1ValueCLM (E := E)) := by
  intro f
  let H (r : ℝ) := flatHeatEvolution (Real.toNNReal r) f
  have hConv : Tendsto H (𝓝[Ioi (0 : ℝ)] 0) (𝓝 f) := by
    have h0 : ContinuousAt (fun r : ℝ => flatHeatEvolution (Real.toNNReal r) f) 0 :=
      (continuousAt_flatHeatEvolution_zero f).comp_of_eq
        continuous_real_toNNReal.continuousAt Real.toNNReal_zero
    simpa only [ContinuousWithinAt, Real.toNNReal_zero, flatHeatEvolution_zero,
      ContinuousLinearMap.id_apply] using h0.continuousWithinAt (s := Ioi (0 : ℝ))
  refine mem_closure_of_tendsto hConv ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
  have hτ : (0 : ℝ) < (Real.toNNReal r : ℝ) := by
    rw [Real.coe_toNNReal', max_eq_left hr.le]
    exact hr
  refine ⟨flatHeatEvolutionC1 (Real.toNNReal r) hτ f, ?_⟩
  rw [torusC1ValueCLM_apply, flatHeatEvolutionC1_fst]

private theorem exists_weightedGraphEvolutionCLM {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    {A : ℝ}
    (hEstimate : ∀ (f : torusC1Submodule E) (v : C(Icc a b, torusC1Submodule E)),
      (∀ t, torusC1SlabValue v t = weightedHeatSlabRhs hab
        (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c)
          0 f.1.1 (torusC1SlabValue v) t) →
      ‖sqrtWeightedPath v‖ ≤ A * ‖f.1.1‖) :
    ∃ G : C(Torus2, E) →L[ℝ] C(Icc a b, torusC1Submodule E),
      (∀ f, ‖G f‖ ≤ A * ‖f‖) ∧
      ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab
          (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) →
        torusC1SlabValue (G f) = sqrtWeightedPath u := by
  let B₀ (j : Fin 2) := torusC1SlabCoefficientValue (B j)
  let c₀ := torusC1SlabCoefficientValue c
  obtain ⟨S, hS⟩ := exists_valueEvolutionCLM hab B₀ c₀
  have hLift (f : torusC1Submodule E) :
      ∃ v : C(Icc a b, torusC1Submodule E),
        torusC1SlabValue v = S (torusC1ValueCLM f) ∧
        ‖sqrtWeightedPath v‖ ≤ A * ‖torusC1ValueCLM f‖ := by
    obtain ⟨_, _, v, _, hv⟩ := exists_torusC1_heatSlabMild hab B c f
    have hu (t : Icc a b) := (hv t).2
    have h := heatSlabMild_unique hab B₀ c₀ f.1.1 hu
      (by simpa only [torusC1ValueCLM_apply] using hS (torusC1ValueCLM f))
    exact ⟨v, by simpa only [torusC1ValueCLM_apply] using h,
      by simpa only [torusC1ValueCLM_apply] using hEstimate f v hu⟩
  choose v hv hSize using hLift
  have hProj (f : torusC1Submodule E) (t : Icc a b) :
      torusC1ValueCLM (sqrtWeightedPath (v f) t) =
        Real.sqrt ((t : ℝ) - a) • S (torusC1ValueCLM f) t := by
    rw [weighted_graphValue, hv]
  let F : torusC1Submodule E →ₗ[ℝ] C(Icc a b, torusC1Submodule E) :=
    { toFun := fun f => sqrtWeightedPath (v f)
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        apply torusC1ValueCLM_injective
        simp only [ContinuousMap.add_apply, map_add, hProj, smul_add]
      map_smul' := by
        intro r f
        apply ContinuousMap.ext
        intro t
        apply torusC1ValueCLM_injective
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, map_smul, hProj]
        exact smul_comm _ _ _ }
  let P := (torusC1ValueCLM (E := E)).toLinearMap
  have hDense : DenseRange P := denseRange_torusC1ValueCLM
  have hF (f : torusC1Submodule E) : ‖F f‖ ≤ A * ‖P f‖ := hSize f
  let G := F.extendOfNorm P
  refine ⟨G, LinearMap.norm_extendOfNorm_apply_le hDense A hF, fun f u hu => ?_⟩
  have he : S f = u := heatSlabMild_unique hab B₀ c₀ f (hS f) hu
  rw [← he]
  apply ContinuousMap.ext
  intro t
  rw [sqrtWeightedPath_apply, torusC1SlabValue_apply, ← torusC1ValueCLM_apply]
  have hcl : IsClosed { g : C(Torus2, E) |
      torusC1ValueCLM (G g t) = Real.sqrt ((t : ℝ) - a) • S g t } := by
    have hG := ((ContinuousMap.evalCLM (R := ℝ) t).comp G).continuous
    have hS' := ((ContinuousMap.evalCLM (R := ℝ) t).comp S).continuous
    exact isClosed_eq ((torusC1ValueCLM (E := E)).continuous.comp hG)
      (hS'.const_smul (Real.sqrt ((t : ℝ) - a)))
  refine hDense.induction_on f hcl (fun g => ?_)
  change torusC1ValueCLM (G (P g) t) = Real.sqrt ((t : ℝ) - a) • S (P g) t
  rw [LinearMap.extendOfNorm_eq hDense ⟨A, hF⟩]
  exact hProj g t

/-- Short-slab smoothing for a continuous divergence-form mild path with spatially \(C^1\)
coefficients. The square-root weighted graph path is continuous through the initial time
and the terminal time. The length of the slab can be chosen uniformly in a coefficient bound. -/
theorem exists_torusC1_positive_heatSlabMild_short (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a b : ℝ} (hab : a ≤ b)
        (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
        (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))),
      ‖c‖ + ∑ j, ‖B j‖ ≤ M → b - a ≤ d →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab
          (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) →
        ∃ v : C(Icc a b, torusC1Submodule E), torusC1SlabValue v = sqrtWeightedPath u ∧
          ‖v‖ ≤ A * ‖f‖ := by
  obtain ⟨d, hd, h⟩ := exists_norm_sqrtWeightedPath_torusC1_le (E := E) M
  refine ⟨d, hd, fun {a b} hab B c hM hLen => ?_⟩
  obtain ⟨A, hA, hEst⟩ := h hab B c hM hLen
  obtain ⟨G, hNorm, hEq⟩ := exists_weightedGraphEvolutionCLM hab B c hEst
  exact ⟨A, hA, fun f u hu => ⟨G f, hEq f u hu, hNorm f⟩⟩

omit [CompleteSpace E] in
/-- A square-root weighted graph path gives a continuous \(C^1\) path on the
positive-time part of the slab, including its terminal endpoint. -/
theorem exists_torusC1_path_of_sqrtWeightedValue {a b : ℝ}
    (u : C(Icc a b, C(Torus2, E))) (w : C(Icc a b, torusC1Submodule E))
    (h : torusC1SlabValue w = sqrtWeightedPath u) :
    ∃ v : C(Ioc a b, torusC1Submodule E), ∀ t : Ioc a b,
      torusC1ValueCLM (v t) = u ⟨t, t.property.1.le, t.property.2⟩ ∧
        Real.sqrt ((t : ℝ) - a) * ‖v t‖ ≤ ‖w‖ := by
  let i (t : Ioc a b) : Icc a b := ⟨t, t.property.1.le, t.property.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let d (t : Ioc a b) := Real.sqrt ((t : ℝ) - a)
  have hPos (t : Ioc a b) : 0 < d t := Real.sqrt_pos_of_pos (sub_pos.mpr t.property.1)
  have hd : Continuous d := (continuous_subtype_val.sub continuous_const).sqrt
  let v : C(Ioc a b, torusC1Submodule E) :=
    ⟨fun t => (d t)⁻¹ • w (i t),
      (hd.inv₀ fun t => (hPos t).ne').smul (w.continuous.comp hi)⟩
  refine ⟨v, fun t => ?_⟩
  have hEval := congrArg (fun g : C(Icc a b, C(Torus2, E)) => g (i t)) h
  change torusC1SlabValue w (i t) = sqrtWeightedPath u (i t) at hEval
  rw [torusC1SlabValue_apply, ← torusC1ValueCLM_apply, sqrtWeightedPath_apply] at hEval
  refine ⟨?_, ?_⟩
  · change torusC1ValueCLM ((d t)⁻¹ • w (i t)) = u (i t)
    rw [map_smul, hEval, ← show d t = Real.sqrt (((i t : Icc a b) : ℝ) - a) by rfl,
      smul_smul, inv_mul_cancel₀ (hPos t).ne', one_smul]
  · change d t * ‖(d t)⁻¹ • w (i t)‖ ≤ ‖w‖
    rw [mul_norm_inv_smul (V := torusC1Submodule E) (hPos t) (w (i t))]
    exact w.norm_coe_le_norm (i t)

omit [CompleteSpace E] in
theorem sqrtWeighted_graph_initial {a b : ℝ} (hab : a ≤ b)
    {u : C(Icc a b, C(Torus2, E))} {w : C(Icc a b, torusC1Submodule E)}
    (h : torusC1SlabValue w = sqrtWeightedPath u) :
    w ⟨a, le_rfl, hab⟩ = 0 := by
  apply torusC1ValueCLM_injective
  have hA := congrArg (fun p : C(Icc a b, C(Torus2, E)) => p ⟨a, le_rfl, hab⟩) h
  simpa only [torusC1ValueCLM_apply, torusC1SlabValue_apply, sqrtWeightedPath_apply,
    sub_self, Real.sqrt_zero, zero_smul, map_zero] using hA

private def restrictHeatSlabPath {W : Type*} [TopologicalSpace W] {a b m n : ℝ}
    (h : Icc m n ⊆ Icc a b) (v : C(Icc a b, W)) : C(Icc m n, W) :=
  ⟨fun t => v ⟨t, h t.property⟩, v.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

private theorem restrictHeatSlabPath_apply {W : Type*} [TopologicalSpace W] {a b m n : ℝ}
    (h : Icc m n ⊆ Icc a b) (v : C(Icc a b, W)) (t : Icc m n) :
    restrictHeatSlabPath h v t = v ⟨t, h t.property⟩ := rfl

private theorem norm_restrictHeatSlabPath_le {W : Type*} [NormedAddCommGroup W] {a b m n : ℝ}
    (h : Icc m n ⊆ Icc a b) (v : C(Icc a b, W)) :
    ‖restrictHeatSlabPath h v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun t =>
    v.norm_coe_le_norm ⟨t, h t.property⟩

omit [CompleteSpace E] in
private theorem restrict_graphCoefficient_integral {a b m n : ℝ} (hab : a ≤ b) (hmn : m ≤ n)
    (hSub : Icc m n ⊆ Icc a b)
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (B : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (u : C(Icc a b, C(Torus2, E))) (t : Icc m n) :
    weightedHeatVolterraIntegral K 0 m (IccExtend hmn
      (heatSlabCoefficientCLM (torusC1SlabCoefficientValue (restrictHeatSlabPath hSub B))
        (restrictHeatSlabPath hSub u))) t =
    weightedHeatVolterraIntegral K 0 m (IccExtend hab
      (heatSlabCoefficientCLM (torusC1SlabCoefficientValue B) u)) t := by
  unfold weightedHeatVolterraIntegral
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  have hs' : s ∈ Icc m n := ⟨hs.1, hs.2.trans t.property.2⟩
  dsimp only
  rw [IccExtend_of_mem hmn _ hs', IccExtend_of_mem hab _ (hSub hs')]
  apply congrArg (fun z : C(Torus2, E) => Real.exp (-(0 * ((t : ℝ) - s))) • K (t - s) z)
  ext x
  simp only [heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
    restrictHeatSlabPath_apply]

private theorem restrict_torusC1SlabMild {a b m n : ℝ} (hab : a ≤ b) (hmn : m ≤ n)
    (hSub : Icc m n ⊆ Icc a b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t)
    (t : Icc m n) :
    restrictHeatSlabPath hSub u t = weightedHeatSlabRhs hmn
      (fun j => torusC1SlabCoefficientValue (restrictHeatSlabPath hSub (B j)))
      (torusC1SlabCoefficientValue (restrictHeatSlabPath hSub c))
      0 (u ⟨m, hSub ⟨le_rfl, hmn⟩⟩) (restrictHeatSlabPath hSub u) t := by
  let m' : Icc a b := ⟨m, hSub ⟨le_rfl, hmn⟩⟩
  let t' : Icc a b := ⟨t, hSub t.property⟩
  have hmt : m' ≤ t' := t.property.1
  have he := heatSlabMild_restart hab
    (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) f u hu m' t' hmt
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul,
    restrictHeatSlabPath_apply, restrict_graphCoefficient_integral hab hmn hSub]
  exact he

private theorem torusC1SlabMild_initial {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) :
    u ⟨a, le_rfl, hab⟩ = f := by
  rw [hu]
  simp [weightedHeatSlabRhs]

/-- Continuous mild data gain one spatial derivative at positive times on any closed slab
with spatially \(C^1\) coefficients. The graph path with the initial square-root weight
extends continuously to the initial face. -/
theorem exists_torusC1_sqrtWeighted_heatSlabMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) :
    ∃ v : C(Icc a b, torusC1Submodule E), torusC1SlabValue v = sqrtWeightedPath u := by
  let M := ‖c‖ + ∑ j, ‖B j‖
  obtain ⟨d, hd, hShort⟩ := exists_torusC1_positive_heatSlabMild_short (E := E) M
  rcases le_or_gt (b - a) d with h | h
  · obtain ⟨_, _, hV⟩ := hShort hab B c le_rfl h
    obtain ⟨v, hv, _⟩ := hV f u hu
    exact ⟨v, hv⟩
  let m := a + d
  have ham : a < m := lt_add_of_pos_right a hd
  have hmb : m ≤ b := by dsimp [m]; linarith only [h]
  let left : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hmb
  let right : Icc m b ⊆ Icc a b := Icc_subset_Icc ham.le le_rfl
  let u₁ := restrictHeatSlabPath left u
  let u₂ := restrictHeatSlabPath right u
  let B₁ (j : Fin 2) := restrictHeatSlabPath left (B j)
  let B₂ (j : Fin 2) := restrictHeatSlabPath right (B j)
  let c₁ := restrictHeatSlabPath left c
  let c₂ := restrictHeatSlabPath right c
  have hCoeff : ‖c₁‖ + ∑ j, ‖B₁ j‖ ≤ M :=
    add_le_add (norm_restrictHeatSlabPath_le left c)
      (Finset.sum_le_sum fun j _ => norm_restrictHeatSlabPath_le left (B j))
  have hSmall : m - a ≤ d := by dsimp only [m]; linarith
  have hInit := torusC1SlabMild_initial hab B c f u hu
  have hu₁ (t : Icc a m) :
      u₁ t = weightedHeatSlabRhs ham.le (fun j => torusC1SlabCoefficientValue (B₁ j))
        (torusC1SlabCoefficientValue c₁) 0 f u₁ t := by
    simpa only [← hInit] using restrict_torusC1SlabMild hab ham.le left B c f u hu t
  obtain ⟨_, _, hv₁⟩ := hShort ham.le B₁ c₁ hCoeff hSmall
  obtain ⟨w₁, hw₁, _⟩ := hv₁ f u₁ hu₁
  obtain ⟨v₁, hv₁⟩ := exists_torusC1_path_of_sqrtWeightedValue u₁ w₁ hw₁
  let g := v₁ ⟨m, ham, le_rfl⟩
  have hg : g.1.1 = u ⟨m, ham.le, hmb⟩ := by
    simpa only [torusC1ValueCLM_apply, u₁, restrictHeatSlabPath_apply]
      using (hv₁ ⟨m, ham, le_rfl⟩).1
  have hu₂ (t : Icc m b) :
      u₂ t = weightedHeatSlabRhs hmb (fun j => torusC1SlabCoefficientValue (B₂ j))
        (torusC1SlabCoefficientValue c₂) 0 g.1.1 u₂ t := by
    rw [hg]
    exact restrict_torusC1SlabMild hab hmb right B c f u hu t
  obtain ⟨_, _, v₂, hv₂, _, _⟩ := exists_torusC1_of_heatSlabMild hmb B₂ c₂ g u₂ hu₂
  let l (t : Icc a b) := IccExtend ham.le w₁ (t : ℝ)
  let r (t : Icc a b) := Real.sqrt ((t : ℝ) - a) • IccExtend hmb v₂ (t : ℝ)
  have hl : Continuous l := w₁.continuous.Icc_extend'.comp continuous_subtype_val
  have ht : Continuous (fun t : Icc a b => (t : ℝ) - a) :=
    continuous_subtype_val.sub continuous_const
  have hr : Continuous r := ht.sqrt.smul (v₂.continuous.Icc_extend'.comp continuous_subtype_val)
  have hLeft (t : Icc a b) (ht : (t : ℝ) ≤ m) :
      torusC1ValueCLM (l t) = Real.sqrt ((t : ℝ) - a) • u t := by
    have ht' : (t : ℝ) ∈ Icc a m := ⟨t.property.1, ht⟩
    change torusC1ValueCLM (IccExtend ham.le w₁ (t : ℝ)) = _
    rw [IccExtend_of_mem ham.le _ ht', torusC1ValueCLM_apply, ← torusC1SlabValue_apply,
      hw₁, sqrtWeightedPath_apply]
    rfl
  have hRight (t : Icc a b) (ht : m ≤ (t : ℝ)) :
      torusC1ValueCLM (r t) = Real.sqrt ((t : ℝ) - a) • u t := by
    have ht' : (t : ℝ) ∈ Icc m b := ⟨ht, t.property.2⟩
    change torusC1ValueCLM (Real.sqrt ((t : ℝ) - a) • IccExtend hmb v₂ (t : ℝ)) = _
    rw [map_smul, IccExtend_of_mem hmb _ ht', torusC1ValueCLM_apply,
      ← torusC1SlabValue_apply, hv₂]
    rfl
  let v : C(Icc a b, torusC1Submodule E) :=
    ⟨fun t => if (t : ℝ) ≤ m then l t else r t,
      hl.if_le hr continuous_subtype_val continuous_const (fun t ht =>
        torusC1ValueCLM_injective ((hLeft t ht.le).trans (hRight t ht.ge).symm))⟩
  refine ⟨v, ?_⟩
  apply ContinuousMap.ext
  intro t
  rw [sqrtWeightedPath_apply, torusC1SlabValue_apply, ← torusC1ValueCLM_apply]
  change torusC1ValueCLM (if (t : ℝ) ≤ m then l t else r t) = _
  by_cases ht : (t : ℝ) ≤ m
  · rw [ite_eq_left ht, hLeft t ht]
  · rw [ite_eq_right ht, hRight t (le_of_not_ge ht)]

/-- On any such slab the mild evolution is continuous in the spatial \(C^1\) norm
at all positive times, including at the right endpoint. -/
theorem exists_torusC1_positive_heatSlabMild {a b : ℝ} (hab : a ≤ b)
    (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : ∀ t, u t = weightedHeatSlabRhs hab
      (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) :
    ∃ v : C(Ioc a b, torusC1Submodule E), ∀ t : Ioc a b,
      torusC1ValueCLM (v t) = u ⟨t, t.property.1.le, t.property.2⟩ := by
  obtain ⟨w, hw⟩ := exists_torusC1_sqrtWeighted_heatSlabMild hab B c f u hu
  obtain ⟨v, hv⟩ := exists_torusC1_path_of_sqrtWeightedValue u w hw
  exact ⟨v, fun t => (hv t).1⟩

end Graph

end YangMillsGlobal

end
