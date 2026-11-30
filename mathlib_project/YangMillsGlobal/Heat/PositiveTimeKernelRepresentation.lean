/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.PositiveTimeL1Smoothing
public import YangMillsGlobal.Heat.PositiveTimeDuality
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Filter.AtTopBot.Prod

/-! # Fixed-gap spatial kernel representation -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace YangMillsGlobal

private theorem circleHeatKernel_neg {r : ℝ} (hr : 0 < r)
    (x : AddCircle (2 * Real.pi)) : circleHeatKernel r (-x) = circleHeatKernel r x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change circleHeatKernel r (-(z : AddCircle (2 * Real.pi))) =
    circleHeatKernel r (z : AddCircle (2 * Real.pi))
  rw [← AddCircle.coe_neg, circleHeatKernel_coe r (-z) hr, circleHeatKernel_coe r z hr]
  congr 1
  calc
    _ = ∑' n : ℤ, Real.exp (-((z + ((-n : ℤ) : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)) := by
      congr 1
      funext n
      push_cast
      ring_nf
    _ = _ := (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ => Real.exp (-((z + (n : ℝ) * (2 * Real.pi)) ^ 2) / (4 * r)))

/-- The flat torus kernel is even at every positive delay. -/
theorem torusHeatKernel_neg {r : ℝ} (hr : 0 < r) (x : Torus2) :
    torusHeatKernel r (-x) = torusHeatKernel r x := by
  simp only [torusHeatKernel, Pi.neg_apply, circleHeatKernel_neg hr]

/-- Distance to the origin of the additive torus. -/
noncomputable def torusOriginDistance : C(Torus2, ℝ) :=
  ⟨fun x => dist x 0, continuous_id.dist continuous_const⟩

private theorem torusOriginDistance_apply (x : Torus2) :
    torusOriginDistance x = dist x 0 := rfl

private theorem dist_neg_zero (x : Torus2) : dist (-x) 0 = dist x 0 := by
  simpa only [neg_zero] using dist_neg_neg x 0

/-- First distance moment of the mass-one heat kernel, defined through zero delay. -/
@[expose] noncomputable def flatHeatDistanceMoment (r : ℝ≥0) : ℝ :=
  flatHeatEvolution r torusOriginDistance 0

theorem flatHeatDistanceMoment_eq_integral {r : ℝ≥0} (hr : (0 : ℝ) < r) :
    flatHeatDistanceMoment r = ∫ z : Torus2, torusHeatKernel r z * dist z 0 := by
  unfold flatHeatDistanceMoment
  rw [flatHeatEvolution_apply_pos hr]
  simp only [zero_sub, torusOriginDistance_apply, dist_neg_zero, smul_eq_mul]

theorem flatHeatDistanceMoment_nonneg (r : ℝ≥0) : 0 ≤ flatHeatDistanceMoment r := by
  by_cases hr : (0 : ℝ) < r
  · rw [flatHeatDistanceMoment_eq_integral hr]
    exact integral_nonneg fun z => mul_nonneg (torusHeatKernel_pos hr z).le dist_nonneg
  · have hr₀ : r = 0 := NNReal.eq (le_antisymm (le_of_not_gt hr) r.property)
    simp only [hr₀, flatHeatDistanceMoment, flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
      torusOriginDistance_apply, dist_self, le_refl]

theorem tendsto_flatHeatDistanceMoment_zero :
    Tendsto flatHeatDistanceMoment (𝓝 (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
  have h := ((ContinuousMap.evalCLM (R := ℝ) (M := ℝ) (0 : Torus2)).continuous.continuousAt).comp
    (continuousAt_flatHeatEvolution_zero torusOriginDistance)
  change Tendsto (fun r => flatHeatEvolution r torusOriginDistance 0) (𝓝 0) (𝓝 0)
  simpa only [ContinuousAt, Function.comp_def, ContinuousMap.evalCLM_apply,
    flatHeatEvolution_zero, ContinuousLinearMap.id_apply,
    torusOriginDistance_apply, dist_self] using h

section Moment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform approximation of a Lipschitz datum by the flat evolution, in terms
of the first distance moment of its kernel. -/
theorem norm_flatHeatEvolution_sub_le_distanceMoment {r L : ℝ≥0} (hr : (0 : ℝ) < r)
    (f : C(Torus2, E)) (hf : LipschitzWith L f) (y : Torus2) :
    ‖flatHeatEvolution r f y - f y‖ ≤ (L : ℝ) * flatHeatDistanceMoment r := by
  let k := torusHeatKernel (r : ℝ)
  have hk : Continuous k := continuous_torusHeatKernel hr
  have hg : Continuous (fun z : Torus2 => k z • f (y - z)) :=
    hk.smul (f.continuous.comp (continuous_const.sub continuous_id))
  have h₁ := hg.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun z : Torus2 => k z • f y) volume :=
    (hk.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hConstant : (∫ z : Torus2, k z • f y) = f y := by
    rw [integral_smul_const, integral_torusHeatKernel hr, one_smul]
  have hMain : flatHeatEvolution r f y - f y =
      ∫ z : Torus2, k z • (f (y - z) - f y) := by
    calc
      _ = (∫ z : Torus2, k z • f (y - z)) - f y := by rw [flatHeatEvolution_apply_pos hr]
      _ = (∫ z : Torus2, k z • f (y - z)) - (∫ z : Torus2, k z • f y) := by rw [hConstant]
      _ = _ := by simp only [smul_sub, integral_sub h₁ h₂]
  rw [hMain, flatHeatDistanceMoment_eq_integral hr, ← integral_const_mul]
  have hB : Integrable (fun z : Torus2 => (L : ℝ) * (k z * dist z 0)) volume :=
    ((hk.mul (continuous_id.dist continuous_const)).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply norm_integral_le_of_norm_le hB
  filter_upwards with z
  have hK : 0 ≤ k z := (torusHeatKernel_pos hr z).le
  have hDist : dist (y - z) y = dist z 0 := by
    calc
      _ = dist (y + (-z)) (y + 0) := by rw [sub_eq_add_neg, add_zero]
      _ = dist (-z) 0 := dist_add_left _ _ _
      _ = _ := dist_neg_zero z
  rw [norm_smul, Real.norm_of_nonneg hK]
  calc
    _ ≤ k z * ((L : ℝ) * dist z 0) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← dist_eq_norm, ← hDist]
      exact hf.dist_le_mul _ _
    _ = _ := by ring

end Moment

/-- The supremum bound on the periodic derivative gives the same Lipschitz
bound for the quotient torus metric. -/
theorem lipschitzWith_torusC1Value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : torusC1Submodule E) : LipschitzWith ‖f‖₊ (torusC1ValueCLM f) := by
  have hLift : LipschitzWith ‖f‖₊ (f.1.1 ∘ torusProj) :=
    lipschitzWith_of_nnnorm_fderiv_le (fun x => (f.2 x).differentiableAt) (fun x => by
      rw [(f.2 x).fderiv]
      exact (f.1.2.norm_coe_le_norm (torusProj x)).trans (norm_snd_le f.1))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [torusC1ValueCLM_apply, coe_nnnorm, dist_eq_norm x y]
  obtain ⟨v, hv⟩ := torusProj_surjective y
  have hApprox (ε : ℝ) (hε : 0 < ε) : dist (f.1.1 x) (f.1.1 y) ≤ ‖f‖ * (‖x - y‖ + ε) := by
    have hRep (j : Fin 2) : ∃ u : ℝ, (u : AddCircle (2 * Real.pi)) = (x - y) j ∧
        ‖u‖ < ‖(x - y) j‖ + ε :=
      QuotientAddGroup.exists_norm_mk_lt ((x - y) j) hε
    choose u hu hSmall using hRep
    have hNorm : ‖u‖ ≤ ‖x - y‖ + ε := by
      apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hε.le)).mpr
      intro j
      exact ((hSmall j).trans_le (add_le_add_left (norm_le_pi_norm (x - y) j) ε)).le
    have huv : torusProj (u + v) = x := by
      ext j
      have h := hu j
      have h' : ((v j : ℝ) : AddCircle (2 * Real.pi)) = y j := congrFun hv j
      change (((u j + v j : ℝ) : AddCircle (2 * Real.pi))) = x j
      rw [AddCircle.coe_add, h, h', Pi.sub_apply, sub_add_cancel]
    have hD := hLift.dist_le_mul (u + v) v
    change dist (f.1.1 (torusProj (u + v))) (f.1.1 (torusProj v)) ≤ ‖f‖ * dist (u + v) v at hD
    rw [huv, hv, dist_eq_norm (u + v) v, add_sub_cancel_right] at hD
    exact hD.trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  have hCont : Continuous (fun ε : ℝ => ‖f‖ * (‖x - y‖ + ε)) :=
    continuous_const.mul (continuous_const.add continuous_id)
  have hWithin : ContinuousWithinAt (fun ε : ℝ => ‖f‖ * (‖x - y‖ + ε)) (Ioi 0) 0 :=
    hCont.continuousAt.continuousWithinAt
  have hLim : Tendsto (fun ε : ℝ => ‖f‖ * (‖x - y‖ + ε)) (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (‖f‖ * ‖x - y‖)) := by
    simpa only [ContinuousWithinAt, add_zero] using hWithin
  apply ge_of_tendsto hLim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact hApprox ε hε

/-- The terminal evaluation of a short-slab mild solution has a Lipschitz
bound proportional to the supremum norm of its datum. -/
theorem exists_lipschitz_heatSlabMild_terminal_short
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (M : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a b : ℝ} (hab : a < b)
        (B : Fin 2 → C(Icc a b, torusC1Submodule (E →L[ℝ] E)))
        (c : C(Icc a b, torusC1Submodule (E →L[ℝ] E))),
      ‖c‖ + ∑ j, ‖B j‖ ≤ M → b - a ≤ d →
      ∃ L : ℝ≥0, ∀ (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E))),
        (∀ t, u t = weightedHeatSlabRhs hab.le
          (fun j => torusC1SlabCoefficientValue (B j)) (torusC1SlabCoefficientValue c) 0 f u t) →
        LipschitzWith (L * ‖f‖₊) (u ⟨b, hab.le, le_rfl⟩) := by
  obtain ⟨d, hd, hGain⟩ := exists_torusC1_positive_heatSlabMild_short (E := E) M
  refine ⟨d, hd, fun {a b} hab B c hNorm hLen => ?_⟩
  obtain ⟨A, hA, hSmooth⟩ := hGain hab.le B c hNorm hLen
  let L : ℝ≥0 := ⟨A / Real.sqrt (b - a), div_nonneg hA (Real.sqrt_nonneg _)⟩
  refine ⟨L, fun f u hu => ?_⟩
  obtain ⟨w, hw, hwNorm⟩ := hSmooth f u hu
  obtain ⟨v, hv⟩ := exists_torusC1_path_of_sqrtWeightedValue u w hw
  let t : Ioc a b := ⟨b, hab, le_rfl⟩
  obtain ⟨hEq, hEst⟩ := hv t
  change torusC1ValueCLM (v t) = u ⟨b, hab.le, le_rfl⟩ at hEq
  change Real.sqrt (b - a) * ‖v t‖ ≤ ‖w‖ at hEst
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos_of_pos (sub_pos.mpr hab)
  have hLipNorm : ‖v t‖₊ ≤ L * ‖f‖₊ := by
    change ‖v t‖ ≤ (A / Real.sqrt (b - a)) * ‖f‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt, mul_comm ‖v t‖]
    exact hEst.trans hwNorm
  rw [← hEq]
  exact (lipschitzWith_torusC1Value (v t)).weaken hLipNorm

section Representation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integrable_pairing (u v : C(Torus2, E)) :
    Integrable (fun x : Torus2 => inner ℝ (u x) (v x)) volume :=
  (u.continuous.inner v.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem torusInnerPairing_sub_left (u v w : C(Torus2, E)) :
    torusInnerPairing (u - v) w = torusInnerPairing u w - torusInnerPairing v w := by
  simp only [torusInnerPairing, ContinuousMap.sub_apply, inner_sub_left]
  exact integral_sub (integrable_pairing u w) (integrable_pairing v w)

private noncomputable def regularizedDirection (w : C(Torus2, E)) {ε : ℝ} (hε : 0 < ε) :
    C(Torus2, E) :=
  ⟨fun x => (max ‖w x‖ ε)⁻¹ • w x,
    ((w.continuous.norm.max continuous_const).inv₀
      (fun _ => (hε.trans_le (le_max_right ..)).ne')).smul w.continuous⟩

/-- Uniform testing against the unit ball of continuous fields controls the
integral of the pointwise norm. -/
theorem torusFieldL1Norm_le_of_pairing_bound (w : C(Torus2, E)) {K : ℝ}
    (h : ∀ g : C(Torus2, E), ‖g‖ ≤ 1 → torusInnerPairing w g ≤ K) :
    torusFieldL1Norm w ≤ K := by
  let M := volume.real (univ : Set Torus2)
  have hInt := w.continuous.norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hApprox (ε : ℝ) (hε : 0 < ε) : torusFieldL1Norm w ≤ K + M * ε := by
    let g := regularizedDirection w hε
    have hg : ‖g‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x => ?_
      let m := max ‖w x‖ ε
      have hm : 0 < m := hε.trans_le (le_max_right ..)
      change ‖m⁻¹ • w x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
      exact (mul_le_mul_of_nonneg_left (le_max_left ‖w x‖ ε) (inv_nonneg.mpr hm.le)).trans_eq
        (inv_mul_cancel₀ hm.ne')
    have hlo (x : Torus2) : ‖w x‖ - ε ≤ inner ℝ (w x) (g x) := by
      change ‖w x‖ - ε ≤ inner ℝ (w x) ((max ‖w x‖ ε)⁻¹ • w x)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases le_or_gt ε ‖w x‖ with hx | hx
      · rw [max_eq_left hx, pow_two, ← mul_assoc, inv_mul_cancel₀ (hε.trans_le hx).ne', one_mul]
        exact sub_le_self _ hε.le
      · rw [max_eq_right hx.le]
        exact (sub_nonpos.mpr hx.le).trans (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))
    have hIntegral : (∫ x : Torus2, ‖w x‖ - ε) ≤ torusInnerPairing w g :=
      integral_mono (hInt.sub (integrable_const ε)) (integrable_pairing w g) hlo
    have hLower : torusFieldL1Norm w - M * ε ≤ torusInnerPairing w g := by
      simpa only [torusFieldL1Norm, torusInnerPairing, integral_sub hInt (integrable_const ε),
        integral_const, smul_eq_mul, M] using hIntegral
    exact sub_le_iff_le_add.mp (hLower.trans (h g hg))
  have hCont : Continuous (fun ε : ℝ => K + M * ε) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hWithin : ContinuousWithinAt (fun ε : ℝ => K + M * ε) (Ioi 0) 0 :=
    hCont.continuousAt.continuousWithinAt
  have hLim : Tendsto (fun ε : ℝ => K + M * ε) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 K) := by
    simpa only [ContinuousWithinAt, mul_zero, add_zero] using hWithin
  apply ge_of_tendsto hLim
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  exact hApprox ε hε

private noncomputable def flatPointMollifier (r : ℝ≥0) (hr : (0 : ℝ) < r) (e : E) :
    C(Torus2, C(Torus2, E)) :=
  (⟨fun p : Torus2 × Torus2 => torusHeatKernel r (p.2 - p.1) • e,
    ((continuous_torusHeatKernel hr).comp (continuous_snd.sub continuous_fst)).smul
      continuous_const⟩ : C(Torus2 × Torus2, E)).curry

private theorem flatPointMollifier_apply (r : ℝ≥0) (hr : (0 : ℝ) < r) (e : E) (y x : Torus2) :
    flatPointMollifier r hr e y x = torusHeatKernel r (x - y) • e := rfl

variable [CompleteSpace E]

private theorem torusInnerPairing_flatPointMollifier {r : ℝ≥0} (hr : (0 : ℝ) < r)
    (e : E) (y : Torus2) (f : C(Torus2, E)) :
    torusInnerPairing (flatPointMollifier r hr e y) f = inner ℝ e (flatHeatEvolution r f y) := by
  simp only [torusInnerPairing, flatPointMollifier_apply, real_inner_smul_left,
    flatHeatEvolution_apply_pos_kernel_sub hr, ← innerSL_apply_apply ℝ e]
  have hI : Integrable (fun z : Torus2 => torusHeatKernel r (y - z) • f z) volume :=
    (((continuous_torusHeatKernel hr).comp (continuous_const.sub continuous_id)).smul
      f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (innerSL ℝ e).integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_smul, smul_eq_mul, ← neg_sub z y, torusHeatKernel_neg hr]

private theorem torusFieldL1Norm_mollifier_sub_le
    (A Astar : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hAdj : ∀ f g, torusInnerPairing (A f) g = torusInnerPairing f (Astar g))
    (L : ℝ≥0) (hLip : ∀ g, LipschitzWith (L * ‖g‖₊) (Astar g))
    (e : E) (y : Torus2) {r s : ℝ≥0} (hr : (0 : ℝ) < r) (hs : (0 : ℝ) < s) :
    torusFieldL1Norm (A (flatPointMollifier r hr e y - flatPointMollifier s hs e y)) ≤
      ‖e‖ * ((L : ℝ) * (flatHeatDistanceMoment r + flatHeatDistanceMoment s)) := by
  apply torusFieldL1Norm_le_of_pairing_bound
  intro g hg
  rw [hAdj, torusInnerPairing_sub_left, torusInnerPairing_flatPointMollifier hr,
    torusInnerPairing_flatPointMollifier hs, ← inner_sub_right]
  let v := Astar g
  have hD : ‖flatHeatEvolution r v y - flatHeatEvolution s v y‖ ≤
      (L : ℝ) * (flatHeatDistanceMoment r + flatHeatDistanceMoment s) := by
    calc
      _ = ‖(flatHeatEvolution r v y - v y) - (flatHeatEvolution s v y - v y)‖ := by
        rw [sub_sub_sub_cancel_right]
      _ ≤ _ := (norm_sub_le _ _).trans (by
        rw [mul_add]
        apply add_le_add
        · refine (norm_flatHeatEvolution_sub_le_distanceMoment hr v (hLip g) y).trans ?_
          rw [NNReal.coe_mul, coe_nnnorm, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (flatHeatDistanceMoment_nonneg _) hg) L.coe_nonneg
        · refine (norm_flatHeatEvolution_sub_le_distanceMoment hs v (hLip g) y).trans ?_
          rw [NNReal.coe_mul, coe_nnnorm, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (flatHeatDistanceMoment_nonneg _) hg) L.coe_nonneg)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _)))

private noncomputable def mollifiedColumn (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (e : E) (r : ℝ≥0) (hr : (0 : ℝ) < r) : C(Torus2 × Torus2, E) :=
  (⟨fun y => S (flatPointMollifier r hr e y),
    S.continuous.comp (flatPointMollifier r hr e).continuous⟩ : C(Torus2, C(Torus2, E))).uncurry

omit [CompleteSpace E] in
private theorem mollifiedColumn_apply (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (e : E) (r : ℝ≥0) (hr : (0 : ℝ) < r) (y x : Torus2) :
    mollifiedColumn S e r hr (y, x) = S (flatPointMollifier r hr e y) x := rfl

private noncomputable def scalarDirection (g : C(Torus2, ℝ)) (e : E) : C(Torus2, E) :=
  ⟨fun y => g y • e, g.continuous.smul continuous_const⟩

private theorem integral_mollifiedColumn (S : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (e : E) (r : ℝ≥0) (hr : (0 : ℝ) < r) (g : C(Torus2, ℝ)) (x : Torus2) :
    (∫ y, g y • mollifiedColumn S e r hr (y, x)) =
      S (flatHeatEvolution r (scalarDirection g e)) x := by
  let F (y : Torus2) : C(Torus2, E) := g y • flatPointMollifier r hr e y
  have hF : Integrable F volume :=
    (g.continuous.smul (flatPointMollifier r hr e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hHeat : (∫ y, F y) = flatHeatEvolution r (scalarDirection g e) := by
    ext z
    change ContinuousMap.evalCLM ℝ z (∫ y, F y) = _
    rw [← (ContinuousMap.evalCLM ℝ z).integral_comp_comm hF,
      flatHeatEvolution_apply_pos_kernel_sub hr]
    apply integral_congr_ae
    filter_upwards with y
    simp only [F, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, flatPointMollifier_apply,
      scalarDirection, ContinuousMap.coe_mk, smul_smul]
    rw [mul_comm]
  let T := (ContinuousMap.evalCLM ℝ x).comp S
  calc
    _ = ∫ y, T (F y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [T, F, mollifiedColumn_apply, ContinuousLinearMap.comp_apply, map_smul,
        ContinuousMap.evalCLM_apply]
    _ = T (∫ y, F y) := T.integral_comp_comm hF
    _ = _ := by rw [hHeat]; rfl

omit [CompleteSpace E] in
private theorem continuous_integral_column (g : C(Torus2, ℝ)) (x : Torus2) :
    Continuous (fun k : C(Torus2 × Torus2, E) => ∫ y, g y • k (y, x)) := by
  let M : ℝ≥0 := ⟨volume.real (univ : Set Torus2), ENNReal.toReal_nonneg⟩
  apply (LipschitzWith.of_dist_le_mul (K := M * ‖g‖₊) (f := fun k : C(Torus2 × Torus2, E) =>
    ∫ y, g y • k (y, x)) ?_).continuous
  intro k l
  have hI (p : C(Torus2 × Torus2, E)) : Integrable (fun y => g y • p (y, x)) volume := by
    have h : Continuous (fun y => g y • p (y, x)) :=
      g.continuous.smul (p.continuous.comp (continuous_id.prodMk continuous_const))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hI k) (hI l), dist_eq_norm, NNReal.coe_mul, coe_nnnorm]
  have hb (y : Torus2) : ‖g y • k (y, x) - g y • l (y, x)‖ ≤ ‖g‖ * ‖k - l‖ := by
    rw [← smul_sub, norm_smul]
    exact mul_le_mul (g.norm_coe_le_norm y) ((k - l).norm_coe_le_norm (y, x))
      (norm_nonneg _) (norm_nonneg _)
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hb)).trans_eq
    (show ‖g‖ * ‖k - l‖ * (M : ℝ) = (M : ℝ) * ‖g‖ * ‖k - l‖ by ring)

private theorem exists_continuous_column
    (A B Astar : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hAdj : ∀ f g, torusInnerPairing (A f) g = torusInnerPairing f (Astar g))
    {C : ℝ} (hC : 0 ≤ C) (hOut : ∀ f, ‖B f‖ ≤ C * torusFieldL1Norm f)
    (L : ℝ≥0) (hLip : ∀ g, LipschitzWith (L * ‖g‖₊) (Astar g)) (e : E) :
    ∃ k : C(Torus2 × Torus2, E), ∀ (g : C(Torus2, ℝ)) (x : Torus2),
      (∫ y, g y • k (y, x)) = B (A (scalarDirection g e)) x := by
  let S := B.comp A
  let r (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : (0 : ℝ) < r n := by
    rw [NNReal.coe_pos]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
  let k (n : ℕ) := mollifiedColumn S e (r n) (hr n)
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmLim := tendsto_flatHeatDistanceMoment_zero.comp hrLim
  have hBound (i j : ℕ) : dist (k i) (k j) ≤
      C * (‖e‖ * ((L : ℝ) * (flatHeatDistanceMoment (r i) + flatHeatDistanceMoment (r j)))) := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _
      (mul_nonneg hC (mul_nonneg (norm_nonneg _) (mul_nonneg L.coe_nonneg
        (add_nonneg (flatHeatDistanceMoment_nonneg _) (flatHeatDistanceMoment_nonneg _)))))).mpr ?_
    rintro ⟨y, x⟩
    simp only [k, S, ContinuousMap.sub_apply, mollifiedColumn_apply, ContinuousLinearMap.comp_apply]
    let w := flatPointMollifier (r i) (hr i) e y - flatPointMollifier (r j) (hr j) e y
    have heq : B (A w) x =
        B (A (flatPointMollifier (r i) (hr i) e y)) x -
          B (A (flatPointMollifier (r j) (hr j) e y)) x := by
      simp only [w, map_sub, ContinuousMap.sub_apply]
    rw [← heq]
    exact ((B (A w)).norm_coe_le_norm x).trans ((hOut (A w)).trans
      (mul_le_mul_of_nonneg_left
        (torusFieldL1Norm_mollifier_sub_le A Astar hAdj L hLip e y (hr i) (hr j)) hC))
  have hCauchy : CauchySeq k := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have h₁ : Tendsto (fun p : ℕ × ℕ => flatHeatDistanceMoment (r p.1)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact hmLim.comp tendsto_fst
    have h₂ : Tendsto (fun p : ℕ × ℕ => flatHeatDistanceMoment (r p.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      exact hmLim.comp tendsto_snd
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => hBound p.1 p.2) ?_
    simpa only [add_zero, mul_zero] using
      ((((h₁.add h₂).const_mul (L : ℝ)).const_mul ‖e‖).const_mul C)
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨K, fun g x => ?_⟩
  have hLeft := (continuous_integral_column g x).continuousAt.tendsto.comp hK
  have hHeat := (continuousAt_flatHeatEvolution_zero (scalarDirection g e)).tendsto.comp hrLim
  have hRight := ((ContinuousMap.evalCLM ℝ x).comp S).continuous.continuousAt.tendsto.comp hHeat
  have hRight' : Tendsto (fun n => ∫ y, g y • k n (y, x)) atTop
      (𝓝 (B (A (scalarDirection g e)) x)) := by
    simpa only [Function.comp_def, k, integral_mollifiedColumn, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, S]
      using hRight
  exact tendsto_nhds_unique hLeft hRight'

end Representation

section FiniteDimensionalRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed-gap spatial kernel assembly for a split linear evolution. The incoming
adjoint maps supremum-bounded data to uniformly Lipschitz fields. The outgoing
operator maps integral norm bounds to supremum norm bounds. -/
theorem exists_continuous_kernel_of_split_duality
    (A B Astar : C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hAdj : ∀ f g, torusInnerPairing (A f) g = torusInnerPairing f (Astar g))
    {C : ℝ} (hC : 0 ≤ C) (hOut : ∀ f, ‖B f‖ ≤ C * torusFieldL1Norm f)
    (L : ℝ≥0) (hLip : ∀ g, LipschitzWith (L * ‖g‖₊) (Astar g)) :
    ∃ K : C(Torus2 × Torus2, E →L[ℝ] E), ∀ (f : C(Torus2, E)) (x : Torus2),
      B (A f) x = ∫ y, K (y, x) (f y) := by
  classical
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let c (i : I) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  choose k hk using fun i : I => exists_continuous_column A B Astar hAdj hC hOut L hLip (b i)
  let K (i : I) : C(Torus2 × Torus2, E →L[ℝ] E) :=
    ⟨fun p => (c i).smulRight (k i p),
      (ContinuousLinearMap.smulRightL ℝ E E (c i)).continuous.comp (k i).continuous⟩
  refine ⟨∑ i, K i, fun f x => ?_⟩
  let g (i : I) : C(Torus2, ℝ) := ⟨fun y => c i (f y), (c i).continuous.comp f.continuous⟩
  have hI (i : I) : Integrable (fun y => g i y • k i (y, x)) volume := by
    have h : Continuous (fun y => g i y • k i (y, x)) :=
      (g i).continuous.smul ((k i).continuous.comp (continuous_id.prodMk continuous_const))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAction (y : Torus2) : (∑ i, K i) (y, x) (f y) =
      ∑ i, g i y • k i (y, x) := by
    simp only [ContinuousMap.sum_apply, sum_apply]
    rfl
  simp only [hAction, integral_finsetSum Finset.univ (fun i _ => hI i), hk]
  let S := B.comp A
  have hSum : (∑ i, scalarDirection (g i) (b i)) = f := by
    ext y
    simp only [ContinuousMap.sum_apply, scalarDirection, g, ContinuousMap.coe_mk, c,
      LinearMap.coe_toContinuousLinearMap']
    exact b.sum_repr (f y)
  change S f x = ∑ i, S (scalarDirection (g i) (b i)) x
  rw [← ContinuousMap.sum_apply, ← map_sum S, hSum]

end FiniteDimensionalRepresentation

end YangMillsGlobal

end
