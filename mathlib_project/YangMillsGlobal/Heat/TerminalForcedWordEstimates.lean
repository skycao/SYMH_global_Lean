/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Heat.TerminalForcedEnergy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Compact
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.KernelRowBounds
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.TerminalCurvatureDifference
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantLateHessian
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

/-! # Terminal forced word estimates

Low-order terminal bounds with a forcing derivative placed in the flux.
See `Yang-Mills_Global.tex` L6070–6142.
-/

public section

namespace YangMillsGlobal.Proofs

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open scoped Interval

/-- Internal. Continuity of a row integral on a compact slab. -/
theorem forcedWord_integral_continuousOn_internal {a c : ℝ} {f : ℝ → Torus2 → ℝ}
    (h : Continuous (fun p : Icc a c × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc a c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc a c => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc a c) y => f r y)
    h isCompact_univ

private theorem forcedWord_ofReal_sqrt {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.sqrt r) = ENNReal.ofReal r ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hr (by norm_num)]

private theorem sqrt_slice_and_dissipation_of_cutoff_balance
    {a c A B : ℝ} (hac : a ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {e d : ℝ → ℝ} (he : ContinuousOn e (Icc a c))
    (hen : ∀ r ∈ Icc a c, 0 ≤ e r) (hdn : ∀ r ∈ Icc a c, 0 ≤ d r)
    (hbalance : ∀ m ∈ Icc a c, IsMaxOn e (Icc a c) m →
      ∀ t ∈ Icc a c, (e t + d t) / 2 ≤ A ^ 2 / 2 + B * Real.sqrt (e m)) :
    ∀ t ∈ Icc a c, Real.sqrt (e t) ≤ A + 2 * B ∧ Real.sqrt (d t) ≤ A + 2 * B := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hac⟩ he
  let M := Real.sqrt (e m)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hmSq : M ^ 2 = e m := Real.sq_sqrt (hen m hm)
  have hbound : M ≤ A + 2 * B := by
    by_contra! hlt
    have hprod := mul_pos (sub_pos.mpr hlt) (show 0 < M + A by linarith)
    have hbal := hbalance m hm hmax m hm
    rw [← hmSq, Real.sqrt_sq hM] at hbal
    change (M ^ 2 + d m) / 2 ≤ A ^ 2 / 2 + B * M at hbal
    nlinarith only [hbal, hprod, hdn m hm, mul_nonneg hA hB]
  intro t ht
  refine ⟨(Real.sqrt_le_sqrt (hmax ht)).trans hbound, Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩⟩
  have hbal := hbalance m hm hmax t ht
  change (e t + d t) / 2 ≤ A ^ 2 / 2 + B * M at hbal
  nlinarith only [hbal, hen t ht, mul_le_mul_of_nonneg_left hbound hB, mul_nonneg hA hB]

private theorem sqrt_slice_and_dissipation_of_pointwise_work
    {a c A B : ℝ} (hac : a < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {e d W p q : ℝ → ℝ} (he : ContinuousOn e (Icc a c))
    (hd : ContinuousOn d (Icc a c)) (hW : ContinuousOn W (Icc a c))
    (hp : ContinuousOn p (Icc a c)) (hq : ContinuousOn q (Icc a c))
    (hen : ∀ r ∈ Icc a c, 0 ≤ e r) (hEa : e a = 0)
    (hdn : ∀ r ∈ Icc a c, 0 ≤ d r) (hpn : ∀ r ∈ Icc a c, 0 ≤ p r)
    (hqn : ∀ r ∈ Icc a c, 0 ≤ q r)
    (hP : (∫ r in a..c, p r) ≤ B) (hQ : (∫ r in a..c, q r) ≤ A ^ 2 / 2)
    (hwork : ∀ r ∈ Ioo a c, W r ≤ q r + p r * Real.sqrt (e r) + d r / 2)
    (henergy : ∀ t ∈ Ioc a c,
      e t / 2 + (∫ r in a..t, d r) = ∫ r in a..t, W r) :
    ∀ t ∈ Icc a c,
      Real.sqrt (e t) ≤ A + 2 * B ∧ Real.sqrt (∫ r in a..t, d r) ≤ A + 2 * B := by
  have hdn' (t : ℝ) (ht : t ∈ Icc a c) : 0 ≤ ∫ r in a..t, d r :=
    intervalIntegral.integral_nonneg ht.1 fun r hr => hdn r ⟨hr.1, hr.2.trans ht.2⟩
  refine sqrt_slice_and_dissipation_of_cutoff_balance hac.le hA hB he hen hdn' ?_
  intro m hm hmax t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simpa only [hEa, intervalIntegral.integral_same, add_zero, zero_div] using
      add_nonneg (div_nonneg (sq_nonneg A) zero_le_two)
        (mul_nonneg hB (Real.sqrt_nonneg (e m)))
  let M := Real.sqrt (e m)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hI (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a c)) :
      IntervalIntegrable F volume a t :=
    (hF.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc hat.le
  have hmono (F : ℝ → ℝ) (hF : ContinuousOn F (Icc a c))
      (hFn : ∀ r ∈ Icc a c, 0 ≤ F r) : (∫ r in a..t, F r) ≤ ∫ r in a..c, F r := by
    refine intervalIntegral.integral_mono_interval le_rfl hat.le ht.2 ?_
      (hF.intervalIntegrable_of_Icc hac.le)
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hFn r (Ioc_subset_Icc_self hr))
  have hpm : ContinuousOn (fun r => p r * M) (Icc a c) :=
    hp.mul continuousOn_const
  have hqm : ContinuousOn (fun r => q r + p r * M) (Icc a c) := hq.add hpm
  have hdm : ContinuousOn (fun r => d r / 2) (Icc a c) := hd.div_const 2
  have hWle : (∫ r in a..t, W r) ≤ ∫ r in a..t, q r + p r * M + d r / 2 := by
    refine intervalIntegral.integral_mono_ae_restrict hat.le (hI W hW) (hI _ (hqm.add hdm)) ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr =>
      (hwork r ⟨hr.1, hr.2.trans_le ht.2⟩).trans ?_)
    have hr' : r ∈ Icc a c := ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax hr')) (hpn r hr')
    change q r + p r * Real.sqrt (e r) + d r / 2 ≤ q r + p r * M + d r / 2
    exact add_le_add (add_le_add le_rfl h) le_rfl
  rw [intervalIntegral.integral_add (hI _ hqm) (hI _ hdm),
      intervalIntegral.integral_add (hI q hq) (hI _ hpm), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div] at hWle
  have Hq := (hmono q hq hqn).trans hQ
  have Hp := mul_le_mul_of_nonneg_right ((hmono p hp hpn).trans hP) hM
  change _ ≤ A ^ 2 / 2 + B * M
  linarith [henergy t ⟨hat, ht.2⟩]

private theorem forcedWord_sqrt_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : 0 ≤ᵐ[μ] f) (hgn : 0 ≤ᵐ[μ] g) :
    (∫ y, f y * g y ∂μ) ≤
      Real.sqrt (∫ y, f y ^ 2 ∂μ) * Real.sqrt (∫ y, g y ^ 2 ∂μ) := by
  have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      hfn hgn (hp ▸ hf) (hp ▸ hg)

private theorem forcedWord_memLp_two {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem forcedWord_integral_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Torus2 → ℝ} {v F : Torus2 → E}
    (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y) (hv : Continuous v) (hF : Continuous F) :
    (∫ y, K y * inner ℝ (F y) (v y)) ≤
      Real.sqrt (∫ y, K y * ‖F y‖ ^ 2) * Real.sqrt (∫ y, K y * ‖v y‖ ^ 2) := by
  let p (y : Torus2) := Real.sqrt (K y) * ‖F y‖
  let q (y : Torus2) := Real.sqrt (K y) * ‖v y‖
  have hp : Continuous p := (Real.continuous_sqrt.comp hK).mul hF.norm
  have hq : Continuous q := (Real.continuous_sqrt.comp hK).mul hv.norm
  have hH := forcedWord_sqrt_integral_le (forcedWord_memLp_two (μ := volume) hp)
    (forcedWord_memLp_two hq) (ae_of_all _ (fun y => by dsimp [p]; positivity))
    (ae_of_all _ (fun y => by dsimp [q]; positivity))
  have hp2 : (fun y => p y ^ 2) = fun y => K y * ‖F y‖ ^ 2 := by
    funext y
    exact (mul_pow _ _ 2).trans (by rw [Real.sq_sqrt (hKn y)])
  have hq2 : (fun y => q y ^ 2) = fun y => K y * ‖v y‖ ^ 2 := by
    funext y
    exact (mul_pow _ _ 2).trans (by rw [Real.sq_sqrt (hKn y)])
  rw [hp2, hq2] at hH
  refine (integral_mono ((hK.mul (hF.inner hv)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hp.mul hq).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun y => ?_)).trans hH
  calc
    _ ≤ K y * (‖F y‖ * ‖v y‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hKn y)
    _ = p y * q y := by
      dsimp only [p, q]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (hKn y)]

section RowEstimates

variable {𝔤 E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem forcedWord_slice_eq {a b : ℝ} {v : ℝ → Torus2 → E}
    (hv : Continuous (fun p : Icc a b × Torus2 => v p.1 p.2))
    {r : ℝ} (hr : r ∈ Icc a b) (hrb : r < b) (x : Torus2) :
    heatRowSliceSq b x v r =
      ENNReal.ofReal (∫ y, torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2) := by
  have hvr : Continuous (v r) := hv.comp
    (continuous_const (y := (⟨r, hr⟩ : Icc a b)) |>.prodMk continuous_id)
  have hK := continuous_of_continuous_comp_torusProj
    ((contDiff_torusLift_slice (f := fun s y => torusHeatKernel (b - s) (x - y))
      ((lateHeatRow_backwardWeight (a := a) (b := r) hrb x).1) (right_mem_Icc.mpr hr.1)).continuous)
  unfold heatRowSliceSq
  symm
  apply ofReal_integral_eq_lintegral_ofReal (f := fun y =>
    torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2)
    ((hK.mul (hvr.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
  exact ae_of_all _ fun y => mul_nonneg (torusHeatKernel_pos (sub_pos.mpr hrb) _).le (sq_nonneg _)

private theorem forcedWord_lintegral_le_of_cutoff {a b : ℝ} {D : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hab : a < b) (hD : ∀ c ∈ Ioo a b, (∫⁻ r in Ioo a c, D r) ≤ M) :
    (∫⁻ r in Ioo a b, D r) ≤ M := by
  obtain ⟨v, hmon, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hab
  have hu : (⋃ i, Ioo a (v i)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset fun i => Ioo_subset_Ioo_right (hmem i).2.le) ?_
    intro r hr
    obtain ⟨i, hi⟩ := (hlim.eventually (Ioi_mem_nhds hr.2)).exists
    exact mem_iUnion.mpr ⟨i, hr.1, hi⟩
  rw [← hu, setLIntegral_iUnion_of_directed D (s := fun i => Ioo a (v i))]
  · exact iSup_le fun i => hD (v i) (hmem i)
  · exact (fun i j => ⟨max i j, Ioo_subset_Ioo_right (hmon.monotone (le_max_left i j)),
      Ioo_subset_Ioo_right (hmon.monotone (le_max_right i j))⟩)

/-- Internal. Pass from cutoffs to row energy and the terminal point. -/
theorem forcedWord_word_bounds_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {v : ℝ → Torus2 → E} {a b : ℝ} (hab : a < b) (x : Torus2) (k : ℕ)
    (hv : Continuous (fun p : Icc a b × Torus2 => v p.1 p.2))
    (hD : ∀ j, Continuous (fun p : Icc a b × Torus2 => covD act (B p.1) j (v p.1) p.2))
    {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ r ∈ Ioo a b,
      Real.sqrt ((r - a) ^ k * ∫ y, torusHeatKernel (b - r) (x - y) * ‖v r y‖ ^ 2) ≤ M)
    (hI : ∀ c ∈ Ioo a b, Real.sqrt (∫ r in a..c, (r - a) ^ k *
      ∫ y, torusHeatKernel (b - r) (x - y) * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2)
      ≤ M) :
    (essSup (fun r => (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^
      (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) +
      (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ k) * ∑ j : Fin 2,
        heatRowSliceSq b x (fun s => covD act (B s) j (v s)) r) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (2 * M)) ∧
    ENNReal.ofReal ((b - a) ^ ((k : ℝ) / 2) * ‖v b x‖) ≤ ENNReal.ofReal M := by
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  let e (r : ℝ) := (r - a) ^ k * ∫ y, K r y * ‖v r y‖ ^ 2
  let d (r : ℝ) := (r - a) ^ k * ∫ y, K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2
  have hK (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr hr.2) _).le
  have hE₀ (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ e r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1.le) _)
      (integral_nonneg fun y => mul_nonneg (hK r hr y) (sq_nonneg _))
  have hD₀ (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ d r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1.le) _)
      (integral_nonneg fun y => mul_nonneg (hK r hr y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hSup : essSup (fun r => (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^
      (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal M := by
    refine essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
    change (ENNReal.ofReal ((r - a) ^ k) * heatRowSliceSq b x v r) ^ (1 / 2 : ℝ) ≤ _
    rw [forcedWord_slice_eq hv (Ioo_subset_Icc_self hr) hr.2,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1.le) _)]
    change ENNReal.ofReal (e r) ^ (1 / 2 : ℝ) ≤ _
    rw [← forcedWord_ofReal_sqrt (hE₀ r hr)]
    exact ENNReal.ofReal_le_ofReal (hE r hr)
  have hSum (r : ℝ) (hr : r ∈ Ioo a b) :
      ENNReal.ofReal ((r - a) ^ k) * ∑ j : Fin 2,
        heatRowSliceSq b x (fun s => covD act (B s) j (v s)) r = ENNReal.ofReal (d r) := by
    let A (j : Fin 2) (y : Torus2) := K r y * ‖covD act (B r) j (v r) y‖ ^ 2
    have hKc : Continuous (K r) := continuous_of_continuous_comp_torusProj
      ((contDiff_torusLift_slice (f := K) ((lateHeatRow_backwardWeight (a := a) (b := r) hr.2 x).1)
        (right_mem_Icc.mpr hr.1.le)).continuous)
    have hAc (j : Fin 2) : Continuous (A j) := hKc.mul
      (((hD j).comp (continuous_const (y := (⟨r, Ioo_subset_Icc_self hr⟩ : Icc a b)) |>.prodMk
        continuous_id)).norm.pow 2)
    have hInt : (∫ y, ∑ j, A j y) = ∫ y,
        K r y * ∑ j : Fin 2, ‖covD act (B r) j (v r) y‖ ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => (Finset.mul_sum _ _ _).symm
    have hEq (j : Fin 2) := forcedWord_slice_eq (v := fun s => covD act (B s) j (v s))
      (hD j) (Ioo_subset_Icc_self hr) hr.2 x
    simp_rw [hEq]
    change ENNReal.ofReal ((r - a) ^ k) * ∑ j, ENNReal.ofReal (∫ y, A j y) = _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg
      (fun y => mul_nonneg (hK r hr y) (sq_nonneg _))),
      ← integral_finsetSum _ (fun j _ => (hAc j).integrable_of_hasCompactSupport
        (.of_compactSpace _)), hInt, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1.le) _)]
  have hd : (∫⁻ r in Ioo a b, ENNReal.ofReal (d r)) ≤ ENNReal.ofReal (M ^ 2) := by
    apply forcedWord_lintegral_le_of_cutoff hab
    intro c hc
    have hDc (j : Fin 2) : Continuous (fun p : Icc a c × Torus2 =>
        covD act (B p.1) j (v p.1) p.2) := (hD j).comp
      ((continuous_inclusion (Icc_subset_Icc_right hc.2.le)).prodMap continuous_id)
    have hKc := continuous_torusLift_slab (f := K)
      (lateHeatRow_backwardWeight (a := a) hc.2 x).1.continuousOn
    have hdc : ContinuousOn d (Icc a c) := ((continuousOn_id.sub continuousOn_const).pow k).mul
      (forcedWord_integral_continuousOn_internal (hKc.mul
        (continuous_finsetSum _ (fun j _ => (hDc j).norm.pow 2))))
    have hi : IntegrableOn d (Ioo a c) volume :=
      hdc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        hD₀ r ⟨hr.1, hr.2.trans hc.2⟩), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc.1.le]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mp (hI c hc)).2
  refine ⟨?_, ?_⟩
  · rw [setLIntegral_congr_fun measurableSet_Ioo hSum, two_mul, ENNReal.ofReal_add hM hM]
    apply add_le_add hSup
    exact (ENNReal.rpow_le_rpow hd (by norm_num)).trans_eq
      ((forcedWord_ofReal_sqrt (sq_nonneg M)).symm.trans (congrArg _ (Real.sqrt_sq hM)))
  · have hl : Tendsto e (𝓝[<] b) (𝓝 ((b - a) ^ k * ‖v b x‖ ^ 2)) :=
      ((((continuous_id.sub continuous_const).pow k).continuousAt :
        ContinuousAt (fun r : ℝ => (r - a) ^ k) b).continuousWithinAt.tendsto).mul
          (tendsto_flatHeatRow_sqNorm_moving_slice_internal hab hv x)
    have hb : Real.sqrt ((b - a) ^ k * ‖v b x‖ ^ 2) ≤ M :=
      le_of_tendsto ((Real.continuous_sqrt.tendsto _).comp hl)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT hab) fun r hr => hE r hr)
    rw [Real.sqrt_mul (pow_nonneg (sub_nonneg.mpr hab.le) _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab.le),
      ← div_eq_mul_one_div] at hb
    exact ENNReal.ofReal_le_ofReal hb

/-- Internal. Monotonicity of the forcing norm on shorter slabs and words. -/
theorem terminalForcingNorm_mono_right_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (G : ℝ → Torus2 → E)
    {a d b : ℝ} (hdb : d ≤ b) {j k : ℕ} (hjk : j ≤ k) :
    terminalForcingNorm act B G a d j ≤ terminalForcingNorm act B G a b k := by
  let g (w : List (Fin 2)) (r : ℝ) :=
    ⨆ y : Torus2, ENNReal.ofReal ‖covariantDerivativeWord act (B r) (G r) w y‖
  let f (l : ℕ) (w : List (Fin 2)) (r : ℝ) :=
    ENNReal.ofReal ((r - a) ^ (((l : ℝ) + 1) / 2)) * g w r
  let cost (t : ℝ) (l : ℕ) (w : List (Fin 2)) :=
    (∫⁻ r in Ioo a t, (f l w r) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      (⨆ e : Ioc a t, ∫⁻ r in Ioo a (e : ℝ),
        ENNReal.ofReal (((e : ℝ) - r) ^ (-(1 / 2 : ℝ))) * f l w r)
  change (∫⁻ r in Ioo a d, g [] r) +
      (∑ l ∈ Finset.range j, ((covariantDerivativeWords l).map (cost d l)).sum) ≤
    (∫⁻ r in Ioo a b, g [] r) +
      (∑ l ∈ Finset.range k, ((covariantDerivativeWords l).map (cost b l)).sum)
  refine add_le_add (lintegral_mono_set (Ioo_subset_Ioo_right hdb)) ?_
  refine (Finset.sum_le_sum (fun l _ => List.sum_le_sum fun w _ => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ => zero_le)
  refine add_le_add (ENNReal.rpow_le_rpow
    (lintegral_mono_set (Ioo_subset_Ioo_right hdb)) (by norm_num)) (iSup_le fun e => ?_)
  exact le_iSup (fun e : Ioc a b => ∫⁻ r in Ioo a (e : ℝ),
    ENNReal.ofReal (((e : ℝ) - r) ^ (-(1 / 2 : ℝ))) * f l w r)
    ⟨(e : ℝ), e.property.1, e.property.2.trans hdb⟩

/-- Internal. A single cutoff dissipation is bounded by the row energy. -/
theorem ofReal_sqrt_cutoff_dissipation_le_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E} {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {k : ℕ} {w : List (Fin 2)} (hw : w ∈ covariantDerivativeWords k) (i : Fin 2)
    (hu : Continuous (fun p : Icc a c × Torus2 =>
      covariantDerivativeWord act (B p.1) (u p.1) (i :: w) p.2)) :
    ENNReal.ofReal (Real.sqrt (∫ r in a..c, (r - a) ^ k *
      ∫ y, torusHeatKernel (b - r) (x - y) *
        ‖covariantDerivativeWord act (B r) (u r) (i :: w) y‖ ^ 2)) ≤
      heatRowWordEnergy act B u a b x k := by
  let v := fun r => covariantDerivativeWord act (B r) (u r) (i :: w)
  let K := fun r y => torusHeatKernel (b - r) (x - y)
  let Q := fun r => (r - a) ^ k * ∫ y, K r y * ‖v r y‖ ^ 2
  let P (w : List (Fin 2)) (j : Fin 2) :=
    fun r => heatRowSliceSq b x (fun s => covariantDerivativeWord act (B s) (u s) (j :: w)) r
  let D (w : List (Fin 2)) :=
    (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ k) * ∑ j, P w j r) ^ (1 / 2 : ℝ)
  have hK := continuous_torusLift_slab (f := K)
    (lateHeatRow_backwardWeight (a := a) hcb x).1.continuousOn
  have hpos (r : ℝ) (hr : r ∈ Icc a c) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_lt hcb)) _).le
  have hQ (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ Q r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1) _)
      (integral_nonneg fun y => mul_nonneg (hpos r hr y) (sq_nonneg _))
  have hQeq (r : ℝ) (hr : r ∈ Icc a c) :
      ENNReal.ofReal (Q r) = ENNReal.ofReal ((r - a) ^ k) * P w i r := by
    have hfun : Continuous (fun y : Torus2 => (⟨r, hr⟩, y) : _ → Icc a c × Torus2) :=
      continuous_const.prodMk continuous_id
    dsimp only [Q]
    rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr.1) _)]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal
      (((hK.comp hfun).mul ((hu.comp hfun).norm.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (ae_of_all _ fun y => mul_nonneg (hpos r hr y) (sq_nonneg _))
  have hi : ENNReal.ofReal (∫ r in a..c, Q r) ≤
      ∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ k) * ∑ j, P w j r := by
    refine (ofReal_intervalIntegral_le_lintegral hac.le (fun r hr => hQ r
      (Ioc_subset_Icc_self hr))).trans ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (setLIntegral_mono' measurableSet_Ioo (fun r hr => ?_)).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right hcb.le))
    rw [hQeq r (Ioo_subset_Icc_self hr)]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j _ => show 0 ≤ P w j r from zero_le) (Finset.mem_univ i)) zero_le
  let A (w : List (Fin 2)) := essSup (fun r =>
      (ENNReal.ofReal ((r - a) ^ k) *
        heatRowSliceSq b x (fun s => covariantDerivativeWord act (B s) (u s) w) r) ^
        (1 / 2 : ℝ)) (volume.restrict (Ioo a b))
  change ENNReal.ofReal (Real.sqrt (∫ r in a..c, Q r)) ≤
    ((covariantDerivativeWords k).map fun w => A w + D w).sum
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (intervalIntegral.integral_nonneg hac.le hQ) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ((ENNReal.rpow_le_rpow hi (by norm_num)).trans
    (show D w ≤ A w + D w from le_add_self)).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun w => A w + D w) hw))

omit [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] in
private theorem neg_weighted_row_flux_le {a r b : ℝ} (har : a < r) (hrb : r < b)
    (x : Torus2) (i : Fin 2) (k : ℕ)
    {v H D : Torus2 → E} (hv : Continuous v) (hH : Continuous H) (hD : Continuous D)
    {f : ℝ} (hf : 0 ≤ f) (hF : ∀ y, Real.sqrt (r - a) ^ k * ‖H y‖ ≤ f) :
    let K := fun y => torusHeatKernel (b - r) (x - y);
    (-((r - a) ^ k)) *
        (∫ y, K y * inner ℝ (H y) (D y) + torusPartial i K y * inner ℝ (H y) (v y)) ≤
      f ^ 2 / 2 + ((r - a) ^ k * ∫ y, K y * ‖D y‖ ^ 2) / 2 +
        (Real.sqrt (1 / (b - r)) * f) *
          Real.sqrt ((r - a) ^ k * ∫ y, K y * ‖v y‖ ^ 2) := by
  intro K
  let w := Real.sqrt (r - a) ^ k
  have hw : 0 < w := pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr har)) k
  have hwEq : (r - a) ^ k = w ^ 2 := by
    dsimp only [w]
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (sub_nonneg.mpr har.le)]
  have h := neg_integral_torusHeatRow_flux_le_internal (sub_pos.mpr hrb) x i hv hH hD
    (g := f / w) (div_nonneg hf hw.le) (fun y =>
      (le_div_iff₀ hw).mpr (by rw [mul_comm]; exact hF y))
  have hmult := mul_le_mul_of_nonneg_left h (sq_nonneg w)
  dsimp only at hmult
  rw [hwEq, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
  convert hmult using 1
  · ring
  · field_simp [hw.ne']
    ring

end RowEstimates

variable {n : ℕ} {𝔤 E V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable abbrev forcedWordLift {W : Type*} (u : ℝ → Torus2 → W)
    (p : ℝ × (Fin 2 → ℝ)) : W := u p.1 (torusProj p.2)

/-- Internal. Close the weighted energy estimate for a word with one forcing flux. -/
theorem forcedWord_cutoff_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2) (j : ℕ) (i : Fin 2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v R H : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) (Icc a c ×ˢ univ))
    (hR : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => R q.1 (torusProj q.2)) (Icc a c ×ˢ univ))
    (hH : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => H q.1 (torusProj q.2)) (Icc a c ×ˢ univ))
    (hv : IsClassicalSolOn (fun r f y => covLap act (B r) f y + R r y +
      ∑ l, covD act (B r) l (if l = i then H r else 0) y) (Icc a c) v)
    {f p : ℝ → ℝ} (hf : ContinuousOn f (Icc a c)) (hp : ContinuousOn p (Icc a c))
    (hfn : ∀ r ∈ Icc a c, 0 ≤ f r) (hpn : ∀ r ∈ Icc a c, 0 ≤ p r)
    (hfg : ∀ r ∈ Icc a c, ∀ y, Real.sqrt (r - a) ^ (j + 1) * ‖H r y‖ ≤ f r)
    {L N P : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N) (hP : 0 ≤ P)
    (hf2 : Real.sqrt (∫ r in a..c, f r ^ 2) ≤ N)
    (hf1 : (∫ r in a..c, Real.sqrt (1 / (b - r)) * f r) ≤ N)
    (hP1 : (∫ r in a..c, p r) ≤ P) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let Q := fun r => ∫ y, K r y * ‖v r y‖ ^ 2
    let e := fun r => (r - a) ^ (j + 1) * Q r
    let d := fun r => (r - a) ^ (j + 1) *
      ∫ y, K r y * ∑ l : Fin 2, ‖covD act (B r) l (v r) y‖ ^ 2
    Real.sqrt (∫ r in a..c, (r - a) ^ j * Q r) ≤ L →
    (∀ r ∈ Ioo a c, (r - a) ^ (j + 1) * (∫ y, K r y * inner ℝ (R r y) (v r y)) ≤
      p r * Real.sqrt (e r)) →
    Real.sqrt (e c) ≤ Real.sqrt (j + 1 : ℝ) * L + 3 * N + 2 * P ∧
      Real.sqrt (∫ r in a..c, d r) ≤ Real.sqrt (j + 1 : ℝ) * L + 3 * N + 2 * P := by
  intro K Q e d hQ hwork
  let W (r : ℝ) := (r - a) ^ (j + 1)
  let I (r : ℝ) :=
    ∫ y, K r y * inner ℝ (H r y) (covD act (B r) i (v r) y) +
      torusPartial i (K r) y * inner ℝ (H r y) (v r y)
  let A (r : ℝ) := ∫ y, K r y * inner ℝ (R r y) (v r y)
  let q₀ (r : ℝ) := (j + 1 : ℝ) * ((r - a) ^ j * Q r) / 2
  let q (r : ℝ) := q₀ r + f r ^ 2 / 2
  let p₀ (r : ℝ) := Real.sqrt (1 / (b - r)) * f r
  let p₁ (r : ℝ) := p r + p₀ r
  let work (r : ℝ) := q₀ r + W r * (A r - I r)
  have hK := (lateHeatRow_backwardWeight (a := a) hcb x).1
  have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
  have hvC := continuous_torusLift_slab (f := v) hv.1.continuousOn
  have hRC := continuous_torusLift_slab (f := R) hR
  have hHC := continuous_torusLift_slab (f := H) hH.continuousOn
  have hDC (l : Fin 2) := continuous_torusLift_slab (f := fun r => covD act (B r) l (v r))
    (contDiffOn_covD_torusLift act hac (m := 1) hB (hv.1.of_le (by simp)) l).continuousOn
  have hKpC := continuous_torusLift_slab (f := fun r => torusPartial i (K r))
    (contDiffOn_torusPartial_lift (f := K) hac (m := 1) (hK.of_le (by norm_num)) i).continuousOn
  have hQC : ContinuousOn Q (Icc a c) :=
    forcedWord_integral_continuousOn_internal (hKc.mul (hvC.norm.pow 2))
  have hAC : ContinuousOn A (Icc a c) :=
    forcedWord_integral_continuousOn_internal (hKc.mul (hRC.inner hvC))
  have hIC : ContinuousOn I (Icc a c) := forcedWord_integral_continuousOn_internal
    ((hKc.mul (hHC.inner (hDC i))).add (hKpC.mul (hHC.inner hvC)))
  have hW : Continuous W := (continuous_sub_right a).pow _
  have he : ContinuousOn e (Icc a c) := hW.continuousOn.mul hQC
  have hd : ContinuousOn d (Icc a c) := hW.continuousOn.mul
    (forcedWord_integral_continuousOn_internal
      (hKc.mul (continuous_finsetSum _ fun l _ => (hDC l).norm.pow 2)))
  have hqc₀ : ContinuousOn (fun r => (r - a) ^ j * Q r) (Icc a c) :=
    ((continuous_sub_right a).pow j).continuousOn.mul hQC
  have hqc₁ : ContinuousOn q₀ (Icc a c) := (hqc₀.const_mul _).div_const _
  have hfc : ContinuousOn (fun r => f r ^ 2 / 2) (Icc a c) := (hf.pow 2).div_const _
  have hpc : ContinuousOn p₀ (Icc a c) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div
      (continuous_sub_left b).continuousOn (fun r hr => sub_ne_zero.mpr
        (hr.2.trans_lt hcb).ne'))).mul hf
  have hKn (r : ℝ) (hr : r ∈ Icc a c) (y : Torus2) : 0 ≤ K r y :=
    (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_lt hcb)) _).le
  have hWn (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ W r := pow_nonneg (sub_nonneg.mpr hr.1) _
  have hQn (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ Q r :=
    integral_nonneg fun y => mul_nonneg (hKn r hr y) (sq_nonneg _)
  have hen (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ e r := mul_nonneg (hWn r hr) (hQn r hr)
  have hdn (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ d r := mul_nonneg (hWn r hr)
    (integral_nonneg fun y => mul_nonneg (hKn r hr y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hqn (r : ℝ) (hr : r ∈ Icc a c) : 0 ≤ (r - a) ^ j * Q r :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1) _) (hQn r hr)
  have hqB : (∫ r in a..c, q r) ≤ (Real.sqrt (j + 1 : ℝ) * L + N) ^ 2 / 2 := by
    have hq := (Real.sqrt_le_iff.mp hQ).2
    have hf' := (Real.sqrt_le_iff.mp hf2).2
    have hn : 0 ≤ (j + 1 : ℝ) := by positivity
    have hm : 0 ≤ Real.sqrt (j + 1 : ℝ) * L * N := by positivity
    dsimp only [q]
    rw [intervalIntegral.integral_add (hqc₁.intervalIntegrable_of_Icc hac.le)
      (hfc.intervalIntegrable_of_Icc hac.le)]
    simp only [q₀, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hq hn, hf', hm,
      Real.sq_sqrt hn, show (Real.sqrt (j + 1 : ℝ) * L) ^ 2 = (j + 1) * L ^ 2 by
        rw [mul_pow, Real.sq_sqrt hn]
    ]
  have hpB : (∫ r in a..c, p₁ r) ≤ P + N := by
    dsimp only [p₁]
    rw [intervalIntegral.integral_add (hp.intervalIntegrable_of_Icc hac.le)
      (hpc.intervalIntegrable_of_Icc hac.le)]
    exact add_le_add hP1 hf1
  have hstep := sqrt_slice_and_dissipation_of_pointwise_work hac
    (show 0 ≤ Real.sqrt (j + 1 : ℝ) * L + N by positivity)
    (show 0 ≤ P + N by positivity) he hd (hqc₁.add (hW.continuousOn.mul (hAC.sub hIC)))
    (hp.add hpc) (hqc₁.add hfc) hen
    (show e a = 0 by simp [e, Q]) hdn
    (fun r hr => add_nonneg (hpn r hr) (mul_nonneg (Real.sqrt_nonneg _) (hfn r hr)))
    (fun r hr => add_nonneg (div_nonneg (mul_nonneg (by positivity) (hqn r hr)) zero_le_two)
      (div_nonneg (sq_nonneg _) zero_le_two)) hpB hqB
  have hwork' (r : ℝ) (hr : r ∈ Ioo a c) :
      work r ≤ q r + p₁ r * Real.sqrt (e r) + d r / 2 := by
    let z (y : Torus2) : Icc a c × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, y)
    have hz : Continuous z := continuous_const.prodMk continuous_id
    have hF := neg_weighted_row_flux_le hr.1 (hr.2.trans hcb) x i (j + 1)
      (hvC.comp hz) (hHC.comp hz) ((hDC i).comp hz) (hfn r (Ioo_subset_Icc_self hr))
      (hfg r (Ioo_subset_Icc_self hr))
    change -W r * I r ≤
      f r ^ 2 / 2 + (W r * ∫ y, K r y * ‖covD act (B r) i (v r) y‖ ^ 2) / 2 +
        p₀ r * Real.sqrt (e r) at hF
    have hD : W r * (∫ y, K r y * ‖covD act (B r) i (v r) y‖ ^ 2) ≤ d r := by
      apply mul_le_mul_of_nonneg_left _ (hWn r (Ioo_subset_Icc_self hr))
      refine integral_mono ?_ ?_ fun y => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun l _ => sq_nonneg ‖covD act (B r) l (v r) y‖)
          (Finset.mem_univ i)) (hKn r (Ioo_subset_Icc_self hr) y)
      · exact ((hKc.comp hz).mul (((hDC i).comp hz).norm.pow 2)
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      · exact ((hKc.comp hz).mul (continuous_finsetSum _ fun l _ => ((hDC l).comp hz).norm.pow 2)
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hA := hwork r hr
    change W r * A r ≤ p r * Real.sqrt (e r) at hA
    dsimp only [work, q, p₁]
    linarith only [hA, hD, hF]
  have hbalance (t : ℝ) (ht : t ∈ Ioc a c) :
      e t / 2 + (∫ r in a..t, d r) = ∫ r in a..t, work r := by
    have hsub : Icc a t ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a c ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right ht.2) subset_rfl
    let H' (l : Fin 2) (r : ℝ) := if l = i then H r else 0
    have hH' (l : Fin 2) : ContDiffOn ℝ 1 (forcedWordLift (H' l)) (Icc a t ×ˢ univ) := by
      by_cases hl : l = i
      · simpa only [H', hl, ite_true] using hH.mono hsub
      · simp only [H', hl, ite_false]
        exact contDiffOn_const (c := (0 : E))
    have hv' : IsClassicalSolOn (fun r f y =>
        covLap act (B r) f y + R r y + ∑ l, covD act (B r) l (H' l r) y) (Icc a t) v := by
      refine ⟨hv.1.mono hsub, fun r hr y => hv.2 r ?_ y⟩
      rw [interior_Icc] at hr ⊢
      exact ⟨hr.1, hr.2.trans_le ht.2⟩
    have h := terminal_flatHeatRow_weighted_divergence_identity_internal act hskew
      ht.1 (ht.2.trans_lt hcb) x j (hB.mono hsub) (hR.mono hsub) hH' hv'
    have hI (r : ℝ) (y : Torus2) :
        (∑ l : Fin 2, (K r y * inner ℝ (H' l r y) (covD act (B r) l (v r) y) +
          torusPartial l (K r) y * inner ℝ (H' l r y) (v r y))) =
        K r y * inner ℝ (H r y) (covD act (B r) i (v r) y) +
          torusPartial i (K r) y * inner ℝ (H r y) (v r y) := by
      rw [Finset.sum_eq_single i]
      · simp [H']
      · intro l _ hl
        simp [H', hl]
      · simp
    dsimp only at h
    change W t * (1 / 2 * Q t) + (∫ r in a..t, d r) =
      (∫ r in a..t, (j + 1 : ℝ) * (r - a) ^ j * (1 / 2 * Q r) + W r * (A r -
        ∫ y, ∑ l : Fin 2, (K r y * inner ℝ (H' l r y) (covD act (B r) l (v r) y) +
          torusPartial l (K r) y * inner ℝ (H' l r y) (v r y)))) at h
    simp_rw [hI] at h
    convert h using 1
    · dsimp only [e, W]
      ring
    · apply intervalIntegral.integral_congr
      intro r _
      dsimp only [work, q₀, I]
      ring
  have h := hstep hwork' hbalance c (right_mem_Icc.mpr hac.le)
  convert h using 2 <;> ring

/-- Internal. Bound the scalar commutator by curvature rates. -/
theorem norm_scalarHeatWordForcing_le_curvatureRates_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2)
    (w : List (Fin 2)) {k : ℕ} (hw : w.length = k) :
    ‖scalarHeatWordForcing S act A u w x‖ ≤
      (2 : ℝ) ^ k * ∑ j ∈ Finset.range k, scalarWordCurvatureRate S act A j x *
        Real.sqrt (covariantWordEnergy act A u (k - j) x) := by
  let c (j : ℕ) := scalarWordCurvatureRate S act A j x *
    Real.sqrt (covariantWordEnergy act A u (k - j) x)
  let M := ∑ j ∈ Finset.range k, c j
  have hc (j : ℕ) : 0 ≤ c j := by
    dsimp only [c, scalarWordCurvatureRate]
    positivity
  let L := scalarHeatCommutatorTerms w
  have hsingle (d : CovariantHeatContraction) (hd : d ∈ L) : c d.curvatureWord.length ≤ M := by
    have hdegree := scalarHeatCommutatorTerms_orders (w := w) hd 0
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_range.mpr (by omega))
  have hLen : (L.length : ℝ) ≤ 2 ^ k := by
    have h := length_scalarHeatCommutatorTerms_add_one w
    rw [hw] at h
    exact_mod_cast (show L.length ≤ 2 ^ k by dsimp only [L]; omega)
  calc
    _ ≤ (L.map (fun d => c d.curvatureWord.length)).sum := by
      simpa only [L, c, scalarWordCurvatureRate, hw] using
        norm_scalarHeatWordForcing_le S act A u x w
    _ ≤ (L.map (fun _ => M)).sum := List.sum_le_sum hsingle
    _ = (L.length : ℝ) * M := by
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * M := mul_le_mul_of_nonneg_right hLen (Finset.sum_nonneg fun j _ => hc j)

/-- Internal. Count the ordered words of a given length. -/
theorem forcedWord_count_internal (j : ℕ) : (covariantDerivativeWords j).length = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h (L : List (List (Fin 2))) :
        (L.flatMap (fun w => [0 :: w, 1 :: w])).length = 2 * L.length := by
      induction L with
      | nil => rfl
      | cons w L hL => simp [hL]; omega
    rw [covariantDerivativeWords, h, ih, pow_succ, Nat.mul_comm]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. Bound the square root of word energy by the sum of norms. -/
theorem forcedWord_sqrt_energy_le_sum_internal (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (j : ℕ) (y : Torus2) :
    Real.sqrt (covariantWordEnergy act B u j y) ≤
      ((covariantDerivativeWords j).map fun w => ‖covariantDerivativeWord act B u w y‖).sum := by
  unfold covariantWordEnergy
  generalize covariantDerivativeWords j = L
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    let M := (L.map fun v => ‖covariantDerivativeWord act B u v y‖).sum
    have hM : 0 ≤ M := List.sum_nonneg (fun z hz => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
      exact norm_nonneg _)
    have hi := (Real.sqrt_le_iff.mp ih).2
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg (norm_nonneg _) hM, by
      change ‖covariantDerivativeWord act B u w y‖ ^ 2 + _ ≤
        (‖covariantDerivativeWord act B u w y‖ + M) ^ 2
      nlinarith only [hi, mul_nonneg (norm_nonneg (covariantDerivativeWord act B u w y)) hM]⟩

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. Bound the weighted work by the row Cauchy–Schwarz inequality. -/
theorem forcedWord_row_work_internal
    {K : Torus2 → ℝ} {u R : Torus2 → E} {q : Torus2 → ℝ} {A B : ℝ}
    (hK : Continuous K) (hKn : ∀ y, 0 ≤ K y)
    (hu : Continuous u) (hR : Continuous R) (hq : Continuous q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hRle : ∀ y, ‖R y‖ ≤ A * q y + B)
    (hmass : ∫ y, K y = 1) :
    (∫ y, K y * inner ℝ (R y) (u y)) ≤
      (A * Real.sqrt (∫ y, K y * q y ^ 2) + B) *
        Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) := by
  have hi₁ := forcedWord_integral_inner_le (E := ℝ) hK hKn hu.norm hq
  have hi₂ := forcedWord_integral_inner_le (E := ℝ) hK hKn hu.norm
    (continuous_const (y := (1 : ℝ)))
  simp only [RCLike.inner_apply, conj_trivial, norm_norm] at hi₁ hi₂
  have h₁ : (∫ y, K y * q y * ‖u y‖) ≤
      Real.sqrt (∫ y, K y * q y ^ 2) * Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs, mul_comm (q _), mul_assoc] using hi₁
  have h₂ : (∫ y, K y * ‖u y‖) ≤ Real.sqrt (∫ y, K y * ‖u y‖ ^ 2) := by
    simpa [Real.norm_eq_abs, hmass] using hi₂
  have hqc := (hK.mul hq).mul hu.norm
  have huc := hK.mul hu.norm
  calc
    _ ≤ ∫ y, A * (K y * q y * ‖u y‖) + B * (K y * ‖u y‖) := by
      refine integral_mono ((hK.mul (hR.inner hu)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) (((hqc.const_mul A).add (huc.const_mul B))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun y => ?_)
      calc
        _ ≤ K y * (‖R y‖ * ‖u y‖) := mul_le_mul_of_nonneg_left
          (real_inner_le_norm _ _) (hKn y)
        _ ≤ K y * ((A * q y + B) * ‖u y‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hRle y) (norm_nonneg _)) (hKn y)
        _ = _ := by ring
    _ ≤ _ := by
      have hi₁ : Integrable (fun y => A * (K y * q y * ‖u y‖)) volume :=
        (hqc.const_mul A).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi₂ : Integrable (fun y => B * (K y * ‖u y‖)) volume :=
        (huc.const_mul B).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hB)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. Bound the sum of word dissipations on a cutoff slab. -/
theorem forcedWord_cutoff_aggregate_internal
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E} {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {j : ℕ} (hj : j ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (huc : ∀ w : List (Fin 2), Continuous (fun p : Icc a c × Torus2 =>
      covariantDerivativeWord act (B p.1) (u p.1) w p.2))
    (hprev : heatRowWordEnergy act B u a b x j ≤ ENNReal.ofReal L) :
    Real.sqrt (∫ r in a..c, (r - a) ^ j * ∫ y,
      torusHeatKernel (b - r) (x - y) * covariantWordEnergy act (B r) (u r) (j + 1) y) ≤
      2 * L := by
  let K (r : ℝ) (y : Torus2) := torusHeatKernel (b - r) (x - y)
  let U (w : List (Fin 2)) (r : ℝ) := covariantDerivativeWord act (B r) (u r) w
  let H (w : List (Fin 2)) (r : ℝ) := (r - a) ^ j * ∫ y, K r y * ‖U w r y‖ ^ 2
  let W := covariantDerivativeWords (j + 1)
  have hK := continuous_torusLift_slab (f := K)
    (lateHeatRow_backwardWeight (a := a) hcb x).1.continuousOn
  have hC (w : List (Fin 2)) : ContinuousOn (H w) (Icc a c) :=
    ((continuous_sub_right a).pow j).continuousOn.mul
      (forcedWord_integral_continuousOn_internal (hK.mul ((huc w).norm.pow 2)))
  have hS (r : ℝ) (hr : r ∈ Icc a c) :
      (r - a) ^ j * (∫ y, K r y * covariantWordEnergy act (B r) (u r) (j + 1) y) =
        (W.map (fun w => H w r)).sum := by
    let e (w : List (Fin 2)) (y : Torus2) := ‖U w r y‖ ^ 2
    let z (y : Torus2) : Icc a c × Torus2 := (⟨r, hr⟩, y)
    have hz : Continuous z := continuous_const.prodMk continuous_id
    have he (w : List (Fin 2)) : Continuous (e w) := ((huc w).comp hz).norm.pow 2
    change (r - a) ^ j * (∫ y, K r y * (W.map (fun w => e w y)).sum) = _
    induction W with
    | nil => simp
    | cons w W ih =>
      have hcs (J : List (List (Fin 2))) :
          Continuous (fun y => (J.map (fun w => e w y)).sum) := by
        induction J with
        | nil => exact continuous_const
        | cons v J hJ => exact (he v).add hJ
      simp only [List.map_cons, List.sum_cons]
      simp_rw [mul_add]
      have hi₁ : Integrable (fun y => K r y * e w y) volume :=
        ((hK.comp hz).mul (he w)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi₂ : Integrable (fun y => K r y * (W.map (fun w => e w y)).sum) volume :=
        ((hK.comp hz).mul (hcs W)).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [integral_add hi₁ hi₂, mul_add, ih]
  have hSum (J : List (List (Fin 2))) :
      (∫ r in a..c, (J.map (fun w => H w r)).sum) =
        (J.map (fun w => ∫ r in a..c, H w r)).sum := by
    have hcs (J : List (List (Fin 2))) :
        ContinuousOn (fun r => (J.map (fun w => H w r)).sum) (Icc a c) := by
      induction J with
      | nil => exact continuousOn_const
      | cons v J hJ => exact (hC v).add hJ
    induction J with
    | nil => simp
    | cons w J ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [intervalIntegral.integral_add ((hC w).intervalIntegrable_of_Icc hac.le)
        ((hcs J).intervalIntegrable_of_Icc hac.le), ih]
  have hW (w : List (Fin 2)) (hw : w ∈ W) : (∫ r in a..c, H w r) ≤ L ^ 2 := by
    have hlen := mem_covariantDerivativeWords_iff.mp hw
    cases w with
    | nil => simp at hlen
    | cons i w =>
      have hw' : w ∈ covariantDerivativeWords j :=
        mem_covariantDerivativeWords_iff.mpr (by simpa using hlen)
      have hD :=
        (ofReal_sqrt_cutoff_dissipation_le_internal act hac hcb x hw' i (huc _)).trans hprev
      exact (Real.sqrt_le_iff.mp ((ENNReal.ofReal_le_ofReal_iff hL).mp hD)).2
  have hlen : W.length ≤ 4 := by
    dsimp only [W]
    rw [forcedWord_count_internal]
    interval_cases j <;> decide
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ = ∫ r in a..c, (W.map (fun w => H w r)).sum := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hac.le] at hr
      exact hS r hr
    _ ≤ (W.map (fun _ => L ^ 2)).sum := hSum W ▸ List.sum_le_sum hW
    _ = (W.length : ℝ) * L ^ 2 := by
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    _ ≤ (2 * L) ^ 2 := by
      have hlen' : (W.length : ℝ) ≤ 4 := by exact_mod_cast hlen
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        mul_le_mul_of_nonneg_right hlen' (sq_nonneg L)

/-- Internal. Apply time Cauchy–Schwarz on a cutoff slab. -/
theorem forcedWord_Cauchy_on_cutoff_internal {a c : ℝ} (hac : a < c) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a c)) (hg : ContinuousOn g (Icc a c))
    (hfn : ∀ r ∈ Icc a c, 0 ≤ f r) (hgn : ∀ r ∈ Icc a c, 0 ≤ g r) :
    (∫ r in a..c, f r * g r) ≤
      Real.sqrt (∫ r in a..c, f r ^ 2) * Real.sqrt (∫ r in a..c, g r ^ 2) := by
  have hmem (p : ℝ → ℝ) (hp : ContinuousOn p (Icc a c)) :
      MemLp p 2 (volume.restrict (Ioc a c)) :=
    (memLp_two_iff_integrable_sq (hp.intervalIntegrable_of_Icc hac.le).1.aestronglyMeasurable).mpr
      ((hp.pow 2).intervalIntegrable_of_Icc hac.le).1
  simp only [intervalIntegral.integral_of_le hac.le]
  exact forcedWord_sqrt_integral_le (hmem f hf) (hmem g hg)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hfn r (Ioc_subset_Icc_self hr))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hgn r (Ioc_subset_Icc_self hr))

private theorem forcedWord_scalar_residual
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (x : Torus2)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    {j : ℕ} (hj : j ≤ 1) {w : List (Fin 2)} (hw : w ∈ covariantDerivativeWords (j + 1))
    (huc : ∀ v : List (Fin 2), Continuous (fun p : Icc a c × Torus2 =>
      covariantDerivativeWord act (B p.1) (u p.1) v p.2))
    (hRc : Continuous (fun p : Icc a c × Torus2 =>
      scalarHeatWordForcing S act (B p.1) (u p.1) w p.2))
    {L F : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hprev : heatRowWordEnergy act B u a b x j ≤ ENNReal.ofReal L)
    (hpoint : ∀ r ∈ Ioo a c, ∀ y, Real.sqrt (r - a) ^ j *
      Real.sqrt (covariantWordEnergy act (B r) (u r) j y) ≤ L)
    (f : ℕ → ℝ → ℝ) (hfc : ∀ i, Continuous (f i)) (hfn : ∀ i r, 0 ≤ f i r)
    (hrate : ∀ i r, r ∈ Icc a c → ∀ y, scalarWordCurvatureRate S act (B r) i y ≤
      (4 * ‖act.toContinuousBilinearMap‖) * f i r)
    (hf₀ : Real.sqrt (∫ r in a..c, (r - a) * f 0 r ^ 2) ≤ F)
    (hf₁ : j = 1 → (∫ r in a..c, Real.sqrt (r - a) * f 1 r) ≤ F) :
    let K := fun r y => torusHeatKernel (b - r) (x - y)
    let v := fun r => covariantDerivativeWord act (B r) (u r) w
    ∃ p : ℝ → ℝ, ContinuousOn p (Icc a c) ∧
      (∀ r ∈ Icc a c, 0 ≤ p r) ∧
      (∫ r in a..c, p r) ≤ (48 * ‖act.toContinuousBilinearMap‖) * F * L ∧
      ∀ r ∈ Ioo a c,
        (r - a) ^ (j + 1) * (∫ y, K r y *
          inner ℝ (scalarHeatWordForcing S act (B r) (u r) w y) (v r y)) ≤
        p r * Real.sqrt ((r - a) ^ (j + 1) * ∫ y, K r y * ‖v r y‖ ^ 2) := by
  intro K v
  let M := 16 * ‖act.toContinuousBilinearMap‖
  let Q (r : ℝ) := ∫ y, K r y * covariantWordEnergy act (B r) (u r) (j + 1) y
  let s (r : ℝ) := Real.sqrt (r - a)
  let Z (r : ℝ) := Real.sqrt ((r - a) ^ j * Q r)
  let χ : ℝ := if j = 1 then 1 else 0
  let p₀ (r : ℝ) := s r * f 0 r * Z r
  let p₁ (r : ℝ) := χ * L * (s r * f 1 r)
  let p (r : ℝ) := M * (p₀ r + p₁ r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hχ : 0 ≤ χ := by dsimp [χ]; split <;> norm_num
  have hs : Continuous s := Real.continuous_sqrt.comp (continuous_sub_right _)
  have hK := continuous_torusLift_slab (f := K)
    (lateHeatRow_backwardWeight (a := a) hcb x).1.continuousOn
  have hEc (k : ℕ) : Continuous (fun z : Icc a c × Torus2 =>
      covariantWordEnergy act (B z.1) (u z.1) k z.2) :=
    backwardWord_continuous_list _ (fun w _ => (huc w).norm.pow 2)
  have hQc : ContinuousOn Q (Icc a c) := forcedWord_integral_continuousOn_internal (hK.mul (hEc _))
  have hZc : ContinuousOn Z (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn (((continuous_sub_right a).pow j).continuousOn.mul hQc)
  have hp₀c : ContinuousOn p₀ (Icc a c) := (hs.mul (hfc 0)).continuousOn.mul hZc
  have hp₁c : Continuous p₁ := (hs.mul (hfc 1)).const_mul _
  have hp₀ : (∫ r in a..c, p₀ r) ≤ 2 * F * L := by
    have h := forcedWord_Cauchy_on_cutoff_internal hac (hs.mul (hfc 0)).continuousOn hZc
      (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (hfn 0 r)) (fun _ _ => Real.sqrt_nonneg _)
    have he₀ : (∫ r in a..c, (s r * f 0 r) ^ 2) = ∫ r in a..c, (r - a) * f 0 r ^ 2 := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hac.le] at hr
      simp only [s, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr.1)]
    have he₁ : (∫ r in a..c, Z r ^ 2) = ∫ r in a..c, (r - a) ^ j * Q r := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hac.le] at hr
      apply Real.sq_sqrt
      apply mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.1) _)
      exact integral_nonneg fun y => mul_nonneg
        (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans_lt hcb)) _).le
        (covariantWordEnergy_nonneg _ _ _ _ _)
    simp only [Pi.mul_apply] at h
    rw [he₀, he₁] at h
    exact h.trans ((mul_le_mul hf₀
      (forcedWord_cutoff_aggregate_internal act hac hcb x hj hL huc hprev)
      (Real.sqrt_nonneg _) hF).trans_eq (by ring))
  have hp₁ : (∫ r in a..c, p₁ r) ≤ F * L := by
    dsimp only [p₁]
    rw [intervalIntegral.integral_const_mul]
    by_cases h : j = 1
    · simpa only [χ, h, ite_true, one_mul, mul_comm F L] using
        mul_le_mul_of_nonneg_left (hf₁ h) hL
    · simpa only [χ, h, ite_false, zero_mul] using mul_nonneg hF hL
  refine ⟨p, (hp₀c.add hp₁c.continuousOn).const_mul _, fun r _ => ?_, ?_, ?_⟩
  · exact mul_nonneg hM (add_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hfn 0 r)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hχ hL) (mul_nonneg (Real.sqrt_nonneg _) (hfn 1 r))))
  · dsimp only [p]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hp₀c.intervalIntegrable_of_Icc hac.le) (hp₁c.intervalIntegrable a c)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hp₀ hp₁) hM).trans_eq (by dsimp [M]; ring)
  · intro r hr
    let z (y : Torus2) : Icc a c × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, y)
    have hz : Continuous z := continuous_const.prodMk continuous_id
    let X (k : ℕ) (y : Torus2) := Real.sqrt (covariantWordEnergy act (B r) (u r) k y)
    have hX (k : ℕ) : Continuous (X k) := Real.continuous_sqrt.comp ((hEc k).comp hz)
    have hXn (k : ℕ) (y : Torus2) : 0 ≤ X k y := Real.sqrt_nonneg _
    have hsP : 0 < s r := Real.sqrt_pos.mpr (sub_pos.mpr hr.1)
    have hU (y : Torus2) : X j y ≤ L / (s r ^ j) :=
      (le_div_iff₀ (pow_pos hsP _)).mpr (by rw [mul_comm]; exact hpoint r hr y)
    have hKn (y : Torus2) : 0 ≤ K r y :=
      (torusHeatKernel_pos (sub_pos.mpr (hr.2.trans hcb)) _).le
    have hmass : ∫ y, K r y = 1 := by
      dsimp only [K]
      rw [integral_sub_left_eq_self _ _ x, integral_torusHeatKernel (sub_pos.mpr (hr.2.trans hcb))]
    let N := ‖act.toContinuousBilinearMap‖
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hR (y : Torus2) : ‖scalarHeatWordForcing S act (B r) (u r) w y‖ ≤
        (M * f 0 r) * X (j + 1) y + M * χ * f 1 r * (L / s r ^ j) := by
      refine (norm_scalarHeatWordForcing_le_curvatureRates_internal S act (B r) (u r) y w
        (mem_covariantDerivativeWords_iff.mp hw)).trans ?_
      have h₀ := mul_le_mul_of_nonneg_right (hrate 0 r (Ioo_subset_Icc_self hr) y) (hXn (j+1) y)
      have h₁ := mul_le_mul (hrate 1 r (Ioo_subset_Icc_self hr) y) (hU y) (hXn j y)
        (mul_nonneg (mul_nonneg (by norm_num) hN) (hfn 1 r))
      change scalarWordCurvatureRate S act (B r) 0 y * X (j + 1) y ≤ 4 * N * f 0 r *
        X (j + 1) y at h₀
      change scalarWordCurvatureRate S act (B r) 1 y * X j y ≤ 4 * N * f 1 r *
        (L / s r ^ j) at h₁
      change (2 : ℝ) ^ (j + 1) * ∑ l ∈ Finset.range (j + 1),
        scalarWordCurvatureRate S act (B r) l y * X (j + 1 - l) y ≤ _
      dsimp only [N] at h₀ h₁ hN
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · norm_num [χ, M, Finset.sum_range_succ] at h₀ ⊢
        nlinarith only [h₀, mul_nonneg (mul_nonneg hN (hfn 0 r)) (hXn 1 y)]
      · norm_num [χ, M, Finset.sum_range_succ] at h₀ h₁ ⊢
        nlinarith only [h₀, h₁]
    have h := forcedWord_row_work_internal (K := K r) (u := v r) (q := X (j + 1))
      (hK.comp hz) hKn ((huc w).comp hz) (hRc.comp hz) (hX _)
      (mul_nonneg hM (hfn 0 r))
      (mul_nonneg (mul_nonneg (mul_nonneg hM hχ) (hfn 1 r))
        (div_nonneg hL (pow_nonneg hsP.le _))) hR hmass
    have hQ : (∫ y, K r y * X (j + 1) y ^ 2) = Q r := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => congrArg (K r y * ·) (Real.sq_sqrt
        (covariantWordEnergy_nonneg _ _ _ _ _))
    rw [hQ] at h
    have hrn := sub_nonneg.mpr hr.1.le
    have hsSq : s r ^ 2 = r - a := Real.sq_sqrt hrn
    have hsPow (k : ℕ) : Real.sqrt ((r - a) ^ k) = s r ^ k := by
      change Real.sqrt ((r - a) ^ k) = Real.sqrt (r - a) ^ k
      calc
        _ = ((r - a) ^ (k : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrn, ← Real.rpow_mul_natCast hrn]
          congr 1
          ring
    have hZ : Z r = s r ^ j * Real.sqrt (Q r) := by
      dsimp only [Z]
      rw [Real.sqrt_mul (pow_nonneg hrn _), hsPow]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hrn _)).trans_eq ?_
    rw [Real.sqrt_mul (pow_nonneg hrn _), hsPow, ← hsSq, ← pow_mul, Nat.mul_comm, pow_mul]
    dsimp only [p, p₀, p₁]
    rw [hZ, pow_succ (s r) j]
    field_simp [hsP.ne']

/-- TeX L6085–6093 and L6095–6142. Start from normalized row energy and
commute one or two words. Bound the row flux by Fisher information and use the
moving-row limit at the terminal point. -/
theorem exists_terminal_flatHeatRow_forced_covariantWord_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
  (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
  (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
  ∀ k : ℕ, k ≤ 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {u G : ℝ → Torus2 → E},
        IsYMFlowOn S (Icc a b) B →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin 2 → ℝ) => G q.1 (torusProj q.2))
          (Icc a b ×ˢ univ) →
        IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a b) u →
        u a = 0 →
        terminalForcedWordEstimate act B u G a b
          (ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) a b (k - 1) ^ k)) k
          := by
  intro hact hskew k
  induction k with
  | zero =>
    intro _
    refine ⟨2, by norm_num, ?_⟩
    intro a b _ hab B u G hB hG hu h0
    have heq (A : ℝ≥0∞) : ENNReal.ofReal 2 * (1 + A ^ (0 : ℕ)) = ENNReal.ofReal 4 := by
      rw [pow_zero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [heq]
    exact terminal_flatHeatRow_forced_zeroOrder_le_internal act hskew hab hB.1 hG hu h0
  | succ j ih =>
    intro hj
    have hj₁ : j ≤ 1 := by omega
    obtain ⟨C, hC, hPrev⟩ := ih (by omega)
    let M : ℝ := 100 + 100 * ‖act.toContinuousBilinearMap‖
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨8 * (4 * M * C + 3), by positivity, ?_⟩
    intro a b ha hab B u G hB hG hu h0
    let F := fun r => curvature S (B r)
    let A := curvNorm S B F a b j
    let N := terminalForcingNorm act B G a b (j + 1)
    have heq : j + 1 - 1 = j := Nat.add_sub_cancel j 1
    rw [heq]
    intro x
    change _ ≤ ENNReal.ofReal (8 * (4 * M * C + 3)) * (1 + A ^ (j + 1)) * N ∧
      _ ≤ ENNReal.ofReal (8 * (4 * M * C + 3)) * (1 + A ^ (j + 1)) * N
    by_cases hN : N = ⊤
    · rw [hN, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
        (by positivity))]
      exact ⟨le_top, le_top⟩
    obtain ⟨hA, f, hfc, hfn, hfr, _, hF1, hF2⟩ := difference_curvature_profile S hab hB.1 j
    change A ≠ ⊤ at hA
    let L := C * (1 + A.toReal ^ j) * N.toReal
    let T := M * (1 + A.toReal) * L + 3 * N.toReal
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hLcast : ENNReal.ofReal L = ENNReal.ofReal C * (1 + A ^ j) * N := by
      dsimp only [L]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hN, ENNReal.ofReal_one]
    have hbudget {r : ℝ} (hr : r ≤ b) :
        ENNReal.ofReal C * (1 + curvNorm S B F a r (j - 1) ^ j) *
          terminalForcingNorm act B G a r j ≤ ENNReal.ofReal L := by
      rw [hLcast]
      gcongr
      · exact (curvNorm_mono_interval S B F le_rfl hr (j - 1)).trans
          (curvNorm_mono_k S B F a b (Nat.sub_le _ _))
      · exact terminalForcingNorm_mono_right_internal act B G hr (Nat.le_succ _)
    have hEprev : heatRowWordEnergy act B u a b x j ≤ ENNReal.ofReal L :=
      ((hPrev ha hab hB hG hu h0 x).1).trans (hbudget le_rfl)
    have hpoint (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
        Real.sqrt (r - a) ^ j * Real.sqrt (covariantWordEnergy act (B r) (u r) j y) ≤ L := by
      have hsub : Icc a r ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
        prod_mono (Icc_subset_Icc_right hr.2.le) subset_rfl
      have hIn : interior (Icc a r) ⊆ interior (Icc a b) :=
        interior_mono (Icc_subset_Icc_right hr.2.le)
      have hBr : IsYMFlowOn S (Icc a r) B := ⟨hB.1.mono hsub, fun t ht => hB.2 t (hIn ht)⟩
      have hur : IsClassicalSolOn (fun r f y => covLap act (B r) f y + G r y) (Icc a r) u :=
        ⟨hu.1.mono hsub, fun t ht => hu.2 t (hIn ht)⟩
      have hp := ((hPrev ha hr.1 hBr (hG.mono hsub) hur h0 y).2).trans (hbudget hr.2.le)
      apply le_trans (mul_le_mul_of_nonneg_left
        (forcedWord_sqrt_energy_le_sum_internal act (B r) (u r) j y) (by positivity))
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (sub_nonneg.mpr hr.1.le),
        show (1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) / 2 by ring]
      exact (ENNReal.ofReal_le_ofReal_iff hL).mp hp
    have hrate (i : ℕ) (r : ℝ) (hr : r ∈ Icc a b) (y : Torus2) :
        scalarWordCurvatureRate S act (B r) i y ≤
          (4 * ‖act.toContinuousBilinearMap‖) * f i r :=
      (scalarWordCurvatureRate_le_twoFormNorm_sum S act B i r y).trans
        (mul_le_mul_of_nonneg_left (hfr i r hr y) (by positivity))
    have hU (w : List (Fin 2)) :=
      contDiffOn_covariantDerivativeWord act hab hB.1 hu.1 w
    have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords (j + 1)) :
        let v := fun r => covariantDerivativeWord act (B r) (u r) w
        ((essSup (fun r => (ENNReal.ofReal ((r - a) ^ (j + 1)) * heatRowSliceSq b x v r) ^
          (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) +
          (∫⁻ r in Ioo a b, ENNReal.ofReal ((r - a) ^ (j + 1)) * ∑ l : Fin 2,
            heatRowSliceSq b x (fun s => covD act (B s) l (v s)) r) ^ (1 / 2 : ℝ))
          ≤ ENNReal.ofReal (2 * T)) ∧
          ENNReal.ofReal ((b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) * ‖v b x‖) ≤ ENNReal.ofReal T := by
      have hlen := mem_covariantDerivativeWords_iff.mp hw
      cases w with
      | nil => simp at hlen
      | cons i w =>
        have hw' : w ∈ covariantDerivativeWords j :=
          mem_covariantDerivativeWords_iff.mpr (by simpa using hlen)
        let v := fun r => covariantDerivativeWord act (B r) (u r) (i :: w)
        let H := fun r => covariantDerivativeWord act (B r) (G r) w
        let R := fun r => scalarHeatWordForcing S act (B r) (u r) (i :: w)
        have ⟨hR, _, hv⟩ :=
          isClassicalSolOn_covariantDerivativeWord_divergence_internal S act hact hab hB hG hu i w
        have hH := contDiffOn_covariantDerivativeWord act hab hB.1 hG w
        obtain ⟨g, hgc, hgn, hg, hbg⟩ := exists_terminalForcingNorm_word_profile_internal
          act hab (Nat.lt_succ_self j) hw' (continuous_torusLift_slab (f := H) hH.continuousOn)
        have hcut (c : ℝ) (hc : c ∈ Ioo a b) :
            Real.sqrt ((c - a) ^ (j + 1) *
              ∫ y, torusHeatKernel (b - c) (x - y) * ‖v c y‖ ^ 2) ≤ T ∧
            Real.sqrt (∫ r in a..c, (r - a) ^ (j + 1) * ∫ y, torusHeatKernel (b - r) (x - y) *
                ∑ l : Fin 2, ‖covD act (B r) l (v r) y‖ ^ 2) ≤ T := by
          have hsub : Icc a c ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Icc a b ×ˢ univ :=
            prod_mono (Icc_subset_Icc_right hc.2.le) subset_rfl
          have huc (w : List (Fin 2)) :=
            continuous_torusLift_slab (f := fun r => covariantDerivativeWord act (B r) (u r) w)
              ((hU w).continuousOn.mono hsub)
          have hRc := continuous_torusLift_slab (f := R) (hR.mono hsub)
          have hvc : IsClassicalSolOn (fun r f y => covLap act (B r) f y + R r y +
              ∑ l, covD act (B r) l (if l = i then H r else 0) y) (Icc a c) v :=
            ⟨hv.1.mono hsub, fun t ht => hv.2 t (interior_mono (Icc_subset_Icc_right hc.2.le) ht)⟩
          have hQ :=
            (ofReal_sqrt_cutoff_dissipation_le_internal act hc.1 hc.2 x hw' i (huc _)).trans hEprev
          have hF2c : Real.sqrt (∫ r in a..c, (r - a) * f 0 r ^ 2) ≤ A.toReal :=
            (Real.sqrt_le_sqrt (difference_prefix_le_internal hc.1.le hc.2.le
              (((continuous_sub_right a).mul ((hfc 0).pow 2)).continuousOn)
              (fun r hr => mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg _)))).trans hF2
          have hF1c (hj : j = 1) : (∫ r in a..c, Real.sqrt (r - a) * f 1 r) ≤ A.toReal := by
            refine (difference_prefix_le_internal hc.1.le hc.2.le
              (f := fun r => Real.sqrt (r - a) * f 1 r)
              (((Real.continuous_sqrt.comp (continuous_sub_right a)).mul (hfc 1)).continuousOn)
              (fun r _ => mul_nonneg (Real.sqrt_nonneg _) (hfn 1 r))).trans ?_
            exact (by simpa only [pow_one] using hF1 1 hj.ge)
          obtain ⟨p, hpc, hpn, hpB, hwork⟩ := forcedWord_scalar_residual S act hc.1 hc.2 x hj₁
            hw huc hRc hL ENNReal.toReal_nonneg hEprev
            (fun r hr => hpoint r ⟨hr.1, hr.2.trans hc.2⟩)
            f hfc hfn (fun i r hr => hrate i r ⟨hr.1, hr.2.trans hc.2.le⟩) hF2c hF1c
          have hcut := forcedWord_cutoff_internal act hskew hc.1 hc.2 x j i
            ((hB.1.of_le (by simp)).mono hsub) (hR.mono hsub)
            ((hH.of_le (by simp)).mono hsub) hvc hgc.continuousOn hpc (fun r _ => hgn r) hpn
            (fun r hr => hg r ⟨hr.1, hr.2.trans hc.2.le⟩) hL ENNReal.toReal_nonneg (by positivity)
            ((ENNReal.ofReal_le_iff_le_toReal hN).mp (hbg c hc).1)
            ((ENNReal.ofReal_le_iff_le_toReal hN).mp (hbg c hc).2) hpB
            ((ENNReal.ofReal_le_ofReal_iff hL).mp hQ) hwork
          have hcoeff : Real.sqrt (j + 1 : ℝ) ≤ 2 := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨by norm_num, ?_⟩
            have : (j : ℝ) ≤ 1 := by exact_mod_cast hj₁
            linarith
          have hm : 0 ≤ ‖act.toContinuousBilinearMap‖ := by positivity
          have ht : Real.sqrt (j + 1 : ℝ) * L + 3 * N.toReal +
              2 * ((48 * ‖act.toContinuousBilinearMap‖) * A.toReal * L) ≤ T := by
            have h₁ := mul_le_mul_of_nonneg_right hcoeff hL
            have h₂ : 2 + 2 * (48 * ‖act.toContinuousBilinearMap‖) * A.toReal ≤
                M * (1 + A.toReal) := by
              dsimp only [M]
              have ha : 0 ≤ A.toReal := ENNReal.toReal_nonneg
              nlinarith only [hm, ha, mul_nonneg hm ha]
            have h₃ := mul_le_mul_of_nonneg_right h₂ hL
            dsimp only [T]
            linarith only [h₁, h₃]
          exact ⟨hcut.1.trans ht, hcut.2.trans ht⟩
        exact forcedWord_word_bounds_internal act hab x (j + 1)
          (continuous_torusLift_slab (f := v) (hU _).continuousOn)
          (fun l => continuous_torusLift_slab
            (f := fun r => covariantDerivativeWord act (B r) (u r) (l :: i :: w))
            (hU _).continuousOn) hT (fun c hc => (hcut c hc).1) (fun c hc => (hcut c hc).2)
    have hcount : (covariantDerivativeWords (j + 1)).length ≤ 4 := by
      rw [forcedWord_count_internal]
      interval_cases j <;> decide
    have hsum {f : List (Fin 2) → ℝ≥0∞} (hf : ∀ w ∈ covariantDerivativeWords (j + 1),
        f w ≤ ENNReal.ofReal (2 * T)) : ((covariantDerivativeWords (j + 1)).map f).sum ≤
          ENNReal.ofReal (8 * T) := by
      refine (List.sum_le_sum hf).trans ?_
      simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have hc : ((covariantDerivativeWords (j + 1)).length : ℝ) ≤ 4 := by exact_mod_cast hcount
      nlinarith [mul_le_mul_of_nonneg_right hc hT]
    have hFin : ENNReal.ofReal (8 * T) ≤
        ENNReal.ofReal (8 * (4 * M * C + 3)) * (1 + A ^ (j + 1)) * N := by
      have hF : 0 ≤ A.toReal := ENNReal.toReal_nonneg
      have hpoly : (1 + A.toReal) * (1 + A.toReal ^ j) ≤ 4 * (1 + A.toReal ^ (j + 1)) := by
        interval_cases j
        · simp only [pow_zero, zero_add, pow_one]; linarith
        · norm_num; nlinarith [sq_nonneg (A.toReal - 1)]
      have hmain : T ≤ (4 * M * C + 3) * (1 + A.toReal ^ (j + 1)) * N.toReal := by
        have hprod := mul_le_mul_of_nonneg_right hpoly
          (show 0 ≤ M * C * N.toReal by positivity)
        have hs : 3 * N.toReal ≤ 3 * (1 + A.toReal ^ (j + 1)) * N.toReal := by
          nlinarith [mul_nonneg (pow_nonneg hF (j + 1)) (ENNReal.toReal_nonneg (a := N))]
        dsimp only [T, L]
        linarith only [hprod, hs]
      rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_pow hF,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [hmain]
    constructor
    · exact (hsum (fun w hw => (hword w hw).1)).trans hFin
    · refine (le_trans ?_ hFin)
      let W := covariantDerivativeWords (j + 1)
      let q (w : List (Fin 2)) := (b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) *
        ‖covariantDerivativeWord act (B b) (u b) w x‖
      have hq : ∀ w, 0 ≤ q w := fun _ => mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab.le) _)
        (norm_nonneg _)
      have hmap (W' : List (List (Fin 2))) :
          ENNReal.ofReal ((W'.map q).sum) = (W'.map fun w => ENNReal.ofReal (q w)).sum := by
        induction W' with
        | nil => simp
        | cons w W' ih =>
          have hqn : 0 ≤ (W'.map q).sum := List.sum_nonneg (fun z hz => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
            exact hq v)
          simp only [List.map_cons, List.sum_cons]
          rw [ENNReal.ofReal_add (hq w) hqn, ih]
      change ENNReal.ofReal ((b - a) ^ (((j + 1 : ℕ) : ℝ) / 2) *
        (W.map fun w => ‖covariantDerivativeWord act (B b) (u b) w x‖).sum) ≤ _
      rw [← List.sum_map_mul_left]
      change ENNReal.ofReal ((W.map q).sum) ≤ _
      rw [hmap]
      exact hsum (fun w hw => ((hword w hw).2).trans (ENNReal.ofReal_le_ofReal (by linarith)))

end YangMillsGlobal.Proofs
