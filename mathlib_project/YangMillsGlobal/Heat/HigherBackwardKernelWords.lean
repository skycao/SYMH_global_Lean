/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.BackwardKernelEquation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelGradients
public import YangMillsGlobal.Heat.KernelRowBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.ReverseCurvatureWeightedEnergy

/-! # Higher backward kernel words

Scalar source differentiation for the mixed Gaussian estimate in `Yang-Mills_Global.tex`
L4734–4746, using the reversed weighted estimate of L4802–4854 on the slab in L4882–4928.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal. Reverse the scalar backward word equation on a closed positive-source slab,
retaining the curvature orders zero through the full word length in the forcing bound. -/
theorem exists_reverse_scalarWord_forcing (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      a < b → 0 < σ - b → σ - a ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → E},
        IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc a b) u →
        ∀ (v : List (Fin 2)), v.length = m →
          let U := fun r w => covariantDerivativeWord act (B (σ - r)) (u r) w
          let F := fun j r y => ((covariantDerivativeWords j).map fun w =>
            ‖covariantDerivativeWord S.bracket (B (σ - r))
              (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum
          let W := fun j r y => ((covariantDerivativeWords j).map fun w => ‖U r w y‖).sum
          ∃ G : ℝ → Torus2 → E, Continuous (fun p : Icc a b × Torus2 => G p.1 p.2) ∧
            IsClassicalSolOn (fun r f y => covLap act (B (σ - r)) f y + G r y)
              (Icc a b) (fun r => U r v) ∧
            ∀ r ∈ Ioo a b, ∀ y, ‖G r y‖ ≤
              C * ∑ j ∈ Finset.range (m + 1), F j r y * W (m - j) r y := by
  obtain ⟨C, hC, hword⟩ := hasDerivAt_covariantDerivativeWord_backward S act hLie m
  refine ⟨C, hC, ?_⟩
  intro a b σ T B hab ha hb hB u hu v hv U F W
  let A (r : ℝ) := B (σ - r)
  let flip (p : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) := (σ - p.1, p.2)
  have hflip : ContDiff ℝ (⊤ : ℕ∞) flip :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p.1 (torusProj p.2)) (Icc a b ×ˢ univ) :=
    hB.1.comp hflip.contDiffOn (fun _ hp =>
      ⟨⟨ha.trans_le (sub_le_sub_left hp.1.2 σ), (sub_le_sub_left hp.1.1 σ).trans hb⟩, hp.2⟩)
  have hab' : σ - b < σ - a := sub_lt_sub_left hab σ
  let u' (q : ℝ) := u (σ - q)
  have hmap : MapsTo flip (Icc (σ - b) (σ - a) ×ˢ (univ : Set (Fin 2 → ℝ)))
      (Icc a b ×ˢ univ) := by
    intro p hp
    exact ⟨⟨by dsimp [flip]; linarith [hp.1.2], by dsimp [flip]; linarith [hp.1.1]⟩, hp.2⟩
  have hu' : IsClassicalSolOn (fun q f y => -covLap act (B q) f y)
      (Icc (σ - b) (σ - a)) u' := by
    refine ⟨hu.1.comp hflip.contDiffOn hmap, ?_⟩
    intro q hq y
    rw [interior_Icc] at hq
    have hq' : σ - q ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨by linarith [hq.2], by linarith [hq.1]⟩
    simpa only [u', sub_sub_cancel] using (hu.2 _ hq' y).comp_const_sub σ q
  have hUs := contDiffOn_covariantDerivativeWord act hab hA hu.1 v
  let Δ (r : ℝ) (y : Torus2) := covLap act (A r) (U r v) y
  let G (r : ℝ) (y : Torus2) := derivWithin (fun q => U q v y) (Icc a b) r - Δ r y
  have hG : Continuous (fun p : Icc a b × Torus2 => G p.1 p.2) := by
    apply continuous_torusLift_slab (f := G)
    let D := Icc a b ×ˢ (univ : Set (Fin 2 → ℝ))
    let f (p : ℝ × (Fin 2 → ℝ)) := U p.1 v (torusProj p.2)
    let e : ℝ × (Fin 2 → ℝ) := (1, 0)
    have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
    have hf : ContDiffOn ℝ 1 f D := hUs.of_le (by simp)
    have htime : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        derivWithin (fun r => U r v (torusProj p.2)) (Icc a b) p.1) D := by
      have hdf : ContDiffOn ℝ 0 (fderivWithin ℝ f D) D := hf.fderivWithin hD (by simp)
      refine ((ContinuousLinearMap.apply ℝ E e).continuous.comp_continuousOn
        hdf.continuousOn).congr ?_
      intro p hp
      have hline : HasDerivAt (fun r : ℝ => (r, p.2)) e p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have hmap' : MapsTo (fun r : ℝ => (r, p.2)) (Icc a b) D :=
        fun _ h => ⟨h, mem_univ _⟩
      exact ((hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
        p.1 hline.hasDerivWithinAt hmap').derivWithin
        (uniqueDiffOn_Icc hab _ hp.1)
    have hlap (i : Fin 2) : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
        U p.1 (i :: i :: v) (torusProj p.2)) (Icc a b ×ˢ univ) :=
      (contDiffOn_covariantDerivativeWord act hab hA hu.1 (i :: i :: v)).continuousOn
    exact htime.sub (continuousOn_finsetSum _ fun i _ => hlap i)
  have hGspec (r : ℝ) (hr : r ∈ Ioo a b) (y : Torus2) :
      HasDerivAt (fun r => U r v y) (Δ r y + G r y) r ∧
        ‖G r y‖ ≤ C * ∑ j ∈ Finset.range (m + 1), F j r y * W (m - j) r y := by
    let q := σ - r
    have hq : q ∈ Ioo (σ - b) (σ - a) :=
      ⟨sub_lt_sub_left hr.2 σ, sub_lt_sub_left hr.1 σ⟩
    obtain ⟨J, hJ, hbound⟩ := hword ha hab' hb hB hu' hq v hv y
    have hD : HasDerivAt (fun r => U r v y) (Δ r y - J) r := by
      have h := hJ.comp_const_sub σ r
      rw [neg_add_rev, neg_neg, ← sub_eq_neg_add] at h
      simpa only [q, u', U, Δ, A, sub_sub_cancel] using h
    have hGJ : G r y = -J := by
      dsimp only [G]
      rw [hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self hr))]
      abel
    refine ⟨by simpa only [hGJ, sub_eq_add_neg] using hD, ?_⟩
    rw [hGJ, norm_neg]
    simpa only [q, U, F, W, u', sub_sub_cancel] using hbound
  exact ⟨G, hG, ⟨hUs, fun r hr y => (hGspec r (by simpa only [interior_Icc] using hr) y).1⟩,
    fun r hr y => (hGspec r hr y).2⟩

private theorem backwardWord_integral_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[μ] g) :
    (∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hf' : Integrable (fun x => Real.sqrt (f x) ^ 2) μ :=
    hf.congr (hf₀.mono fun _ h => (Real.sq_sqrt h).symm)
  have hg' : Integrable (fun x => Real.sqrt (g x) ^ 2) μ :=
    hg.congr (hg₀.mono fun _ h => (Real.sq_sqrt h).symm)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg (f x))
    (Eventually.of_forall fun x => Real.sqrt_nonneg (g x))
    (by simpa using (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 hf')
    (by simpa using (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).2 hg')
  simp only [Real.rpow_two] at h
  rw [integral_congr_ae (hf₀.mono fun _ h => Real.sq_sqrt h),
    integral_congr_ae (hg₀.mono fun _ h => Real.sq_sqrt h)] at h
  simpa only [Real.sqrt_eq_rpow] using h

private theorem backwardWord_interval_sqrt_mul_sqrt {b : ℝ} (hb : 0 ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b)) (hg : ContinuousOn g (Icc 0 b))
    (hf₀ : ∀ r ∈ Icc 0 b, 0 ≤ f r) (hg₀ : ∀ r ∈ Icc 0 b, 0 ≤ g r) :
    (∫ r in 0..b, Real.sqrt (f r) * Real.sqrt (g r)) ≤
      Real.sqrt (∫ r in 0..b, f r) * Real.sqrt (∫ r in 0..b, g r) := by
  simp only [intervalIntegral.integral_of_le hb]
  exact backwardWord_integral_sqrt_mul_sqrt
    (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun _ h =>
      hf₀ _ (Ioc_subset_Icc_self h)))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun _ h =>
      hg₀ _ (Ioc_subset_Icc_self h)))

/-- Internal. Close one weighted energy step from the previous dissipation and curvature control. -/
theorem backwardWord_energy_step {b C R P : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hP : 0 ≤ P) (m : ℕ) {e d g : ℝ → ℝ} {f v : ℕ → ℝ → ℝ}
    (he : ContinuousOn e (Icc 0 b)) (hd : ContinuousOn d (Icc 0 b))
    (hg : ContinuousOn g (Icc 0 b)) (hf : ∀ i, ContinuousOn (f i) (Icc 0 b))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 b))
    (he₀ : ∀ r ∈ Icc 0 b, 0 ≤ e r) (hd₀ : ∀ r ∈ Icc 0 b, 0 ≤ d r)
    (hg₀ : ∀ r ∈ Icc 0 b, 0 ≤ g r) (hf₀ : ∀ i r, r ∈ Icc 0 b → 0 ≤ f i r)
    (hgR : (∫ r in 0..b, g r) ≤ R ^ 2) (hfR : ∀ i ∈ Finset.range m, (∫ r in 0..b, f i r) ≤ R)
    (hdP : (∫ r in 0..b, d r) ≤ P) (hvP : ∀ i ∈ Finset.range m, ∀ r ∈ Icc 0 b, v i r ≤ P)
    {D : ℝ → ℝ} (hD₀ : ∀ r ∈ Icc 0 b, 0 ≤ D r)
    (hbalance : ∀ t ∈ Icc 0 b, e t + 2 * (∫ r in 0..t, D r) ≤
      (m + 1 : ℝ) * (∫ r in 0..t, d r) + 2 * C *
        (∫ r in 0..t, Real.sqrt (e r) * (Real.sqrt (g r) * Real.sqrt (d r) +
          ∑ i ∈ Finset.range m, f i r * Real.sqrt (v i r)))) :
    let A := 2 * (m + 1 : ℝ) + (2 * C * (m + 1 : ℝ)) ^ 2
    (∀ t ∈ Icc 0 b, e t ≤ A * R ^ 2 * P) ∧ (∫ r in 0..b, D r) ≤ A * R ^ 2 * P := by
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) he
  have hmax' (t : ℝ) (ht : t ∈ Icc 0 b) : e t ≤ e q := hmax ht
  let J := R * Real.sqrt P
  let M := Real.sqrt (e q)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = e q := Real.sq_sqrt (he₀ _ hq)
  have hJ2 : J ^ 2 = R ^ 2 * P := by
    dsimp only [J]
    rw [mul_pow, Real.sq_sqrt hP]
  have hP' : P ≤ J ^ 2 := by
    rw [hJ2]
    nlinarith only [mul_nonneg hP (show 0 ≤ R ^ 2 - 1 by
      nlinarith only [hR, sq_nonneg (R - 1)])]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 b) :
      e t + 2 * (∫ r in 0..t, D r) ≤ (m + 1 : ℝ) * J ^ 2 +
        (2 * C * (m + 1 : ℝ)) * M * J := by
    have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hprefix {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 b))
        (hx₀ : ∀ r ∈ Icc 0 b, 0 ≤ x r) :
        (∫ r in 0..t, x r) ≤ ∫ r in 0..b, x r :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        ((ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun _ hr => hx₀ _ (Ioc_subset_Icc_self hr)))
        (hx.intervalIntegrable_of_Icc hb)
    have hd' := (hprefix hd hd₀).trans hdP
    have hg' := (hprefix hg hg₀).trans hgR
    have hdg : (∫ r in 0..t, Real.sqrt (g r) * Real.sqrt (d r)) ≤ J := by
      refine (backwardWord_interval_sqrt_mul_sqrt ht.1 (hg.mono hsub) (hd.mono hsub)
        (fun r hr => hg₀ r (hsub hr)) (fun r hr => hd₀ r (hsub hr))).trans ?_
      have hEq : J = Real.sqrt (R ^ 2) * Real.sqrt P := by
        rw [Real.sqrt_sq (zero_le_one.trans hR)]
      rw [hEq]
      gcongr
    let X (i : ℕ) (r : ℝ) := f i r * Real.sqrt (v i r)
    have hX (i : ℕ) : ContinuousOn (X i) (Icc 0 b) := (hf i).mul (hv i).sqrt
    have hXint (i : ℕ) (hi : i ∈ Finset.range m) : (∫ r in 0..t, X i r) ≤ J := by
      have hfu := (hprefix (hf i) (hf₀ i)).trans (hfR i hi)
      calc
        _ ≤ ∫ r in 0..t, f i r * Real.sqrt P := by
          refine intervalIntegral.integral_mono_on ht.1
            ((hX i).mono hsub |>.intervalIntegrable_of_Icc ht.1)
            (((hf i).mul continuousOn_const).mono hsub |>.intervalIntegrable_of_Icc ht.1)
            (fun r hr => ?_)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hvP i hi r (hsub hr)))
            (hf₀ i r (hsub hr))
        _ ≤ J := by
          rw [intervalIntegral.integral_mul_const]
          exact mul_le_mul_of_nonneg_right hfu (Real.sqrt_nonneg _)
    let Y (r : ℝ) := Real.sqrt (g r) * Real.sqrt (d r) + ∑ i ∈ Finset.range m, X i r
    have hY : ContinuousOn Y (Icc 0 b) :=
      (hg.sqrt.mul hd.sqrt).add (continuousOn_finsetSum _ fun i _ => hX i)
    have hY₀ (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ Y r :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hf₀ i r hr) (Real.sqrt_nonneg _))
    have hYint : (∫ r in 0..t, Y r) ≤ (m + 1 : ℝ) * J := by
      dsimp only [Y]
      have hFirst : IntervalIntegrable (fun r => Real.sqrt (g r) * Real.sqrt (d r)) volume 0 t :=
        (hg.sqrt.mul hd.sqrt).mono hsub |>.intervalIntegrable_of_Icc ht.1
      have hRest : IntervalIntegrable (fun r => ∑ i ∈ Finset.range m, X i r) volume 0 t :=
        (continuousOn_finsetSum _ fun i _ => hX i).mono hsub |>.intervalIntegrable_of_Icc ht.1
      rw [intervalIntegral.integral_add hFirst hRest,
        intervalIntegral.integral_finsetSum fun i _ => (hX i).mono hsub
          |>.intervalIntegrable_of_Icc ht.1]
      have hsum := Finset.sum_le_sum (s := Finset.range m) fun i hi => hXint i hi
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      linarith only [hdg, hsum]
    have hwork : (∫ r in 0..t, Real.sqrt (e r) * Y r) ≤ M * ((m + 1 : ℝ) * J) := by
      calc
        _ ≤ ∫ r in 0..t, M * Y r := intervalIntegral.integral_mono_on ht.1
          ((he.sqrt.mul hY).mono hsub |>.intervalIntegrable_of_Icc ht.1)
          ((continuousOn_const.mul hY).mono hsub |>.intervalIntegrable_of_Icc ht.1)
          (fun r hr => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmax' r (hsub hr)))
            (hY₀ r (hsub hr)))
        _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left hYint hM
    refine (hbalance t ht).trans ?_
    change _ + 2 * C * (∫ r in 0..t, Real.sqrt (e r) * Y r) ≤ _
    calc
      _ ≤ (m + 1 : ℝ) * J ^ 2 + 2 * C * (M * ((m + 1 : ℝ) * J)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hd'.trans hP') (by positivity))
          (mul_le_mul_of_nonneg_left hwork (by positivity))
      _ = _ := by ring
  let L := 2 * C * (m + 1 : ℝ)
  have hyoung : L * M * J ≤ (M ^ 2 + L ^ 2 * J ^ 2) / 2 := by
    nlinarith only [sq_nonneg (M - L * J)]
  have hqD : 0 ≤ ∫ r in 0..q, D r := intervalIntegral.integral_nonneg hq.1
    (fun r hr => hD₀ r (Icc_subset_Icc_right hq.2 hr))
  have hqBound : M ^ 2 ≤ (2 * (m + 1 : ℝ) + L ^ 2) * J ^ 2 := by
    have h := hbound q hq
    change _ ≤ _ + L * M * J at h
    rw [← hM2] at h
    linarith only [h, hyoung, hqD]
  dsimp only
  rw [show (2 * (m + 1 : ℝ) + L ^ 2) * R ^ 2 * P =
    (2 * (m + 1 : ℝ) + L ^ 2) * J ^ 2 by rw [hJ2]; ring]
  refine ⟨fun t ht => (hmax' t ht).trans (hM2 ▸ hqBound), ?_⟩
  have h := hbound b ⟨hb, le_rfl⟩
  change _ ≤ _ + L * M * J at h
  linarith only [h, hqBound, hyoung, he₀ b ⟨hb, le_rfl⟩,
    intervalIntegral.integral_nonneg (μ := volume) hb hD₀]

/-- Internal. The normalized double time weight for a reversed source slab. -/
@[expose] noncomputable def backwardWord_weight (σ r : ℝ) : ℝ := r * (σ - r) / σ

/-- Internal. Bounds for the normalized double time weight on the source slab. -/
theorem backwardWord_weight_bounds {σ b r : ℝ} (hσ : 0 < σ) (hb : b ≤ σ)
    (hr : r ∈ Icc 0 b) :
    0 ≤ backwardWord_weight σ r ∧ backwardWord_weight σ r ≤ σ - r := by
  have hq := sub_nonneg.mpr (hr.2.trans hb)
  refine ⟨div_nonneg (mul_nonneg hr.1 hq) hσ.le, (div_le_iff₀ hσ).2 ?_⟩
  rw [mul_comm (σ - r)]
  exact mul_le_mul_of_nonneg_right (hr.2.trans hb) hq

/-- Internal. The derivative bound for a positive power of the double time weight. -/
theorem backwardWord_weight_deriv {σ r : ℝ} (hσ : 0 < σ)
    (hr : r ∈ Icc 0 σ) (m : ℕ) :
    deriv (fun q => backwardWord_weight σ q ^ (m + 1)) r ≤
      (m + 1 : ℝ) * backwardWord_weight σ r ^ m := by
  have hd : HasDerivAt (backwardWord_weight σ) ((σ - r - r) / σ) r := by
    have h₁ : HasDerivAt (fun q : ℝ => q) 1 r := hasDerivAt_id r
    have h₂ : HasDerivAt (fun q : ℝ => σ - q) (-1) r := h₁.const_sub σ
    convert (h₁.mul h₂).div_const σ using 1
    · funext q
      exact div_eq_mul_inv _ _
    · ring
  rw [(hd.fun_pow (m + 1)).deriv]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  exact mul_le_of_le_one_right
    (mul_nonneg (by positivity) (pow_nonneg (backwardWord_weight_bounds hσ le_rfl hr).1 _))
    ((div_le_iff₀ hσ).2 (by linarith [hr.1]))

private theorem backwardWord_normalized_balance (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {b σ : ℝ} (hb : 0 < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    {u G : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ}
    (hA : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hG : Continuous (fun p : Icc 0 b × Torus2 => G p.1 p.2))
    (hu : IsClassicalSolOn (fun r f y => covLap act (A r) f y + G r y) (Icc 0 b) u)
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    let W := fun r => backwardWord_weight σ r ^ j
    let En := fun r => ∫ y : Torus2, K r y * ‖u r y‖ ^ 2
    let Diss := fun r => ∫ y : Torus2, K r y * ∑ i : Fin 2, ‖covD act (A r) i (u r) y‖ ^ 2
    let Work := fun r => ∫ y : Torus2, K r y * inner ℝ (u r y) (G r y)
    W t * En t + 2 * (∫ r in 0..t, W r * Diss r) =
      W 0 * En 0 + (∫ r in 0..t, deriv W r * En r) + 2 * (∫ r in 0..t, W r * Work r) := by
  have h := doubleTimeWeighted_energy_identity act hskew (T₁ := σ) (u := u) hb hA
    (R := fun _ _ => 0) (continuous_const : Continuous (fun _ : Icc 0 b × Torus2 =>
      (0 : E →L[ℝ] E))) hG (by simpa only [zero_apply, add_zero] using hu)
    hK hKb j ht
  dsimp only at h ⊢
  simp only [sub_zero, zero_apply, zero_add] at h
  have hW : (fun r => backwardWord_weight σ r ^ j) =
      (fun r => (σ ^ j)⁻¹ * (r * (σ - r)) ^ j) := by
    funext r
    rw [backwardWord_weight, div_pow, div_eq_mul_inv, mul_comm]
  have hW' (r : ℝ) := congrFun hW r
  simp only [hW', deriv_const_mul_field', mul_assoc, intervalIntegral.integral_const_mul]
  linear_combination (σ ^ j)⁻¹ * h

private theorem backwardWord_integral_list {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (L : List ι) (f : ι → α → ℝ) (hf : ∀ i ∈ L, Integrable (f i) μ) :
    Integrable (fun x => (L.map fun i => f i x).sum) μ ∧
      (∫ x, (L.map fun i => f i x).sum ∂μ) = (L.map fun i => ∫ x, f i x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hi := hf i List.mem_cons_self
    obtain ⟨hL, heq⟩ := ih fun j hj => hf j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add hL, (integral_add hi hL).trans (congrArg (_ + ·) heq)⟩

private theorem backwardWord_intervalIntegral_list {ι : Type*} {t : ℝ} (ht : 0 ≤ t)
    (L : List ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ L, IntervalIntegrable (f i) volume 0 t) :
    (∫ r in 0..t, (L.map fun i => f i r).sum) =
      (L.map fun i => ∫ r in 0..t, f i r).sum := by
  simp only [intervalIntegral.integral_of_le ht]
  exact (backwardWord_integral_list L f (fun i hi => (hf i hi).1)).2

/-- Internal. A finite sum of continuous functions is continuous. -/
theorem backwardWord_continuous_list {ι α : Type*} [TopologicalSpace α]
    (L : List ι) {f : ι → α → ℝ} (hf : ∀ i ∈ L, Continuous (f i)) :
    Continuous (fun x => (L.map fun i => f i x).sum) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih => exact (hf i List.mem_cons_self).add (ih fun j hj =>
      hf j (List.mem_cons_of_mem i hj))

/-- Internal. Spatial integration preserves continuity on a closed time slab. -/
theorem backwardWord_continuous_row {b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc 0 b × Torus2 => f p.1 p.2)) :
    ContinuousOn (fun r => ∫ y, f r y) (Icc 0 b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun r : Icc 0 b => ∫ y, f r y)
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := (volume : Measure Torus2)) (s := univ) (f := fun (r : Icc 0 b) y => f r y)
    hf isCompact_univ

private theorem backwardWord_integrable_slice {b : ℝ} {f : ℝ → Torus2 → ℝ}
    (hf : Continuous (fun p : Icc 0 b × Torus2 => f p.1 p.2))
    {r : ℝ} (hr : r ∈ Icc 0 b) : Integrable (f r) :=
  (hf.comp ((continuous_const (y := (⟨r, hr⟩ : Icc 0 b))).prodMk continuous_id))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem backwardWord_sum_dissipation (L : List (List (Fin 2)))
    (f : List (Fin 2) → ℝ) :
    (L.map fun w => ∑ i : Fin 2, f (i :: w)).sum =
      ((L.flatMap fun w => [0 :: w, 1 :: w]).map f).sum := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [Fin.sum_univ_two] at ih
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_two, ih]

private theorem backwardWord_count (m : ℕ) : (covariantDerivativeWords m).length = 2 ^ m := by
  have h (L : List (List (Fin 2))) : (L.flatMap fun w => [0 :: w, 1 :: w]).length =
      2 * L.length := by
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih,
        Nat.mul_succ]
      omega
  induction m with
  | zero => rfl
  | succ m ih => rw [covariantDerivativeWords, h, ih, pow_succ, Nat.mul_comm]

omit [InnerProductSpace ℝ 𝔤] in
/-- Internal. Heat-weighted squared energy of all spatial words of a fixed length. -/
@[expose] noncomputable def backwardWord_energy (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : ℝ → Torus2 → OneFormVal 𝔤) (u : ℝ → Torus2 → E) (K : ℝ → Torus2 → ℝ)
    (j : ℕ) (r : ℝ) : ℝ :=
  ∫ y, K r y * covariantWordEnergy act (A r) (u r) j y

/-- Internal. Sum the double-weighted energy identity over a full word order. -/
theorem backwardWord_sum_balance (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {b σ : ℝ} (hb : 0 < b) {A : ℝ → Torus2 → OneFormVal 𝔤}
    {u : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ} (j : ℕ)
    {G : List (Fin 2) → ℝ → Torus2 → E}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hG : ∀ w ∈ covariantDerivativeWords j,
      Continuous (fun p : Icc 0 b × Torus2 => G w p.1 p.2))
    (hsol : ∀ w ∈ covariantDerivativeWords j,
      IsClassicalSolOn (fun r f y => covLap act (A r) f y + G w r y) (Icc 0 b)
        (fun r => covariantDerivativeWord act (A r) (u r) w))
    (hK : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hKb : ∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    let W := fun r => backwardWord_weight σ r ^ j
    let En := backwardWord_energy act A u K
    let Work := fun r => ∫ y, K r y * ((covariantDerivativeWords j).map fun w =>
      inner ℝ (covariantDerivativeWord act (A r) (u r) w y) (G w r y)).sum
    W t * En j t + 2 * (∫ r in 0..t, W r * En (j + 1) r) =
      W 0 * En j 0 + (∫ r in 0..t, deriv W r * En j r) + 2 * (∫ r in 0..t, W r * Work r) := by
  dsimp only
  let L := covariantDerivativeWords j
  let W (r : ℝ) := backwardWord_weight σ r ^ j
  let U (w : List (Fin 2)) (r : ℝ) := covariantDerivativeWord act (A r) (u r) w
  let e (w : List (Fin 2)) (r : ℝ) (y : Torus2) := K r y * ‖U w r y‖ ^ 2
  let d (w : List (Fin 2)) (r : ℝ) (y : Torus2) := K r y * ∑ i : Fin 2, ‖U (i :: w) r y‖ ^ 2
  let g (w : List (Fin 2)) (r : ℝ) (y : Torus2) := K r y * inner ℝ (U w r y) (G w r y)
  have hUc (w : List (Fin 2)) : Continuous (fun p : Icc 0 b × Torus2 => U w p.1 p.2) :=
    continuous_torusLift_slab (f := U w)
      (contDiffOn_covariantDerivativeWord act hb hA hu w).continuousOn
  have hKc : Continuous (fun p : Icc 0 b × Torus2 => K p.1 p.2) :=
    continuous_torusLift_slab (f := K) hK.continuousOn
  have he (w : List (Fin 2)) : Continuous (fun p : Icc 0 b × Torus2 => e w p.1 p.2) :=
    hKc.mul ((hUc w).norm.pow 2)
  have hd (w : List (Fin 2)) : Continuous (fun p : Icc 0 b × Torus2 => d w p.1 p.2) :=
    hKc.mul (continuous_finsetSum _ fun i _ => (hUc (i :: w)).norm.pow 2)
  have hg (w : List (Fin 2)) (hw : w ∈ L) :
      Continuous (fun p : Icc 0 b × Torus2 => g w p.1 p.2) :=
    hKc.mul ((hUc w).inner (hG w hw))
  have hW : ContDiff ℝ 1 W :=
    ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const σ).pow j
  have hcombine (f : List (Fin 2) → ℝ → Torus2 → ℝ)
      (hf : ∀ w ∈ L, Continuous (fun p : Icc 0 b × Torus2 => f w p.1 p.2))
      (r : ℝ) (hr : r ∈ Icc 0 b) :
      (∫ y, (L.map fun w => f w r y).sum) = (L.map fun w => ∫ y, f w r y).sum :=
    (backwardWord_integral_list L (fun w => f w r) (fun w hw =>
      backwardWord_integrable_slice (hf w hw) hr)).2
  have hE (r : ℝ) (hr : r ∈ Icc 0 b) : backwardWord_energy act A u K j r =
      (L.map fun w => ∫ y, e w r y).sum := by
    rw [← hcombine e (fun w _ => he w) r hr]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [covariantWordEnergy, e, L, U, List.sum_map_mul_left])
  have hD (r : ℝ) (hr : r ∈ Icc 0 b) : backwardWord_energy act A u K (j + 1) r =
      (L.map fun w => ∫ y, d w r y).sum := by
    rw [← hcombine d (fun w _ => hd w) r hr]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [covariantWordEnergy, covariantDerivativeWords, d, L, U,
        List.sum_map_mul_left]
      exact congrArg (K r y * ·) (backwardWord_sum_dissipation (covariantDerivativeWords j)
        (fun w => ‖U w r y‖ ^ 2)).symm)
  have hG' (r : ℝ) (hr : r ∈ Icc 0 b) :
      (∫ y, K r y * (L.map fun w => inner ℝ (U w r y) (G w r y)).sum) =
        (L.map fun w => ∫ y, g w r y).sum := by
    rw [← hcombine g hg r hr]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [g, List.sum_map_mul_left])
  have hsum (f : List (Fin 2) → ℝ → Torus2 → ℝ)
      (hf : ∀ w ∈ L, Continuous (fun p : Icc 0 b × Torus2 => f w p.1 p.2))
      {Q : ℝ → ℝ} (hQ : Continuous Q) :
      (∫ r in 0..t, Q r * (L.map fun w => ∫ y, f w r y).sum) =
        (L.map fun w => ∫ r in 0..t, Q r * ∫ y, f w r y).sum := by
    simp only [← List.sum_map_mul_left]
    exact backwardWord_intervalIntegral_list ht.1 L _ fun w hw =>
      (hQ.continuousOn.mul (backwardWord_continuous_row (hf w hw))).mono
        (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1
  have hsumE := hsum e (fun w _ => he w) hW.continuous_deriv_one
  have hsumD := hsum d (fun w _ => hd w) hW.continuous
  have hsumG := hsum g hg hW.continuous
  have heq (w : List (Fin 2)) (hw : w ∈ L) :
      W t * (∫ y, e w t y) + 2 * (∫ r in 0..t, W r * ∫ y, d w r y) =
      W 0 * (∫ y, e w 0 y) + (∫ r in 0..t, deriv W r * ∫ y, e w r y) +
        2 * (∫ r in 0..t, W r * ∫ y, g w r y) :=
    backwardWord_normalized_balance act hskew hb (hA.of_le (by simp)) (hG w hw)
      (hsol w hw) hK hKb j ht
  change W t * _ + 2 * (∫ r in 0..t, W r * _) =
    W 0 * _ + (∫ r in 0..t, deriv W r * _) + 2 * (∫ r in 0..t, W r * _)
  rw [hE t ht, hE 0 ⟨le_rfl, hb.le⟩]
  have hc {z z' : ℝ → ℝ} (hz : ∀ r ∈ Icc 0 b, z r = z' r) (Q : ℝ → ℝ) :
      (∫ r in 0..t, Q r * z r) = ∫ r in 0..t, Q r * z' r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro r hr
    exact congrArg (Q r * ·) (hz r (Icc_subset_Icc_right ht.2 hr))
  rw [hc hD W, hc hE (deriv W), hc hG' W, hsumE, hsumD, hsumG]
  simp only [← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  exact List.map_congr_left heq

private theorem backwardWord_list_norm_le {ι : Type*} (L : List ι) (f : ι → ℝ)
    {M : ℝ} (h : ∀ w ∈ L, f w ≤ M) : (L.map f).sum ≤ (L.length : ℝ) * M := by
  have := List.sum_le_sum (g := fun _ => M) h
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using this

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. Bound the summed work by the energies of the participating orders. -/
theorem backwardWord_work_le (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (K : Torus2 → ℝ) (j : ℕ)
    (hk : Continuous K) (hk₀ : ∀ y, 0 ≤ K y) {G : List (Fin 2) → Torus2 → E}
    (hg : ∀ w ∈ covariantDerivativeWords j, Continuous (G w))
    (hU : ∀ w, Continuous (covariantDerivativeWord act A u w)) {C : ℝ} (hC : 0 ≤ C)
    {c : ℕ → ℝ} (hc₀ : ∀ i, 0 ≤ c i)
    (hG : ∀ w ∈ covariantDerivativeWords j, ∀ y, ‖G w y‖ ≤
      C * ∑ i ∈ Finset.range (j + 1), c i *
        ((covariantDerivativeWords (j - i)).map fun w =>
          ‖covariantDerivativeWord act A u w y‖).sum) :
    let U := covariantDerivativeWord act A u
    let E₀ := covariantWordEnergy act A u
    let E₁ := fun i => ∫ y, K y * E₀ i y
    (∫ y, K y * ((covariantDerivativeWords j).map fun w => inner ℝ (U w y) (G w y)).sum) ≤
      (C * (2 : ℝ) ^ j * (2 : ℝ) ^ j) *
        ∑ i ∈ Finset.range (j + 1), c i * (Real.sqrt (E₁ j) * Real.sqrt (E₁ (j - i))) := by
  dsimp only
  let N : ℝ := 2 ^ j
  let L := covariantDerivativeWords j
  let U := covariantDerivativeWord act A u
  let Q := covariantWordEnergy act A u
  let P (i : ℕ) (y : Torus2) := K y * Q i y
  let W (i : ℕ) (y : Torus2) := Real.sqrt (P j y) * Real.sqrt (P (j - i) y)
  have hP (i : ℕ) : Continuous (P i) := hk.mul
    (backwardWord_continuous_list (covariantDerivativeWords i) fun w _ => (hU w).norm.pow 2)
  have hPint (i : ℕ) : Integrable (P i) :=
    (hP i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP₀ (i : ℕ) (y : Torus2) : 0 ≤ P i y :=
    mul_nonneg (hk₀ y) (covariantWordEnergy_nonneg act A u i y)
  have hWc (i : ℕ) : Continuous (fun y => c i * W i y) :=
    continuous_const.mul ((hP j).sqrt.mul (hP (j - i)).sqrt)
  have hworkc : Continuous (fun y => K y * (L.map fun w => inner ℝ (U w y) (G w y)).sum) :=
    hk.mul (backwardWord_continuous_list L fun w hw => (hU w).inner (hg w hw))
  change _ ≤ (C * N * N) * ∑ i ∈ Finset.range (j + 1), c i *
    (Real.sqrt (∫ y, P j y) * Real.sqrt (∫ y, P (j - i) y))
  calc
    _ ≤ ∫ y, (C * N * N) * ∑ i ∈ Finset.range (j + 1), c i * W i y := by
      refine integral_mono (hworkc.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.mul (continuous_finsetSum _ fun i _ => hWc i))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun y => ?_)
      let X (i : ℕ) := Real.sqrt (Q i y)
      let F := ∑ i ∈ Finset.range (j + 1), c i * X (j - i)
      have hX (w : List (Fin 2)) : ‖U w y‖ ≤ X w.length :=
        Real.le_sqrt_of_sq_le (norm_sq_covariantDerivativeWord_le_energy act A u y w)
      have hX₀ (i : ℕ) : 0 ≤ X i := Real.sqrt_nonneg _
      have hsum (i : ℕ) : ((covariantDerivativeWords (j - i)).map fun w => ‖U w y‖).sum ≤
          N * X (j - i) := calc
        _ ≤ ((covariantDerivativeWords (j - i)).length : ℝ) * X (j - i) := by
          apply backwardWord_list_norm_le
          intro w hw
          simpa only [mem_covariantDerivativeWords_iff.mp hw] using hX w
        _ ≤ _ := by
          rw [backwardWord_count, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le j i)) (hX₀ _)
      have hinner (w : List (Fin 2)) (hw : w ∈ L) : inner ℝ (U w y) (G w y) ≤
          C * X j * N * F := by
        have hg' : ‖G w y‖ ≤ C * (N * F) := by
          refine (hG w hw y).trans (mul_le_mul_of_nonneg_left ?_ hC)
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          simpa only [mul_left_comm N] using mul_le_mul_of_nonneg_left (hsum i) (hc₀ i)
        calc
          _ ≤ ‖U w y‖ * ‖G w y‖ := real_inner_le_norm _ _
          _ ≤ X j * (C * (N * F)) := mul_le_mul
            (by simpa only [mem_covariantDerivativeWords_iff.mp hw] using hX w) hg'
            (norm_nonneg _) (hX₀ _)
          _ = _ := by ring
      have htotal := backwardWord_list_norm_le L (fun w => inner ℝ (U w y) (G w y)) hinner
      have hW (i : ℕ) : W i y = K y * (X j * X (j - i)) := by
        simp only [W, P, Real.sqrt_mul (hk₀ y), ← mul_assoc, X]
        rw [mul_right_comm (Real.sqrt (K y)) (X j), Real.mul_self_sqrt (hk₀ y)]
      calc
        _ ≤ K y * (N * (C * X j * N * F)) := by
          simpa only [L, backwardWord_count, Nat.cast_pow, Nat.cast_ofNat] using
            mul_le_mul_of_nonneg_left htotal (hk₀ y)
        _ = (C * N * N) * ∑ i ∈ Finset.range (j + 1), c i * W i y := by
          dsimp only [F]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hW]
          ring
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ =>
        (hWc i).integrable_of_hasCompactSupport (.of_compactSpace _)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (backwardWord_integral_sqrt_mul_sqrt (hPint j)
        (hPint (j - i)) (Eventually.of_forall (hP₀ j)) (Eventually.of_forall (hP₀ (j - i)))) (hc₀ i)

/-- Internal. Distribute the double weight across the curvature work terms. -/
theorem backwardWord_weight_work_le {L q : ℝ} (hL : 0 ≤ L) (hLq : L ≤ q)
    (m : ℕ) {c e : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) :
    let j := m + 1
    let X := fun i => L ^ i * e i
    L ^ j * (∑ i ∈ Finset.range (j + 1), c i *
      (Real.sqrt (e j) * Real.sqrt (e (j - i)))) ≤
      Real.sqrt (X j) *
        (Real.sqrt (q * c 0 ^ 2) * Real.sqrt (L ^ m * e j) +
          ∑ i ∈ Finset.range (m + 1), Real.sqrt (q ^ (i + 1)) * c (i + 1) *
            Real.sqrt (X (j - (i + 1)))) := by
  intro j X
  have hq := hL.trans hLq
  have hL' : 0 ≤ L ^ j := pow_nonneg hL _
  have hre (i : ℕ) : L ^ j * (c i * (Real.sqrt (e j) * Real.sqrt (e (j - i)))) =
      Real.sqrt (X j) * (c i * Real.sqrt (L ^ j * e (j - i))) := by
    simp only [X, Real.sqrt_mul hL']
    calc
      _ = (Real.sqrt (L ^ j) * Real.sqrt (L ^ j)) *
          (c i * (Real.sqrt (e j) * Real.sqrt (e (j - i)))) := by
        rw [Real.mul_self_sqrt hL']
      _ = _ := by ring
  simp_rw [Finset.mul_sum, hre]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [show j + 1 = (m + 1) + 1 by rfl, Finset.sum_range_succ', add_comm]
  apply add_le_add
  · rw [Nat.sub_zero, show L ^ j * e j = L * (L ^ m * e j) by
      dsimp only [j]; rw [pow_succ']; ring, Real.sqrt_mul hL,
      Real.sqrt_mul hq, Real.sqrt_sq (hc 0), ← mul_assoc, mul_comm (c 0) (Real.sqrt L)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hLq) (hc 0)) (Real.sqrt_nonneg _)
  · apply Finset.sum_le_sum
    intro i hi
    have hij : i + 1 ≤ j := by dsimp only [j]; exact Finset.mem_range.mp hi
    have heq : L ^ j * e (j - (i + 1)) = L ^ (i + 1) * X (j - (i + 1)) := by
      dsimp only [X]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hij]
    rw [heq, Real.sqrt_mul (pow_nonneg hL _), ← mul_assoc, mul_comm (c (i + 1))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (pow_le_pow_left₀ hL hLq _)) (hc _)) (Real.sqrt_nonneg _)

/-- Internal. Smoothness of the reflected connection on a positive-source slab. -/
theorem backwardWord_connection (S : YMHSetting n 𝔤 V) {b σ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hb : b < σ) (hσ : σ ≤ T) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => B (σ - p.1) (torusProj p.2)) (Icc 0 b ×ˢ univ) :=
  hB.1.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hp => ⟨⟨sub_pos.mpr (hp.1.2.trans_lt hb), (sub_le_self _ hp.1.1).trans hσ⟩,
      hp.2⟩)

/-- Internal. Continuity of the heat-weighted word energy. -/
theorem backwardWord_energy_continuous (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {b : ℝ} (hb : 0 < b) {A : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    {K : ℝ → Torus2 → ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => u p.1 (torusProj p.2))
      (Icc 0 b ×ˢ univ))
    (hK : Continuous (fun p : Icc 0 b × Torus2 => K p.1 p.2)) (j : ℕ) :
    ContinuousOn (backwardWord_energy act A u K j) (Icc 0 b) :=
  backwardWord_continuous_row (hK.mul
    (backwardWord_continuous_list (covariantDerivativeWords j) fun w _ =>
      (continuous_torusLift_slab (f := fun r => covariantDerivativeWord act (A r) (u r) w)
        (contDiffOn_covariantDerivativeWord act hb hA hu w).continuousOn).norm.pow 2))

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] in
/-- Internal. Nonnegativity of the word energy for a nonnegative heat weight. -/
theorem backwardWord_energy_nonneg (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E} {K : ℝ → Torus2 → ℝ}
    (j : ℕ) {r : ℝ} (hK : ∀ y, 0 ≤ K r y) : 0 ≤ backwardWord_energy act A u K j r :=
  integral_nonneg fun y => mul_nonneg (hK y) (covariantWordEnergy_nonneg act (A r) (u r) j y)

private theorem exists_backwardWord_energy_step (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < b → b < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → E},
      IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc 0 b) u →
      ∀ {K : ℝ → Torus2 → ℝ},
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ) →
      (∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r) →
      (∀ r ∈ Icc 0 b, ∀ y, 0 ≤ K r y) →
      ∀ {c : ℕ → ℝ → ℝ}, (∀ i, ContinuousOn (c i) (Icc 0 b)) →
      (∀ i r, r ∈ Icc 0 b → 0 ≤ c i r) →
      (∀ i r, r ∈ Icc 0 b → ∀ y, ((covariantDerivativeWords i).map fun w =>
        ‖covariantDerivativeWord S.bracket (B (σ - r))
          (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum ≤ c i r) →
      let A := fun r => B (σ - r)
      let L := backwardWord_weight σ
      let En := backwardWord_energy act A u K
      let X := fun j r => L r ^ j * En j r
      let D := fun j r => L r ^ j * En (j + 1) r
      let g := fun r => (σ - r) * c 0 r ^ 2
      let f := fun i r => Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r
      ∀ t ∈ Icc 0 b, X (m + 1) t + 2 * (∫ r in 0..t, D (m + 1) r) ≤
        (m + 1 : ℝ) * (∫ r in 0..t, D m r) + 2 * C *
          (∫ r in 0..t, Real.sqrt (X (m + 1) r) *
            (Real.sqrt (g r) * Real.sqrt (D m r) + ∑ i ∈ Finset.range (m + 1),
              f i r * Real.sqrt (X (m + 1 - (i + 1)) r))) := by
  obtain ⟨C, hC, hforce⟩ := exists_reverse_scalarWord_forcing S act hLie (m + 1)
  let C' := C * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1)
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c hc hc₀ hcurv A L En X D g f t ht
  have hA := backwardWord_connection S hB hbσ hσT
  have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
  let j := m + 1
  let W (r : ℝ) := L r ^ j
  let U (w : List (Fin 2)) (r : ℝ) := covariantDerivativeWord act (A r) (u r) w
  let words := covariantDerivativeWords j
  classical
  choose G hGc hGsol hGnorm using fun w (hw : w ∈ words) =>
    hforce (a := 0) hb (sub_pos.mpr hbσ) (by simpa only [sub_zero] using hσT) hB
      hu w (mem_covariantDerivativeWords_iff.mp hw)
  let F (w : List (Fin 2)) := if hw : w ∈ words then G w hw else fun _ _ => 0
  have hFc (w : List (Fin 2)) (hw : w ∈ words) :
      Continuous (fun p : Icc 0 b × Torus2 => F w p.1 p.2) := by
    simpa [F, hw] using hGc w hw
  have hFsol (w : List (Fin 2)) (hw : w ∈ words) :
      IsClassicalSolOn (fun r f y => covLap act (A r) f y + F w r y) (Icc 0 b) (U w) := by
    simpa [F, hw] using hGsol w hw
  let Work (r : ℝ) := ∫ y, K r y * (words.map fun w => inner ℝ (U w r y) (F w r y)).sum
  have hU (w : List (Fin 2)) : Continuous (fun p : Icc 0 b × Torus2 => U w p.1 p.2) :=
    continuous_torusLift_slab (f := U w)
      (contDiffOn_covariantDerivativeWord act hb hA hu.1 w).continuousOn
  have hWork : ContinuousOn Work (Icc 0 b) := backwardWord_continuous_row
    (hKc.mul (backwardWord_continuous_list words fun w hw => (hU w).inner (hFc w hw)))
  have hEn (i : ℕ) : ContinuousOn (En i) (Icc 0 b) :=
    backwardWord_energy_continuous act hb hA hu.1 hKc i
  have hL : ContDiff ℝ 1 L := (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const σ
  have hW : ContDiff ℝ 1 W := hL.pow j
  have hn (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ En i r :=
    backwardWord_energy_nonneg act i (hK₀ r hr)
  have hwork (r : ℝ) (hr : r ∈ Ioo 0 b) : Work r ≤ C' *
      ∑ i ∈ Finset.range (j + 1), c i r * (Real.sqrt (En j r) * Real.sqrt (En (j-i) r)) := by
    let incl (y : Torus2) : Icc 0 b × Torus2 := (⟨r, Ioo_subset_Icc_self hr⟩, y)
    have hIncl : Continuous incl := continuous_const.prodMk continuous_id
    apply backwardWord_work_le act (A r) (u r) (K r) j (hKc.comp hIncl)
      (hK₀ r (Ioo_subset_Icc_self hr)) (fun w hw => (hFc w hw).comp hIncl)
      (fun w => (hU w).comp hIncl) hC.le (fun i => hc₀ i r (Ioo_subset_Icc_self hr))
    intro w hw y
    have h' := hGnorm w hw r hr y
    simp only at h'
    have hw' : w ∈ words := hw
    have hFw : F w = G w hw := by simp [F, hw']
    rw [hFw]
    refine h'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hC.le)
    exact mul_le_mul_of_nonneg_right (hcurv i r (Ioo_subset_Icc_self hr) y)
      (List.sum_nonneg (by simp))
  have hbal := backwardWord_sum_balance act hskew (σ := σ) hb j hA hu.1 hFc hFsol hK hKb ht
  change X j t + 2 * (∫ r in 0..t, D j r) = W 0 * En j 0 +
    (∫ r in 0..t, deriv W r * En j r) + 2 * (∫ r in 0..t, W r * Work r) at hbal
  have hW0 : W 0 = 0 := by simp [W, L, backwardWord_weight, j]
  rw [hW0, zero_mul, zero_add] at hbal
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have hDc : ContinuousOn (D m) (Icc 0 b) := hL.continuous.continuousOn.pow m |>.mul (hEn j)
  have hXc (i : ℕ) : ContinuousOn (X i) (Icc 0 b) :=
    hL.continuous.continuousOn.pow i |>.mul (hEn i)
  have hgc : ContinuousOn g (Icc 0 b) :=
    (continuous_const.sub continuous_id).continuousOn.mul ((hc 0).pow 2)
  have hfc (i : ℕ) : ContinuousOn (f i) (Icc 0 b) :=
    ((continuous_const.sub continuous_id).pow (i + 1)).continuousOn.sqrt.mul (hc (i + 1))
  have hderiv : (∫ r in 0..t, deriv W r * En j r) ≤
      (m + 1 : ℝ) * (∫ r in 0..t, D m r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1
      ((hW.continuous_deriv_one.continuousOn.mul (hEn j)).mono hsub
        |>.intervalIntegrable_of_Icc ht.1)
      ((hDc.const_mul _).mono hsub |>.intervalIntegrable_of_Icc ht.1)
    intro r hr
    change deriv W r * En j r ≤ (m + 1 : ℝ) * (L r ^ m * En j r)
    simpa only [W, L, j, mul_assoc] using mul_le_mul_of_nonneg_right
      (backwardWord_weight_deriv (hb.trans hbσ) ⟨hr.1, hr.2.trans (ht.2.trans hbσ.le)⟩ m)
      (hn j r (hsub hr))
  let R (r : ℝ) := Real.sqrt (X j r) * (Real.sqrt (g r) * Real.sqrt (D m r) +
    ∑ i ∈ Finset.range (m + 1), f i r * Real.sqrt (X (j - (i + 1)) r))
  have hRc : ContinuousOn R (Icc 0 b) := (hXc j).sqrt.mul ((hgc.sqrt.mul hDc.sqrt).add
    (continuousOn_finsetSum _ fun i _ => (hfc i).mul (hXc (j - (i + 1))).sqrt))
  have hworkInt : (∫ r in 0..t, W r * Work r) ≤ C' * (∫ r in 0..t, R r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      ((hW.continuous.continuousOn.mul hWork).mono hsub |>.intervalIntegrable_of_Icc ht.1)
      ((hRc.const_mul C').mono hsub |>.intervalIntegrable_of_Icc ht.1)
    intro r hr
    have hr' : r ∈ Ioo 0 b := ⟨hr.1, hr.2.trans_le ht.2⟩
    have hL' := backwardWord_weight_bounds (hb.trans hbσ) hbσ.le (Ioo_subset_Icc_self hr')
    calc
      _ ≤ W r * (C' * ∑ i ∈ Finset.range (j + 1), c i r *
          (Real.sqrt (En j r) * Real.sqrt (En (j - i) r))) :=
        mul_le_mul_of_nonneg_left (hwork r hr') (pow_nonneg hL'.1 _)
      _ ≤ C' * R r := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (backwardWord_weight_work_le hL'.1 hL'.2 m
          (e := fun i => En i r) (fun i => hc₀ i r (Ioo_subset_Icc_self hr'))) hC'.le
  change X j t + 2 * (∫ r in 0..t, D j r) ≤ (m + 1 : ℝ) *
    (∫ r in 0..t, D m r) + 2 * C' * (∫ r in 0..t, R r)
  linarith only [hbal, hderiv, hworkInt]

/-- The normalized double weight yields one factor of the curvature control at each order
after taking square roots. The order-zero balance has no reaction term. -/
private theorem exists_reverse_scalarWord_weighted_energy (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < b → b < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      ∀ {u : ℝ → Torus2 → E},
      IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc 0 b) u →
      ∀ {K : ℝ → Torus2 → ℝ},
      ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ) →
      (∀ r ∈ Ioo 0 b, ∀ y, HasDerivAt (fun p => K p y) (-flatLap (K r) y) r) →
      (∀ r ∈ Icc 0 b, ∀ y, 0 ≤ K r y) →
      ∀ {c : ℕ → ℝ → ℝ}, (∀ i, ContinuousOn (c i) (Icc 0 b)) →
      (∀ i r, r ∈ Icc 0 b → 0 ≤ c i r) →
      (∀ i r, r ∈ Icc 0 b → ∀ y, ((covariantDerivativeWords i).map fun w =>
        ‖covariantDerivativeWord S.bracket (B (σ - r))
          (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum ≤ c i r) →
      ∀ {R : ℝ}, 1 ≤ R → (∫ r in 0..b, (σ - r) * c 0 r ^ 2) ≤ R ^ 2 →
      (∀ i < m, (∫ r in 0..b, Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r) ≤ R) →
      let En := backwardWord_energy act (fun r => B (σ - r)) u K
      ∀ j ≤ m,
        (∀ t ∈ Icc 0 b, backwardWord_weight σ t ^ j * En j t ≤ C * R ^ (2 * m) * En 0 0) ∧
        (∫ r in 0..b, backwardWord_weight σ r ^ j * En (j + 1) r) ≤ C * R ^ (2 * m) * En 0 0 := by
  induction m with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c _hc _hc₀ _hcurv R _hR _hg _hf En j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    have hA := backwardWord_connection S hB hbσ hσT
    have hbal (t : ℝ) (ht : t ∈ Icc 0 b) : En 0 t + 2 * (∫ r in 0..t, En 1 r) = En 0 0 := by
      have h := backwardWord_sum_balance act hskew (σ := σ) hb 0 hA hu.1
        (G := fun _ _ _ => 0) (fun _ _ => continuous_const) (fun w hw => by
          have hw' := mem_covariantDerivativeWords_iff.mp hw
          have : w = [] := List.length_eq_zero_iff.mp hw'
          subst w
          simpa only [add_zero, covariantDerivativeWord] using hu) hK hKb ht
      simpa only [pow_zero, one_mul, deriv_const, zero_mul, inner_zero_right, List.map_const',
        List.sum_replicate, nsmul_zero, mul_zero, integral_zero, intervalIntegral.integral_zero,
        add_zero, Nat.zero_add] using h
    have hn (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ En j t :=
      backwardWord_energy_nonneg act j (hK₀ t ht)
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul]
    refine ⟨fun t ht => ?_, ?_⟩
    · have hi : 0 ≤ ∫ r in 0..t, En 1 r := intervalIntegral.integral_nonneg ht.1
        (fun r hr => hn 1 r (Icc_subset_Icc_right ht.2 hr))
      linarith only [hbal t ht, hi]
    · have hb' : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
      linarith only [hbal b hb', hn 0 b hb', hn 0 0 ⟨le_rfl, hb.le⟩]
  | succ m ih =>
    obtain ⟨C, hC, hprev⟩ := ih
    obtain ⟨D, hD, hstep⟩ := exists_backwardWord_energy_step S act hLie hskew m
    let J := 2 * ((m + 1 : ℕ) + 1 : ℝ) + (2 * D * ((m + 1 : ℕ) + 1 : ℝ)) ^ 2
    have hJ : 1 ≤ J := by
      dsimp only [J]
      push_cast
      nlinarith only [sq_nonneg (2 * D * ((m : ℝ) + 1 + 1)), Nat.cast_nonneg (α := ℝ) m]
    refine ⟨J * C, mul_pos (zero_lt_one.trans_le hJ) hC, ?_⟩
    intro b σ T B hb hbσ hσT hB u hu K hK hKb hK₀ c hc hc₀ hcurv R hR hg hf En j hj
    let X (j : ℕ) (r : ℝ) := backwardWord_weight σ r ^ j * En j r
    let V (j : ℕ) (r : ℝ) := backwardWord_weight σ r ^ j * En (j + 1) r
    let P := C * R ^ (2 * m) * En 0 0
    have hEn₀ : 0 ≤ En 0 0 := backwardWord_energy_nonneg act 0 (hK₀ 0 ⟨le_rfl, hb.le⟩)
    have hP : 0 ≤ P := mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hR) _)) hEn₀
    have hprev' {i : ℕ} (hi : i ≤ m) :
        (∀ t ∈ Icc 0 b, X i t ≤ P) ∧ (∫ r in 0..b, V i r) ≤ P :=
      hprev hb hbσ hσT hB hu hK hKb hK₀ hc hc₀ hcurv hR hg
        (fun i hi => hf i (Nat.lt_succ_of_lt hi)) i hi
    have hJconv : J * R ^ 2 * P = (J * C) * R ^ (2 * (m + 1)) * En 0 0 := by
      dsimp only [P]
      rw [Nat.mul_succ, pow_add]
      ring
    change (∀ t ∈ Icc 0 b, X j t ≤ (J * C) * R ^ (2 * (m + 1)) * En 0 0) ∧
      (∫ r in 0..b, V j r) ≤ (J * C) * R ^ (2 * (m + 1)) * En 0 0
    rw [← hJconv]
    by_cases hj' : j ≤ m
    · have hJR : 1 ≤ J * R ^ 2 := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hR)
      have hP' : P ≤ J * R ^ 2 * P := le_mul_of_one_le_left hP hJR
      exact ⟨fun t ht => ((hprev' hj').1 t ht).trans hP', (hprev' hj').2.trans hP'⟩
    have hjeq : j = m + 1 := by omega
    subst j
    have hA := backwardWord_connection S hB hbσ hσT
    have hKc := continuous_torusLift_slab (f := K) hK.continuousOn
    have hE (i : ℕ) : ContinuousOn (En i) (Icc 0 b) :=
      backwardWord_energy_continuous act hb hA hu.1 hKc i
    have hW : Continuous (backwardWord_weight σ) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).div_const σ
    have hX (i : ℕ) : ContinuousOn (X i) (Icc 0 b) := hW.continuousOn.pow i |>.mul (hE i)
    have hV (i : ℕ) : ContinuousOn (V i) (Icc 0 b) := hW.continuousOn.pow i |>.mul (hE (i + 1))
    have hX₀ (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ X i r :=
      mul_nonneg (pow_nonneg (backwardWord_weight_bounds (hb.trans hbσ) hbσ.le hr).1 _)
        (backwardWord_energy_nonneg act i (hK₀ r hr))
    have hV₀ (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ V i r :=
      mul_nonneg (pow_nonneg (backwardWord_weight_bounds (hb.trans hbσ) hbσ.le hr).1 _)
        (backwardWord_energy_nonneg act (i + 1) (hK₀ r hr))
    have hgc : ContinuousOn (fun r => (σ - r) * c 0 r ^ 2) (Icc 0 b) :=
      (continuous_const.sub continuous_id).continuousOn.mul ((hc 0).pow 2)
    have hfc (i : ℕ) : ContinuousOn (fun r => Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r)
        (Icc 0 b) := ((continuous_const.sub continuous_id).pow (i + 1)).continuousOn.sqrt.mul
      (hc (i + 1))
    have hg₀ (r : ℝ) (hr : r ∈ Icc 0 b) : 0 ≤ (σ - r) * c 0 r ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hr.2.trans hbσ.le)) (sq_nonneg _)
    refine backwardWord_energy_step hb.le hD.le hR hP (m + 1) (hX (m + 1)) (hV m)
      hgc hfc (fun i => hX (m + 1 - (i + 1))) (hX₀ (m + 1)) (hV₀ m) hg₀
      (fun i r hr => mul_nonneg (Real.sqrt_nonneg _) (hc₀ _ _ hr)) hg
      (fun i hi => hf i (Finset.mem_range.mp hi)) (hprev' le_rfl).2
      (fun i _ => (hprev' (show m + 1 - (i + 1) ≤ m by omega)).1) (hV₀ (m + 1)) ?_
    intro t ht
    have hh := hstep hb hbσ hσT hB hu hK hKb hK₀ hc hc₀ hcurv t ht
    have hcoef : ((m : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hcoef
      (intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun r hr => hV₀ m r (Icc_subset_Icc_right ht.2 hr)))) le_rfl)

/-- Internal. The backward flat heat weight on a slab before its pole. -/
theorem backwardWord_heat_weight {b d : ℝ} (hbd : b < d) (y : Torus2) :
    let K := fun r z => torusHeatKernel (d - r) (y - z)
    ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => K p.1 (torusProj p.2)) (Icc 0 b ×ˢ univ) ∧
      (∀ r ∈ Ioo 0 b, ∀ z, HasDerivAt (fun p => K p z) (-flatLap (K r) z) r) ∧
      (∀ r ∈ Icc 0 b, ∀ z, 0 ≤ K r z) := by
  intro K
  have h₀ (t : ℝ) (ht : 0 < t) (z : Torus2) :
      HasDerivAt (fun q => torusHeatKernel q z) (flatLap (torusHeatKernel t) z) t := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective z
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => torusHeatKernel q (torusProj ξ)) (Ioi 0) :=
      contDiffOn_torusHeatKernel_lift.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ h => ⟨h, mem_univ _⟩)
    have h := (hc.differentiableOn (by simp) t ht).differentiableAt (Ioi_mem_nhds ht)
    simpa only [deriv_torusHeatKernel_eq_sum_torusPartial ht, flatLap] using h.hasDerivAt
  have hp (u : Torus2 → ℝ) (i : Fin 2) (z : Torus2) :
      torusPartial i (fun v => u (y - v)) z = -torusPartial i u (y - z) := by
    unfold torusPartial
    have he : (fun q : ℝ => u (y - (z + Pi.single i (q : AddCircle (2 * Real.pi))))) =
        (fun q : ℝ => u (y - z + Pi.single i ((-q : ℝ) : AddCircle (2 * Real.pi)))) := by
      funext q
      simp only [AddCircle.coe_neg, Pi.single_neg]
      congr 1
      abel
    rw [he]
    simpa only [neg_zero] using
      (deriv_comp_neg (fun q : ℝ => u (y - z + Pi.single i (q : AddCircle (2 * Real.pi)))) 0)
  have hn (u : Torus2 → ℝ) (i : Fin 2) (z : Torus2) :
      torusPartial i (fun v => -u v) z = -torusPartial i u z := by
    unfold torusPartial
    exact deriv.neg (f := fun q : ℝ => u (z + Pi.single i (q : AddCircle (2 * Real.pi))))
  have hΔ (u : Torus2 → ℝ) (z : Torus2) :
      flatLap (fun v => u (y - v)) z = flatLap u (y - z) := by
    unfold flatLap
    apply Finset.sum_congr rfl
    intro i _
    rw [funext (hp u i), hn, hp, neg_neg]
  refine ⟨?_, fun r hr z => ?_, fun r hr z => (torusHeatKernel_pos (sub_pos.mpr
    (hr.2.trans_lt hbd)) _).le⟩
  · obtain ⟨ξ, rfl⟩ := torusProj_surjective y
    have hsub (a b : Fin 2 → ℝ) : torusProj (a - b) = torusProj a - torusProj b := by
      ext j
      exact AddCircle.coe_sub (2 * Real.pi) (a j) (b j)
    let Z (p : ℝ × (Fin 2 → ℝ)) := (d - p.1, ξ - p.2)
    have hZ : ContDiff ℝ (⊤ : ℕ∞) Z :=
      (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
    have h := contDiffOn_torusHeatKernel_lift.comp hZ.contDiffOn
      (fun p (hp : p ∈ Icc 0 b ×ˢ univ) => ⟨sub_pos.mpr (hp.1.2.trans_lt hbd), mem_univ _⟩)
    simpa only [K, Z, Function.comp_def, hsub] using h.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  · change HasDerivAt (fun p => K p z) (-flatLap (fun v => torusHeatKernel (d - r) (y - v)) z) r
    rw [hΔ]
    exact (h₀ (d - r) (sub_pos.mpr (hr.2.trans hbd)) (y - z)).comp_const_sub d r

/-- Internal. Express the square root of a natural power as a real power. -/
theorem backwardWord_sqrt_pow_rpow {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    Real.sqrt (q ^ i) = q ^ ((i : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq]
  congr 1
  ring

/-- Internal. Transfer the frozen curvature norm to reflected slab controls. -/
theorem backwardWord_reflected_control (S : YMHSetting n 𝔤 V) {d σ T : ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hd : 0 < d) (hdσ : d < σ) (hσT : σ ≤ T) (m : ℕ)
    (hM : curvNorm S B (fun r => curvature S (B r)) 0 T m ≠ ⊤) :
    let M := (curvNorm S B (fun r => curvature S (B r)) 0 T m).toReal
    let R := 1 + (2 : ℝ) ^ m * M
    ∃ c : ℕ → ℝ → ℝ, (∀ i, ContinuousOn (c i) (Icc 0 d)) ∧
      (∀ i r, r ∈ Icc 0 d → 0 ≤ c i r) ∧
      (∀ i r, r ∈ Icc 0 d → ∀ y, ((covariantDerivativeWords i).map fun w =>
        ‖covariantDerivativeWord S.bracket (B (σ - r))
          (fun z => curvature S (B (σ - r)) z 0 1) w y‖).sum ≤ c i r) ∧
      ∀ b ∈ Icc 0 d, (∫ r in 0..b, (σ - r) * c 0 r ^ 2) ≤ R ^ 2 ∧
        ∀ i < m, (∫ r in 0..b, Real.sqrt ((σ - r) ^ (i + 1)) * c (i + 1) r) ≤ R := by
  intro M R
  let A := fun r => B (σ - r)
  let F := fun r => curvature S (A r)
  let p (w : List (Fin 2)) (r : ℝ) (z : Torus2) :=
    covariantDerivativeWord S.bracket (A r) (fun y => F r y 0 1) w z
  have hA := backwardWord_connection S hB hdσ hσT
  have hF := contDiffOn_curvature_torusLift S hd (B := A) (m := (⊤ : ℕ∞))
    (by simpa using hA) 0 1
  let P (w : List (Fin 2)) : C(Icc 0 d × Torus2, 𝔤) := ⟨fun x => p w x.1 x.2,
    continuous_torusLift_slab (f := p w)
      (contDiffOn_covariantDerivativeWord S.bracket hd (B := A)
        hA (u := fun r y => F r y 0 1) hF w).continuousOn⟩
  let Q (w : List (Fin 2)) (r : ℝ) := ‖(P w).curry (projIcc 0 d hd.le r)‖
  have hQ (w : List (Fin 2)) : Continuous (Q w) :=
    ((P w).curry.continuous.comp continuous_projIcc).norm
  have hp (w : List (Fin 2)) (r : ℝ) (hr : r ∈ Icc 0 d) (y : Torus2) : ‖p w r y‖ ≤ Q w r := by
    simpa only [Q, projIcc_of_mem hd.le hr, ContinuousMap.curry_apply, P, ContinuousMap.coe_mk]
      using (P w).curry ⟨r, hr⟩ |>.norm_coe_le_norm y
  let c (j : ℕ) (r : ℝ) := ((covariantDerivativeWords j).map fun w => Q w r).sum
  have hc (j : ℕ) : Continuous (c j) := backwardWord_continuous_list _ fun w _ => hQ w
  have hc₀ (j : ℕ) (r : ℝ) : 0 ≤ c j r := List.sum_nonneg (by simp [Q])
  refine ⟨c, fun j => (hc j).continuousOn, fun j r _ => hc₀ j r,
    fun j r hr y => List.sum_le_sum fun w _ => hp w r hr y, ?_⟩
  let N := curvNorm S B (fun r => curvature S (B r)) 0 T m
  let N' := curvTrepNorm S A F 0 d σ m
  have hN' : N' ≤ N := curvTrepNorm_reflect_le_curvNorm S B (fun r => curvature S (B r))
    hdσ.le hσT m
  let X (w : List (Fin 2)) (e : ℝ) := terminalWeightedTwoFormSup S A F w e σ
  have hX (w : List (Fin 2)) (e : ℝ) (r : ℝ) (hr : r ∈ Icc 0 d) :
      ENNReal.ofReal ((σ - r) ^ e * Q w r) ≤ X w e r := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr (hr.2.trans hdσ.le)) _)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    have hq : Q w r = ⨆ z : Torus2, ‖p w r z‖ := by
      simpa only [Q, projIcc_of_mem hd.le hr, ContinuousMap.curry_apply, P, ContinuousMap.coe_mk]
        using ContinuousMap.norm_eq_iSup_norm ((P w).curry ⟨r, hr⟩)
    rw [hq]
    simpa only [p, F, twoFormNorm_twoFormDerivativeWord_curvature,
      Real.norm_of_nonneg (norm_nonneg _)] using
      (ofReal_iSup_le_iSup_ofReal (fun z : Torus2 => ‖p w r z‖))
  have hselect {j : ℕ} (hj : j ≤ m) {w : List (Fin 2)} (hw : w ∈ covariantDerivativeWords j) :
      (∫⁻ r in Icc 0 d, X w (((j : ℝ) + 1) / 2) r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∫⁻ r in Icc 0 d, X w ((j : ℝ) / 2) r) ≤ N := by
    refine le_trans ?_ hN'
    let term (i : ℕ) (v : List (Fin 2)) :=
      (∫⁻ r in Icc 0 d, X v (((i : ℝ) + 1) / 2) r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∫⁻ r in Icc 0 d, X v ((i : ℝ) / 2) r)
    exact (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := term j) hw)).trans
      (Finset.single_le_sum (f := fun i => ((covariantDerivativeWords i).map (term i)).sum)
        (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hprefix (b : ℝ) (hb : b ∈ Icc 0 d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 d))
      (hf₀ : ∀ r ∈ Icc 0 d, 0 ≤ f r) : (∫ r in 0..b, f r) ≤ ∫ r in 0..d, f r :=
    intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun _ hr => hf₀ _ (Ioc_subset_Icc_self hr)))
      (hf.intervalIntegrable_of_Icc hd.le)
  have hs (r : ℝ) (hr : r ∈ Icc 0 d) : 0 ≤ σ - r := sub_nonneg.mpr (hr.2.trans hdσ.le)
  intro b hb
  let g (r : ℝ) := (σ - r) * c 0 r ^ 2
  have hg : Continuous g := (continuous_const.sub continuous_id).mul ((hc 0).pow 2)
  have hg₀ (r : ℝ) (hr : r ∈ Icc 0 d) : 0 ≤ g r := mul_nonneg (hs r hr) (sq_nonneg _)
  have hgn : 0 ≤ ∫ r in 0..d, g r := intervalIntegral.integral_nonneg hd.le hg₀
  have hgENN : ENNReal.ofReal (Real.sqrt (∫ r in 0..d, g r)) ≤ N := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hgn (by norm_num)]
    have hi : ENNReal.ofReal (∫ r in 0..d, g r) ≤ ∫⁻ r in Icc 0 d, X [] (1 / 2) r ^ (2 : ℝ) := by
      refine (ofReal_intervalIntegral_le_lintegral hd.le
        (fun r hr => hg₀ r (Ioc_subset_Icc_self hr))).trans ?_
      apply setLIntegral_mono' measurableSet_Icc
      intro r hr
      have hh := ENNReal.rpow_le_rpow (hX [] (1 / 2) r hr) (show 0 ≤ (2 : ℝ) by norm_num)
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
        (mul_nonneg (Real.rpow_nonneg (hs r hr) _) (norm_nonneg _)),
        mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (hs r hr)] at hh
      simpa only [g, c, covariantDerivativeWords, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] using hh
    have hw : ([] : List (Fin 2)) ∈ covariantDerivativeWords 0 :=
      mem_covariantDerivativeWords_iff.mpr rfl
    have hh := hselect (Nat.zero_le m) hw
    exact (ENNReal.rpow_le_rpow hi (by norm_num)).trans
      (le_self_add.trans (by simpa only [Nat.cast_zero, zero_add, zero_div] using hh))
  have hgR : Real.sqrt (∫ r in 0..d, g r) ≤ M := by
    simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using ENNReal.toReal_mono hM hgENN
  have hR : M ≤ R := by
    dsimp only [R]
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m))
      (ENNReal.toReal_nonneg (a := N))
    dsimp only [M, N] at this ⊢
    linarith
  refine ⟨(hprefix b hb hg.continuousOn hg₀).trans ?_, ?_⟩
  · rw [← Real.sq_sqrt hgn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgR.trans hR) _
  intro i hi
  let j := i + 1
  let f (w : List (Fin 2)) (r : ℝ) := Real.sqrt ((σ - r) ^ j) * Q w r
  have hf (w : List (Fin 2)) : Continuous (f w) :=
    ((continuous_const.sub continuous_id).pow j).sqrt.mul (hQ w)
  have hf' (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords j) :
      (∫ r in 0..b, f w r) ≤ M := by
    have hfn (r : ℝ) : 0 ≤ f w r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    refine (hprefix b hb (hf w).continuousOn (fun r _ => hfn r)).trans ?_
    have hle : ENNReal.ofReal (∫ r in 0..d, f w r) ≤ N :=
      (ofReal_intervalIntegral_le_lintegral hd.le (fun r _ => hfn r)).trans
        ((setLIntegral_mono' measurableSet_Icc fun r hr => by
          simpa only [f, backwardWord_sqrt_pow_rpow (hs r hr)] using hX w ((j : ℝ) / 2) r hr).trans
          (le_add_self.trans (hselect (show j ≤ m by omega) hw)))
    simpa only [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hd.le (fun r _ => hfn r))]
      using ENNReal.toReal_mono hM hle
  change (∫ r in 0..b, Real.sqrt ((σ - r) ^ j) * c j r) ≤ R
  simp only [c, ← List.sum_map_mul_left]
  rw [backwardWord_intervalIntegral_list hb.1 _ f (fun w _ => (hf w).intervalIntegrable 0 b)]
  refine (backwardWord_list_norm_le _ _ hf').trans ?_
  rw [backwardWord_count, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (show j ≤ m by omega))
    ENNReal.toReal_nonneg).trans (le_add_of_nonneg_left zero_le_one)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Internal. The flat midpoint datum estimate with Gaussian rate one thirty-second. -/
theorem exists_backwardWord_midpoint_datum :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → ∀ x y : Torus2,
      ∀ {v : Torus2 → E} {M : ℝ}, 0 ≤ M → Continuous v →
      (∀ z, ‖v z‖ ≤ torusHeatKernel (τ / 2) (x - z) * M) →
      Real.sqrt (∫ z, torusHeatKernel (τ / 2) (y - z) * ‖v z‖ ^ 2) ≤
        C / τ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) * M := by
  obtain ⟨H, hH, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  obtain ⟨D, hD, hprod⟩ := integral_gaussian_mul_gaussian_half_le
    (c := 1 / 8) (by norm_num)
  refine ⟨Real.sqrt (8 * H ^ 3 * D), Real.sqrt_pos_of_pos (by positivity), ?_⟩
  intro τ hτ hτ₁ x y v M hM hv hpoint
  let d := τ / 2
  have hd : 0 < d := half_pos hτ
  have hd₁ : d ≤ 1 := by dsimp only [d]; linarith
  let f (a b : Torus2) := Real.exp (-((1 / 8 : ℝ) * dist a b ^ 2 / d))
  have hf₀ (a b : Torus2) : 0 ≤ f a b := Real.exp_nonneg _
  have hf₁ (a b : Torus2) : f a b ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hK (a b : Torus2) : torusHeatKernel d (a - b) ≤ H / d * f a b := by
    have h := hFlat hd hd₁ (a - b)
    rw [← dist_eq_norm] at h
    convert h using 1
    dsimp only [f]
    rw [show -((1 / 8 : ℝ) * dist a b ^ 2 / d) = -dist a b ^ 2 / (8 * d) by ring]
    ring
  have hcont : Continuous (fun z : Torus2 => f x z * f z y) := by
    dsimp only [f]
    fun_prop
  have hbound : (∫ z, torusHeatKernel d (y - z) * ‖v z‖ ^ 2) ≤
      (Real.sqrt (8 * H ^ 3 * D) / τ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) * M) ^ 2 := by
    calc
      _ ≤ ∫ z : Torus2, ((H / d) ^ 3 * M ^ 2) * (f x z * f z y) := by
        refine integral_mono (((continuous_torusHeatKernel hd).comp
          (continuous_const.sub continuous_id)).mul (hv.norm.pow 2)
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hcont).integrable_of_hasCompactSupport (.of_compactSpace _))
          (fun z => ?_)
        have hv' : ‖v z‖ ≤ H / d * f x z * M := (hpoint z).trans
          (mul_le_mul_of_nonneg_right (hK x z) hM)
        have hsquare := pow_le_pow_left₀ (norm_nonneg _) hv' 2
        have hsymm : f y z = f z y := by dsimp only [f]; rw [dist_comm]
        have hsmall : f x z ^ 2 ≤ f x z := by
          rw [pow_two]
          exact mul_le_of_le_one_right (hf₀ _ _) (hf₁ _ _)
        calc
          _ ≤ (H / d * f y z) * (H / d * f x z * M) ^ 2 :=
            mul_le_mul (hK y z) hsquare (sq_nonneg _) (by positivity)
          _ = (H / d) ^ 3 * M ^ 2 * f z y * f x z ^ 2 := by rw [hsymm]; ring
          _ ≤ (H / d) ^ 3 * M ^ 2 * f z y * f x z :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = _ := by ring
      _ ≤ (H / d) ^ 3 * M ^ 2 * (D * τ * Real.exp (-((1 / 16 : ℝ) * dist x y ^ 2 / τ))) := by
        rw [integral_const_mul]
        have hrate : (1 / 8 : ℝ) / 2 = 1 / 16 := by norm_num
        exact mul_le_mul_of_nonneg_left (by simpa only [f, d, hrate] using hprod hτ hτ₁ x y)
          (by positivity)
      _ = _ := by
        rw [mul_pow, mul_pow, div_pow (Real.sqrt _) τ 2, Real.sq_sqrt (by positivity),
          pow_two (Real.exp _),
          ← Real.exp_add]
        rw [show -((1 / 32 : ℝ) * dist x y ^ 2 / τ) +
          -((1 / 32 : ℝ) * dist x y ^ 2 / τ) = -((1 / 16 : ℝ) * dist x y ^ 2 / τ) by ring]
        dsimp only [d]
        field_simp
        ring
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (by positivity))

/-- Internal. Lower bound the normalized double weight at the source endpoint. -/
theorem backwardWord_end_weight {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    min s (t - s) / 4 ≤ backwardWord_weight ((s + t) / 2) ((t - s) / 2) := by
  have hd : 0 < (t - s) / 2 := half_pos (sub_pos.mpr hst)
  have hσ : 0 < (s + t) / 2 := by linarith
  have hId : (s + t) / 2 - (t - s) / 2 = s := by ring
  rw [backwardWord_weight, hId]
  apply (le_div_iff₀ hσ).2
  by_cases h : s ≤ (t - s) / 2
  · rw [min_eq_left (by linarith : s ≤ t - s)]
    nlinarith only [mul_nonneg hs.le (show 0 ≤ (t - s) / 2 - s from sub_nonneg.mpr h),
      mul_nonneg hs.le hd.le]
  · have h' : (t - s) / 2 ≤ s := le_of_not_ge h
    have hmin : min s (t - s) ≤ t - s := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmin (by norm_num : 0 ≤ (4 : ℝ))) hσ.le
    nlinarith only [h1, mul_nonneg hd.le (sub_nonneg.mpr h')]

private theorem exists_backwardWord_endpoint (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d σ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < d → d < σ → σ ≤ T → IsYMFlowOn S (Ioc 0 T) B →
      curvNorm S B (fun r => curvature S (B r)) 0 T m ≠ ⊤ →
      ∀ {u : ℝ → Torus2 → E},
      IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc 0 d) u →
      ∀ (w : List (Fin 2)), w.length = m → ∀ y : Torus2,
      let M := (curvNorm S B (fun r => curvature S (B r)) 0 T m).toReal
      Real.sqrt (backwardWord_weight σ d ^ m) *
        ‖covariantDerivativeWord act (B (σ - d)) (u d) w y‖ ≤ C * (1 + M) ^ m *
          Real.sqrt (∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2) := by
  obtain ⟨A, hA, henergy⟩ := exists_reverse_scalarWord_weighted_energy S act hLie hskew m
  let C := Real.sqrt A * ((2 : ℝ) ^ m) ^ m
  refine ⟨C, mul_pos (Real.sqrt_pos_of_pos hA) (by positivity), ?_⟩
  intro d σ T B hd hdσ hσT hB hM u hu w hw y M
  let R := 1 + (2 : ℝ) ^ m * M
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨c, hc, hc₀, hcurv, hRint⟩ := backwardWord_reflected_control S hB hd hdσ hσT m hM
  let K (r : ℝ) (z : Torus2) := torusHeatKernel (d - r) (y - z)
  let U (r : ℝ) := covariantDerivativeWord act (B (σ - r)) (u r) w
  let I := ∫ z, torusHeatKernel d (y - z) * ‖u 0 z‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg (fun z =>
    mul_nonneg (torusHeatKernel_pos hd _).le (sq_nonneg _))
  have hU := contDiffOn_covariantDerivativeWord act hd (B := fun r => B (σ - r))
    (backwardWord_connection S hB hdσ hσT) hu.1 w
  have hlim : Tendsto (fun r => backwardWord_weight σ r ^ m * (∫ z, K r z * ‖U r z‖ ^ 2))
      (𝓝[<] d) (𝓝 (backwardWord_weight σ d ^ m * ‖U d y‖ ^ 2)) := by
    have hW : Continuous (fun r => backwardWord_weight σ r ^ m) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).div_const σ).pow m
    exact (hW.continuousAt.continuousWithinAt.tendsto).mul
      (tendsto_flatHeatRow_sqNorm_moving_slice_internal hd
        (continuous_torusLift_slab (f := U) hU.continuousOn) y)
  have hsq : backwardWord_weight σ d ^ m * ‖U d y‖ ^ 2 ≤ A * R ^ (2 * m) * I := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hd] with b hb
    have hsub : Icc 0 b ⊆ Icc 0 d := Icc_subset_Icc_right hb.2.le
    have hu' : IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc 0 b) u :=
      ⟨hu.1.mono (prod_mono_left hsub), fun r hr => hu.2 r (interior_mono hsub hr)⟩
    obtain ⟨hK, hKb, hK₀⟩ := backwardWord_heat_weight hb.2 y
    obtain ⟨hg, hf⟩ := hRint b ⟨hb.1.le, hb.2.le⟩
    have h := (henergy hb.1 (hb.2.trans hdσ) hσT hB hu' hK hKb hK₀
      (fun j => (hc j).mono hsub) (fun j r hr => hc₀ j r (hsub hr))
      (fun j r hr => hcurv j r (hsub hr)) hR hg hf m le_rfl).1 b ⟨hb.1.le, le_rfl⟩
    have hE : (∫ z, K b z * ‖U b z‖ ^ 2) ≤
        backwardWord_energy act (fun r => B (σ - r)) u K m b := by
      have hk : Continuous (K b) := (continuous_torusHeatKernel (sub_pos.mpr hb.2)).comp
        (continuous_const.sub continuous_id)
      have hslice (v : List (Fin 2)) : Continuous (covariantDerivativeWord act (B (σ-b)) (u b) v) :=
        continuous_of_continuous_comp_torusProj
          (contDiff_torusLift_slice (f := fun r => covariantDerivativeWord act (B (σ-r)) (u r) v)
            (contDiffOn_covariantDerivativeWord act hd
            (B := fun r => B (σ - r))
            (backwardWord_connection S hB hdσ hσT) hu.1 v)
            (show b ∈ Icc 0 d from ⟨hb.1.le, hb.2.le⟩)).continuous
      exact integral_mono ((hk.mul ((hslice w).norm.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((hk.mul (backwardWord_continuous_list _
          fun v _ => (hslice v).norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun z => mul_le_mul_of_nonneg_left (hw ▸
          norm_sq_covariantDerivativeWord_le_energy act (B (σ - b)) (u b) z w)
          (torusHeatKernel_pos (sub_pos.mpr hb.2) _).le)
    refine (mul_le_mul_of_nonneg_left hE (pow_nonneg
      (backwardWord_weight_bounds (hd.trans hdσ) hdσ.le (hsub ⟨hb.1.le, le_rfl⟩)).1 _)).trans ?_
    simpa only [backwardWord_energy, covariantWordEnergy, covariantDerivativeWords, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, covariantDerivativeWord, sub_zero]
      using h
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (pow_nonneg (backwardWord_weight_bounds (hd.trans hdσ) hdσ.le
    ⟨hd.le, le_rfl⟩).1 _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (mul_nonneg hA.le (pow_nonneg (zero_le_one.trans hR) _)),
    Real.sqrt_mul hA.le, pow_mul, ← pow_mul, show 2 * m = m * 2 by omega, pow_mul,
    Real.sqrt_sq (pow_nonneg (zero_le_one.trans hR) _)] at hroot
  have hR' : R ≤ (2 : ℝ) ^ m * (1 + M) := by
    dsimp only [R]
    rw [mul_add, mul_one]
    gcongr
    exact one_le_pow₀ (by norm_num)
  calc
    _ ≤ Real.sqrt A * R ^ m * Real.sqrt I := hroot
    _ ≤ Real.sqrt A * ((2 : ℝ) ^ m * (1 + M)) ^ m * Real.sqrt I := by gcongr
    _ = _ := by dsimp only [C, I]; rw [mul_pow]; ring

/-- Internal (M2). TeX L4802–4826 (second estimate: no Gronwall factor for `fp_B`) and L4882–4928.
Gronwall-free form of `exists_isCovHeatKernel_sourceWord_gaussian`. -/
theorem exists_isCovHeatKernel_sourceWord_gaussian_noGronwall (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernel act T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
        ‖mixedKernelRow act B K T [] w 0 s y t x‖ₑ ≤
          ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) 0 T j) ^ j *
            ENNReal.ofReal ((min s (t - s)) ^ (-(j : ℝ) / 2) * (t - s)⁻¹ *
              Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
  refine ⟨1 / 32, by norm_num, fun j => ?_⟩
  have hflat {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ} {K : OperatorKernel E}
      (hB : IsYMFlowOn S (Ioc 0 T) B) (hK : IsCovHeatKernel act T B K)
      (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (y x : Torus2) :
      ‖K s y t x‖ ≤ torusHeatKernel (t - s) (x - y) :=
    norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hK hs hst ht
      (fun r hr => (contDiff_torusLift_slice hB.1 ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le
        (by simp)) y x
  obtain ⟨A, hA, hend⟩ := exists_backwardWord_endpoint S act hLie hSkew j
  obtain ⟨D, hD, hdat⟩ := exists_backwardWord_midpoint_datum (E := E)
  obtain ⟨H, hH, hheat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let J := (4 : ℝ) ^ ((j : ℝ) / 2)
  let C := max H (A * D * J)
  have hC : 0 < C := hH.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  let τ := t - s
  let p := min s τ
  let N := curvNorm S B (fun r => curvature S (B r)) 0 T j
  let P := p ^ (-(j : ℝ) / 2) * τ⁻¹ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ))
  have hτ : 0 < τ := sub_pos.mpr hst
  have hp : 0 < p := lt_min hs hτ
  have hP : 0 < P := by dsimp only [P]; positivity
  change ‖mixedKernelRow act B K T [] w 0 s y t x‖ₑ ≤
    ENNReal.ofReal C * (1 + N) ^ j * ENNReal.ofReal P
  rw [← ofReal_norm]
  by_cases hj : j = 0
  · subst hj
    have hw' : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    have hh := hheat hτ hlag (x - y)
    rw [← dist_eq_norm] at hh
    have hdec : Real.exp (-dist x y ^ 2 / (8 * τ)) ≤
        Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      apply neg_le_neg
      have hden : 0 < 8 * τ := mul_pos (by norm_num) hτ
      apply (div_le_div_iff₀ hτ hden).2
      nlinarith only [mul_nonneg hτ.le (sq_nonneg (dist x y))]
    have hb : ‖K s y t x‖ ≤ C * P := by
      refine (hflat hB hK hs hst ht y x).trans (hh.trans ?_)
      simp only [P, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul]
      calc
        _ = H * (τ⁻¹ * Real.exp (-dist x y ^ 2 / (8 * τ))) := by ring
        _ ≤ _ := mul_le_mul (le_max_left H _)
          (mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hτ.le)) (by positivity) hC.le
    simp only [pow_zero, mul_one]
    change ENNReal.ofReal ‖K s y t x‖ ≤ _
    simpa only [ENNReal.ofReal_mul hC.le] using ENNReal.ofReal_le_ofReal hb
  by_cases hN : N = ⊤
  · rw [hN, add_top, ENNReal.top_pow hj, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hC)),
      ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hP))]
    exact le_top
  let σ := (s + t) / 2
  let d := τ / 2
  have hd : 0 < d := half_pos hτ
  have hσd : σ - d = s := by dsimp only [σ, d, τ]; ring
  have hdσ : d < σ := sub_pos.mp (hσd ▸ hs)
  have hσt : σ < t := by dsimp only [σ]; linarith
  have hσT := hσt.le.trans ht
  have hB' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => B p.1 (torusProj p.2))
      (Icc (σ - d) T ×ˢ univ) := hB.1.mono (prod_mono_left fun r hr =>
        ⟨hs.trans_le (hσd ▸ hr.1), hr.2⟩)
  let Q := mixedKernelRow act B K T [] w 0 s y t x
  have hnorm : ‖Q‖ ≤ C * (1 + N.toReal) ^ j * P := by
    rw [← ContinuousLinearMap.adjoint.toLinearIsometry.norm_map Q]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    let u (r : ℝ) (z : Torus2) := (K (σ - r) z t x).adjoint v
    have hsol : IsClassicalSolOn (fun r => covLap act (B (σ - r))) (Icc 0 d) u :=
      isClassicalSolOn_isCovHeatKernel_adjoint_reverse act hSkew hB' hK
        (hσd ▸ hs) (by simpa only [sub_zero] using hσt) ht x v
    have hv0 : Continuous (u 0) := continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hsol.1 (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl, hd.le⟩)).continuous
    have hdata := hdat hτ hlag x y (norm_nonneg v) hv0 fun z => by
      have hh := ContinuousLinearMap.le_opNorm ((K σ z t x).adjoint) v
      have hn := ContinuousLinearMap.adjoint.toLinearIsometry.norm_map (K σ z t x)
      change ‖(K σ z t x).adjoint‖ = ‖K σ z t x‖ at hn
      rw [hn] at hh
      have htσ : t - σ = d := by dsimp only [σ, d, τ]; ring
      simpa only [u, sub_zero, htσ] using
        hh.trans (mul_le_mul_of_nonneg_right (hflat hB hK (hs.trans (by linarith [hσd]))
          hσt ht z x) (norm_nonneg v))
    have hh := hend hd hdσ hσT hB hN hsol w hw y
    rw [hσd] at hh
    have huEnd : u d = fun z => (K s z t x).adjoint v := by simp only [u, hσd]
    rw [huEnd] at hh
    change ‖(mixedKernelRow act B K T [] w 0 s y t x).adjoint v‖ ≤ _
    rw [adjoint_mixedKernelRow_sourceWord act hSkew hB.1 hK.1 hs hst ht w y x v]
    let L := backwardWord_weight σ d
    have hL : p / 4 ≤ L := backwardWord_end_weight hs hst
    have hL' : 0 < L := (div_pos hp (by norm_num)).trans_le hL
    have hW : 0 < Real.sqrt (L ^ j) := Real.sqrt_pos_of_pos (pow_pos hL' _)
    have hInv : (Real.sqrt (L ^ j))⁻¹ ≤ J * p ^ (-(j : ℝ) / 2) := by
      rw [backwardWord_sqrt_pow_rpow hL'.le, ← Real.rpow_neg hL'.le, ← neg_div]
      have hf : -(j : ℝ) / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
      refine (Real.rpow_le_rpow_of_nonpos (div_pos hp (by norm_num)) hL hf).trans_eq ?_
      rw [Real.div_rpow hp.le (by norm_num : 0 ≤ (4 : ℝ)), neg_div,
        Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)), div_inv_eq_mul, mul_comm]
    let Z := A * (1 + N.toReal) ^ j *
      (D / τ * Real.exp (-((1 / 32 : ℝ) * dist x y ^ 2 / τ)) * ‖v‖)
    have hfirst := hh.trans (mul_le_mul_of_nonneg_left hdata (by positivity))
    change Real.sqrt (L ^ j) * ‖covariantDerivativeWord act (B s)
      (fun z => (K s z t x).adjoint v) w y‖ ≤ Z at hfirst
    calc
      _ ≤ Z / Real.sqrt (L ^ j) := (le_div_iff₀ hW).2 (by simpa only [mul_comm] using hfirst)
      _ ≤ Z * (J * p ^ (-(j : ℝ) / 2)) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hInv (by dsimp only [Z]; positivity)
      _ = (A * D * J) * (1 + N.toReal) ^ j * P * ‖v‖ := by
        dsimp only [P, Z]
        rw [div_eq_mul_inv]
        ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hN]

/-- TeX L4802–4826 and L4882–4928. Run the double-weighted reversed energy induction with
no potential and take the flat heat weight to the source endpoint. -/
theorem exists_isCovHeatKernel_sourceWord_gaussian (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ → Torus2 → OneFormVal 𝔤} {T s t : ℝ}
        {K : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B →
        IsCovHeatKernel act T B K →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (w : List (Fin 2)), w.length = j → ∀ y x : Torus2,
        ‖mixedKernelRow act B K T [] w 0 s y t x‖ₑ ≤
          mixedLagGaussianBound S B T C₀ C c s t 0 j y x := by
  obtain ⟨c, hc, hbound⟩ := exists_isCovHeatKernel_sourceWord_gaussian_noGronwall S act hLie hskew
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  refine ⟨hC₀, c, hc, fun j => ?_⟩
  obtain ⟨C, hC, hCbound⟩ := hbound j
  refine ⟨C, hC, ?_⟩
  intro B T s t K hB hK hs hst ht hlag w hw y x
  refine (hCbound hB hK hs hst ht hlag w hw y x).trans ?_
  simp only [mixedLagGaussianBound, zero_max, Nat.cast_zero, zero_add,
    show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  gcongr
  exact le_mul_of_one_le_right zero_le (one_le_gronwallFactor hC₀ _ _ _)

end YangMillsGlobal.Proofs
