/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.LinearAndQuadratic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Interval.Set.Union
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Deterministic cylindrical integration on the step closure

The linear isometry for deterministic interval steps extends to their
topological closure in time-space `L²`. Its output has a centered Gaussian
law with variance equal to the squared norm of the integrand.

Compact positive-time windows admit jointly continuous kernels with smooth
spatial slices by approximation with finite temporal grids.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The deterministic integration domain in actual time-space (L^2). -/
@[expose] noncomputable def cylindricalIntervalClosure (Y : Type*)
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Submodule ℝ (Lp Y 2 (volume : Measure (ℝ × Torus2))) :=
  (cylindricalIntervalSteps Y).topologicalClosure

/-- Include a finite interval step in its closure. -/
@[expose] noncomputable def cylindricalIntervalStepsInclusion :
    cylindricalIntervalSteps Y →ₗ[ℝ] cylindricalIntervalClosure Y :=
  Submodule.inclusion (cylindricalIntervalSteps Y).le_topologicalClosure

/-- Finite steps are dense in the closed integration domain. -/
theorem denseRange_cylindricalIntervalStepsInclusion :
    DenseRange (cylindricalIntervalStepsInclusion (Y := Y)) :=
  (denseRange_inclusion_iff (cylindricalIntervalSteps Y).le_topologicalClosure).2
    Set.Subset.rfl

/-- Every integrand in the closure vanishes almost everywhere at nonpositive
times with respect to the restricted product measure. -/
theorem ae_zero_cylindricalIntervalClosure_nonpos (f : cylindricalIntervalClosure Y) :
    ∀ᵐ z ∂(volume : Measure (ℝ × Torus2)).restrict {z | z.1 ≤ 0}, (f : Lp Y 2 volume) z = 0 := by
  let s : Set (ℝ × Torus2) := {z | z.1 ≤ 0}
  let μ : Measure (ℝ × Torus2) := volume
  let ρ : Lp Y 2 μ →L[ℝ] Lp Y 2 (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
  have hρ (g : Lp Y 2 μ) : ρ g =ᵐ[μ.restrict s] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  have hzero (g : cylindricalIntervalClosure Y) : ρ g.1 = 0 := by
    refine denseRange_cylindricalIntervalStepsInclusion.induction ?_
      (isClosed_eq (ρ.continuous.comp continuous_subtype_val) continuous_const) g
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨n, l, r, φ, v, _, rfl⟩ := ha
    change ρ (cylindricalIntervalIntegrandLp l r φ v) = 0
    apply Lp.ext
    have hrep := (memLp_cylindricalIntervalIntegrand l r φ v).coeFn_toLp.filter_mono
      (ae_mono (Measure.restrict_le_self (μ := μ) (s := s)))
    have hs : MeasurableSet s := measurableSet_le measurable_fst measurable_const
    filter_upwards [hρ (cylindricalIntervalIntegrandLp l r φ v), hrep, ae_restrict_mem hs,
      Lp.coeFn_zero (E := Y) (p := 2) (μ := μ.restrict s)] with z h₁ h₂ hz h₀
    rw [h₁, show cylindricalIntervalIntegrandLp l r φ v z = _ from h₂, h₀]
    apply Finset.sum_eq_zero
    intro i _
    have hzi : z.1 ∉ Set.Ioc (l i : ℝ) (r i : ℝ) :=
      fun hi => (not_lt_of_ge hz) ((l i).coe_nonneg.trans_lt hi.1)
    simp [hzi]
  have h := hρ f.1
  rw [hzero f] at h
  exact h.symm.trans (Lp.coeFn_zero (E := Y) (p := 2) (μ := μ.restrict s))

section Wiener

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  [IsProbabilityMeasure P]

/-- The deterministic cylindrical integral on the closed step submodule. -/
@[expose] noncomputable def IsCylindricalWiener.cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) : cylindricalIntervalClosure Y →ₗᵢ[ℝ] Lp ℝ 2 P :=
  hW.cylindricalIntervalIntegration.toLinearMap.extendOfIsometry
    denseRange_cylindricalIntervalStepsInclusion hW.cylindricalIntervalIntegration.norm_map

/-- On a finite interval step the extended integral agrees with the step isometry. -/
theorem IsCylindricalWiener.cylindricalIntegration_apply_steps
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalSteps Y) :
    hW.cylindricalIntegration (cylindricalIntervalStepsInclusion f) =
      hW.cylindricalIntervalIntegration f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- On an ordered interval representation the extended integral is the original
stochastic sum in (L^2(P)). -/
theorem IsCylindricalWiener.cylindricalIntegration_apply_intervals
    (hW : IsCylindricalWiener 𝓕 P W) {n : ℕ} {s t : Fin n → ℝ≥0}
    (hst : ∀ i, s i ≤ t i) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    hW.cylindricalIntegration (cylindricalIntervalStepsInclusion
      ⟨cylindricalIntervalIntegrandLp s t φ v, cylindricalIntervalIntegrandLp_mem_steps hst φ v⟩) =
      hW.cylindricalIntervalIntegralLp hst φ v := by
  rw [hW.cylindricalIntegration_apply_steps, hW.cylindricalIntervalIntegration_apply hst φ v]

private theorem hasLaw_cylindricalIntervalIntegration (hW : IsCylindricalWiener 𝓕 P W)
    (f : cylindricalIntervalSteps Y) :
    HasLaw (hW.cylindricalIntervalIntegration f : Ω → ℝ)
      (gaussianReal 0 (Real.toNNReal (‖f‖ ^ 2))) P := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨n, s, t, φ, v, hst, rfl⟩ := hf
  rw [hW.cylindricalIntervalIntegration_apply hst φ v]
  change HasLaw _ (gaussianReal 0 (Real.toNNReal (‖cylindricalIntervalIntegrandLp s t φ v‖ ^ 2))) P
  rw [norm_sq_cylindricalIntervalIntegrandLp]
  exact (hW.hasLaw_cylindricalIntervalIntegral hst φ v).congr
    (hW.memLp_two_integral_sq_cylindricalIntervalIntegral hst φ v).1.coeFn_toLp

/-- The deterministic integral of every element in the step closure is centered
Gaussian with variance equal to its squared time-space (L^2) norm. -/
theorem IsCylindricalWiener.hasLaw_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f : cylindricalIntervalClosure Y) :
    HasLaw (hW.cylindricalIntegration f : Ω → ℝ)
      (gaussianReal 0 (Real.toNNReal (‖f‖ ^ 2))) P := by
  let I := hW.cylindricalIntegration
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_cylindricalIntervalStepsInclusion f)
  choose u hu using hg
  have hgLaw (n : ℕ) : HasLaw (I (g n) : Ω → ℝ)
      (gaussianReal 0 (Real.toNNReal (‖g n‖ ^ 2))) P := by
    rw [← hu n]
    change HasLaw (hW.cylindricalIntegration (cylindricalIntervalStepsInclusion (u n)) : Ω → ℝ)
      (gaussianReal 0 (Real.toNNReal (‖u n‖ ^ 2))) P
    rw [hW.cylindricalIntegration_apply_steps]
    exact hasLaw_cylindricalIntervalIntegration hW (u n)
  have hLp : Tendsto (fun n => I (g n)) atTop (𝓝 (I f)) :=
    (I.continuous.tendsto f).comp hgf
  have hdist := (tendstoInMeasure_of_tendsto_Lp hLp).tendstoInDistribution
    (fun n => (Lp.aestronglyMeasurable (I (g n))).aemeasurable)
  have hfm := (Lp.aestronglyMeasurable (I f)).aemeasurable
  let : IsProbabilityMeasure (P.map (I f : Ω → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hfm).2 inferInstance
  refine ⟨hfm, Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  have hdistξ := hdist.tendsto_charFun ξ
  have hnorm : Tendsto (fun n => ‖g n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto f).comp hgf
  let χ (q : ℝ) : ℂ := Complex.exp (-(q : ℂ) * (ξ : ℂ) ^ 2 / 2)
  have hχ : Continuous χ := by unfold χ; fun_prop
  have hχlim := (hχ.tendsto (‖f‖ ^ 2)).comp hnorm
  have hgauss (q : ℝ) (hq : 0 ≤ q) :
      charFun (gaussianReal 0 q.toNNReal) ξ = χ q := by
    simp [charFun_gaussianReal, Real.coe_toNNReal _ hq, χ, neg_mul, neg_div]
  refine tendsto_nhds_unique hdistξ ?_
  rw [hgauss _ (sq_nonneg _)]
  refine hχlim.congr fun n => ?_
  rw [(hgLaw n).map_eq, hgauss _ (sq_nonneg _)]
  rfl

/-- The covariance of two cylindrical integrals is the time-space inner
product of the deterministic integrands. -/
theorem IsCylindricalWiener.integral_mul_cylindricalIntegration
    (hW : IsCylindricalWiener 𝓕 P W) (f g : cylindricalIntervalClosure Y) :
    (∫ ω, hW.cylindricalIntegration f ω * hW.cylindricalIntegration g ω ∂P) =
      ⟪f, g⟫_ℝ := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using
    hW.cylindricalIntegration.inner_map_map f g

end Wiener

section TimeWindow

open Set

/-- Restrict a time-space kernel to the positive-time window `(0, T]`. -/
@[expose] noncomputable def cylindricalTimeWindow (T : ℝ≥0)
    (K : ℝ × Torus2 → Y) : ℝ × Torus2 → Y :=
  (Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ)).indicator K

private theorem isCompact_timeSpaceWindow (T : ℝ≥0) :
    IsCompact (Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2)) :=
  isCompact_Icc.prod isCompact_univ

omit [InnerProductSpace ℝ Y] in
/-- A continuous kernel on a closed bounded time window is square-integrable
after extension by zero outside the corresponding interval `(0, T]`. -/
theorem memLp_cylindricalTimeWindow {T : ℝ≥0} {K : ℝ × Torus2 → Y}
    (hK : ContinuousOn K (Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2))) :
    MemLp (cylindricalTimeWindow T K) 2 volume := by
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ)
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hC := isCompact_timeSpaceWindow T
  have hDC : D ⊆ Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2) :=
    fun z hz => ⟨⟨hz.1.le, hz.2⟩, mem_univ z.2⟩
  have hfinite : (volume : Measure (ℝ × Torus2)) D ≠ ∞ :=
    ne_top_of_le_ne_top hC.measure_ne_top (measure_mono hDC)
  unfold cylindricalTimeWindow
  rw [memLp_indicator_iff_restrict hD.nullMeasurableSet]
  refine (memLp_two_iff_integrable_sq_norm
    (hK.aestronglyMeasurable_of_subset_isCompact hC hD hDC)).2 ?_
  exact (hK.norm.pow 2).integrableOn_of_subset_isCompact hC hD hDC hfinite

private theorem norm_sq_le_of_window_bound {D : Set (ℝ × Torus2)}
    (hD : MeasurableSet D) (hfinite : (volume : Measure (ℝ × Torus2)) D ≠ ∞)
    (F : Lp Y 2 (volume : Measure (ℝ × Torus2))) (η : ℝ)
    (hF : ∀ᵐ z ∂volume, ‖F z‖ ^ 2 ≤ D.indicator (fun _ => η ^ 2) z) :
    ‖F‖ ^ 2 ≤ η ^ 2 * (volume : Measure (ℝ × Torus2)).real D := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  have hnorm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  have hbound : Integrable (D.indicator fun _ => η ^ 2)
      (volume : Measure (ℝ × Torus2)) :=
    (integrableOn_const hfinite).integrable_indicator hD
  calc
    _ ≤ ∫ z, D.indicator (fun _ => η ^ 2) z := integral_mono_ae hnorm hbound hF
    _ = _ := by rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_comm]

variable [FiniteDimensional ℝ Y]

/-- A jointly continuous kernel on a compact positive-time window, with smooth
spatial slices, belongs to the closed step submodule after extension by zero. -/
theorem cylindricalTimeWindow_toLp_mem_closure {T : ℝ≥0} {K : ℝ × Torus2 → Y}
    (hK : ContinuousOn K (Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2)))
    (hsmooth : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun x => K (r, torusProj x))) :
    (memLp_cylindricalTimeWindow hK).toLp (cylindricalTimeWindow T K) ∈
      cylindricalIntervalClosure Y := by
  change (memLp_cylindricalTimeWindow hK).toLp (cylindricalTimeWindow T K) ∈
    closure ((cylindricalIntervalSteps Y) : Set (Lp Y 2 (volume : Measure (ℝ × Torus2))))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioc (0 : ℝ) (T : ℝ)
  let μ : Measure (ℝ × Torus2) := volume
  have hD : MeasurableSet D := measurableSet_Ioc.preimage measurable_fst
  have hC := isCompact_timeSpaceWindow T
  have hDC : D ⊆ Icc (0 : ℝ) (T : ℝ) ×ˢ (univ : Set Torus2) :=
    fun z hz => ⟨⟨hz.1.le, hz.2⟩, mem_univ z.2⟩
  have hfinite : μ D ≠ ∞ := ne_top_of_le_ne_top hC.measure_ne_top (measure_mono hDC)
  let c := μ.real D
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  let η := ε / (c + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous hK) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ + 1)
  have hNpos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hsmall : (T : ℝ) / (N : ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).2
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).1 (by linarith only [hN])
  let r (i : ℕ) : ℝ := (T : ℝ) * i / N
  have hr0 : r 0 = 0 := by simp [r]
  have hrN : r N = T := mul_div_cancel_right₀ _ hNpos.ne'
  have hr_nonneg (i : ℕ) : 0 ≤ r i := by dsimp [r]; positivity
  have hrmono : Monotone r := by
    intro i j hij
    dsimp only [r]
    gcongr
  have hrEnds (i : Fin N) : r (i.val + 1) ∈ Icc (0 : ℝ) (T : ℝ) :=
    ⟨hr_nonneg _, hrN ▸ hrmono (Nat.succ_le_of_lt i.isLt)⟩
  have hmesh (i : ℕ) : r (i + 1) - r i = (T : ℝ) / N := by
    simp only [r, Nat.cast_add, Nat.cast_one]
    ring
  let cell (i : Fin N) := Ioc (r i.val) (r (i.val + 1))
  have hcell (i : Fin N) : cell i ⊆ Ioc (0 : ℝ) (T : ℝ) :=
    fun _ hz => ⟨(hr_nonneg _).trans_lt hz.1, hz.2.trans (hrEnds i).2⟩
  have hcover {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (T : ℝ)) : ∃ i : Fin N, t ∈ cell i := by
    have ht' : t ∈ Ioc (r 0) (r N) := by simpa only [hr0, hrN] using ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 (Ioc_subset_biUnion_Ioc N r ht')
    obtain ⟨hiN, hi⟩ := mem_iUnion.1 hi
    exact ⟨⟨i, Finset.mem_range.1 hiN⟩, hi⟩
  have hdisjoint {i j : Fin N} (hij : i ≠ j) : Disjoint (cell i) (cell j) :=
    hrmono.pairwise_disjoint_on_Ioc_succ (show i.val ≠ j.val from fun h => hij (Fin.ext h))
  let b := stdOrthonormalBasis ℝ Y
  let e := (Fintype.equivFin (Fin N × Fin (Module.finrank ℝ Y))).symm
  let s i : ℝ≥0 := ⟨r (e i).1.val, hr_nonneg _⟩
  let t i : ℝ≥0 := ⟨r ((e i).1.val + 1), hr_nonneg _⟩
  let φ i : testFunctions :=
    ⟨fun x => inner ℝ (b (e i).2) (K (r ((e i).1.val + 1), x)),
      (innerSL ℝ (b (e i).2)).contDiff.comp (hsmooth _ (hrEnds (e i).1))⟩
  let v i := b (e i).2
  have hst (i) : s i ≤ t i := hrmono (Nat.le_succ _)
  refine ⟨cylindricalIntervalIntegrandLp s t φ v,
    cylindricalIntervalIntegrandLp_mem_steps hst φ v, ?_⟩
  let f₀ := (memLp_cylindricalTimeWindow hK).toLp (cylindricalTimeWindow T K)
  let f₁ := cylindricalIntervalIntegrandLp s t φ v
  let F := f₀ - f₁
  rw [dist_eq_norm]
  change ‖F‖ < ε
  have hrep (z : ℝ × Torus2) : cylindricalIntervalIntegrand s t φ v z =
      ∑ i : Fin N, ((cell i).indicator (1 : ℝ → ℝ) z.1) • K (r (i.val + 1), z.2) := by
    let term (j : Fin N × Fin (Module.finrank ℝ Y)) :=
      ((cell j.1).indicator (1 : ℝ → ℝ) z.1) •
        (inner ℝ (b j.2) (K (r (j.1.val + 1), z.2)) • b j.2)
    change (∑ i, term (e i)) = _
    rw [e.sum_comp, Fintype.sum_prod_type]
    simp only [term, ← Finset.smul_sum, b.sum_repr']
  have hb : ∀ᵐ z ∂μ, ‖F z‖ ^ 2 ≤ D.indicator (fun _ => η ^ 2) z := by
    have hstep := (memLp_cylindricalIntervalIntegrand s t φ v).coeFn_toLp
    filter_upwards [Lp.coeFn_sub f₀ f₁, (memLp_cylindricalTimeWindow hK).coeFn_toLp, hstep]
      with z hz hm hp
    rw [hz, Pi.sub_apply, hm, show cylindricalIntervalIntegrandLp s t φ v z = _ from hp, hrep]
    by_cases hzD : z ∈ D
    · obtain ⟨i, hi⟩ := hcover hzD
      rw [cylindricalTimeWindow, indicator_of_mem hzD, indicator_of_mem hzD]
      have hsum : (∑ j : Fin N, ((cell j).indicator (1 : ℝ → ℝ) z.1) •
          K (r (j.val + 1), z.2)) = K (r (i.val + 1), z.2) := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp [indicator_of_mem hi]
        · intro j _ hji
          have hn : z.1 ∉ cell j :=
            fun hj => Set.disjoint_left.1 (hdisjoint hji) hj hi
          simp [indicator_of_notMem hn]
      rw [hsum]
      have hh : dist z (r (i.val + 1), z.2) < δ := by
        rcases z with ⟨a, x⟩
        rw [dist_prod_same_right, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.2), neg_sub]
        exact (sub_lt_sub_left hi.1 _).trans_le (le_of_lt (by rw [hmesh]; exact hsmall))
      have hc' := hclose z (hDC hzD) (r (i.val + 1), z.2) ⟨hrEnds i, mem_univ _⟩ hh
      rw [dist_eq_norm] at hc'
      exact pow_le_pow_left₀ (norm_nonneg _) hc'.le 2
    · have hn (i : Fin N) : z.1 ∉ cell i := fun hi => hzD (hcell i hi)
      rw [cylindricalTimeWindow, indicator_of_notMem hzD, indicator_of_notMem hzD]
      simp [hn]
  have hsq : ‖F‖ ^ 2 ≤ η ^ 2 * c := norm_sq_le_of_window_bound hD hfinite F η hb
  apply (sq_lt_sq₀ (norm_nonneg F) hε.le).1
  calc
    ‖F‖ ^ 2 ≤ η ^ 2 * c := hsq
    _ < η ^ 2 * (c + 1) ^ 2 :=
      mul_lt_mul_of_pos_left (by nlinarith only [hc, sq_nonneg c]) (sq_pos_of_pos hη)
    _ = ε ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ (by positivity : c + 1 ≠ 0)]

end TimeWindow

end YangMillsGlobal
