/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocalAtTarget

/-! # Positive-time smoothing and Duhamel on the two-torus -/

public section

open MeasureTheory Set Filter
open scoped Convolution Topology

namespace YangMillsGlobal

/-- The covering map sends volume on one period cell to the unnormalized torus volume. -/
theorem measurePreserving_torusProj_periodCell :
    MeasurePreserving torusProj
      ((volume : Measure (Fin 2 → ℝ)).restrict (Set.univ.pi fun _ => Ioc 0 (2 * Real.pi)))
      (volume : Measure Torus2) := by
  let P : ℝ := 2 * Real.pi
  let _ : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩
  have h :=
    measurePreserving_pi
      (fun _ : Fin 2 => (volume : Measure ℝ).restrict (Ioc 0 P))
      (fun _ : Fin 2 => (volume : Measure (AddCircle P)))
      (f := fun _ x => (x : AddCircle P))
      (fun _ => by simpa only [zero_add] using AddCircle.measurePreserving_mk P 0)
  rw [← Measure.restrict_pi_pi] at h
  exact h

/-- At positive time the lifted flat heat evolution is smooth in time and space.
The integral on a period cell allows the use of Euclidean convolution on each
neighborhood of the output point. -/
theorem contDiffOn_flatHeatEvolution_positive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : C(Torus2, E)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => flatHeatEvolution (Real.toNNReal q.1) f (torusProj q.2))
      (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Ioc 0 (2 * Real.pi)
  let μ := (volume : Measure (Fin 2 → ℝ)).restrict box
  let R : ℝ := ‖p.2‖ + 2 * Real.pi + 1
  let χ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨R, R + 1, by dsimp [R]; positivity, by linarith⟩
  let g (t : ℝ) (z : Fin 2 → ℝ) := χ z * torusHeatKernel t (torusProj z)
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hπ : Continuous torusProj := torusProj_isOpenQuotientMap.continuous
  have hf : LocallyIntegrable (f ∘ torusProj) μ :=
    (f.continuous.comp hπ).locallyIntegrable
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (Ioi (0 : ℝ) ×ˢ univ) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.mul contDiffOn_torusHeatKernel_lift
  have hsupport (t : ℝ) (z : Fin 2 → ℝ) (_ : t ∈ Ioi (0 : ℝ))
      (hz : z ∉ Metric.closedBall 0 χ.rOut) : g t z = 0 := by
    have h : χ z = 0 := by
      by_contra hn
      have hs : z ∈ Function.support χ := hn
      rw [χ.support_eq] at hs
      exact hz (Metric.ball_subset_closedBall hs)
    simp [g, h]
  have hconv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 2 → ℝ) => ((f ∘ torusProj) ⋆[L, μ] g q.1) q.2)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_convolution_right_with_param L isOpen_Ioi (isCompact_closedBall 0 χ.rOut)
      hsupport hf hg
  apply ((hconv p hp).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).congr_of_eventuallyEq
  have hnear : Ioi (0 : ℝ) ×ˢ Metric.ball p.2 1 ∈ 𝓝 p :=
    (isOpen_Ioi.prod Metric.isOpen_ball).mem_nhds ⟨hp.1, Metric.mem_ball_self zero_lt_one⟩
  filter_upwards [hnear] with q hq
  have ht : 0 < q.1 := hq.1
  have htcoe : (Real.toNNReal q.1 : ℝ) = q.1 := Real.coe_toNNReal _ ht.le
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [htcoe]), htcoe]
  let F (y : Torus2) := torusHeatKernel q.1 (torusProj q.2 - y) • f y
  have hF : Continuous F :=
    ((continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)).smul f.continuous
  have hcell : MeasurePreserving torusProj μ volume := measurePreserving_torusProj_periodCell
  have hint : (∫ y : Torus2, F y) = ∫ y, F (torusProj y) ∂μ := by
    rw [← hcell.map_eq]
    exact integral_map hcell.measurable.aemeasurable hF.aestronglyMeasurable
  change (∫ y : Torus2, F y) = ∫ y, L (f (torusProj y)) (g q.1 (q.2 - y)) ∂μ
  rw [hint]
  apply integral_congr_ae
  have hbox : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  filter_upwards [ae_restrict_mem hbox] with y hy
  have hcoord (i : Fin 2) : y i ∈ Ioc 0 (2 * Real.pi) := hy i (mem_univ _)
  have hy' : ‖y‖ ≤ 2 * Real.pi := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Real.norm_of_nonneg (hcoord i).1.le]
    exact (hcoord i).2
  have hdist : ‖q.2 - p.2‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hq.2
  have hq' : ‖q.2‖ < ‖p.2‖ + 1 := calc
    _ = ‖q.2 - p.2 + p.2‖ := by rw [sub_add_cancel]
    _ ≤ ‖q.2 - p.2‖ + ‖p.2‖ := norm_add_le _ _
    _ < _ := by linarith
  have hbound : ‖q.2 - y‖ ≤ R := by
    dsimp [R]
    linarith [norm_sub_le q.2 y]
  have hχ : χ (q.2 - y) = 1 := χ.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, χ, dist_eq_norm] using hbound)
  have hsub : torusProj (q.2 - y) = torusProj q.2 - torusProj y := by
    ext i
    exact AddCircle.coe_sub (2 * Real.pi) (q.2 i) (y i)
  simp [F, L, g, hχ, hsub]

private theorem continuousOn_of_torusLift {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {f : ℝ × Torus2 → E}
    (hf : ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) => f (q.1, torusProj q.2)) (I ×ˢ univ)) :
    ContinuousOn f (I ×ˢ univ) := by
  let π : ℝ × (Fin 2 → ℝ) → ℝ × Torus2 := Prod.map id torusProj
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hπ.restrictPreimage (I ×ˢ univ)).continuous_comp_iff.mp
  exact continuousOn_iff_continuous_domRestrict.mp hf

private theorem hasDerivAt_torusHeatKernel_time {t : ℝ} (ht : 0 < t) (y : Fin 2 → ℝ) :
    HasDerivAt (fun s => torusHeatKernel s (torusProj y))
      (fderiv ℝ (fun q : ℝ × (Fin 2 → ℝ) => torusHeatKernel q.1 (torusProj q.2)) (t, y)
        (1, 0)) t := by
  have h := (contDiffOn_torusHeatKernel_lift.differentiableOn (by simp) (t, y)
    ⟨ht, mem_univ _⟩).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ _⟩)
  exact h.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t y))

private theorem continuousOn_torusHeatKernel_time :
    ContinuousOn (fun q : ℝ × Torus2 => torusHeatKernel q.1 q.2) (Ioi (0 : ℝ) ×ˢ univ) :=
  continuousOn_of_torusLift contDiffOn_torusHeatKernel_lift.continuousOn

private theorem continuousOn_deriv_torusHeatKernel_time :
    ContinuousOn (fun q : ℝ × Torus2 => deriv (fun s => torusHeatKernel s q.2) q.1)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  apply continuousOn_of_torusLift
  have h := contDiffOn_torusHeatKernel_lift.continuousOn_fderiv_of_isOpen
    (isOpen_Ioi.prod isOpen_univ) (by simp)
  refine (h.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × (Fin 2 → ℝ))))).congr ?_
  intro q hq
  exact (hasDerivAt_torusHeatKernel_time hq.1 q.2).deriv

private theorem hasDerivAt_integral_torus {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → Torus2 → E} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hD : ∀ s ∈ Icc a b, ∀ y, HasDerivAt (fun r => F r y) (G s y) s) :
    HasDerivAt (fun s => ∫ y, F s y) (∫ y, G t y) t := by
  have hslice {H : ℝ → Torus2 → E}
      (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
      {s : ℝ} (hs : s ∈ Icc a b) : Continuous (H s) :=
    continuousOn_univ.mp (hH.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hs, hy⟩))
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set Torus2)))
    |>.exists_bound_of_continuousOn hG
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs =>
      (hslice hF hs).aestronglyMeasurable)
    ((hslice hF ht').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hslice hG ht').aestronglyMeasurable
    (Filter.Eventually.of_forall fun y s hs => hM (s, y) ⟨hs, mem_univ _⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun y s hs => hD s hs y)).2

/-- Differentiate the flat heat evolution in time at positive elapsed time. -/
theorem hasDerivAt_flatHeatEvolution_time {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) (x : Torus2) :
    HasDerivAt (fun s => flatHeatEvolution (Real.toNNReal s) f x)
      (∫ y, deriv (fun s => torusHeatKernel s (x - y)) t • f y) t := by
  have ht' : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  let F (s : ℝ) (y : Torus2) := torusHeatKernel s (x - y) • f y
  let G (s : ℝ) (y : Torus2) := deriv (fun r => torusHeatKernel r (x - y)) s • f y
  have hshift : Continuous (fun q : ℝ × Torus2 => (q.1, x - q.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hmaps : MapsTo (fun q : ℝ × Torus2 => (q.1, x - q.2))
      (Icc (t / 2) (t + 1) ×ˢ univ) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun q hq => ⟨lt_of_lt_of_le (by positivity) hq.1.1, mem_univ _⟩
  have hF : ContinuousOn (Function.uncurry F) (Icc (t / 2) (t + 1) ×ˢ univ) :=
    (continuousOn_torusHeatKernel_time.comp hshift.continuousOn hmaps).smul
      (f.continuous.comp continuous_snd).continuousOn
  have hG : ContinuousOn (Function.uncurry G) (Icc (t / 2) (t + 1) ×ˢ univ) :=
    (continuousOn_deriv_torusHeatKernel_time.comp hshift.continuousOn hmaps).smul
      (f.continuous.comp continuous_snd).continuousOn
  have hD (s : ℝ) (hs : s ∈ Icc (t / 2) (t + 1)) (y : Torus2) :
      HasDerivAt (fun r => F r y) (G s y) s := by
    obtain ⟨z, hz⟩ := torusProj_isOpenQuotientMap.surjective (x - y)
    have htime := hasDerivAt_torusHeatKernel_time (lt_of_lt_of_le (by positivity) hs.1) z
    change HasDerivAt (fun r => torusHeatKernel r (x - y) • f y)
      (deriv (fun r => torusHeatKernel r (x - y)) s • f y) s
    rw [← hz, htime.deriv]
    exact htime.smul_const (f y)
  apply (hasDerivAt_integral_torus ht' hF hG hD).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal _ (le_of_lt hs)
  rw [flatHeatEvolution_apply_pos_kernel_sub (by rwa [hs']), hs']

private theorem iteratedDeriv_two_torusSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) (x : Torus2) (j : Fin 2) :
    iteratedDeriv 2 (fun s : ℝ => f (x + Pi.single j (s : AddCircle (2 * Real.pi)))) 0 =
      torusPartial j (torusPartial j f) x := by
  let g (s : ℝ) := f (x + Pi.single j (s : AddCircle (2 * Real.pi)))
  have h (s : ℝ) :
      deriv g s = torusPartial j f (x + Pi.single j (s : AddCircle (2 * Real.pi))) := by
    have hshift :
        (fun r : ℝ => f (x + Pi.single j (s : AddCircle (2 * Real.pi)) +
          Pi.single j (r : AddCircle (2 * Real.pi)))) = (fun r => g (s + r)) := by
      funext r
      simp only [g, AddCircle.coe_add, Pi.single_add, add_assoc]
    rw [torusPartial, hshift, deriv_comp_const_add, add_zero]
  change iteratedDeriv 2 g 0 = _
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext h]
  rfl

/-- The time derivative of the kernel is the flat Laplacian on the quotient torus. -/
theorem deriv_torusHeatKernel_eq_sum_torusPartial {t : ℝ} (ht : 0 < t) (y : Torus2) :
    deriv (fun s => torusHeatKernel s y) t =
      ∑ j : Fin 2, torusPartial j (torusPartial j (torusHeatKernel t)) y := by
  obtain ⟨x, rfl⟩ := torusProj_surjective y
  rw [deriv_torusHeatKernel ht]
  apply Finset.sum_congr rfl
  intro j _
  let g (s : ℝ) := torusHeatKernel t
    (torusProj x + Pi.single j (s : AddCircle (2 * Real.pi)))
  have h (s : ℝ) :
      torusProj (Function.update x j s) =
        torusProj x + Pi.single j ((s - x j : ℝ) : AddCircle (2 * Real.pi)) := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [torusProj]
    · simp [torusProj, Function.update_of_ne hij, Pi.single_eq_of_ne hij]
  simp_rw [h]
  change iteratedDeriv 2 (fun s => g (s - x j)) (x j) = _
  simpa only [iteratedDeriv_comp_sub_const, sub_self] using
    iteratedDeriv_two_torusSlice (torusHeatKernel t) (torusProj x) j

section PeriodicParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem flatHeat_torusProj_add_single (y : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    torusProj (y + t • Pi.single j 1) =
      torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)) := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, hij]

private theorem flatHeat_hasDerivAt_torusLine {f : Torus2 → E} (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    HasDerivAt (fun t : ℝ => f (x + Pi.single j (t : AddCircle (2 * Real.pi))))
      (torusPartial j f x) 0 := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hline : HasDerivAt (fun s : ℝ => y + s • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa only [id, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
  have hd : DifferentiableAt ℝ (f ∘ torusProj) (y + (0 : ℝ) • Pi.single j 1) :=
    hf.differentiable (by simp) _
  have heq : (fun t : ℝ => f (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) =
      (f ∘ torusProj) ∘ (fun s : ℝ => y + s • Pi.single j (1 : ℝ)) := by
    funext t; simp only [Function.comp_apply, flatHeat_torusProj_add_single]
  have hdiff : DifferentiableAt ℝ
      (fun t : ℝ => f (torusProj y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0 := by
    rw [heq]; exact (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).differentiableAt
  exact hdiff.hasDerivAt          -- torusPartial unfolds to this `deriv` (defeq, @[expose])

private theorem flatHeat_contDiff_torusPartial_comp {f : Torus2 → E}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (j : Fin 2) :
    ContDiff ℝ 1 (torusPartial j f ∘ torusProj) := by
  have h1 : ContDiff ℝ 1 (f ∘ torusProj) := hf.of_le (by norm_num)
  have heq : torusPartial j f ∘ torusProj = fun y => fderiv ℝ (f ∘ torusProj) y (Pi.single j 1) :=
    funext fun y => torusPartial_torusProj (h1.differentiable (by simp) y) j
  rw [heq]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem flatHeat_torusPartial_smul {K : Torus2 → ℝ} {g : Torus2 → E}
    (hK : ContDiff ℝ 1 (K ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    torusPartial j (fun z => K z • g z) x =
      torusPartial j K x • g x + K x • torusPartial j g x := by
  have h := (flatHeat_hasDerivAt_torusLine hK j x).smul (flatHeat_hasDerivAt_torusLine hg j x)
  simp only [AddCircle.coe_zero, Pi.single_zero, add_zero] at h
  change deriv (fun t : ℝ => K (x + Pi.single j (t : AddCircle (2 * Real.pi))) •
    g (x + Pi.single j (t : AddCircle (2 * Real.pi)))) 0 = _
  simpa only [Pi.smul_def', add_comm] using h.deriv

private theorem flatHeat_torusPartial_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →L[ℝ] F) {g : Torus2 → E} (hg : ContDiff ℝ 1 (g ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun z => φ (g z)) x = φ (torusPartial j g x) := by
  unfold torusPartial
  exact (φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flatHeat_hasDerivAt_torusLine hg j x)).deriv

/-- ∂_j (y ↦ h (x - y)) = -(∂_j h)(x - y). -/
private theorem flatHeat_torusPartial_sub_left (h : Torus2 → E)
    (j : Fin 2) (x y : Torus2) :
    torusPartial j (fun z => h (x - z)) y = -torusPartial j h (x - y) := by
  have heq : (fun t : ℝ => h (x - (y + Pi.single j (t : AddCircle (2 * Real.pi))))) =
      (fun t : ℝ => h (x - y + Pi.single j ((-t : ℝ) : AddCircle (2 * Real.pi)))) := by
    funext t
    simp only [AddCircle.coe_neg, Pi.single_neg]
    congr 1
    abel
  unfold torusPartial
  rw [heq]
  simpa only [neg_zero] using
    deriv_comp_neg (fun t : ℝ => h (x - y + Pi.single j (t : AddCircle (2 * Real.pi)))) 0

private theorem flatHeat_integral_torusPartial_mul {K g : Torus2 → ℝ}
    (hK : ContDiff ℝ 1 (K ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) (j : Fin 2) :
    (∫ x, torusPartial j K x * g x) = -∫ x, K x * torusPartial j g x := by
  have h0 := integral_torusPartial_eq_zero (h := fun z => K z • g z) (hK.smul hg) j
  simp_rw [flatHeat_torusPartial_smul hK hg j, smul_eq_mul] at h0
  have cK := continuous_of_continuous_comp_torusProj hK.continuous
  have cg := continuous_of_continuous_comp_torusProj hg.continuous
  have hi1 : Integrable (fun x => torusPartial j K x * g x) :=
    ((continuous_torusPartial hK j).mul cg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun x => K x * torusPartial j g x) :=
    (cK.mul (continuous_torusPartial hg j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add hi1 hi2] at h0
  linarith

/-- Vector-valued periodic integration by parts. -/
theorem integral_torusPartial_smul_eq_neg [CompleteSpace E] {K : Torus2 → ℝ} {g : Torus2 → E}
    (hK : ContDiff ℝ 1 (K ∘ torusProj)) (hg : ContDiff ℝ 1 (g ∘ torusProj)) (j : Fin 2) :
    (∫ x, torusPartial j K x • g x) = -∫ x, K x • torusPartial j g x := by
  have cK := continuous_of_continuous_comp_torusProj hK.continuous
  have cg := continuous_of_continuous_comp_torusProj hg.continuous
  have hi1 : Integrable (fun x => torusPartial j K x • g x) :=
    ((continuous_torusPartial hK j).smul cg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi2 : Integrable (fun x => K x • torusPartial j g x) :=
    (cK.smul (continuous_torusPartial hg j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).injective
  apply ContinuousLinearMap.ext
  intro φ
  change φ (∫ x, torusPartial j K x • g x) = φ (-(∫ x, K x • torusPartial j g x))
  rw [map_neg, ← φ.integral_comp_comm hi1, ← φ.integral_comp_comm hi2]
  simp only [map_smul, smul_eq_mul]
  rw [flatHeat_integral_torusPartial_mul hK (φ.contDiff.comp hg) j]
  simp_rw [flatHeat_torusPartial_clm φ hg j]

/-- Two derivatives move from `y ↦ K (x - y)` onto `u`, with no sign. -/
theorem integral_torusPartial_torusPartial_sub_smul [CompleteSpace E]
    {K : Torus2 → ℝ} {u : Torus2 → E}
    (hK : ContDiff ℝ 2 (K ∘ torusProj)) (hu : ContDiff ℝ 2 (u ∘ torusProj))
    (j : Fin 2) (x : Torus2) :
    (∫ y, torusPartial j (torusPartial j K) (x - y) • u y) =
      ∫ y, K (x - y) • torusPartial j (torusPartial j u) y := by
  have hK1 : ContDiff ℝ 1 (K ∘ torusProj) := hK.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (u ∘ torusProj) := hu.of_le (by norm_num)
  have hK' := flatHeat_contDiff_torusPartial_comp hK j
  have hu' := flatHeat_contDiff_torusPartial_comp hu j
  have hsub {h : Torus2 → ℝ} (hh : ContDiff ℝ 1 (h ∘ torusProj)) :
      ContDiff ℝ 1 ((fun z => h (x - z)) ∘ torusProj) := by
    obtain ⟨a, rfl⟩ := torusProj_surjective x
    have heq : (fun z => h (torusProj a - z)) ∘ torusProj = (h ∘ torusProj) ∘ (fun w => a - w) := by
      funext w; simp only [Function.comp_apply]; congr 1
    rw [heq]; exact hh.comp (contDiff_const.sub contDiff_id)
  calc (∫ y, torusPartial j (torusPartial j K) (x - y) • u y)
      = -∫ y, torusPartial j (fun z => torusPartial j K (x - z)) y • u y := by
        rw [← integral_neg]; congr 1; funext y
        rw [flatHeat_torusPartial_sub_left (torusPartial j K) j x y, neg_smul, neg_neg]
    _ = ∫ y, torusPartial j K (x - y) • torusPartial j u y := by
        rw [integral_torusPartial_smul_eq_neg (hsub hK') hu1 j, neg_neg]
    _ = -∫ y, torusPartial j (fun z => K (x - z)) y • torusPartial j u y := by
        rw [← integral_neg]; congr 1; funext y
        rw [flatHeat_torusPartial_sub_left K j x y, neg_smul, neg_neg]
    _ = ∫ y, K (x - y) • torusPartial j (torusPartial j u) y := by
        rw [integral_torusPartial_smul_eq_neg (hsub hK1) hu' j, neg_neg]

/-- For a twice continuously differentiable datum, the time derivative of the
heat evolution is the heat evolution applied to the flat Laplacian of the datum. -/
theorem hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian [CompleteSpace E]
    {t : ℝ} (ht : 0 < t) (f : C(Torus2, E)) (x : Torus2)
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) :
    HasDerivAt (fun s => flatHeatEvolution (Real.toNNReal s) f x)
      (∫ y, torusHeatKernel t (x - y) •
        ∑ j : Fin 2, torusPartial j (torusPartial j f) y) t := by
  have hKsmooth : ContDiff ℝ (⊤ : ℕ∞) (torusHeatKernel t ∘ torusProj) := by
    have h := contDiffOn_torusHeatKernel_lift.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨ht, hy⟩ : MapsTo (fun y : Fin 2 → ℝ => (t, y)) univ (Ioi 0 ×ˢ univ))
    exact contDiffOn_univ.mp h
  have hK : ContDiff ℝ 2 (torusHeatKernel t ∘ torusProj) := hKsmooth.of_le (by simp)
  have hk (j : Fin 2) : Continuous (torusPartial j (torusPartial j (torusHeatKernel t))) :=
    continuous_torusPartial (flatHeat_contDiff_torusPartial_comp hK j) j
  have hfx (j : Fin 2) : Continuous (torusPartial j (torusPartial j f)) :=
    continuous_torusPartial (flatHeat_contDiff_torusPartial_comp hf j) j
  have hshift : Continuous (fun y : Torus2 => x - y) := continuous_const.sub continuous_id
  have hi1 (j : Fin 2) :
      Integrable (fun y => torusPartial j (torusPartial j (torusHeatKernel t)) (x - y) • f y) :=
    (((hk j).comp hshift).smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 (j : Fin 2) :
      Integrable (fun y => torusHeatKernel t (x - y) • torusPartial j (torusPartial j f) y) :=
    (((continuous_torusHeatKernel ht).comp hshift).smul (hfx j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (hasDerivAt_flatHeatEvolution_time ht f x).congr_deriv
  simp_rw [deriv_torusHeatKernel_eq_sum_torusPartial ht, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finsetSum _ (fun j _ => hi1 j), integral_finsetSum _ (fun j _ => hi2 j)]
  exact Finset.sum_congr rfl fun j _ => integral_torusPartial_torusPartial_sub_smul hK hf j x

end PeriodicParts

/-- The time-dependent integrand in the Duhamel formula is continuous through
the endpoint where the heat evolution has zero duration. -/
theorem continuousOn_flatHeatEvolution_delay {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → C(Torus2, E)} {I : Set ℝ} (hF : ContinuousOn F I) (t : ℝ) :
    ContinuousOn (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (F s)) I := by
  have hlag : Continuous (fun s : ℝ => Real.toNNReal (t - s)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  exact continuous_flatHeatEvolution_apply.comp_continuousOn (hlag.continuousOn.prodMk hF)

/-- Continuous time-dependent forcing gives an interval-integrable Duhamel integrand. -/
theorem intervalIntegrable_flatHeatEvolution_delay {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → C(Torus2, E)} {a t : ℝ} (hF : ContinuousOn F (uIcc a t)) :
    IntervalIntegrable (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (F s)) volume a t :=
  (continuousOn_flatHeatEvolution_delay hF t).intervalIntegrable

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem hasDerivAt_flatHeatEvolution_delay_sub {u : ℝ → C(Torus2, E)}
    {v : C(Torus2, E)} {s : ℝ} (hu : HasDerivAt u v s) (t : ℝ) (x : Torus2) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal (t - r)) (u r - u s) x)
      (flatHeatEvolution (Real.toNNReal (t - s)) v x) s := by
  have hlag : Continuous (fun r : ℝ => Real.toNNReal (t - r)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hpair := (hlag.continuousAt (x := s) |>.tendsto.mono_left nhdsWithin_le_nhds)
    |>.prodMk_nhds hu.tendsto_slope
  have happly := continuous_flatHeatEvolution_apply.continuousAt
    (x := (Real.toNNReal (t - s), v))
  have heval : Continuous (fun f : C(Torus2, E) => f x) :=
    continuous_eval_const x
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (heval.continuousAt.tendsto.comp (happly.tendsto.comp hpair)).congr' ?_
  refine Filter.Eventually.of_forall fun r => ?_
  simp only [slope_def_module, Function.comp_apply, sub_self, map_zero,
    ContinuousMap.zero_apply, sub_zero, map_smul, ContinuousMap.smul_apply]

private theorem hasDerivAt_flatHeatEvolution_delay {u : ℝ → C(Torus2, E)}
    {v F : C(Torus2, E)} {s t : ℝ} (hst : s < t) (x : Torus2)
    (hu : HasDerivAt u v s) (hsp : ContDiff ℝ 2 (u s ∘ torusProj))
    (hEq : ∀ y, v y = (∑ j : Fin 2, torusPartial j (torusPartial j (u s)) y) + F y) :
    HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal (t - r)) (u r) x)
      (flatHeatEvolution (Real.toNNReal (t - s)) F x) s := by
  let τ := Real.toNNReal (t - s)
  have hτ : (τ : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.mpr hst.le)
  have hτpos : (0 : ℝ) < τ := hτ ▸ sub_pos.mpr hst
  let L (y : Torus2) := ∑ j : Fin 2, torusPartial j (torusPartial j (u s)) y
  let A := ∫ y, torusHeatKernel (t - s) (x - y) • L y
  have htime :=
    hasDerivAt_flatHeatEvolution_time_eq_integral_laplacian (sub_pos.mpr hst) (u s) x hsp
  have hfixed : HasDerivAt (fun r => flatHeatEvolution (Real.toNNReal (t - r)) (u s) x)
      (-A) s := htime.comp_const_sub t s
  have hsum := (hasDerivAt_flatHeatEvolution_delay_sub hu t x).add hfixed
  simp only [Pi.add_def] at hsum
  have heq : (fun r => flatHeatEvolution (Real.toNNReal (t - r)) (u r - u s) x +
        flatHeatEvolution (Real.toNNReal (t - r)) (u s) x) =
      fun r => flatHeatEvolution (Real.toNNReal (t - r)) (u r) x := by
    funext r
    rw [map_sub, ContinuousMap.sub_apply, sub_add_cancel]
  rw [heq] at hsum
  have hcancel : flatHeatEvolution τ v x + -A = flatHeatEvolution τ F x := by
    simp only [flatHeatEvolution_apply_pos_kernel_sub hτpos, hτ, A]
    have hL : L = fun y => v y - F y := by
      funext y
      rw [hEq y, add_sub_cancel_right]
    have hK : Continuous (fun y : Torus2 => torusHeatKernel (t - s) (x - y)) :=
      (continuous_torusHeatKernel (sub_pos.mpr hst)).comp (continuous_const.sub continuous_id)
    have hi {f : C(Torus2, E)} : Integrable (fun y => torusHeatKernel (t - s) (x - y) • f y) :=
      (hK.smul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [hL, smul_sub]
    rw [integral_sub (hi (f := v)) (hi (f := F)), neg_sub, add_sub_cancel]
  exact hsum.congr_deriv hcancel

/-- A classical solution of the inhomogeneous heat equation satisfies Duhamel's
formula on the closed time interval, including the zero-delay endpoint. -/
theorem flatHeatEvolution_duhamel {u v F : ℝ → C(Torus2, E)} {a t : ℝ} (hat : a ≤ t)
    (hu : ContinuousOn u (Icc a t)) (hF : ContinuousOn F (Icc a t))
    (hderiv : ∀ s ∈ Ioo a t, HasDerivAt u (v s) s)
    (hsp : ∀ s ∈ Ioo a t, ContDiff ℝ 2 (u s ∘ torusProj))
    (hEq : ∀ s ∈ Ioo a t, ∀ y, v s y =
      (∑ j : Fin 2, torusPartial j (torusPartial j (u s)) y) + F s y) :
    u t = flatHeatEvolution (Real.toNNReal (t - a)) (u a) +
      ∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s) := by
  ext x
  let ev := (ContinuousMap.evalCLM ℝ x : C(Torus2, E) →L[ℝ] E)
  have heval : Continuous (fun f : C(Torus2, E) => f x) :=
    continuous_eval_const x
  have hcont := heval.comp_continuousOn (continuousOn_flatHeatEvolution_delay hu t)
  have hconF := continuousOn_flatHeatEvolution_delay hF t
  have hconF' := heval.comp_continuousOn hconF
  rw [← uIcc_of_le hat] at hconF hconF'
  have hi := hconF.intervalIntegrable (μ := volume)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hcont
    (fun s hs => hasDerivAt_flatHeatEvolution_delay hs.2 x (hderiv s hs) (hsp s hs) (hEq s hs))
    hconF'.intervalIntegrable
  change (∫ s in a..t, ev (flatHeatEvolution (Real.toNNReal (t - s)) (F s))) = _ at hint
  rw [ev.intervalIntegral_comp_comm hi] at hint
  change ev (∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s)) =
    flatHeatEvolution (Real.toNNReal (t - t)) (u t) x -
      flatHeatEvolution (Real.toNNReal (t - a)) (u a) x at hint
  rw [sub_self, Real.toNNReal_zero, flatHeatEvolution_zero, ContinuousLinearMap.id_apply] at hint
  change u t x = flatHeatEvolution (Real.toNNReal (t - a)) (u a) x +
    ev (∫ s in a..t, flatHeatEvolution (Real.toNNReal (t - s)) (F s))
  rw [hint]
  abel

end Duhamel

end YangMillsGlobal
