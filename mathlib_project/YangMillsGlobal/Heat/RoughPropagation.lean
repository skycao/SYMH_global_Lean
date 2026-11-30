/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Heat.IsPropagationFrom
public import YangMillsGlobal.Gauge.GaugeActionApproximation
public import YangMillsGlobal.Heat.RoughEvolution
public import YangMillsGlobal.Heat.PositiveTimeHigherTimeSpaceRegularity
public import YangMillsGlobal.Frozen.Section11.TorusContinuousTestDual
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeEvolutionKernelTime
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel

/-! # Initial trace and propagation of rough heat data -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


theorem isRepresentedBy_torusContinuousTestDual (f : C(Torus2, E)) :
    IsRepresentedBy (torusContinuousTestDual f) f :=
  isRepresentedBy_integralTestDual f (integrable_of_continuous_torus f.continuous)

theorem isDistribution_torusContinuousTestDual (f : C(Torus2, E)) :
    IsDistribution (torusContinuousTestDual f) :=
  (isRepresentedBy_torusContinuousTestDual f).isDistribution
    (integrable_of_continuous_torus f.continuous)

variable [CompleteSpace E]

private theorem norm_flatHeatEvolution_apply_le (r : ℝ≥0) (f : C(Torus2, E)) :
    ‖flatHeatEvolution r f‖ ≤ ‖f‖ :=
  ((flatHeatEvolution r).le_opNorm f).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_flatHeatEvolution_le_one (E := E) r) (norm_nonneg f))

/-- Applying the flat heat semigroup to a continuous representative is a
contraction in the exact frozen negative Hölder norm. -/
theorem negHolderNorm_torusContinuousTestDual_flatHeatEvolution_le
    {α : ℝ} (hα : α < 0) (r : ℝ≥0) (f : C(Torus2, E)) :
    negHolderNorm α (torusContinuousTestDual (flatHeatEvolution r f)) ≤
      negHolderNorm α (torusContinuousTestDual f) := by
  let F := flatHeatEvolution r f
  rw [negHolderNorm, ite_eq_left ⟨hα, isDistribution_torusContinuousTestDual F⟩]
  refine iSup₂_le fun t ht => iSup_le fun x => ?_
  let U := flatHeatEvolution (Real.toNNReal t) f
  have hComm : flatHeatEvolution (Real.toNNReal t) F = flatHeatEvolution r U := by
    dsimp only [F, U]
    rw [← flatHeatEvolution_add, ← flatHeatEvolution_add, add_comm]
  rw [← flatHeatEvolution_eq_heatFlow ht.1 F (isRepresentedBy_torusContinuousTestDual F), hComm]
  have hn : ‖flatHeatEvolution r U x‖ₑ ≤ ‖U‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (((flatHeatEvolution r U).norm_coe_le_norm x).trans (norm_flatHeatEvolution_apply_le r U))
  refine (mul_le_mul' le_rfl hn).trans ?_
  rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
  refine iSup_le fun y => ?_
  simpa only [U, flatHeatEvolution_eq_heatFlow ht.1 f (isRepresentedBy_torusContinuousTestDual f)]
    using le_negHolderNorm_of_isDistribution hα (isDistribution_torusContinuousTestDual f) ht y

/-- Continuous torus fields represent elements of the little negative
Hölder space. Smooth approximants are positive-time flat heat evolutions. -/
theorem torusContinuousTestDual_mem_negHolderSpace {α : ℝ} (hα : α < 0) (f : C(Torus2, E)) :
    torusContinuousTestDual f ∈ negHolderSpace α := by
  let r (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : (0 : ℝ) < r n := by
    rw [NNReal.coe_pos]
    exact div_pos zero_lt_one (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) := flatHeatEvolution (r n) f
  refine ⟨isDistribution_torusContinuousTestDual f, fun n => F n,
    fun n => torusContinuousTestDual (F n), ?_, ?_⟩
  · intro n
    refine ⟨?_, isRepresentedBy_torusContinuousTestDual (F n)⟩
    have h := (contDiffOn_flatHeatEvolution_positive f).comp_contDiff
      (contDiff_const.prodMk contDiff_id) fun y => ⟨hr n, mem_univ y⟩
    change ContDiff ℝ ∞ (flatHeatEvolution (Real.toNNReal (r n : ℝ)) f ∘ torusProj) at h
    rwa [Real.toNNReal_coe] at h
  · have hF : Tendsto F atTop (𝓝 f) := by
      simpa only [flatHeatEvolution_zero, ContinuousLinearMap.id_apply, Function.comp_def, F] using
        (continuousAt_flatHeatEvolution_zero f).tendsto.comp hrLim
    have h := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hF
      (fun n => isRepresentedBy_torusContinuousTestDual (F n))
      (isRepresentedBy_torusContinuousTestDual f)
    exact h.congr' (.of_forall fun n => by rw [← neg_sub, negHolderNorm_neg])

end Representatives

section FreeTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem negHolderNorm_sub_le_add_sub {α : ℝ} (hα : α < 0)
    {u v w : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v) (hw : IsDistribution w) :
    negHolderNorm α (u - w) ≤ negHolderNorm α (u - v) + negHolderNorm α (v - w) := by
  calc
    _ = negHolderNorm α ((u - v) + (v - w)) := by congr 1; abel
    _ ≤ _ := negHolderNorm_add_le_of_isDistribution hα (hu.sub hv) (hv.sub hw)

omit [CompleteSpace E] in
private theorem negHolderNorm_sub_comm (α : ℝ) (u v : TestDual E) :
    negHolderNorm α (u - v) = negHolderNorm α (v - u) := by
  rw [← neg_sub v u, negHolderNorm_neg]

private theorem tendsto_flatHeatEvolution_of_tendsto_negHolderNorm {κ t : ℝ}
    (hκ : 0 < κ) (ht : t ∈ Ioc (0 : ℝ) 1) {u : TestDual E} (hu : IsDistribution u)
    (f : ℕ → C(Torus2, E))
    (hf : Tendsto (fun n => negHolderNorm (-κ) (u - torusContinuousTestDual (f n))) atTop (𝓝 0))
    (g : C(Torus2, E)) (hg : ∀ x, g x = heatFlow t u x) :
    Tendsto (fun n => flatHeatEvolution (Real.toNNReal t) (f n)) atTop (𝓝 g) := by
  let p := t ^ (κ / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos ht.1 _
  let F (n : ℕ) := flatHeatEvolution (Real.toNNReal t) (f n)
  have hSize (n : ℕ) :
      ENNReal.ofReal p * ‖F n - g‖ₑ ≤ negHolderNorm (-κ) (u - torusContinuousTestDual (f n)) := by
    rw [ContinuousMap.enorm_eq_iSup_enorm, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    let v := torusContinuousTestDual (f n)
    have hv : IsDistribution v := isDistribution_torusContinuousTestDual (f n)
    have hx : (F n - g) x = -heatFlow t (u - v) x := by
      rw [ContinuousMap.sub_apply, hg, sub_eq_add_neg u v, heatFlow_add_of_isDistribution hu hv.neg
        ht.1, heatFlow_neg]
      dsimp only [F, v]
      rw [flatHeatEvolution_eq_heatFlow ht.1 (f n) (isRepresentedBy_torusContinuousTestDual (f n))]
      abel
    rw [hx, enorm_neg]
    simpa only [neg_neg, p] using
      le_negHolderNorm_of_isDistribution (neg_lt_zero.mpr hκ) (hu.sub hv) ht x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < p * ε := mul_pos hp hε
  have hε'' : (0 : ℝ≥0∞) < ENNReal.ofReal (p * ε) := ENNReal.ofReal_pos.mpr hε'
  filter_upwards [hf.eventually (Iio_mem_nhds hε'')] with n hn
  have h := (hSize n).trans_lt hn
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hp.le] at h
  have hnDist : ‖F n - g‖ < ε :=
    lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff hε').mp h) hp.le
  simpa only [dist_eq_norm, F] using hnDist

private theorem negHolderNorm_sub_flatHeatLimit_le {α : ℝ} (hα : α < 0)
    {u : TestDual E} (hu : IsDistribution u) (f : ℕ → C(Torus2, E))
    (hf : Tendsto (fun n => negHolderNorm α (u - torusContinuousTestDual (f n))) atTop (𝓝 0))
    (r : ℝ≥0) (g : C(Torus2, E))
    (hg : Tendsto (fun m => flatHeatEvolution r (f m)) atTop (𝓝 g)) (n : ℕ) :
    negHolderNorm α
      (torusContinuousTestDual g - torusContinuousTestDual (flatHeatEvolution r (f n)))
      ≤ negHolderNorm α (u - torusContinuousTestDual (f n)) := by
  let P := torusContinuousTestDual (E := E)
  let F (m : ℕ) := flatHeatEvolution r (f m)
  let N (m : ℕ) := negHolderNorm α (u - P (f m))
  have hDist (m : ℕ) : IsDistribution (P (f m)) :=
    isDistribution_torusContinuousTestDual (f m)
  have hApprox (m : ℕ) : negHolderNorm α (P (f m) - P (f n)) ≤ N m + N n := by
    refine (negHolderNorm_sub_le_add_sub hα (hDist m) hu (hDist n)).trans_eq ?_
    rw [negHolderNorm_sub_comm α (P (f m)) u]
  have hHeat (m : ℕ) : negHolderNorm α (P (F m) - P (F n)) ≤ N m + N n := by
    rw [← map_sub, ← map_sub]
    exact (negHolderNorm_torusContinuousTestDual_flatHeatEvolution_le hα r (f m - f n)).trans
      (by simpa only [map_sub] using hApprox m)
  have hBound (m : ℕ) :
      negHolderNorm α (P g - P (F n)) ≤ ENNReal.ofReal ‖F m - g‖ + N m + N n := by
    have hRep := negHolderNorm_sub_le_of_isRepresentedBy hα g (F m)
      (isRepresentedBy_torusContinuousTestDual g) (isRepresentedBy_torusContinuousTestDual (F m))
    rw [norm_sub_rev] at hRep
    have hTri := negHolderNorm_sub_le_add_sub hα (isDistribution_torusContinuousTestDual g)
      (isDistribution_torusContinuousTestDual (F m)) (isDistribution_torusContinuousTestDual (F n))
    exact hTri.trans ((add_le_add hRep (hHeat m)).trans_eq (add_assoc _ _ _).symm)
  have hE : Tendsto (fun m => ENNReal.ofReal ‖F m - g‖) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  have hLim : Tendsto (fun m => ENNReal.ofReal ‖F m - g‖ + N m + N n) atTop (𝓝 (N n)) := by
    simpa only [zero_add] using (hE.add hf).add (tendsto_const_nhds (x := N n))
  exact ge_of_tendsto hLim (Eventually.of_forall hBound)

private theorem negHolderNorm_zero_of_neg {α : ℝ} (hα : α < 0) :
    negHolderNorm (E := E) α 0 = 0 := by
  have h := (isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E))).negHolderNorm_le hα 0
  exact le_antisymm (by simpa only [map_zero, norm_zero, ENNReal.ofReal_zero] using h) zero_le

private theorem tendsto_freeHeatTrace_at_zero {κ T : ℝ}
    (hκ : 0 < κ) (hT₁ : T ≤ 1) {u : TestDual E} (hu : u ∈ negHolderSpace (-κ))
    (g : ℝ → C(Torus2, E)) (hg : ∀ t ∈ Ioc 0 T, ∀ x, g t x = heatFlow t u x) :
    Tendsto (fun s => negHolderNorm (-κ)
      ((if s ∈ Ioc 0 T then torusContinuousTestDual (g s) else u) - u)) (𝓝[Icc 0 T] 0) (𝓝 0) := by
  classical
  obtain ⟨hDist, f, v, hf, hTrace⟩ := hu
  let P := torusContinuousTestDual (E := E)
  let H (n : ℕ) : C(Torus2, E) :=
    ⟨f n, continuous_of_continuous_comp_torusProj (hf n).1.continuous⟩
  have hRep (n : ℕ) : v n = P (H n) :=
    (hf n).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (H n))
  let N (n : ℕ) := negHolderNorm (-κ) (u - P (H n))
  have hN : Tendsto N atTop (𝓝 0) := by
    simpa only [hRep] using hTrace
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_of_ge (zero_le : 0 ≤ b) hb).elim, ?_⟩
  intro b hb
  have hNb : Tendsto (fun n => N n + N n) atTop (𝓝 0) := by
    simpa only [zero_add] using hN.add hN
  obtain ⟨n, hn⟩ := (hNb.eventually (Iio_mem_nhds hb)).exists
  let F (s : ℝ) := flatHeatEvolution (Real.toNNReal s) (H n)
  let D (s : ℝ) := negHolderNorm (-κ) (P (F s) - P (H n))
  have hF : Tendsto F (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (H n)) := by
    have h := (continuous_flatHeatEvolution (H n)).comp continuous_real_toNNReal
    simpa only [F, Function.comp_def, ContinuousWithinAt, Real.toNNReal_zero,
      flatHeatEvolution_zero, ContinuousLinearMap.id_apply] using
      h.continuousWithinAt (s := Icc (0 : ℝ) T) (x := (0 : ℝ))
  have hD : Tendsto D (𝓝[Icc (0 : ℝ) T] 0) (𝓝 0) :=
    tendsto_negHolderNorm_sub_of_isRepresentedBy hα hF
      (fun s => isRepresentedBy_torusContinuousTestDual (F s))
      (isRepresentedBy_torusContinuousTestDual (H n))
  have hSum : Tendsto (fun s => N n + D s + N n) (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (N n + N n)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := N n)).add hD).add (tendsto_const_nhds (x := N n))
  filter_upwards [hSum.eventually (Iio_mem_nhds hn)] with s hs
  by_cases hPos : s ∈ Ioc 0 T
  · rw [ite_eq_left hPos]
    have hFT := tendsto_flatHeatEvolution_of_tendsto_negHolderNorm hκ
      ⟨hPos.1, hPos.2.trans hT₁⟩ hDist H hN (g s) (hg s hPos)
    have hE := negHolderNorm_sub_flatHeatLimit_le hα hDist H hN (Real.toNNReal s) (g s) hFT n
    have hTri := negHolderNorm_sub_le_add_sub hα (isDistribution_torusContinuousTestDual (g s))
      (isDistribution_torusContinuousTestDual (F s)) hDist
    have hTri' := negHolderNorm_sub_le_add_sub hα (isDistribution_torusContinuousTestDual (F s))
      (isDistribution_torusContinuousTestDual (H n)) hDist
    rw [negHolderNorm_sub_comm (-κ) (P (H n)) u] at hTri'
    exact (hTri.trans ((add_le_add hE hTri').trans_eq (add_assoc _ _ _).symm)).trans_lt hs
  · simpa only [ite_eq_right hPos, sub_self, negHolderNorm_zero_of_neg hα] using hb

/-- The actual frozen flat heat flow has its little negative Hölder datum
as a norm-continuous initial trace on each initial slab of length at most one. -/
theorem exists_contNegHolderOn_flatHeatTrace {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) {u : TestDual E}
    (hu : u ∈ negHolderSpace (-κ)) :
    ∃ U : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) U ∧ U 0 = u ∧
      ∃ g : ℝ → C(Torus2, E), ContinuousOn g (Ioc 0 T) ∧
        ∀ t ∈ Ioc 0 T, (∀ x, g t x = heatFlow t u x) ∧ IsRepresentedBy (U t) (g t) := by
  classical
  obtain ⟨F, _, hF⟩ := exists_weighted_flatHeatDatum hκ hT hT₁ hu
  let g := roughHeatUnweight hT (κ / 2) F
  have hg : ContinuousOn g (Ioc 0 T) := by
    exact (continuousOn_id.rpow_const (fun _ (ht : _ ∈ Ioc 0 T) => Or.inl ht.1.ne')).smul
      (F.continuous.Icc_extend' (h := hT)).continuousOn
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) : g t x = heatFlow t u x := by
    have ht' := Ioc_subset_Icc_self ht
    change (t ^ (-(κ / 2)) • IccExtend hT F t) x = _
    rw [IccExtend_of_mem hT F ht', ContinuousMap.smul_apply, hF, smul_smul,
      ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, one_smul]
  let U (t : ℝ) := if t ∈ Ioc 0 T then torusContinuousTestDual (g t) else u
  have hU₀ : U 0 = u := by simp only [U, mem_Ioc, lt_irrefl, false_and, ite_false]
  have hRep (t : ℝ) (ht : t ∈ Ioc 0 T) : IsRepresentedBy (U t) (g t) := by
    simpa only [U, ite_eq_left ht] using isRepresentedBy_torusContinuousTestDual (g t)
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  refine ⟨U, ⟨?_, ?_⟩, hU₀, g, hg, fun t ht => ⟨hEq t ht, hRep t ht⟩⟩
  · intro t ht
    by_cases ht₀ : t ∈ Ioc 0 T
    · simpa only [U, ite_eq_left ht₀] using
        torusContinuousTestDual_mem_negHolderSpace hα (g t)
    · simpa only [U, ite_eq_right ht₀] using hu
  · intro t ht
    rcases ht.1.eq_or_lt with h₀ | ht₀
    · subst t
      rw [hU₀]
      exact tendsto_freeHeatTrace_at_zero hκ hT₁ hu g hEq
    · have htP : t ∈ Ioc 0 T := ⟨ht₀, ht.2⟩
      have hOpen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht₀
      have hC : ContinuousWithinAt g (Icc 0 T) t :=
        (continuousWithinAt_inter hOpen).mp ((hg t htP).mono fun _ hq => ⟨hq.2, hq.1.2⟩)
      have h := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hC
        (fun s => isRepresentedBy_torusContinuousTestDual (g s)) (hRep t htP)
      apply h.congr'
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hOpen] with r hr hr₀
      rw [show U r = torusContinuousTestDual (g r) from ite_eq_left ⟨hr₀, hr.2⟩]

/-- Adding the continuous torus correction of a weighted mild solution
preserves the exact negative Hölder trace when the correction is zero at
the initial face. -/
theorem exists_contNegHolderOn_flatHeatTrace_add_correction {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 ≤ T) (hT₁ : T ≤ 1) {u : TestDual E}
    (hu : u ∈ negHolderSpace (-κ)) (R : C(Icc (0 : ℝ) T, C(Torus2, E)))
    (hR : R ⟨0, le_rfl, hT⟩ = 0) :
    ∃ W : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) W ∧ W 0 = u ∧
      ∀ t : Ioc (0 : ℝ) T, IsRepresentedBy (W t) (fun x =>
        heatFlow t u x + R ⟨t, t.property.1.le, t.property.2⟩ x) := by
  obtain ⟨U, hU, hU₀, g, _, hG⟩ := exists_contNegHolderOn_flatHeatTrace hκ hT hT₁ hu
  let V := IccExtend hT R
  let P := torusContinuousTestDual (E := E)
  let W (t : ℝ) := U t + P (V t)
  have hW₀ : W 0 = u := by
    change U 0 + P (IccExtend hT R 0) = u
    rw [IccExtend_of_mem hT R (left_mem_Icc.mpr hT), hR, map_zero, add_zero, hU₀]
  have hWEq (t : ℝ) (ht : t ∈ Ioc 0 T) : W t = P (g t + V t) := by
    have h := (hG t ht).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (g t))
    change U t + P (V t) = P (g t + V t)
    rw [h, map_add]
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  refine ⟨W, ⟨?_, ?_⟩, hW₀, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h₀ | ht₀
    · subst t
      rwa [hW₀]
    · rw [hWEq t ⟨ht₀, ht.2⟩]
      exact torusContinuousTestDual_mem_negHolderSpace hα (g t + V t)
  · intro t ht
    have hContV : Continuous V := R.continuous.Icc_extend' (h := hT)
    have hV := tendsto_negHolderNorm_sub_of_isRepresentedBy hα
      (hContV.continuousWithinAt (s := Icc (0 : ℝ) T) (x := t))
      (fun s => isRepresentedBy_torusContinuousTestDual (V s))
      (isRepresentedBy_torusContinuousTestDual (V t))
    have hSum : Tendsto (fun s =>
        negHolderNorm (-κ) (U s - U t) + negHolderNorm (-κ) (P (V s) - P (V t)))
        (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa only [zero_add] using (hU.2 t ht).add hV
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hSub : W s - W t = (U s - U t) + (P (V s) - P (V t)) := by
      dsimp only [W]
      abel
    rw [hSub]
    exact negHolderNorm_add_le_of_isDistribution hα ((hU.1 s hs).1.sub (hU.1 t ht).1)
      ((isDistribution_torusContinuousTestDual (V s)).sub
        (isDistribution_torusContinuousTestDual (V t)))
  · intro t
    rw [hWEq t t.property]
    have ht := Ioc_subset_Icc_self t.property
    have hfun : ((g t + V t : C(Torus2, E)) : Torus2 → E) =
        fun x => heatFlow t u x + R ⟨t, ht⟩ x := by
      funext x
      change g t x + IccExtend hT R t x = _
      rw [(hG t t.property).1 x, IccExtend_of_mem hT R ht]
    rw [← hfun]
    exact isRepresentedBy_torusContinuousTestDual (g t + V t)

end FreeTrace

section Restart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem toNNReal_sub_add {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    Real.toNNReal (t - r) + Real.toNNReal r = Real.toNNReal t := by
  rw [Real.toNNReal_add_toNNReal (sub_nonneg.mpr hrt) hr, sub_add_cancel]

/-- The flat evolution at positive times restarts on the actual Fourier
heat flow of a little negative Hölder datum. -/
theorem flatHeatEvolution_heatFlow_restart {κ r t : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) {u : TestDual E} (hu : u ∈ negHolderSpace (-κ))
    (g G : C(Torus2, E)) (hg : ∀ x, g x = heatFlow r u x)
    (hG : ∀ x, G x = heatFlow t u x) :
    flatHeatEvolution (Real.toNNReal (t - r)) g = G := by
  obtain ⟨hDist, f, v, hf, hTrace⟩ := hu
  let H (n : ℕ) : C(Torus2, E) :=
    ⟨f n, continuous_of_continuous_comp_torusProj (hf n).1.continuous⟩
  have hRep (n : ℕ) : v n = torusContinuousTestDual (H n) :=
    (hf n).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (H n))
  have hH : Tendsto (fun n => negHolderNorm (-κ) (u - torusContinuousTestDual (H n)))
      atTop (𝓝 0) := by simpa only [hRep] using hTrace
  have hSmall := tendsto_flatHeatEvolution_of_tendsto_negHolderNorm hκ
    ⟨hr, hrt.trans ht⟩ hDist H hH g hg
  have hLarge := tendsto_flatHeatEvolution_of_tendsto_negHolderNorm hκ
    ⟨hr.trans_le hrt, ht⟩ hDist H hH G hG
  let L := flatHeatEvolution (E := E) (Real.toNNReal (t - r))
  have hRestart : Tendsto (fun n => L (flatHeatEvolution (Real.toNNReal r) (H n)))
      atTop (𝓝 (L g)) := L.continuous.continuousAt.tendsto.comp hSmall
  have hTime (n : ℕ) : flatHeatEvolution (Real.toNNReal t) (H n) =
      L (flatHeatEvolution (Real.toNNReal r) (H n)) := by
    change _ = flatHeatEvolution (Real.toNNReal (t - r)) (flatHeatEvolution (Real.toNNReal r) (H n))
    rw [← flatHeatEvolution_add, toNNReal_sub_add hr.le hrt]
  exact tendsto_nhds_unique hRestart (hLarge.congr hTime)

private theorem flatHeatEvolution_comp_flatHeatPartial (s t : ℝ≥0) (ht : (0 : ℝ) < t)
    (j : Fin 2) (f : C(Torus2, E)) :
    flatHeatEvolution s (flatHeatEvolutionPartial j t f) =
      flatHeatEvolutionPartial j (↑(s + t) : ℝ) f := by
  by_cases hs : (0 : ℝ) < s
  · have hC : ContDiff ℝ 1 (flatHeatEvolution t f ∘ torusProj) := by
      rw [← flatHeatEvolutionC1_fst t ht f]
      exact contDiff_torusC1Value _
    let h : C(Torus2, E) := ⟨torusPartial j (flatHeatEvolution t f), continuous_torusPartial hC j⟩
    have hEq : flatHeatEvolutionPartial j t f = h := by
      ext x
      exact flatHeatEvolutionPartial_eq_torusPartial j ht f x
    have hst : (0 : ℝ) < (↑(s + t) : ℝ) := by rw [NNReal.coe_add]; exact add_pos hs ht
    rw [hEq, show h = ⟨torusPartial j (flatHeatEvolution t f), continuous_torusPartial hC j⟩
      from rfl, flatHeatEvolution_torusPartial_eq j hs _ hC]
    ext x
    rw [flatHeatEvolutionPartial_eq_torusPartial j hs,
      flatHeatEvolutionPartial_eq_torusPartial j hst, flatHeatEvolution_add]
  · have hs₀ : s = 0 := by
      apply Subtype.ext
      exact le_antisymm (le_of_not_gt hs) s.property
    simp only [hs₀, flatHeatEvolution_zero, ContinuousLinearMap.id_apply, zero_add]

private theorem roughHeatVolterraIntegral_restart
    (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) (f : ℝ → C(Torus2, E))
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hIntegrable₁ : IntervalIntegrable (fun s => K (r - s) (f s)) volume 0 r)
    (hIntegrable₂ : IntervalIntegrable (fun s => K (t - s) (f s)) volume 0 t)
    (hSemigroup : ∀ s ∈ Ioo (0 : ℝ) r, flatHeatEvolution (Real.toNNReal (t - r))
      (K (r - s) (f s)) = K (t - s) (f s)) :
    roughHeatVolterraIntegral K f t =
      flatHeatEvolution (Real.toNNReal (t - r)) (roughHeatVolterraIntegral K f r) +
        ∫ s in r..t, K (t - s) (f s) := by
  have ht : 0 ≤ t := hr.trans hrt
  have hEarly := hIntegrable₂.mono_set (c := 0) (d := r) (by
    rw [uIcc_of_le hr, uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hrt)
  have hLate := hIntegrable₂.mono_set (c := r) (d := t) (by
    rw [uIcc_of_le hrt, uIcc_of_le ht]
    exact Icc_subset_Icc hr le_rfl)
  rw [roughHeatVolterraIntegral, roughHeatVolterraIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals hEarly hLate,
    ← (flatHeatEvolution (E := E) (Real.toNNReal (t - r))).intervalIntegral_comp_comm hIntegrable₁]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hr fun s hs => (hSemigroup s hs).symm

private noncomputable def roughHeatKernel (i : Option (Fin 2)) (r : ℝ) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem roughHeatKernel_none :
    roughHeatKernel (E := E) none = fun r => flatHeatEvolution (Real.toNNReal r) := rfl

private theorem roughHeatKernel_some (j : Fin 2) :
    roughHeatKernel (E := E) (some j) = flatHeatEvolutionPartial j := rfl

private theorem flatHeatEvolution_apply_roughHeatKernel (i : Option (Fin 2))
    {s r t : ℝ} (hsr : s < r) (hrt : r ≤ t) (f : C(Torus2, E)) :
    flatHeatEvolution (Real.toNNReal (t - r)) (roughHeatKernel i (r - s) f) =
      roughHeatKernel i (t - s) f := by
  have hDelay := toNNReal_sub_add (r := r - s) (t := t - s) (sub_nonneg.mpr hsr.le)
    (sub_le_sub_right hrt s)
  rw [show t - s - (r - s) = t - r by ring] at hDelay
  cases i with
  | none => rw [roughHeatKernel_none, ← flatHeatEvolution_add, hDelay]
  | some j =>
    have hr₀ : (0 : ℝ) < (Real.toNNReal (r - s) : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hsr.le)]
      exact sub_pos.mpr hsr
    have h := flatHeatEvolution_comp_flatHeatPartial (Real.toNNReal (t - r))
      (Real.toNNReal (r - s)) hr₀ j f
    rw [hDelay, Real.coe_toNNReal _ (sub_nonneg.mpr (hsr.le.trans hrt)),
      Real.coe_toNNReal _ (sub_nonneg.mpr hsr.le)] at h
    exact h

/-- A divergence-form rough mild path satisfies the usual Duhamel identity
between any two positive times. Each frozen free term is represented by
its actual Fourier heat field. -/
theorem roughDivergenceHeatMild_restart {κ T : ℝ} (hκ : 0 < κ) (hT : T ≤ 1)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (F u : ℝ → C(Torus2, E))
    (B : Fin 2 → ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (c : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hFree : ∀ t ∈ Ioc 0 T, ∀ x, F t x = heatFlow t u₀ x)
    (hMild : ∀ t ∈ Ioc 0 T, u t = F t +
      (roughHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        (fun s => c s (u s)) t +
        ∑ j, roughHeatVolterraIntegral (flatHeatEvolutionPartial j) (fun s => B j s (u s)) t))
    (hI₀ : ∀ t ∈ Ioc 0 T, IntervalIntegrable
      (fun s => flatHeatEvolution (Real.toNNReal (t - s)) (c s (u s))) volume 0 t)
    (hI₁ : ∀ j t, t ∈ Ioc 0 T → IntervalIntegrable
      (fun s => flatHeatEvolutionPartial j (t - s) (B j s (u s))) volume 0 t)
    {r t : ℝ} (hr : r ∈ Ioc 0 T) (ht : t ∈ Ioc 0 T) (hrt : r ≤ t) :
    u t = flatHeatEvolution (Real.toNNReal (t - r)) (u r) +
      ((∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (c s (u s))) +
        ∑ j, ∫ s in r..t, flatHeatEvolutionPartial j (t - s) (B j s (u s))) := by
  let P (i : Option (Fin 2)) (s : ℝ) := (i.elim c B) s (u s)
  let H := flatHeatEvolution (E := E) (Real.toNNReal (t - r))
  have hMil (z : ℝ) (hz : z ∈ Ioc 0 T) :
      u z = F z + ∑ i, roughHeatVolterraIntegral (roughHeatKernel i) (P i) z := by
    simpa only [Fintype.sum_option, roughHeatKernel_none, roughHeatKernel_some,
      P, Option.elim_none, Option.elim_some] using hMild z hz
  have hInt (i : Option (Fin 2)) (z : ℝ) (hz : z ∈ Ioc 0 T) :
      IntervalIntegrable (fun s => roughHeatKernel i (z - s) (P i s)) volume 0 z := by
    cases i with
    | none => exact hI₀ z hz
    | some j => exact hI₁ j z hz
  have hSplit (i : Option (Fin 2)) :
      roughHeatVolterraIntegral (roughHeatKernel i) (P i) t =
        H (roughHeatVolterraIntegral (roughHeatKernel i) (P i) r) +
          ∫ s in r..t, roughHeatKernel i (t - s) (P i s) :=
    roughHeatVolterraIntegral_restart _ _ hr.1.le hrt (hInt i r hr) (hInt i t ht)
      (fun s hs => flatHeatEvolution_apply_roughHeatKernel i hs.2 hrt (P i s))
  have hF : H (F r) = F t :=
    flatHeatEvolution_heatFlow_restart hκ hr.1 hrt (ht.2.trans hT) hu₀
      (F r) (F t) (hFree r hr) (hFree t ht)
  have hEq : u t = H (u r) + ∑ i, ∫ s in r..t, roughHeatKernel i (t - s) (P i s) := by
    rw [hMil t ht, hMil r hr, map_add, map_sum, hF]
    simp only [hSplit, Finset.sum_add_distrib, add_assoc]
  simpa only [Fintype.sum_option, roughHeatKernel_none, roughHeatKernel_some,
    P, Option.elim_none, Option.elim_some] using hEq

end Restart

section ShortSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem roughHeatUnweight_norm {T : ℝ} (hT : 0 ≤ T) (γ : ℝ)
    (v : C(Icc (0 : ℝ) T, C(Torus2, E))) (s : ℝ) (hs : s ∈ Ioc 0 T) :
    ‖roughHeatUnweight hT γ v s‖ ≤ ‖v‖ * s ^ (-γ) := by
  rw [roughHeatUnweight, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm (projIcc 0 T hT s))
    (Real.rpow_nonneg hs.1.le _)

private theorem continuous_roughHeatKernel (i : Option (Fin 2)) :
    Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, E) => roughHeatKernel i p.1 p.2) := by
  cases i with
  | none =>
    exact continuous_flatHeatEvolution_apply.comp
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)
  | some j => exact continuous_flatHeatEvolutionPartial_apply j

private theorem exists_norm_roughHeatKernel_le (i : Option (Fin 2)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ r, 0 < r → ‖roughHeatKernel (E := E) i r‖ ≤ K * r ^ (-(i.elim 0 fun _ => 1 / 2 : ℝ)) := by
  cases i with
  | none =>
    refine ⟨1, zero_le_one, fun r _ => ?_⟩
    simpa only [Option.elim_none, roughHeatKernel_none, neg_zero, Real.rpow_zero, mul_one]
      using norm_flatHeatEvolution_le_one (E := E) (Real.toNNReal r)
  | some j => exact exists_norm_flatHeatEvolutionPartial_le (E := E) j

omit [CompleteSpace E] in
private theorem roughHeatCoefficient_bound {κ b C M s : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (P : C(Torus2, E) →L[ℝ] C(Torus2, E)) (u : C(Torus2, E))
    (hP : ‖P‖ ≤ C * s ^ (-b)) (hu : ‖u‖ ≤ M * s ^ (-(κ / 2))) :
    ‖P u‖ ≤ (C * M) * s ^ (-(b + κ / 2)) := calc
  ‖P u‖ ≤ (C * s ^ (-b)) * (M * s ^ (-(κ / 2))) :=
    (P.le_opNorm _).trans (mul_le_mul hP hu (norm_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg hs.le _)))
  _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add hs, ← neg_add]

private theorem roughHeatVolterraControl {κ δ T C M : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (B : Fin 2 → ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (c : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E)) (u : ℝ → C(Torus2, E))
    (hB : ∀ j, ContinuousOn (B j) (Ioc 0 T)) (hc : ContinuousOn c (Ioc 0 T))
    (hu : ContinuousOn u (Ioc 0 T))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ‖B j t‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ‖c t‖ ≤ C * t ^ (-δ))
    (hNormu : ∀ t ∈ Ioc 0 T, ‖u t‖ ≤ M * t ^ (-(κ / 2)))
    (i : Option (Fin 2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc 0 T,
      IntervalIntegrable (fun s => roughHeatKernel i (t - s) ((i.elim c B) s (u s)))
        volume 0 t ∧
      ‖roughHeatVolterraIntegral (roughHeatKernel i) (fun s => (i.elim c B) s (u s)) t‖ ≤
        D * t ^ (1 - (i.elim 0 fun _ => 1 / 2 : ℝ) - (i.elim δ (fun _ => κ / 2) + κ / 2)) := by
  let a : ℝ := i.elim 0 fun _ => 1 / 2
  let b : ℝ := i.elim δ fun _ => κ / 2
  let P := i.elim c B
  have ha : 0 ≤ a := by cases i <;> norm_num [a]
  have hb : 0 ≤ b := by cases i <;> simp only [b, Option.elim_none, Option.elim_some,
    hδ, (half_pos hκ).le]
  have hab : a + (b + κ / 2) < 1 := by
    cases i with
    | none => simpa only [a, b, Option.elim_none, zero_add] using hδκ
    | some j => dsimp only [a, b, Option.elim_some]; linarith only [hκ']
  have hP : ContinuousOn P (Ioc 0 T) := by
    cases i with
    | none => exact hc
    | some j => exact hB j
  have hNormP (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖P s‖ ≤ C * s ^ (-b) := by
    cases i with
    | none => exact hNormc s hs
    | some j => exact hNormB j s hs
  have hNormF (s : ℝ) (hs : s ∈ Ioc 0 T) : ‖P s (u s)‖ ≤ (C * M) * s ^ (-(b + κ / 2)) :=
    roughHeatCoefficient_bound hs.1 hC (P s) (u s) (hNormP s hs) (hNormu s hs)
  obtain ⟨K, hK, hNormK⟩ := exists_norm_roughHeatKernel_le (E := E) i
  have hInt := continuousOn_norm_roughHeatVolterraIntegral (roughHeatKernel (E := E) i)
    (fun s => P s (u s)) ha (add_nonneg hb (half_pos hκ).le) hab hK (mul_nonneg hC hM)
    (continuous_roughHeatKernel (E := E) i) (hP.clm_apply hu) hNormK hNormF
  refine ⟨K * (C * M) * roughVolterraConstant a (b + κ / 2),
    mul_nonneg (mul_nonneg hK (mul_nonneg hC hM)) (roughVolterraConstant_nonneg _ _),
    fun t ht => ?_⟩
  obtain ⟨hI, hN⟩ := hInt.2 t (Ioc_subset_Icc_self ht)
  exact ⟨hI, hN.trans_eq (mul_right_comm _ _ _)⟩

private theorem exists_short_roughDivergenceHeatMild {κ δ T C : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (B : Fin 2 → ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (c : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hB : ∀ j, ContinuousOn (B j) (Ioc 0 T)) (hc : ContinuousOn c (Ioc 0 T))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ‖B j t‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ‖c t‖ ≤ C * t ^ (-δ)) :
    ∃ τ : ℝ, ∃ hτ : τ ∈ Ioc 0 T, ∃ u : ℝ → C(Torus2, E), ContinuousOn u (Ioc 0 τ) ∧
      (∃ W, IsContNegHolderOn (-κ) (Icc 0 τ) W ∧ W 0 = u₀ ∧
        ∀ t ∈ Ioc 0 τ, IsRepresentedBy (W t) (u t)) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 τ, ‖u t‖ ≤ M * t ^ (-(κ / 2))) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 τ, ∀ x,
        ‖u t x - heatFlow t u₀ x‖ ≤ K * (t ^ (1 - δ - κ / 2) + t ^ (1 / 2 - κ))) ∧
      (∀ r ∈ Ioc 0 τ, ∀ t ∈ Ioc 0 τ, r ≤ t →
        u t = flatHeatEvolution (Real.toNNReal (t - r)) (u r) +
          ((∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (c s (u s))) +
            ∑ j, ∫ s in r..t, flatHeatEvolutionPartial j (t - s) (B j s (u s)))) ∧
      ∃ U : C(Icc (0 : ℝ) τ, C(Torus2, E)),
        (∀ t, u t = roughHeatUnweight hτ.1.le (κ / 2) U t) ∧
        ∀ (t : Icc (0 : ℝ) τ) (x : Torus2),
          U t x = (t : ℝ) ^ (κ / 2) • heatFlow t u₀ x +
            (((t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
              (fun s => flatHeatEvolution (Real.toNNReal s))
              (fun s => c s (roughHeatUnweight hτ.1.le (κ / 2) U s)) t) +
            ∑ j : Fin 2, (t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral (flatHeatEvolutionPartial j)
              (fun s => B j s (roughHeatUnweight hτ.1.le (κ / 2) U s)) t) x := by
  obtain ⟨F, _, hF⟩ := exists_weighted_flatHeatDatum hκ hT.le hT₁ hu₀
  obtain ⟨τ, hτ, v, ⟨_, hv, R, hR₀, hR⟩, _⟩ :=
    exists_short_roughDivergenceHeatWeightedMild hκ hκ' hT hδ hδκ hC B c hB hc hNormB hNormc F
  let u := roughHeatUnweight hτ.1.le (κ / 2) v
  let G (t : ℝ) := t ^ (-(κ / 2)) • IccExtend hT.le F t
  have hSub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
  have hτ₁ := hτ.2.trans hT₁
  have hPow : ContinuousOn (fun t : ℝ => t ^ (-(κ / 2))) (Ioc 0 τ) :=
    continuousOn_id.rpow_const (fun _ hs => Or.inl hs.1.ne')
  have hCont : ContinuousOn u (Ioc 0 τ) :=
    hPow.smul (v.continuous.Icc_extend' (h := hτ.1.le)).continuousOn
  have hWeight (t : ℝ) (ht : 0 < t) : t ^ (-(κ / 2)) * t ^ (κ / 2) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hFree (t : ℝ) (ht : t ∈ Ioc 0 τ) (x : Torus2) : G t x = heatFlow t u₀ x := by
    have hMem := Ioc_subset_Icc_self (hSub ht)
    simp only [G, IccExtend_of_mem _ _ hMem, ContinuousMap.smul_apply, hF,
      smul_smul, hWeight t ht.1, one_smul]
  have hTrace (t : ℝ) (ht : t ∈ Ioc 0 τ) : u t = G t + R ⟨t, Ioc_subset_Icc_self ht⟩ := by
    have hMem := Ioc_subset_Icc_self (hSub ht)
    simpa only [u, G, IccExtend_of_mem _ _ hMem] using hR ⟨t, Ioc_subset_Icc_self ht⟩ ht.1
  obtain ⟨W, hW, hW₀, hRep⟩ := exists_contNegHolderOn_flatHeatTrace_add_correction
    hκ hτ.1.le hτ₁ hu₀ R hR₀
  have hNorm (t : ℝ) (ht : t ∈ Ioc 0 τ) : ‖u t‖ ≤ ‖v‖ * t ^ (-(κ / 2)) :=
    roughHeatUnweight_norm hτ.1.le (κ / 2) v t ht
  have hMild (t : ℝ) (ht : t ∈ Ioc 0 τ) : u t = G t +
      (roughHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        (fun s => c s (u s)) t +
        ∑ j, roughHeatVolterraIntegral (flatHeatEvolutionPartial j) (fun s => B j s (u s)) t) := by
    let t₀ : Icc (0 : ℝ) τ := ⟨t, Ioc_subset_Icc_self ht⟩
    have h := congrArg (fun f : C(Torus2, E) => t ^ (-(κ / 2)) • f) (hv t₀)
    have hMem := Ioc_subset_Icc_self (hSub ht)
    simpa only [t₀, smul_add, Finset.smul_sum, smul_smul,
      hWeight t ht.1, one_smul, G, u, roughHeatUnweight,
      IccExtend_of_mem _ _ hMem, IccExtend_of_mem _ _ (Ioc_subset_Icc_self ht)] using h
  have hE (i : Option (Fin 2)) :=
    roughHeatVolterraControl hκ hκ' hδ hδκ hC (norm_nonneg v) B c u
      (fun j => (hB j).mono hSub) (hc.mono hSub) hCont
      (fun j s hs => hNormB j s (hSub hs)) (fun s hs => hNormc s (hSub hs)) hNorm i
  choose D hD hI using hE
  have hIntg (i : Option (Fin 2)) (t : ℝ) (ht : t ∈ Ioc 0 τ) := (hI i t ht).1
  have hNone (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      ‖roughHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        (fun s => c s (u s)) t‖ ≤ D none * t ^ (1 - δ - κ / 2) := by
    have he : (1 - ((none : Option (Fin 2)).elim 0 fun _ => 1 / 2 : ℝ) -
        (((none : Option (Fin 2)).elim δ fun _ => κ / 2) + κ / 2)) = 1 - δ - κ / 2 := by
      simp only [Option.elim_none]; ring
    have h := (hI none t ht).2
    rw [he] at h
    exact h
  have hSome (j : Fin 2) (t : ℝ) (ht : t ∈ Ioc 0 τ) :
      ‖roughHeatVolterraIntegral (flatHeatEvolutionPartial j)
        (fun s => B j s (u s)) t‖ ≤ D (some j) * t ^ (1 / 2 - κ) := by
    have he : (1 - ((some j).elim 0 fun _ => 1 / 2 : ℝ) -
        (((some j).elim δ fun _ => κ / 2) + κ / 2)) = 1 / 2 - κ := by
      simp only [Option.elim_some]; ring
    have h := (hI (some j) t ht).2
    rw [he] at h
    exact h
  have hDiff (t : ℝ) (ht : t ∈ Ioc 0 τ) : u t - G t =
      roughHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
        (fun s => c s (u s)) t +
      ∑ j, roughHeatVolterraIntegral (flatHeatEvolutionPartial j) (fun s => B j s (u s)) t := by
    rw [hMild t ht, add_sub_cancel_left]
  have hDnn : 0 ≤ ∑ j, D (some j) := Finset.sum_nonneg fun j _ => hD _
  have hEst (t : ℝ) (ht : t ∈ Ioc 0 τ) (x : Torus2) :
      ‖u t x - heatFlow t u₀ x‖ ≤
        (D none + ∑ j, D (some j)) * (t ^ (1 - δ - κ / 2) + t ^ (1 / 2 - κ)) := by
    have h0 : ‖u t x - heatFlow t u₀ x‖ ≤ ‖u t - G t‖ := by
      have h := (u t - G t).norm_coe_le_norm x
      rwa [ContinuousMap.sub_apply, hFree t ht x] at h
    refine h0.trans ?_
    rw [hDiff t ht]
    have hsum : ‖∑ j, roughHeatVolterraIntegral (flatHeatEvolutionPartial j)
        (fun s => B j s (u s)) t‖ ≤ (∑ j, D (some j)) * t ^ (1 / 2 - κ) := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hSome j t ht)
    have hp₁ := Real.rpow_nonneg ht.1.le (1 - δ - κ / 2)
    have hp₂ := Real.rpow_nonneg ht.1.le (1 / 2 - κ)
    refine ((norm_add_le _ _).trans (add_le_add (hNone t ht) hsum)).trans ?_
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDnn) hp₁)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hD none)) hp₂)
  refine ⟨τ, hτ, u, hCont, ⟨W, hW, hW₀, ?_⟩, ⟨‖v‖, norm_nonneg v, hNorm⟩,
    ⟨D none + ∑ j, D (some j), add_nonneg (hD none) hDnn, hEst⟩,
    (fun r hr t ht hrt => ?_), ⟨v, fun _ => rfl, ?_⟩⟩
  · intro t ht
    rw [hTrace t ht]
    change IsRepresentedBy (W t) (fun x => G t x + R ⟨t, Ioc_subset_Icc_self ht⟩ x)
    simpa only [hFree t ht] using hRep ⟨t, ht⟩
  · exact roughDivergenceHeatMild_restart hκ hτ₁ hu₀ G u B c hFree hMild
      (hIntg none) (fun j => hIntg (some j)) hr ht hrt
  · intro t x
    have hvx := congrArg (fun f : C(Torus2, E) => f x) (hv t)
    simpa only [ContinuousMap.add_apply, hF] using hvx


end ShortSlab

section PositiveSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def coefficientActionLinear (P : C(Torus2, E →L[ℝ] E)) :
    C(Torus2, E) →ₗ[ℝ] C(Torus2, E) where
  toFun u := ⟨fun x => P x (u x), P.continuous.clm_apply u.continuous⟩
  map_add' u v := by ext x; exact map_add (P x) (u x) (v x)
  map_smul' r u := by ext x; exact map_smul (P x) r (u x)

private theorem coefficientActionLinear_bound (P : C(Torus2, E →L[ℝ] E))
    (u : C(Torus2, E)) : ‖coefficientActionLinear P u‖ ≤ ‖P‖ * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg P) (norm_nonneg u))).mpr fun x => ?_
  exact ((P x).le_opNorm (u x)).trans
    (mul_le_mul (P.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg P))

private noncomputable def coefficientAction (P : C(Torus2, E →L[ℝ] E)) :
    C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  (coefficientActionLinear P).mkContinuous ‖P‖ (coefficientActionLinear_bound P)

private theorem coefficientAction_apply (P : C(Torus2, E →L[ℝ] E)) (u : C(Torus2, E)) (x : Torus2) :
    coefficientAction P u x = P x (u x) := rfl

private theorem continuous_coefficientAction :
    Continuous (coefficientAction (E := E)) := by
  have h : IsBoundedLinearMap ℝ (coefficientAction (E := E)) := by
    refine ⟨⟨fun P Q => ?_, fun r P => ?_⟩, ⟨1, zero_lt_one, fun P => ?_⟩⟩
    · ext u x
      rfl
    · ext u x
      rfl
    · rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg P) (coefficientActionLinear_bound P)
  exact h.continuous

noncomputable def roughCoefficientAction {T : ℝ} {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (t : ℝ) : C(Torus2, E) →L[ℝ] C(Torus2, E) :=
  if ht : t ∈ Ioc 0 T then
    coefficientAction ((⟨_, continuous_torusLift_slab hP⟩ :
      C(Ioc (0 : ℝ) T × Torus2, E →L[ℝ] E)).curry ⟨t, ht⟩)
  else 0

theorem roughCoefficientAction_apply {T : ℝ} {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (u : C(Torus2, E)) (x : Torus2) :
    roughCoefficientAction hP t u x = P t x (u x) := by
  rw [roughCoefficientAction, dite_eq_left ht, coefficientAction_apply]
  rfl

theorem continuousOn_roughCoefficientAction {T : ℝ} {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ)) :
    ContinuousOn (roughCoefficientAction hP) (Ioc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := continuous_coefficientAction.comp
    (⟨_, continuous_torusLift_slab hP⟩ : C(Ioc (0 : ℝ) T × Torus2, E →L[ℝ] E)).curry.continuous
  apply h.congr
  intro t
  change _ = roughCoefficientAction hP (t : ℝ)
  rw [roughCoefficientAction, dite_eq_left t.property]
  rfl

theorem norm_roughCoefficientAction_le {T : ℝ} {P : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    {t C : ℝ} (ht : t ∈ Ioc 0 T) (hC : 0 ≤ C) (hPt : ∀ x, ‖P t x‖ ≤ C) :
    ‖roughCoefficientAction hP t‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg u))).mpr fun x => ?_
  rw [roughCoefficientAction_apply hP ht]
  exact ((P t x).le_opNorm (u x)).trans
    (mul_le_mul (hPt x) (u.norm_coe_le_norm x) (norm_nonneg _) hC)

variable [CompleteSpace E]

private def restrictPositiveHeatPath {T a b : ℝ} (ha : 0 < a) (hb : b ≤ T)
    (u : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Ioc 0 T)) : C(Icc a b, C(Torus2, E)) :=
  ⟨fun t => u t, hu.comp_continuous continuous_subtype_val
    (fun t => ⟨ha.trans_le t.property.1, t.property.2.trans hb⟩)⟩

private theorem isLiftedDivergenceHeatSlabMild_of_restart {a b T : ℝ}
    (hab : a < b) (ha : 0 < a) (hb : b ≤ T)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2)) (Icc a b ×ˢ univ))
    (B₀ : Fin 2 → ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (c₀ : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (hEqB : ∀ j t, t ∈ Ioc 0 T → ∀ (v : C(Torus2, E)) (x : Torus2), B₀ j t v x = B j t x (v x))
    (hEqc : ∀ t, t ∈ Ioc 0 T → ∀ (v : C(Torus2, E)) (x : Torus2), c₀ t v x = c t x (v x))
    (u : ℝ → C(Torus2, E)) (hu : ContinuousOn u (Ioc 0 T))
    (hRestart : ∀ r ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, r ≤ t →
      u t = flatHeatEvolution (Real.toNNReal (t - r)) (u r) +
        ((∫ s in r..t, flatHeatEvolution (Real.toNNReal (t - s)) (c₀ s (u s))) +
          ∑ j, ∫ s in r..t, flatHeatEvolutionPartial j (t - s) (B₀ j s (u s)))) :
    IsLiftedDivergenceHeatSlabMild hab B c hB hc (u a) (restrictPositiveHeatPath ha hb u hu) := by
  intro t
  let P (i : Option (Fin 2)) := i.elim c B
  let P₀ (i : Option (Fin 2)) := i.elim c₀ B₀
  have hP (i : Option (Fin 2)) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => P i p.1 (torusProj p.2)) (Icc a b ×ˢ univ) := by
    cases i with
    | none => exact hc
    | some j => exact hB j
  let v := restrictPositiveHeatPath ha hb u hu
  have hInt (i : Option (Fin 2)) : weightedHeatVolterraIntegral (roughHeatKernel i) 0 a
      (IccExtend hab.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hP i))) v)) t =
        ∫ s in a..(t : ℝ), roughHeatKernel i ((t : ℝ) - s) (P₀ i s (u s)) := by
    simp only [weightedHeatVolterraIntegral, zero_mul, neg_zero, Real.exp_zero, one_smul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.property.2⟩
    have hsT : s ∈ Ioc 0 T := ⟨ha.trans_le hsb.1, hsb.2.trans hb⟩
    apply congrArg (roughHeatKernel i ((t : ℝ) - s))
    apply ContinuousMap.ext
    intro x
    rw [IccExtend_of_mem _ _ hsb, heatSlabCoefficientCLM_apply, torusC1SlabCoefficientValue_apply,
      torusC1SlabOfContDiffOn_apply]
    change P i s x (u s x) = P₀ i s (u s) x
    cases i with
    | none => exact (hEqc s hsT (u s) x).symm
    | some j => exact (hEqB j s hsT (u s) x).symm
  have hZero : weightedHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r)) 0 a
      (IccExtend hab.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)) v)) t =
      ∫ s in a..(t : ℝ), flatHeatEvolution (Real.toNNReal ((t : ℝ) - s)) (c₀ s (u s)) := hInt none
  have hDrift (j : Fin 2) : weightedHeatVolterraIntegral (flatHeatEvolutionPartial j) 0 a
      (IccExtend hab.le (heatSlabCoefficientCLM
        (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j))) v)) t =
      ∫ s in a..(t : ℝ), flatHeatEvolutionPartial j ((t : ℝ) - s) (B₀ j s (u s)) := hInt (some j)
  change v t = weightedHeatSlabRhs hab.le
    (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab (hB j)))
    (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn hab hc)) 0 (u a) v t
  simp only [weightedHeatSlabRhs, zero_mul, neg_zero, Real.exp_zero, one_smul,
    hZero, hDrift, add_assoc]
  exact hRestart a ⟨ha, hab.le.trans hb⟩ t
    ⟨ha.trans_le t.property.1, t.property.2.trans hb⟩ t.property.1

private theorem isClassicalSolOn_of_liftedDivergenceHeatSlabMild {a b : ℝ} (hab : a < b)
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc a b ×ˢ univ))
    (f : C(Torus2, E)) (u : C(Icc a b, C(Torus2, E)))
    (hu : IsLiftedDivergenceHeatSlabMild hab B c
      (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u) :
    IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc a b)
      (fun t x => IccExtend hab.le u t x) := by
  refine ⟨contDiffOn_infty_liftedDivergenceHeatSlabMild_positive hab B c hB hc f u hu, ?_⟩
  intro t ht x
  rw [interior_Ioc] at ht
  obtain ⟨P, hP, hPx⟩ := exists_hasDerivAt_heatSlabMild hab B c
    (fun j => (hB j).of_le (by simp)) (hc.of_le (by simp)) f u hu ht
  have hD := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hP
  change HasDerivAt (fun r => IccExtend hab.le u r x) (P x) t at hD
  change HasDerivAt (fun r => IccExtend hab.le u r x)
    (torusDivergenceHeatOperator B c t (IccExtend hab.le u t : C(Torus2, E)) x) t
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht), torusDivergenceHeatOperator, ← hPx x]
  exact hD

end PositiveSlab

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_contNegHolderOn_of_short_trace {κ τ T : ℝ} (hκ : 0 < κ)
    (hτ : 0 < τ) (hτT : τ ≤ T) {u₀ : TestDual E} (u : ℝ → C(Torus2, E))
    (hu : ContinuousOn u (Ioc 0 T))
    (W : ℝ → TestDual E) (hW : IsContNegHolderOn (-κ) (Icc 0 τ) W) (hW₀ : W 0 = u₀)
    (hRep : ∀ t ∈ Ioc 0 τ, IsRepresentedBy (W t) (u t)) :
    ∃ V, IsContNegHolderOn (-κ) (Icc 0 T) V ∧ V 0 = u₀ ∧
      ∀ t ∈ Ioc 0 T, IsRepresentedBy (V t) (u t) := by
  let V (t : ℝ) := if t ∈ Ioc 0 T then torusContinuousTestDual (u t) else u₀
  have hV₀ : V 0 = u₀ := ite_eq_right (fun ht => (lt_irrefl 0) ht.1)
  have hV (t : ℝ) (ht : t ∈ Ioc 0 T) : V t = torusContinuousTestDual (u t) := ite_eq_left ht
  have hEq (t : ℝ) (ht : t ∈ Icc 0 τ) : V t = W t := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      exact hV₀.trans hW₀.symm
    · rw [hV t ⟨h, ht.2.trans hτT⟩]
      exact ((hRep t ⟨h, ht.2⟩).testDual_eq (isRepresentedBy_torusContinuousTestDual (u t))).symm
  have hα := neg_lt_zero.mpr hκ
  refine ⟨V, ⟨?_, ?_⟩, hV₀, fun t ht => ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [hV₀, ← hW₀]
      exact hW.1 0 ⟨le_rfl, hτ.le⟩
    · rw [hV t ⟨h, ht.2⟩]
      exact torusContinuousTestDual_mem_negHolderSpace hα (u t)
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have hA : Iio τ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hτ
      have hSet : Icc (0 : ℝ) T ∩ Iio τ = Icc (0 : ℝ) τ ∩ Iio τ := by
        ext s
        exact ⟨fun hs => ⟨⟨hs.1.1, hs.2.le⟩, hs.2⟩,
          fun hs => ⟨⟨hs.1.1, hs.1.2.trans hτT⟩, hs.2⟩⟩
      have hFilter : 𝓝[Icc 0 T] (0 : ℝ) = 𝓝[Icc 0 τ] (0 : ℝ) := by
        rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hA :
          Iio τ ∈ 𝓝[Icc 0 T] (0 : ℝ)), hSet,
          nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hA :
            Iio τ ∈ 𝓝[Icc 0 τ] (0 : ℝ))]
      rw [hFilter]
      apply (hW.2 0 ⟨le_rfl, hτ.le⟩).congr'
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [hEq s hs, hV₀, hW₀]
    · have hOpen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds h
      have hC : ContinuousWithinAt u (Icc 0 T) t :=
        (continuousWithinAt_inter hOpen).mp
          ((hu t ⟨h, ht.2⟩).mono fun _ hq => ⟨hq.2, hq.1.2⟩)
      have hTrace := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hC
        (fun s => isRepresentedBy_torusContinuousTestDual (u s))
        (isRepresentedBy_torusContinuousTestDual (u t))
      apply hTrace.congr'
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hOpen] with s hs hs₀
      rw [hV s ⟨hs₀, hs.2⟩, hV t ⟨h, ht.2⟩]
  · rw [hV t ht]
    exact isRepresentedBy_torusContinuousTestDual (u t)

private theorem exists_nhds_subset_positiveSlab {a b t T : ℝ} (ha : a < t)
    (h : t < b ∨ b = T) : ∃ S : Set ℝ, S ∈ 𝓝 t ∧ Ioc 0 T ∩ S ⊆ Ioc a b := by
  rcases h with ht | rfl
  · exact ⟨Ioo a b, Ioo_mem_nhds ha ht, fun _ hs => Ioo_subset_Ioc_self hs.2⟩
  · exact ⟨Ioi a, Ioi_mem_nhds ha, fun _ hs => ⟨hs.2, hs.1.2⟩⟩

omit [CompleteSpace E] in
private theorem classical_and_continuous_of_localHeatPaths
    (L : ℝ → (Torus2 → E) → Torus2 → E) (T : ℝ) (v : ℝ → C(Torus2, E))
    (hLocal : ∀ t ∈ Ioc 0 T, ∃ a b : ℝ, a < t ∧ t ≤ b ∧ (t < b ∨ b = T) ∧
      ∃ q : ℝ → C(Torus2, E), Continuous q ∧ IsClassicalSolOn L (Ioc a b) (fun s x => q s x) ∧
        EqOn v q (Ioc a b)) :
    IsClassicalSolOn L (Ioc 0 T) (fun s x => v s x) ∧ ContinuousOn v (Ioc 0 T) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨a, b, ha, hb, hEnd, q, _, hClass, hEq⟩ := hLocal p.1 hp.1
    obtain ⟨S, hS, hSub⟩ := exists_nhds_subset_positiveSlab ha hEnd
    let U : Set (ℝ × (Fin 2 → ℝ)) := Prod.fst ⁻¹' S
    have hU : U ∈ 𝓝 p := continuous_fst.continuousAt.preimage_mem_nhds hS
    have hUSub : ((Ioc (0 : ℝ) T) ×ˢ (univ : Set (Fin 2 → ℝ))) ∩ U ⊆ Ioc a b ×ˢ univ :=
      fun _ hq => ⟨hSub ⟨hq.1.1, hq.2⟩, mem_univ _⟩
    apply (contDiffWithinAt_inter hU).mp
    exact ((hClass.1 p ⟨⟨ha, hb⟩, mem_univ _⟩).mono hUSub).congr_of_mem
      (fun z hz => congrArg (fun f : C(Torus2, E) => f (torusProj z.2)) (hEq (hUSub hz).1))
      ⟨hp, mem_of_mem_nhds hU⟩
  · intro t ht x
    rw [interior_Ioc] at ht
    obtain ⟨a, b, ha, hb, hEnd, q, _, hClass, hEq⟩ := hLocal t (Ioo_subset_Ioc_self ht)
    have htb : t < b := hEnd.elim id (fun h => h ▸ ht.2)
    have htAB : t ∈ interior (Ioc a b) := by rw [interior_Ioc]; exact ⟨ha, htb⟩
    have hAt : (v t : Torus2 → E) = (q t : Torus2 → E) :=
      congrArg DFunLike.coe (hEq ⟨ha, hb⟩)
    change HasDerivAt (fun r => v r x) (L t (v t) x) t
    rw [hAt]
    apply (hClass.2 t htAB x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha htb] with s hs
    exact congrArg (fun f : C(Torus2, E) => f x) (hEq (Ioo_subset_Ioc_self hs))
  · intro t ht
    obtain ⟨a, b, ha, _, hEnd, q, hq, _, hEq⟩ := hLocal t ht
    obtain ⟨S, hS, hSub⟩ := exists_nhds_subset_positiveSlab ha hEnd
    exact (continuousWithinAt_inter hS).mp
      (hq.continuousWithinAt.congr (fun s hs => hEq (hSub hs))
        (hEq (hSub ⟨ht, mem_of_mem_nhds hS⟩)))

end Propagation

section ClassicalPropagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rough divergence-form evolution has a quantitative correction to free heat
on a short slab. The decay rates come from the potential and drift Volterra integrals. -/
theorem exists_isPropagationFrom_torusDivergenceHeatOperator_with_weightedRead_internal
    {κ δ T C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ∀ x, ‖B j t x‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ∀ x, ‖c t x‖ ≤ C * t ^ (-δ)) :
    ∃ v : ℝ → Torus2 → E, IsPropagationFrom (torusDivergenceHeatOperator B c) κ T u₀ v ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ t ∈ Ioc 0 τ, ∀ x,
        ‖v t x - heatFlow t u₀ x‖ ≤ K * (t ^ (1 - δ - κ / 2) + t ^ (1 / 2 - κ))) ∧
      ∃ τ : ℝ, ∃ hτ : τ ∈ Ioc 0 (min T 1),
        ∃ U : C(Icc (0 : ℝ) τ, C(Torus2, E)),
          (∀ t ∈ Ioc 0 τ, ∀ x, v t x = roughHeatUnweight hτ.1.le (κ / 2) U t x) ∧
          ∀ (t : Icc (0 : ℝ) τ) (x : Torus2),
            U t x = (t : ℝ) ^ (κ / 2) • heatFlow t u₀ x +
              (((t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
                (fun s => flatHeatEvolution (Real.toNNReal s))
                (fun s => roughCoefficientAction hc.continuousOn s
                  (roughHeatUnweight hτ.1.le (κ / 2) U s)) t) +
              ∑ j : Fin 2, (t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
                (flatHeatEvolutionPartial j) (fun s =>
                  roughCoefficientAction (hB j).continuousOn s
                    (roughHeatUnweight hτ.1.le (κ / 2) U s)) t) x := by
  let B₀ (j : Fin 2) := roughCoefficientAction (hB j).continuousOn
  let c₀ := roughCoefficientAction hc.continuousOn
  let T₀ := min T 1
  have hT₀ : 0 < T₀ := lt_min hT zero_lt_one
  have hT₀T : T₀ ≤ T := min_le_left _ _
  have hSub₀ : Ioc 0 T₀ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT₀T
  obtain ⟨τ, hτ, u, hu, ⟨W, hW, hW₀, hRep⟩, ⟨M, hM, hMNorm⟩, ⟨K, hK, hKEst⟩, hRestart, U, hUeq,
      hWeighted⟩ :=
    exists_short_roughDivergenceHeatMild hκ hκ' hT₀ (min_le_right _ _) hδ hδκ hC hu₀ B₀ c₀
      (fun j => (continuousOn_roughCoefficientAction (hB j).continuousOn).mono hSub₀)
      ((continuousOn_roughCoefficientAction hc.continuousOn).mono hSub₀)
      (fun j t ht => norm_roughCoefficientAction_le (hB j).continuousOn (hSub₀ ht)
        (mul_nonneg hC (Real.rpow_nonneg ht.1.le _)) (hNormB j t (hSub₀ ht)))
      (fun t ht => norm_roughCoefficientAction_le hc.continuousOn (hSub₀ ht)
        (mul_nonneg hC (Real.rpow_nonneg ht.1.le _)) (hNormc t (hSub₀ ht)))
  have hτT : τ ≤ T := hτ.2.trans hT₀T
  have hSub (d e : ℝ) (hd : 0 < d) (he : e ≤ T) :
      Icc d e ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    Set.prod_mono (fun _ hs => ⟨hd.trans_le hs.1, hs.2.trans he⟩) Subset.rfl
  let hBD (d e : ℝ) (hd : 0 < d) (he : e ≤ T) (j : Fin 2) := (hB j).mono (hSub d e hd he)
  let hcD (d e : ℝ) (hd : 0 < d) (he : e ≤ T) := hc.mono (hSub d e hd he)
  have hMild (d : ℝ) (hd : 0 < d) (hdτ : d < τ) :
      IsLiftedDivergenceHeatSlabMild hdτ B c
        (fun j => (hBD d τ hd hτT j).of_le (by simp)) ((hcD d τ hd hτT).of_le (by simp))
        (u d) (restrictPositiveHeatPath hd le_rfl u hu) :=
    isLiftedDivergenceHeatSlabMild_of_restart hdτ hd le_rfl B c _ _ B₀ c₀
      (fun j _ ht => roughCoefficientAction_apply (hB j).continuousOn (Ioc_subset_Ioc_right hτT ht))
      (fun _ ht => roughCoefficientAction_apply hc.continuousOn (Ioc_subset_Ioc_right hτT ht))
      u hu hRestart
  let a := τ / 4
  let m := τ / 2
  have ha : 0 < a := div_pos hτ.1 (by norm_num)
  have ham : a < m := by dsimp only [a, m]; linarith only [hτ.1]
  have hmτ : m < τ := by dsimp only [m]; linarith only [hτ.1]
  have haτ := ham.trans hmτ
  have haT := haτ.trans_le hτT
  have hOne : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
  let hBτ (j : Fin 2) := (hBD a τ ha hτT j).of_le hOne
  let hcτ := (hcD a τ ha hτT).of_le hOne
  let hBT (j : Fin 2) := (hBD a T ha le_rfl j).of_le hOne
  let hcT := (hcD a T ha le_rfl).of_le hOne
  let q := liftedHeatPathCLM haT B c hBT hcT (u a)
  have hq := isLiftedHeatSlabMild_liftedHeatPathCLM haT B c hBT hcT (u a)
  have hEq : restrictPositiveHeatPath ha le_rfl u hu =
      liftedHeatPathCLM haτ B c hBτ hcτ (u a) :=
    heatSlabMild_unique haτ.le
      (fun j => torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn haτ (hBτ j)))
      (torusC1SlabCoefficientValue (torusC1SlabOfContDiffOn haτ hcτ)) (u a)
      (hMild a ha haτ) (isLiftedHeatSlabMild_liftedHeatPathCLM haτ B c hBτ hcτ (u a))
  let Q := IccExtend haT.le q
  have hMatch (t : ℝ) (ht : t ∈ Ioc a τ) : u t = Q t := by
    have hU := congrArg (fun z : C(Icc a τ, C(Torus2, E)) => z ⟨t, ht.1.le, ht.2⟩) hEq
    change u t = liftedHeatPathCLM haτ B c hBτ hcτ (u a) ⟨t, ht.1.le, ht.2⟩ at hU
    rw [liftedHeatPathCLM_apply_eq_endpoint ht.1 ht.2 B c hBτ hcτ (u a)] at hU
    change u t = IccExtend haT.le q t
    rw [IccExtend_of_mem haT.le q ⟨ht.1.le, ht.2.trans hτT⟩]
    change _ = liftedHeatPathCLM haT B c hBT hcT (u a) ⟨t, ht.1.le, ht.2.trans hτT⟩
    rw [liftedHeatPathCLM_apply_eq_endpoint ht.1 (ht.2.trans hτT) B c hBT hcT (u a)]
    exact hU
  let v (t : ℝ) := if t ≤ m then u t else Q t
  have hShort (t : ℝ) (ht : t ∈ Ioc 0 τ) : v t = u t := by
    by_cases h : t ≤ m
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (hMatch t ⟨ham.trans (lt_of_not_ge h), ht.2⟩).symm
  have hLong (t : ℝ) (ht : t ∈ Ioc a T) : v t = Q t := by
    by_cases h : t ≤ m
    · exact (ite_eq_left h).trans (hMatch t ⟨ht.1, h.trans hmτ.le⟩)
    · exact ite_eq_right h
  have hLocal (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ∃ d e : ℝ, d < t ∧ t ≤ e ∧ (t < e ∨ e = T) ∧
        ∃ p : ℝ → C(Torus2, E), Continuous p ∧
          IsClassicalSolOn (torusDivergenceHeatOperator B c) (Ioc d e) (fun s x => p s x) ∧
          EqOn v p (Ioc d e) := by
    by_cases h : t ≤ m
    · have htτ := h.trans_lt hmτ
      obtain ⟨d, hd, hdt⟩ := exists_between ht.1
      have hdτ := hdt.trans htτ
      let p := restrictPositiveHeatPath hd le_rfl u hu
      refine ⟨d, τ, hdt, htτ.le, Or.inl htτ, IccExtend hdτ.le p,
        p.continuous.Icc_extend' (h := hdτ.le), ?_, ?_⟩
      · exact isClassicalSolOn_of_liftedDivergenceHeatSlabMild hdτ B c
          (hBD d τ hd hτT) (hcD d τ hd hτT) (u d) p (hMild d hd hdτ)
      · intro s hs
        rw [IccExtend_of_mem hdτ.le p (Ioc_subset_Icc_self hs)]
        exact hShort s ⟨hd.trans hs.1, hs.2⟩
    · refine ⟨a, T, ham.trans (lt_of_not_ge h), ht.2, Or.inr rfl, Q,
        q.continuous.Icc_extend' (h := haT.le), ?_, hLong⟩
      exact isClassicalSolOn_of_liftedDivergenceHeatSlabMild haT B c
        (hBD a T ha le_rfl) (hcD a T ha le_rfl) (u a) q hq
  obtain ⟨hClass, hCont⟩ :=
    classical_and_continuous_of_localHeatPaths (torusDivergenceHeatOperator B c) T v hLocal
  refine ⟨fun t x => v t x, ⟨hClass, ?_, ?_⟩,
    ⟨K, hK, τ, hτ.1, hτT, fun t ht x => ?_⟩, ⟨τ, hτ, U, ?_, hWeighted⟩⟩
  · apply exists_contNegHolderOn_of_short_trace hκ hτ.1 hτT v hCont W hW hW₀
    intro t ht
    rw [hShort t ht]
    exact hRep t ht
  · refine ⟨max M (T ^ (κ / 2) * ‖q‖), fun t ht x => ?_⟩
    change t ^ (κ / 2) * ‖v t x‖ ≤ max M (T ^ (κ / 2) * ‖q‖)
    by_cases htτ : t ≤ τ
    · apply le_max_of_le_left
      rw [hShort t ⟨ht.1, htτ⟩]
      calc
        t ^ (κ / 2) * ‖u t x‖ ≤ t ^ (κ / 2) * (M * t ^ (-(κ / 2))) :=
          mul_le_mul_of_nonneg_left (((u t).norm_coe_le_norm x).trans (hMNorm t ⟨ht.1, htτ⟩))
            (Real.rpow_nonneg ht.1.le _)
        _ = M := by
          rw [mul_left_comm, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
    · apply le_max_of_le_right
      have htA : a < t := haτ.trans (lt_of_not_ge htτ)
      rw [hLong t ⟨htA, ht.2⟩]
      change t ^ (κ / 2) * ‖IccExtend haT.le q t x‖ ≤ T ^ (κ / 2) * ‖q‖
      rw [IccExtend_of_mem haT.le q ⟨htA.le, ht.2⟩]
      exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (half_pos hκ).le)
        (((q ⟨t, htA.le, ht.2⟩).norm_coe_le_norm x).trans (q.norm_coe_le_norm _))
        (norm_nonneg _) (Real.rpow_nonneg hT.le _)
  · change ‖v t x - heatFlow t u₀ x‖ ≤ _
    rw [hShort t ht]
    exact hKEst t ht x
  · intro t ht x
    exact congrArg (fun f : C(Torus2, E) => f x) ((hShort t ht).trans (hUeq t))

/-- Positive-time continuation supplies the classical rough heat propagation and
the short-time remainder estimate. -/
theorem exists_isPropagationFrom_torusDivergenceHeatOperator_with_estimate
    {κ δ T C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ∀ x, ‖B j t x‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ∀ x, ‖c t x‖ ≤ C * t ^ (-δ)) :
    ∃ v : ℝ → Torus2 → E, IsPropagationFrom (torusDivergenceHeatOperator B c) κ T u₀ v ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ t ∈ Ioc 0 τ, ∀ x,
        ‖v t x - heatFlow t u₀ x‖ ≤ K * (t ^ (1 - δ - κ / 2) + t ^ (1 / 2 - κ)) := by
  obtain ⟨v, hv, hEst, _⟩ :=
    exists_isPropagationFrom_torusDivergenceHeatOperator_with_weightedRead_internal
    hκ hκ' hT hδ hδκ hC hu₀ B c hB hc hNormB hNormc
  exact ⟨v, hv, hEst⟩

/-- Positive-time continuation of the actual short rough evolution gives a
classical solution with the frozen negative Hölder trace and its weighted
pointwise bound. The potential is the divergence-corrected coefficient. -/
theorem exists_isPropagationFrom_torusDivergenceHeatOperator
    {κ δ T C : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T)
    (hδ : 0 ≤ δ) (hδκ : δ + κ / 2 < 1) (hC : 0 ≤ C)
    {u₀ : TestDual E} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (B : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (c : ℝ → Torus2 → E →L[ℝ] E)
    (hB : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => B j p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Ioc 0 T ×ˢ univ))
    (hNormB : ∀ j t, t ∈ Ioc 0 T → ∀ x, ‖B j t x‖ ≤ C * t ^ (-(κ / 2)))
    (hNormc : ∀ t ∈ Ioc 0 T, ∀ x, ‖c t x‖ ≤ C * t ^ (-δ)) :
    ∃ v : ℝ → Torus2 → E, IsPropagationFrom (torusDivergenceHeatOperator B c) κ T u₀ v := by
  obtain ⟨v, hv, _⟩ := exists_isPropagationFrom_torusDivergenceHeatOperator_with_estimate
    hκ hκ' hT hδ hδκ hC hu₀ B c hB hc hNormB hNormc
  exact ⟨v, hv⟩

end ClassicalPropagation

end YangMillsGlobal

end
