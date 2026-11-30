/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import Mathlib.Topology.ContinuousMap.Compact

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Heat.RoughPropagation

/-! # Negative Hölder traces of uniformly vanishing perturbations -/

public section

namespace YangMillsGlobal.Proofs.RoughDeTurckResearch

open Filter Set
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem tendsto_negHolderNorm_sub_of_represented_perturbation
    {ι : Type*} {l : Filter ι} {α : ℝ} (hα : α < 0)
    {u : TestDual E} (hu : IsDistribution u)
    {U B : ι → C(Torus2, E)} {V W : ι → TestDual E}
    (hV : ∀ᶠ i in l, IsRepresentedBy (V i) (U i))
    (hW : ∀ᶠ i in l, IsRepresentedBy (W i) (B i))
    (hTrace : Tendsto (fun i => negHolderNorm α (W i - u)) l (𝓝 0))
    (hPerturbation : Tendsto (fun i => ‖U i - B i‖) l (𝓝 0)) :
    Tendsto (fun i => negHolderNorm α (V i - u)) l (𝓝 0) := by
  have hPerturbation' : Tendsto (fun i => ENNReal.ofReal ‖U i - B i‖) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hPerturbation
  have hLim := hPerturbation'.add hTrace
  simp only [zero_add] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hV, hW] with i hiV hiW
  have hV' := hiV.isDistribution (integrable_of_continuous_torus (U i).continuous)
  have hW' := hiW.isDistribution (integrable_of_continuous_torus (B i).continuous)
  calc
    negHolderNorm α (V i - u) =
        negHolderNorm α ((V i - W i) + (W i - u)) := by
          rw [sub_add_sub_cancel]
    _ ≤ negHolderNorm α (V i - W i) + negHolderNorm α (W i - u) :=
      negHolderNorm_add_le_of_isDistribution hα (hV'.sub hW') (hW'.sub hu)
    _ ≤ ENNReal.ofReal ‖U i - B i‖ + negHolderNorm α (W i - u) :=
      add_le_add (negHolderNorm_sub_le_of_isRepresentedBy hα (U i) (B i) hiV hiW) le_rfl

/-- A positive-time continuous field whose sup-norm difference from a
represented path tends to zero inherits that path's negative Hölder trace. -/
theorem exists_isContNegHolderOn_of_tendsto_norm_sub
    {α T : ℝ} (hα : α < 0) (hT : 0 ≤ T)
    {B U : ℝ → C(Torus2, E)} {W : ℝ → TestDual E}
    (hW : IsContNegHolderOn α (Icc 0 T) W)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (B s))
    (hU : ContinuousOn U (Ioc 0 T))
    (hClose : Tendsto (fun s => ‖U s - B s‖) (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    ∃ Z : ℝ → TestDual E, IsContNegHolderOn α (Icc 0 T) Z ∧ Z 0 = W 0 ∧
      ∀ s ∈ Ioc 0 T, IsRepresentedBy (Z s) (U s) := by
  classical
  let P := torusContinuousTestDual (E := E)
  let Z (s : ℝ) := if s ∈ Ioc 0 T then P (U s) else W 0
  have hZ₀ : Z 0 = W 0 := by simp only [Z, mem_Ioc, lt_irrefl, false_and, ite_false]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hZ (s : ℝ) (hs : s ∈ Ioc 0 T) : Z s = P (U s) := ite_eq_left hs
  have hRepZ (s : ℝ) (hs : s ∈ Ioc 0 T) : IsRepresentedBy (Z s) (U s) := by
    rw [hZ s hs]
    exact isRepresentedBy_torusContinuousTestDual (U s)
  refine ⟨Z, ⟨?_, ?_⟩, hZ₀, hRepZ⟩
  · intro s hs
    rcases hs.1.eq_or_lt with he | hpos
    · subst s
      simpa only [hZ₀] using hW.1 0 h0
    · rw [hZ s ⟨hpos, hs.2⟩]
      exact torusContinuousTestDual_mem_negHolderSpace hα (U s)
  · intro t ht
    rcases ht.1.eq_or_lt with he | hpos
    · subst t
      rw [hZ₀]
      have hTrace := (hW.2 0 h0).mono_left
        (nhdsWithin_mono 0 (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := T)))
      have hLim : Tendsto (fun s => negHolderNorm α (Z s - W 0)) (𝓝[Ioc 0 T] 0) (𝓝 0) :=
        tendsto_negHolderNorm_sub_of_represented_perturbation hα (hW.1 0 h0).1
          (eventually_mem_nhdsWithin.mono fun s hs => hRepZ s hs)
          (eventually_mem_nhdsWithin.mono fun s hs => hRep s hs) hTrace hClose
      have hUnion : Icc (0 : ℝ) T = {0} ∪ Ioc 0 T := by
        ext s
        constructor
        · intro hs
          rcases hs.1.eq_or_lt with he | hlt
          · exact Or.inl (mem_singleton_iff.mpr he.symm)
          · exact Or.inr ⟨hlt, hs.2⟩
        · rintro (hs | hs)
          · rw [mem_singleton_iff] at hs
            simpa only [hs] using h0
          · exact Ioc_subset_Icc_self hs
      rw [hUnion, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      refine ⟨?_, hLim⟩
      have hZero : negHolderNorm (E := E) α 0 = 0 := by
        have h := (isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E))).negHolderNorm_le
          hα (0 : C(Torus2, E))
        exact le_antisymm (by simpa only [map_zero, norm_zero, ENNReal.ofReal_zero] using h)
          zero_le
      simpa only [hZ₀, sub_self, hZero] using
        (tendsto_pure_nhds (fun s => negHolderNorm α (Z s - W 0)) 0)
    · have htPos : t ∈ Ioc 0 T := ⟨hpos, ht.2⟩
      have hOpen : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hpos
      have hC : ContinuousWithinAt U (Icc 0 T) t :=
        (continuousWithinAt_inter hOpen).mp
          ((hU t htPos).mono fun _ hq => ⟨hq.2, hq.1.2⟩)
      have hLim := tendsto_negHolderNorm_sub_of_isRepresentedBy hα hC
        (fun s => isRepresentedBy_torusContinuousTestDual (U s)) (hRepZ t htPos)
      apply hLim.congr'
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hOpen] with s hs hs₀
      rw [hZ s ⟨hs₀, hs.2⟩]

/-- A vanishing pointwise norm envelope gives the trace-transfer estimate
for continuous spatial slices. -/
theorem exists_isContNegHolderOn_of_eventually_norm_sub_le
    {α T : ℝ} (hα : α < 0) (hT : 0 ≤ T)
    {B U : ℝ → C(Torus2, E)} {W : ℝ → TestDual E} {ε : ℝ → ℝ}
    (hW : IsContNegHolderOn α (Icc 0 T) W)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (B s))
    (hU : ContinuousOn U (Ioc 0 T))
    (hEnvelope : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), ∀ x, ‖U s x - B s x‖ ≤ ε s)
    (hε : Tendsto ε (𝓝[Ioc 0 T] 0) (𝓝 0)) :
    ∃ Z : ℝ → TestDual E, IsContNegHolderOn α (Icc 0 T) Z ∧ Z 0 = W 0 ∧
      ∀ s ∈ Ioc 0 T, IsRepresentedBy (Z s) (U s) := by
  refine exists_isContNegHolderOn_of_tendsto_norm_sub hα hT hW hRep hU ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hEnvelope] with s hs
  have hNonneg : 0 ≤ ε s := (norm_nonneg (U s 0 - B s 0)).trans (hs 0)
  exact (ContinuousMap.norm_le _ hNonneg).mpr fun x => by
    simpa only [ContinuousMap.sub_apply] using hs x

/-- The two decay powers of the gauge trace error preserve the background's
negative Hölder trace. The chart supplies the pointwise error bound. -/
theorem exists_isContNegHolderOn_of_gauge_trace_error_bound
    {κ T C : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1 / 2) (hT : 0 ≤ T)
    {B U : ℝ → C(Torus2, E)} {W : ℝ → TestDual E}
    (hW : IsContNegHolderOn (-κ) (Icc 0 T) W)
    (hRep : ∀ s ∈ Ioc 0 T, IsRepresentedBy (W s) (B s))
    (hU : ContinuousOn U (Ioc 0 T))
    (hError : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), ∀ x,
      ‖U s x - B s x‖ ≤ C * (s ^ (1 - 3 * κ / 2) + s ^ (1 / 2 - κ))) :
    ∃ Z : ℝ → TestDual E, IsContNegHolderOn (-κ) (Icc 0 T) Z ∧ Z 0 = W 0 ∧
      ∀ s ∈ Ioc 0 T, IsRepresentedBy (Z s) (U s) := by
  refine exists_isContNegHolderOn_of_eventually_norm_sub_le (neg_lt_zero.mpr hκ) hT hW hRep hU
    hError ?_
  have h₀ : 0 < 1 - 3 * κ / 2 := by linarith
  have h₁ : 0 < 1 / 2 - κ := sub_pos.mpr hκ₁
  have hc : Continuous (fun s : ℝ => C * (s ^ (1 - 3 * κ / 2) + s ^ (1 / 2 - κ))) :=
    continuous_const.mul ((continuous_id.rpow_const fun _ => Or.inr h₀.le).add
      (continuous_id.rpow_const fun _ => Or.inr h₁.le))
  simpa only [ContinuousWithinAt, Real.zero_rpow h₀.ne', Real.zero_rpow h₁.ne', add_zero,
    mul_zero] using
    hc.continuousAt.continuousWithinAt (s := Ioc (0 : ℝ) T) (x := 0)

end YangMillsGlobal.Proofs.RoughDeTurckResearch
