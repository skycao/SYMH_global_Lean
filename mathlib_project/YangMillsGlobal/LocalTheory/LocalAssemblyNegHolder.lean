/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Heat.RoughPropagation

import Mathlib.Tactic.Abel
import Mathlib.Topology.Order.ProjIcc
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.NegHolderCompleteness

/-! # Negative Hölder traces in the local assembly -/

public section

open Filter Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem localAssembly_negHolderNorm_add_sub_le {α : ℝ} (hα : α < 0)
    {u v u' v' : TestDual E} (hu : IsDistribution u) (hv : IsDistribution v)
    (hu' : IsDistribution u') (hv' : IsDistribution v') :
    negHolderNorm α ((u + v) - (u' + v')) ≤
      negHolderNorm α (u - u') + negHolderNorm α (v - v') := by
  rw [show u + v - (u' + v') = (u - u') + (v - v') by abel]
  exact negHolderNorm_add_le_of_isDistribution hα (hu.sub hu') (hv.sub hv')

private theorem localAssembly_mem_negHolderSpace_add {α : ℝ} (hα : α < 0)
    {u v : TestDual E} (hu : u ∈ negHolderSpace α) (hv : v ∈ negHolderSpace α) :
    u + v ∈ negHolderSpace α := by
  obtain ⟨hDu, f, a, hf, ha⟩ := hu
  obtain ⟨hDv, g, b, hg, hb⟩ := hv
  let F (m : ℕ) : C(Torus2, E) := ⟨f m,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hf m).1.continuous⟩
  let G (m : ℕ) : C(Torus2, E) := ⟨g m,
    torusProj_isOpenQuotientMap.continuous_comp_iff.mp (hg m).1.continuous⟩
  have hFa (m : ℕ) : a m = torusContinuousTestDual (F m) :=
    (hf m).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (F m))
  have hGb (m : ℕ) : b m = torusContinuousTestDual (G m) :=
    (hg m).2.testDual_eq (isRepresentedBy_torusContinuousTestDual (G m))
  refine ⟨hDu.add hDv, fun m => f m + g m, fun m => a m + b m, ?_, ?_⟩
  · intro m
    refine ⟨(hf m).1.add (hg m).1, ?_⟩
    change IsRepresentedBy (a m + b m) (f m + g m)
    rw [hFa m, hGb m, ← map_add]
    exact isRepresentedBy_torusContinuousTestDual (F m + G m)
  · have hSum : Tendsto (fun m => negHolderNorm α (u - a m) + negHolderNorm α (v - b m))
        atTop (𝓝 0) := by
      simpa only [zero_add] using ha.add hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun m => ?_
    have hDa : IsDistribution (a m) := hFa m ▸ isDistribution_torusContinuousTestDual (F m)
    have hDb : IsDistribution (b m) := hGb m ▸ isDistribution_torusContinuousTestDual (G m)
    exact localAssembly_negHolderNorm_add_sub_le hα hDu hDv hDa hDb

private theorem localAssembly_contNegHolderOn_add {α : ℝ} (hα : α < 0)
    {I : Set ℝ} {u v : ℝ → TestDual E} (hu : IsContNegHolderOn α I u)
    (hv : IsContNegHolderOn α I v) : IsContNegHolderOn α I (fun t => u t + v t) := by
  refine ⟨fun t ht => localAssembly_mem_negHolderSpace_add hα (hu.1 t ht) (hv.1 t ht), ?_⟩
  intro t ht
  have hSum : Tendsto (fun s => negHolderNorm α (u s - u t) + negHolderNorm α (v s - v t))
      (𝓝[I] t) (𝓝 0) := by
    simpa only [zero_add] using (hu.2 t ht).add (hv.2 t ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact localAssembly_negHolderNorm_add_sub_le hα (hu.1 s hs).1 (hv.1 s hs).1
    (hu.1 t ht).1 (hv.1 t ht).1

/-- Internal (#105; L10688–10697). The sum of a linear part, a deterministic part and a remainder
lies in the negative Hölder class and converges uniformly in the negative Hölder norm, with the
initial trace preserved. -/
theorem localAssembly_negHolder :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ T : ℝ} (d l : ℝ → TestDual E) (lε : ℕ → ℝ → TestDual E)
    (Rε : ℕ → C(Icc (0 : ℝ) T × Torus2, E)) (R : C(Icc (0 : ℝ) T × Torus2, E)),
    0 < κ → 0 < T → IsContNegHolderOn (-κ) (Icc 0 T) d →
    IsContNegHolderOn (-κ) (Icc 0 T) l → l 0 = 0 →
    (∀ m, IsContNegHolderOn (-κ) (Icc 0 T) (lε m) ∧ lε m 0 = 0) →
    TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) lε l atTop →
    (∀ x (ht : (0 : ℝ) ∈ Icc 0 T), (∀ m, Rε m (⟨0, ht⟩, x) = 0) ∧ R (⟨0, ht⟩, x) = 0) →
    Tendsto Rε atTop (𝓝 R) →
    ∃ (a : ℕ → ℝ → TestDual E) (A : ℝ → TestDual E),
      (∀ m, IsContNegHolderOn (-κ) (Icc 0 T) (a m) ∧ a m 0 = d 0) ∧
      IsContNegHolderOn (-κ) (Icc 0 T) A ∧ A 0 = d 0 ∧
      (∀ m t (ht : t ∈ Icc 0 T), a m t = d t + lε m t +
        torusContinuousTestDual ((Rε m).curry ⟨t, ht⟩)) ∧
      TendstoNegHolderUniformlyOn (-κ) (Icc 0 T) a A atTop := by
  intro E _ _ _ κ T d l lε Rε R hκ hT hd hl hl₀ hlε hLinear hFace hR
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  let slice (F : C(Icc (0 : ℝ) T × Torus2, E)) := IccExtend hT.le F.curry
  let r (F : C(Icc (0 : ℝ) T × Torus2, E)) (t : ℝ) := torusContinuousTestDual (slice F t)
  have hr (F : C(Icc (0 : ℝ) T × Torus2, E)) : IsContNegHolderOn (-κ) (Icc 0 T) (r F) := by
    refine ⟨fun t _ => torusContinuousTestDual_mem_negHolderSpace hα (slice F t), ?_⟩
    intro t ht
    have hc : Continuous (slice F) := F.curry.continuous.Icc_extend'
    exact tendsto_negHolderNorm_sub_of_isRepresentedBy hα (hc.continuousWithinAt (s := Icc 0 T))
      (fun s => isRepresentedBy_torusContinuousTestDual (slice F s))
      (isRepresentedBy_torusContinuousTestDual (slice F t))
  have hr₀ (F : C(Icc (0 : ℝ) T × Torus2, E)) (hF : ∀ x, F (⟨0, h₀⟩, x) = 0) :
      r F 0 = 0 := by
    have hSlice : F.curry ⟨0, h₀⟩ = 0 := ContinuousMap.ext hF
    change torusContinuousTestDual (IccExtend hT.le F.curry 0) = 0
    rw [IccExtend_of_mem hT.le F.curry h₀, hSlice, map_zero]
  let a (m : ℕ) (t : ℝ) := d t + lε m t + r (Rε m) t
  let A (t : ℝ) := d t + l t + r R t
  refine ⟨a, A, fun m => ⟨localAssembly_contNegHolderOn_add hα
    (localAssembly_contNegHolderOn_add hα hd (hlε m).1) (hr (Rε m)), ?_⟩,
    localAssembly_contNegHolderOn_add hα (localAssembly_contNegHolderOn_add hα hd hl) (hr R),
    ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [(hlε m).2, hr₀ (Rε m) (fun x => (hFace x h₀).1 m), add_zero, add_zero]
  · dsimp only [A]
    rw [hl₀, hr₀ R (fun x => (hFace x h₀).2), add_zero, add_zero]
  · intro m t ht
    dsimp only [a, r, slice]
    rw [IccExtend_of_mem hT.le (Rε m).curry ht]
  · have hRnorm : Tendsto (fun m => ENNReal.ofReal ‖Rε m - R‖) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hR)
    unfold TendstoNegHolderUniformlyOn at hLinear ⊢
    have hSum : Tendsto (fun m => (⨆ t ∈ Icc 0 T, negHolderNorm (-κ) (lε m t - l t)) +
        ENNReal.ofReal ‖Rε m - R‖) atTop (𝓝 0) := by
      simpa only [zero_add] using hLinear.add hRnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
      (fun _ => zero_le) fun m => iSup₂_le fun t ht => ?_
    have hCancel : a m t - A t = (lε m t + r (Rε m) t) - (l t + r R t) := by
      dsimp only [a, A]
      abel
    rw [hCancel]
    refine (localAssembly_negHolderNorm_add_sub_le hα ((hlε m).1.1 t ht).1
      ((hr (Rε m)).1 t ht).1 (hl.1 t ht).1 ((hr R).1 t ht).1).trans (add_le_add ?_ ?_)
    · exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    · have hEmbed := negHolderNorm_sub_le_of_isRepresentedBy hα (slice (Rε m) t) (slice R t)
        (isRepresentedBy_torusContinuousTestDual _) (isRepresentedBy_torusContinuousTestDual _)
      refine hEmbed.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [show slice (Rε m) t = (Rε m).curry ⟨t, ht⟩ from IccExtend_of_mem _ _ ht,
        show slice R t = R.curry ⟨t, ht⟩ from IccExtend_of_mem _ _ ht]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
      exact (Rε m - R).norm_coe_le_norm (⟨t, ht⟩, x)

end YangMillsGlobal.Proofs

end
