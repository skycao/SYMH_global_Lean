/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Probability.Process.Stopping

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Adapted gluing on the ordinary iteration intervals

For the iteration of the paper at L13618–13682, a slab starts strictly after the
incoming stopping time and includes its own right endpoint. The initial state
is supplied separately. A path whose strictly increasing endpoints accumulate
uses the given cemetery state at and after its lifetime.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ}
  {σ τ π : Ω → WithTop ℝ≥0} {T : ℕ → Ω → WithTop ℝ≥0}
  {t : ℝ≥0} {ω : Ω}

/-- The paths on which the time `t` falls in the left-open, right-closed stopped slab. -/
@[expose] def stoppedSlab (σ τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) : Set Ω :=
  {ω | σ ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ τ ω}

/-- The active slab event at time `t` is observable at time `t`. -/
theorem measurableSet_stoppedSlab (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (t : ℝ≥0) : MeasurableSet[𝓕 t] (stoppedSlab σ τ t) :=
  (hσ.measurableSet_lt t).inter (hτ.measurableSet_ge t)

omit mΩ in
/-- Restricting the right endpoint from the planned endpoint to the actual endpoint
restricts the active slab. -/
theorem stoppedSlab_mono_right (h : τ ≤ π) : stoppedSlab σ τ t ⊆ stoppedSlab σ π t :=
  fun ω hω => ⟨hω.1, hω.2.trans (h ω)⟩

/-- A measurable planned slab can be restricted to the actual slab. -/
theorem measurable_inclusion_stoppedSlab (h : τ ≤ π)
    {u : stoppedSlab σ π t → E}
    (hu : Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab σ π t → Ω)] u) :
    Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab σ τ t → Ω)]
      (u ∘ Set.inclusion (stoppedSlab_mono_right (σ := σ) (t := t) h)) := by
  let : MeasurableSpace Ω := 𝓕 t
  exact hu.comp (measurable_inclusion _)

/-- On the slab, every event in the incoming stopped history is observable at the
ordinary time `t`. -/
theorem stoppedHistory_comap_le_on_stoppedSlab
    (hσ : IsStoppingTime 𝓕 σ) :
    hσ.measurableSpace.comap (Subtype.val : stoppedSlab σ τ t → Ω) ≤
      (𝓕 t).comap (Subtype.val : stoppedSlab σ τ t → Ω) := by
  rintro B ⟨A, hA, rfl⟩
  refine ⟨A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}, hA.2 t, ?_⟩
  ext x
  exact and_iff_left x.property.1.le

/-- Data chosen in the incoming stopped history restrict measurably to the slab. -/
theorem measurable_stoppedHistory_on_stoppedSlab
    (hσ : IsStoppingTime 𝓕 σ) {u : Ω → E}
    (hu : Measurable[hσ.measurableSpace] u) :
    Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab σ τ t → Ω)]
      (fun ω : stoppedSlab σ τ t => u ω.val) := by
  have hs : Measurable[hσ.measurableSpace.comap
      (Subtype.val : stoppedSlab σ τ t → Ω), hσ.measurableSpace]
      (Subtype.val : stoppedSlab σ τ t → Ω) := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact measurable_subtype_coe
  exact (hu.comp hs).mono (stoppedHistory_comap_le_on_stoppedSlab hσ) le_rfl

/-- The stopped histories grow along a pathwise nondecreasing sequence of stopping times. -/
theorem iterationStoppedHistory_mono (hT : ∀ m, IsStoppingTime 𝓕 (T m)) (hmono : Monotone T)
    {m n : ℕ} (hmn : m ≤ n) :
    (hT m).measurableSpace ≤ (hT n).measurableSpace :=
  (hT m).measurableSpace_mono (hT n) (hmono hmn)

/-- The first active interval determines the selected slab, including on
exceptional paths where the times need not be monotone. -/
@[expose] def selectedStoppedSlab (T : ℕ → Ω → WithTop ℝ≥0) (m : ℕ) (t : ℝ≥0) : Set Ω :=
  stoppedSlab (T m) (T (m + 1)) t \ ⋃ j : Fin m, stoppedSlab (T j) (T (j + 1)) t

/-- Choosing the interval is an event in the history at the observation time. -/
theorem measurableSet_selectedStoppedSlab (hT : ∀ m, IsStoppingTime 𝓕 (T m))
    (m : ℕ) (t : ℝ≥0) : MeasurableSet[𝓕 t] (selectedStoppedSlab T m t) := by
  unfold selectedStoppedSlab
  have hS (n : ℕ) := measurableSet_stoppedSlab (hT n) (hT (n + 1)) t
  let : MeasurableSpace Ω := 𝓕 t
  exact (hS m).diff (MeasurableSet.iUnion fun j => hS j)

open Classical in
omit mΩ in
private theorem mem_selectedStoppedSlab_iff_find {m : ℕ}
    (h : ∃ n, ω ∈ stoppedSlab (T n) (T (n + 1)) t) :
    ω ∈ selectedStoppedSlab T m t ↔ Nat.find h = m := by
  rw [Nat.find_eq_iff]
  constructor
  · intro hm
    exact ⟨hm.1, fun j hj hj' => hm.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hj'⟩)⟩
  · intro hm
    refine ⟨hm.1, ?_⟩
    intro hb
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    exact hm.2 j j.isLt hj

omit mΩ in
/-- On a nondecreasing path, different slabs cannot contain the same time. -/
theorem stoppedSlab_index_unique (hT : Monotone (fun i => T i ω)) {m n : ℕ}
    (hm : ω ∈ stoppedSlab (T m) (T (m + 1)) t)
    (hn : ω ∈ stoppedSlab (T n) (T (n + 1)) t) : m = n := by
  apply le_antisymm
  · exact le_of_not_gt fun h => (hn.2.trans (hT (Nat.succ_le_of_lt h))).not_gt hm.1
  · exact le_of_not_gt fun h => (hm.2.trans (hT (Nat.succ_le_of_lt h))).not_gt hn.1

omit mΩ in
/-- For a nondecreasing path the selected event agrees with the active interval event. -/
theorem mem_selectedStoppedSlab_iff_of_monotone (hT : Monotone (fun i => T i ω)) (m : ℕ) :
    ω ∈ selectedStoppedSlab T m t ↔ ω ∈ stoppedSlab (T m) (T (m + 1)) t := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro hb
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  exact j.isLt.ne (stoppedSlab_index_unique hT hj h)

open Classical in
omit mΩ in
private theorem firstCrossing_mem_stoppedSlab (hzero : T 0 ω = 0) (ht : 0 < t)
    (h : ∃ n, (t : WithTop ℝ≥0) ≤ T (n + 1) ω) :
    ω ∈ stoppedSlab (T (Nat.find h)) (T (Nat.find h + 1)) t := by
  refine ⟨?_, Nat.find_spec h⟩
  rcases hn : Nat.find h with _ | n
  · rw [hzero]
    exact WithTop.coe_lt_coe.mpr ht
  · exact lt_of_not_ge (Nat.find_min h (by rw [hn]; exact Nat.lt_succ_self n))

open Classical in
omit mΩ in
/-- On a nondecreasing path, the active slab at positive time is the one ending
at the first endpoint at or above that time. -/
theorem mem_stoppedSlab_iff_firstCrossing (hzero : T 0 ω = 0) (ht : 0 < t)
    (hT : Monotone (fun i => T i ω)) (m : ℕ)
    (h : ∃ n, (t : WithTop ℝ≥0) ≤ T (n + 1) ω) :
    ω ∈ stoppedSlab (T m) (T (m + 1)) t ↔ Nat.find h = m := by
  have hf := firstCrossing_mem_stoppedSlab hzero ht h
  exact ⟨fun hm => stoppedSlab_index_unique hT hf hm, fun hm => hm ▸ hf⟩

/-- The possibly infinite lifetime is the supremum of the actual endpoints. -/
@[expose] noncomputable def stoppedIterationLifetime (T : ℕ → Ω → WithTop ℝ≥0)
    (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ m, T m ω

/-- The lifetime of a countable family of stopped slabs is a stopping time. -/
theorem isStoppingTime_stoppedIterationLifetime (hT : ∀ m, IsStoppingTime 𝓕 (T m)) :
    IsStoppingTime 𝓕 (stoppedIterationLifetime T) := by
  intro t
  have heq : {ω | stoppedIterationLifetime T ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ m, {ω | T m ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [stoppedIterationLifetime, mem_ofPred_eq, mem_iInter, iSup_le_iff]
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  exact MeasurableSet.iInter fun m => hT m t

omit mΩ in
/-- Every positive time strictly below the lifetime belongs to some slab. -/
theorem exists_mem_stoppedSlab_of_lt_lifetime (hzero : T 0 ω = 0) (ht : 0 < t)
    (hLife : (t : WithTop ℝ≥0) < stoppedIterationLifetime T ω) :
    ∃ m, ω ∈ stoppedSlab (T m) (T (m + 1)) t := by
  classical
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hLife
  have h : ∃ m, (t : WithTop ℝ≥0) ≤ T (m + 1) ω := by
    cases n with
    | zero =>
      rw [hzero] at hn
      exact ((WithTop.coe_lt_coe.mpr ht).le.not_gt hn).elim
    | succ n => exact ⟨n, hn.le⟩
  exact ⟨Nat.find h, firstCrossing_mem_stoppedSlab hzero ht h⟩

omit mΩ in
/-- Under strict increments, every slab lies strictly below the lifetime. -/
theorem lt_lifetime_of_mem_stoppedSlab (hT : StrictMono (fun i => T i ω)) {m : ℕ}
    (hm : ω ∈ stoppedSlab (T m) (T (m + 1)) t) :
    (t : WithTop ℝ≥0) < stoppedIterationLifetime T ω :=
  (hm.2.trans_lt (hT (Nat.lt_succ_self (m + 1)))).trans_le
    (le_iSup (fun i => T i ω) (m + 2))

/-- Glue the initial datum and the stopped slabs, with a designated cemetery state
where no slab is active. Each slab is defined on its own sample space at each time. -/
@[expose] noncomputable def glueStoppedSlabs
    (T : ℕ → Ω → WithTop ℝ≥0) (initial : Ω → E)
    (slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E)
    (cemetery : E) (t : ℝ≥0) (ω : Ω) : E := by
  classical
  exact if t = 0 then initial ω else
    if h : ∃ m, ω ∈ stoppedSlab (T m) (T (m + 1)) t then
      slab (Nat.find h) t ⟨ω, Nat.find_spec h⟩
    else cemetery

variable {initial : Ω → E} {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E}
  {cemetery : E}

omit mΩ [MeasurableSpace E] in
/-- At time zero the glued process has its supplied initial value. -/
theorem glueStoppedSlabs_zero :
    glueStoppedSlabs T initial slab cemetery 0 ω = initial ω := by
  simp [glueStoppedSlabs]

omit mΩ [MeasurableSpace E] in
/-- On the selected interval the glued process has the value of that slab. -/
theorem glueStoppedSlabs_eq_on_selected (ht : t ≠ 0) {m : ℕ}
    (hm : ω ∈ selectedStoppedSlab T m t) :
    glueStoppedSlabs T initial slab cemetery t ω = slab m t ⟨ω, hm.1⟩ := by
  classical
  have h : ∃ n, ω ∈ stoppedSlab (T n) (T (n + 1)) t := ⟨m, hm.1⟩
  have hfind := (mem_selectedStoppedSlab_iff_find h).mp hm
  have heq (n : ℕ) (hn : ω ∈ stoppedSlab (T n) (T (n + 1)) t) (hnm : n = m) :
      slab n t ⟨ω, hn⟩ = slab m t ⟨ω, hm.1⟩ := by
    subst n
    rfl
  unfold glueStoppedSlabs
  rw [ite_eq_right ht, dite_eq_left h]
  exact heq _ _ hfind

omit mΩ [MeasurableSpace E] in
/-- On a nondecreasing path the glued process agrees with the current slab. -/
theorem glueStoppedSlabs_eq_on_slab (hT : Monotone (fun i => T i ω)) (ht : t ≠ 0)
    {m : ℕ} (hm : ω ∈ stoppedSlab (T m) (T (m + 1)) t) :
    glueStoppedSlabs T initial slab cemetery t ω = slab m t ⟨ω, hm⟩ :=
  glueStoppedSlabs_eq_on_selected ht ((mem_selectedStoppedSlab_iff_of_monotone hT m).mpr hm)

omit mΩ [MeasurableSpace E] in
/-- A finite right endpoint keeps the previous slab's value. -/
theorem glueStoppedSlabs_eq_at_right_endpoint (hT : StrictMono (fun i => T i ω))
    {m : ℕ} (hzero : T 0 ω = 0) (ht : T (m + 1) ω = (t : WithTop ℝ≥0)) :
    ∃ h : ω ∈ stoppedSlab (T m) (T (m + 1)) t,
      glueStoppedSlabs T initial slab cemetery t ω = slab m t ⟨ω, h⟩ := by
  have h1 : (0 : WithTop ℝ≥0) < T (m + 1) ω := by
    rw [← hzero]
    exact hT (Nat.zero_lt_succ m)
  rw [ht] at h1
  have hn : t ≠ 0 := (WithTop.coe_lt_coe.mp h1).ne'
  have hl : T m ω < (t : WithTop ℝ≥0) := by
    rw [← ht]
    exact hT (Nat.lt_succ_self m)
  have hs : ω ∈ stoppedSlab (T m) (T (m + 1)) t := ⟨hl, ht.ge⟩
  exact ⟨hs, glueStoppedSlabs_eq_on_slab hT.monotone hn hs⟩

omit mΩ [MeasurableSpace E] in
private theorem glueStoppedSlabs_eq_cemetery (ht : t ≠ 0)
    (h : ¬ ∃ m, ω ∈ stoppedSlab (T m) (T (m + 1)) t) :
    glueStoppedSlabs T initial slab cemetery t ω = cemetery := by
  classical
  simp only [glueStoppedSlabs, ite_eq_right ht, dite_eq_right h]

omit mΩ [MeasurableSpace E] in
/-- At and after a finite accumulation time, a strictly increasing iteration is in
the cemetery state. -/
theorem glueStoppedSlabs_eq_cemetery_of_lifetime_le (hzero : T 0 ω = 0)
    (hT : StrictMono (fun i => T i ω)) (hLife : stoppedIterationLifetime T ω ≤ (t : WithTop ℝ≥0)) :
    glueStoppedSlabs T initial slab cemetery t ω = cemetery := by
  have hp : (0 : WithTop ℝ≥0) < T 1 ω := by rw [← hzero]; exact hT Nat.zero_lt_one
  have ht := hp.trans_le ((le_iSup (fun i => T i ω) 1).trans hLife)
  apply glueStoppedSlabs_eq_cemetery (WithTop.coe_lt_coe.mp ht).ne'
  rintro ⟨m, hm⟩
  exact hLife.not_gt (lt_lifetime_of_mem_stoppedSlab hT hm)

/-- Countable gluing preserves adaptedness when each slab is measurable in the
trace of the time-`t` history on its active event. -/
theorem adapted_glueStoppedSlabs (hT : ∀ m, IsStoppingTime 𝓕 (T m))
    (hinit : Measurable[𝓕 0] initial)
    (hslab : ∀ m t, Measurable[(𝓕 t).comap
      (Subtype.val : stoppedSlab (T m) (T (m + 1)) t → Ω)] (slab m t)) :
    Adapted 𝓕 (glueStoppedSlabs T initial slab cemetery) := by
  classical
  intro t
  by_cases ht : t = 0
  · subst t
    have h0 : glueStoppedSlabs T initial slab cemetery 0 = initial :=
      funext fun _ => glueStoppedSlabs_zero
    simpa only [h0] using hinit
  have hselected (m : ℕ) : MeasurableSet[𝓕 t] (selectedStoppedSlab T m t) :=
    measurableSet_selectedStoppedSlab hT m t
  have hmeas (m : ℕ) : MeasurableSet[𝓕 t] (stoppedSlab (T m) (T (m + 1)) t) :=
    measurableSet_stoppedSlab (hT m) (hT (m + 1)) t
  let : MeasurableSpace Ω := 𝓕 t
  have hactive := MeasurableSet.iUnion hmeas
  intro B hB
  let R (m : ℕ) := (Subtype.val : stoppedSlab (T m) (T (m + 1)) t → Ω) '' (slab m t ⁻¹' B)
  let D : Set Ω := {ω | cemetery ∈ B ∧ ¬ ∃ m, ω ∈ stoppedSlab (T m) (T (m + 1)) t}
  have hR (m : ℕ) : MeasurableSet (R m ∩ selectedStoppedSlab T m t) :=
    ((hmeas m).subtype_image (hslab m t hB)).inter (hselected m)
  have hD : MeasurableSet D := by
    by_cases hc : cemetery ∈ B
    · have hD_eq : D = (⋃ m, stoppedSlab (T m) (T (m + 1)) t)ᶜ := by
        ext x
        simp [D, hc]
      rw [hD_eq]
      exact hactive.compl
    · simp [D, hc]
  have heq : (glueStoppedSlabs T initial slab cemetery t) ⁻¹' B =
      (⋃ m, R m ∩ selectedStoppedSlab T m t) ∪ D := by
    ext x
    constructor
    · intro hx
      change glueStoppedSlabs T initial slab cemetery t x ∈ B at hx
      by_cases ha : ∃ m, x ∈ stoppedSlab (T m) (T (m + 1)) t
      · let m := Nat.find ha
        have hs : x ∈ selectedStoppedSlab T m t :=
          (mem_selectedStoppedSlab_iff_find ha).mpr rfl
        have hx' : slab m t ⟨x, hs.1⟩ ∈ B := by
          rwa [glueStoppedSlabs_eq_on_selected ht hs] at hx
        exact .inl (mem_iUnion.mpr ⟨m, ⟨⟨⟨x, hs.1⟩, hx', rfl⟩, hs⟩⟩)
      · rw [glueStoppedSlabs_eq_cemetery ht ha] at hx
        exact .inr ⟨hx, ha⟩
    · rintro (hx | hx)
      · obtain ⟨m, ⟨⟨y, hy, hyx⟩, hs⟩⟩ := mem_iUnion.mp hx
        change glueStoppedSlabs T initial slab cemetery t x ∈ B
        rw [glueStoppedSlabs_eq_on_selected ht hs,
          show (⟨x, hs.1⟩ : stoppedSlab (T m) (T (m + 1)) t) = y from Subtype.ext hyx.symm]
        exact hy
      · change glueStoppedSlabs T initial slab cemetery t x ∈ B
        rw [glueStoppedSlabs_eq_cemetery ht hx.2]
        exact hx.1
  rw [heq]
  exact (MeasurableSet.iUnion hR).union hD

omit mΩ [MeasurableSpace E] in
/-- Observing a glued state agrees with gluing the observations. -/
theorem map_glueStoppedSlabs {Y : Type*} (test : E → Y) :
    test (glueStoppedSlabs T initial slab cemetery t ω) =
      glueStoppedSlabs T (test ∘ initial) (fun m s x => test (slab m s x))
        (test cemetery) t ω := by
  classical
  by_cases ht : t = 0
  · simp only [glueStoppedSlabs, ite_eq_left ht, Function.comp_apply]
  · by_cases hs : ∃ m, ω ∈ stoppedSlab (T m) (T (m + 1)) t
    · simp only [glueStoppedSlabs, ite_eq_right ht, dite_eq_left hs]
    · simp only [glueStoppedSlabs, ite_eq_right ht, dite_eq_right hs]

omit [MeasurableSpace E] in
/-- Tested gluing requires measurability only of the observations of each slab. -/
theorem adapted_map_glueStoppedSlabs {Y : Type*} [MeasurableSpace Y] (test : E → Y)
    (hT : ∀ m, IsStoppingTime 𝓕 (T m))
    (hinit : Measurable[𝓕 0] (fun ω => test (initial ω)))
    (hslab : ∀ m t, Measurable[(𝓕 t).comap
      (Subtype.val : stoppedSlab (T m) (T (m + 1)) t → Ω)]
      (fun ω => test (slab m t ω))) :
    Adapted 𝓕 (fun t ω => test (glueStoppedSlabs T initial slab cemetery t ω)) := by
  have heq : (fun t ω => test (glueStoppedSlabs T initial slab cemetery t ω)) =
      glueStoppedSlabs T (test ∘ initial) (fun m t ω => test (slab m t ω))
        (test cemetery) := by
    funext t ω
    exact map_glueStoppedSlabs test
  rw [heq]
  exact adapted_glueStoppedSlabs hT hinit hslab

/-- A finite deterministic delay of a nonnegative stopping time is a stopping time. -/
theorem isStoppingTime_nnreal_constDelay (hσ : IsStoppingTime 𝓕 σ) (r : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => σ ω + (r : WithTop ℝ≥0)) := by
  let U : Ω → ℝ≥0∞ := σ
  have hU : Measurable[hσ.measurableSpace] U := hσ.measurable
  let : MeasurableSpace Ω := hσ.measurableSpace
  have hsum : Measurable (fun ω => U ω + (r : ℝ≥0∞)) := hU.add_const _
  intro t
  let A : Set Ω := {ω | σ ω + (r : WithTop ℝ≥0) ≤ t}
  have hmA : MeasurableSet A := hsum measurableSet_Iic
  have heq : A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)} = A := by
    refine inter_eq_left.mpr ?_
    intro ω hω
    exact (le_self_add : U ω ≤ U ω + (r : ℝ≥0∞)).trans hω
  change MeasurableSet[𝓕 t] A
  rw [← heq]
  exact hmA.2 t

/-- The elapsed-time filtration at a stopping time uses the full history at each
deterministically delayed time. -/
@[expose] def stoppedTimeShiftFiltration (hσ : IsStoppingTime 𝓕 σ) : Filtration ℝ≥0 mΩ where
  seq r := (isStoppingTime_nnreal_constDelay hσ r).measurableSpace
  mono' r q h := by
    apply (isStoppingTime_nnreal_constDelay hσ r).measurableSpace_mono
      (isStoppingTime_nnreal_constDelay hσ q)
    intro ω
    exact add_le_add_right (WithTop.coe_le_coe.mpr h) (σ ω)
  le' r := (isStoppingTime_nnreal_constDelay hσ r).measurableSpace_le

private theorem exists_rat_delay {s u t : ℝ≥0} (hlt : s + u < t) :
    ∃ q : ℚ, u ≤ Real.toNNReal (q : ℝ) ∧ s + Real.toNNReal (q : ℝ) < t := by
  have ht : (u : ℝ) < (t : ℝ) - (s : ℝ) := by
    apply lt_sub_iff_add_lt.mpr
    rw [add_comm, ← NNReal.coe_add]
    exact NNReal.coe_lt_coe.mpr hlt
  obtain ⟨q, hu, hq⟩ := exists_rat_btwn ht
  have hq0 : 0 ≤ (q : ℝ) := u.coe_nonneg.trans hu.le
  refine ⟨q, ?_, ?_⟩
  · exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hu.le)
  · apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_add, Real.coe_toNNReal _ hq0, add_comm]
    exact lt_sub_iff_add_lt.mp hq

private theorem add_lt_iff_exists_rat_delay (x y : WithTop ℝ≥0) (t : ℝ≥0) :
    x + y < (t : WithTop ℝ≥0) ↔
      ∃ q : ℚ, y ≤ (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) ∧
        x + (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
  constructor
  · intro h
    have hx : x ≠ ⊤ := by
      intro he
      rw [he, WithTop.top_add] at h
      exact (not_lt_of_ge le_top) h
    have hy : y ≠ ⊤ := by
      intro he
      rw [he, WithTop.add_top] at h
      exact (not_lt_of_ge le_top) h
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hx
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hy
    rw [← hs, ← hu, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
    obtain ⟨q, hqu, hqt⟩ := exists_rat_delay h
    refine ⟨q, ?_, ?_⟩
    · rw [← hu, WithTop.coe_le_coe]
      exact hqu
    · rw [← hs, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact hqt
  · rintro ⟨q, hq, ht⟩
    exact (add_le_add_right hq x).trans_lt ht

/-- A relative stopping time added to the starting stop is an absolute stopping
time for a right-continuous filtration. -/
theorem isStoppingTime_add_stoppedTimeShift [𝓕.IsRightContinuous]
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime (stoppedTimeShiftFiltration hσ) τ) :
    IsStoppingTime 𝓕 (fun ω => σ ω + τ ω) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let u (q : ℚ) := Real.toNNReal (q : ℝ)
  let A (q : ℚ) : Set Ω := {ω | τ ω ≤ (u q : WithTop ℝ≥0)}
  let B (q : ℚ) : Set Ω := {ω | σ ω + (u q : WithTop ℝ≥0) < (t : WithTop ℝ≥0)}
  have hmeas (q : ℚ) : MeasurableSet[𝓕 t] (A q ∩ B q) := by
    have hσq := isStoppingTime_nnreal_constDelay hσ (u q)
    have hA : MeasurableSet[hσq.measurableSpace] (A q) := hτ (u q)
    have hB : MeasurableSet[𝓕 t] (B q) := hσq.measurableSet_lt t
    have heq : A q ∩ B q =
        (A q ∩ {ω | σ ω + (u q : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) ∩ B q := by
      ext ω
      simp only [A, B, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [heq]
    exact (hA.2 t).inter hB
  have heq : {ω | σ ω + τ ω < (t : WithTop ℝ≥0)} = ⋃ q, A q ∩ B q := by
    ext ω
    simpa only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, A, B, u] using
      add_lt_iff_exists_rat_delay (σ ω) (τ ω) t
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  exact MeasurableSet.iUnion hmeas

omit mΩ in
/-- A sequence of finite positive durations starting at zero yields finite,
strictly increasing endpoints. -/
theorem finite_strictMono_stoppedEndpoints
    (hzero : T 0 ω = 0) (d : ℕ → ℝ≥0)
    (hstep : ∀ m, T (m + 1) ω = T m ω + (d m : WithTop ℝ≥0))
    (hpos : ∀ m, 0 < d m) :
    (∀ m, T m ω ≠ ⊤) ∧ StrictMono (fun m => T m ω) := by
  have hfin (m : ℕ) : T m ω ≠ ⊤ := by
    induction m with
    | zero =>
      rw [hzero]
      exact WithTop.coe_ne_top
    | succ m hm =>
      rw [hstep]
      exact WithTop.add_ne_top.mpr ⟨hm, WithTop.coe_ne_top⟩
  refine ⟨hfin, strictMono_nat_of_lt_succ fun m => ?_⟩
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (hfin m)
  rw [hstep, ← hz, ← WithTop.coe_add, WithTop.coe_lt_coe]
  exact lt_add_of_pos_right z (hpos m)

omit mΩ in
/-- On a nondecreasing path the supremum of the endpoints is the source limsup. -/
theorem limsup_eq_stoppedIterationLifetime
    (hT : Monotone (fun m => T m ω)) :
    Filter.limsup (fun m => T m ω) Filter.atTop = stoppedIterationLifetime T ω :=
  (tendsto_atTop_iSup hT).limsup_eq

end YangMillsGlobal
