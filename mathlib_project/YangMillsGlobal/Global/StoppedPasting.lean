/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryIteration
public import YangMillsGlobal.Frozen.Analysis.IsLocBddNegHolder
public import YangMillsGlobal.Frozen.Analysis.IsRightLimitNegHolder
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Heat.RoughPropagation

/-!
# Path regularity of stopped pastings

Glue stopped slabs along their finite, strictly increasing endpoints. Complete the resulting
path on the exceptional null event while preserving the initial value and tested adaptedness
under the filtration completeness assumption of `global_soft`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

variable {Ω E Y : Type*} [mΩ : MeasurableSpace Ω]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

open Classical in
/-- Keep the path on the good event, and use the fixed path `c` elsewhere. -/
@[expose] noncomputable def nullModification (good : Ω → Prop) (c : ℝ → E)
    (X : Ω → ℝ → E) (ω : Ω) : ℝ → E :=
  if good ω then X ω else c

section
variable {good : Ω → Prop} {c : ℝ → E} {X : Ω → ℝ → E}

omit mΩ in
theorem nullModification_of_good {ω : Ω} (h : good ω) :
    nullModification good c X ω = X ω := by
  simp [nullModification, h]

omit mΩ in
theorem nullModification_of_not_good {ω : Ω} (h : ¬ good ω) :
    nullModification good c X ω = c := by
  simp [nullModification, h]

/-- Almost sure equality of the whole process. -/
theorem nullModification_ae_eq (hgood : ∀ᵐ ω ∂P, good ω) :
    ∀ᵐ ω ∂P, nullModification good c X ω = X ω :=
  hgood.mono fun _ h => nullModification_of_good h

omit mΩ in
/-- Every path of the modification has property `Q`, if the good paths and `c` do. -/
theorem nullModification_path {Q : (ℝ → E) → Prop} (hX : ∀ ω, good ω → Q (X ω))
    (hc : Q c) (ω : Ω) : Q (nullModification good c X ω) := by
  by_cases h : good ω
  · rw [nullModification_of_good h]
    exact hX ω h
  · rw [nullModification_of_not_good h]
    exact hc

omit mΩ in
/-- The initial value is unchanged when it is `x₀` on every path and on `c`. -/
theorem nullModification_zero {x₀ : E} (hX : ∀ ω, X ω 0 = x₀) (hc : c 0 = x₀) (ω : Ω) :
    nullModification good c X ω 0 = x₀ := by
  by_cases h : good ω
  · rw [nullModification_of_good h]
    exact hX ω
  · rw [nullModification_of_not_good h]
    exact hc

/-- Under completeness of `𝓕 0`, the exceptional event is `𝓕 0`-measurable. -/
theorem measurableSet_not_good_of_ae
    (hcomplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (hgood : ∀ᵐ ω ∂P, good ω) :
    MeasurableSet[𝓕 0] {ω | ¬ good ω} :=
  hcomplete _ (ae_iff.mp hgood)

/-- The good event is observable at every time `t`. -/
theorem measurableSet_good_of_not_good (t : ℝ≥0)
    (hbad : MeasurableSet[𝓕 0] {ω | ¬ good ω}) :
    MeasurableSet[𝓕 t] {ω | good ω} := by
  have h : MeasurableSet[𝓕 t] {ω | ¬ good ω} :=
    𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ hbad
  have heq : {ω | good ω} = ({ω | ¬ good ω} : Set Ω)ᶜ := by
    ext ω
    simp
  rw [heq]
  exact @MeasurableSet.compl Ω _ (𝓕 t) h

/-- Every tested coordinate of the modification is adapted, given that of the original. -/
theorem measurable_test_nullModification [MeasurableSpace Y] (test : E → Y) (t : ℝ≥0)
    (hbad : MeasurableSet[𝓕 0] {ω | ¬ good ω})
    (hX : Measurable[𝓕 t] (fun ω => test (X ω t))) :
    Measurable[𝓕 t] (fun ω => test (nullModification good c X ω t)) := by
  classical
  have hg := measurableSet_good_of_not_good (good := good) t hbad
  have heq : (fun ω => test (nullModification good c X ω t)) =
      fun ω => if good ω then test (X ω t) else test (c t) := by
    funext ω
    by_cases h : good ω <;> simp [nullModification, h]
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  exact Measurable.ite hg hX measurable_const

/-- Adaptedness of all tested coordinates (the form used for `IsGlobalSYMHSol` (i)). -/
theorem adapted_test_nullModification [MeasurableSpace Y] (test : E → Y)
    (hbad : MeasurableSet[𝓕 0] {ω | ¬ good ω})
    (hX : ∀ t : ℝ≥0, Measurable[𝓕 t] (fun ω => test (X ω t))) :
    ∀ t : ℝ≥0, Measurable[𝓕 t] (fun ω => test (nullModification good c X ω t)) :=
  fun t => measurable_test_nullModification test t hbad (hX t)

/-- Combined form with the complete-filtration hypothesis of `global_soft`. -/
theorem adapted_test_nullModification_of_complete [MeasurableSpace Y] (test : E → Y)
    (hcomplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (hgood : ∀ᵐ ω ∂P, good ω)
    (hX : ∀ t : ℝ≥0, Measurable[𝓕 t] (fun ω => test (X ω t))) :
    ∀ t : ℝ≥0, Measurable[𝓕 t] (fun ω => test (nullModification good c X ω t)) :=
  adapted_test_nullModification test (measurableSet_not_good_of_ae hcomplete hgood) hX

end

end YangMillsGlobal

end

/-!
## One-sided limits at slab endpoints

On a path whose finite slab endpoints start at zero, increase strictly and are
unbounded, the real-time extension of `glueStoppedSlabs` is left-continuous on
`(0, ∞)` and has right limits on `[0, ∞)` in the negative Hölder norm, provided
each slab is left-continuous on its interval, right-continuous inside it and has
a right limit at its left endpoint.
-/

public section

open Filter Set
open scoped ENNReal Topology NNReal

namespace YangMillsGlobal

variable {Ω E : Type*} {T : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} {e : ℕ → ℝ≥0}

/-- A positive time lies in a left-open, right-closed interval of the endpoints. -/
theorem exists_stoppedEndpoint_Ioc (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    {t : ℝ} (ht : 0 < t) : ∃ m, (e m : ℝ) < t ∧ t ≤ e (m + 1) := by
  classical
  have h : ∃ n, t ≤ e n := by
    obtain ⟨n, hn⟩ := hcof t.toNNReal
    have hn' := NNReal.coe_le_coe.mpr hn
    rw [Real.coe_toNNReal t ht.le] at hn'
    exact ⟨n, hn'⟩
  rcases hn : Nat.find h with _ | k
  · have h0 := Nat.find_spec h
    rw [hn, hzero, NNReal.coe_zero] at h0
    exact absurd ht h0.not_gt
  · refine ⟨k, lt_of_not_ge fun hk => ?_, ?_⟩
    · exact Nat.find_min h (by rw [hn]; exact Nat.lt_succ_self k) hk
    · have h1 := Nat.find_spec h
      rwa [hn] at h1

/-- In the first five step caps after a restart, the slab containing the evaluation
time ends within six caps of the restart (TeX L15610–15613). -/
theorem exists_stoppedEndpoint_Ioc_of_mem_shortWindow
    (he : StrictMono e) (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    {δ : ℝ} (hcap : ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) ≤ δ)
    (k : ℕ) {u : ℝ} (hu : u ∈ Ioc 0 (5 * δ)) :
    ∃ m, k ≤ m ∧ (e k : ℝ) + u ∈ Ioc (e m : ℝ) (e (m + 1) : ℝ) ∧
      (e (m + 1) : ℝ) ≤ (e k : ℝ) + 6 * δ := by
  have ht : 0 < (e k : ℝ) + u := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hu.1
  obtain ⟨m, hleft, hright⟩ := exists_stoppedEndpoint_Ioc hzero hcof ht
  refine ⟨m, ?_, ⟨hleft, hright⟩, ?_⟩
  · refine le_of_not_gt fun hmk => ?_
    have hend : (e (m + 1) : ℝ) ≤ e k :=
      NNReal.coe_le_coe.mpr (he.monotone (Nat.succ_le_of_lt hmk))
    exact (not_lt_of_ge (hright.trans hend)) (lt_add_of_pos_right _ hu.1)
  · linarith only [hleft, hu.2, hcap m]

/-- A nonnegative time lies in a left-closed, right-open interval of the endpoints. -/
theorem exists_stoppedEndpoint_Ico (he : StrictMono e) (hzero : e 0 = 0)
    (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m) {t : ℝ} (ht : 0 ≤ t) :
    ∃ m, (e m : ℝ) ≤ t ∧ t < e (m + 1) := by
  classical
  have h : ∃ n, t < e n := by
    obtain ⟨n, hn⟩ := hcof t.toNNReal
    have hn' := NNReal.coe_le_coe.mpr hn
    rw [Real.coe_toNNReal t ht] at hn'
    exact ⟨n + 1, hn'.trans_lt (NNReal.coe_lt_coe.mpr (he (Nat.lt_succ_self n)))⟩
  rcases hn : Nat.find h with _ | k
  · have h0 := Nat.find_spec h
    rw [hn, hzero, NNReal.coe_zero] at h0
    exact absurd ht h0.not_ge
  · refine ⟨k, le_of_not_gt fun hk => ?_, ?_⟩
    · exact Nat.find_min h (by rw [hn]; exact Nat.lt_succ_self k) hk
    · have h1 := Nat.find_spec h
      rwa [hn] at h1

open Classical in
/-- The restart after the first endpoint at or above a deterministic threshold.
The restart time is infinite on paths which never reach the threshold. -/
@[expose] noncomputable def stoppedFirstCrossingRestart
    (T : ℕ → Ω → WithTop ℝ≥0) (s : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  if h : ∃ m, (s : WithTop ℝ≥0) ≤ T m ω then T (Nat.find h + 1) ω else ⊤

open MeasureTheory in
/-- The restart following the first crossing is a stopping time. Before a given
time, it is enough to see one qualifying crossing and its successor. -/
theorem isStoppingTime_stoppedFirstCrossingRestart {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (hT : ∀ m, IsStoppingTime 𝓕 (T m))
    (hmono : ∀ ω, Monotone (fun m => T m ω)) (s : ℝ≥0) :
    IsStoppingTime 𝓕 (stoppedFirstCrossingRestart T s) := by
  classical
  intro t
  have heq : {ω | stoppedFirstCrossingRestart T s ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ m, {ω | (s : WithTop ℝ≥0) ≤ T m ω} ∩ {ω | T (m + 1) ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    constructor
    · intro hω
      change stoppedFirstCrossingRestart T s ω ≤ (t : WithTop ℝ≥0) at hω
      by_cases h : ∃ m, (s : WithTop ℝ≥0) ≤ T m ω
      · rw [stoppedFirstCrossingRestart, dite_eq_left h] at hω
        exact mem_iUnion.mpr ⟨Nat.find h, Nat.find_spec h, hω⟩
      · rw [stoppedFirstCrossingRestart, dite_eq_right h] at hω
        exact (WithTop.coe_ne_top (top_le_iff.mp hω)).elim
    · intro hω
      obtain ⟨m, hm, hnext⟩ := mem_iUnion.mp hω
      have h : ∃ n, (s : WithTop ℝ≥0) ≤ T n ω := ⟨m, hm⟩
      change stoppedFirstCrossingRestart T s ω ≤ (t : WithTop ℝ≥0)
      rw [stoppedFirstCrossingRestart, dite_eq_left h]
      exact (hmono ω (Nat.succ_le_succ (Nat.find_min' h hm))).trans hnext
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  by_cases hst : s ≤ t
  · exact MeasurableSet.iUnion fun m =>
      (𝓕.mono hst _ ((hT m).measurableSet_ge s)).inter (hT (m + 1) t)
  · have hempty : (⋃ m, {ω | (s : WithTop ℝ≥0) ≤ T m ω} ∩
        {ω | T (m + 1) ω ≤ (t : WithTop ℝ≥0)}) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨m, hm, hnext⟩ := mem_iUnion.mp hω
      exact hst (WithTop.coe_le_coe.mp (hm.trans ((hmono ω (Nat.le_succ m)).trans hnext)))
    rw [hempty]
    exact MeasurableSet.empty

open Classical in
/-- Internal pathwise step in TeX L15610–15614. After the first crossing of
`t - 3 * δ`, the next endpoint leaves between one and three step caps before
the target, so the target belongs to the five-cap window of that restart. -/
theorem stoppedFirstCrossingRestart_elapsed_mem_Icc
    (he : Monotone e) (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    {δ t : ℝ} (hδ : 0 < δ) (ht : 3 * δ < t)
    (hcap : ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) ≤ δ) :
    let s := (t - 3 * δ).toNNReal
    ∃ h : ∃ m, (s : WithTop ℝ≥0) ≤ T m ω,
      let M := Nat.find h
      M = sInf {m | (s : WithTop ℝ≥0) ≤ T m ω} ∧
      (e M : ℝ) ∈ Icc (t - 3 * δ) (t - 2 * δ) ∧
      stoppedFirstCrossingRestart T s ω = (e (M + 1) : WithTop ℝ≥0) ∧
      t - (e (M + 1) : ℝ) ∈ Icc δ (3 * δ) ∧
      t - (e (M + 1) : ℝ) ∈ Ioc 0 (5 * δ) := by
  intro s
  have hgap : 0 < t - 3 * δ := sub_pos.mpr ht
  have hs : (s : ℝ) = t - 3 * δ := Real.coe_toNNReal _ hgap.le
  obtain ⟨m, hleft, hright⟩ := exists_stoppedEndpoint_Ioc hzero hcof hgap
  have hbefore : (e m : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr
    (NNReal.coe_lt_coe.mp (by rw [hs]; exact hleft))
  have hhit : (s : WithTop ℝ≥0) ≤ T (m + 1) ω := by
    rw [hT, WithTop.coe_le_coe, ← NNReal.coe_le_coe, hs]
    exact hright
  have h : ∃ i, (s : WithTop ℝ≥0) ≤ T i ω := ⟨m + 1, hhit⟩
  have hM : Nat.find h = m + 1 := (Nat.find_eq_iff h).2 ⟨hhit, fun j hj => by
    rw [hT]
    exact not_le_of_gt ((WithTop.coe_le_coe.mpr (he (Nat.le_of_lt_succ hj))).trans_lt hbefore)⟩
  have hMin : Nat.find h = sInf {i | (s : WithTop ℝ≥0) ≤ T i ω} := by
    let A : Set ℕ := {i | (s : WithTop ℝ≥0) ≤ T i ω}
    have hA : A.Nonempty := h
    change Nat.find h = sInf A
    exact le_antisymm (Nat.find_min' h (Nat.sInf_mem hA))
      (Nat.sInf_le (show Nat.find h ∈ A from Nat.find_spec h))
  have hcross : (e (m + 1) : ℝ) ∈ Icc (t - 3 * δ) (t - 2 * δ) :=
    ⟨hright, by linarith only [hleft, hcap m]⟩
  have hinc : (e (m + 1) : ℝ) ≤ e (m + 1 + 1) :=
    NNReal.coe_le_coe.mpr (he (Nat.le_succ (m + 1)))
  have hlag : t - (e (m + 1 + 1) : ℝ) ∈ Icc δ (3 * δ) :=
    ⟨by linarith only [hcross.2, hcap (m + 1)], by linarith only [hcross.1, hinc]⟩
  refine ⟨h, hMin, ?_⟩
  rw [hM]
  refine ⟨hcross, ?_, hlag, hδ.trans_le hlag.1, ?_⟩
  · rw [stoppedFirstCrossingRestart, dite_eq_left h, hM, hT]
  · linarith only [hlag.2, hδ]

/-- A real time in the `m`-th left-open, right-closed interval puts the path in that slab. -/
theorem mem_stoppedSlab_toNNReal (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0)) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (e m : ℝ) (e (m + 1))) :
    ω ∈ stoppedSlab (T m) (T (m + 1)) s.toNNReal := by
  have hs0 : 0 ≤ s := (NNReal.coe_nonneg (e m)).trans hs.1.le
  refine ⟨?_, ?_⟩
  · rw [hT m, WithTop.coe_lt_coe]
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal s hs0]
    exact hs.1
  · rw [hT (m + 1), WithTop.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal s hs0]
    exact hs.2

/-- On the `m`-th interval the real-time glued path is the `m`-th slab path. -/
theorem glueStoppedSlabs_toNNReal_eq_of_mem_Ioc {initial : Ω → E}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E} {cemetery : E} {v : ℕ → ℝ → E}
    (he : StrictMono e) (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (e m : ℝ) (e (m + 1))) :
    glueStoppedSlabs T initial slab cemetery s.toNNReal ω = v m s := by
  have hmono : Monotone (fun i => T i ω) := fun i j hij => by
    change T i ω ≤ T j ω
    rw [hT i, hT j, WithTop.coe_le_coe]
    exact he.monotone hij
  have hpos : 0 < s := (NNReal.coe_nonneg (e m)).trans_lt hs.1
  have hne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hpos).ne'
  have hmem := mem_stoppedSlab_toNNReal hT hs
  rw [glueStoppedSlabs_eq_on_slab hmono hne hmem, hv m _ hmem, Real.coe_toNNReal s hpos.le]

/-- The pathwise step in TeX L15612–15613. A per-slab inverse-length bound
controls the supremum of the observable of the glued path in the five-cap window.
Only slabs starting at or after the restart and ending within ten caps enter the bound. -/
theorem iSup_glueStoppedSlabs_shortWindow_le_iSup_invLength {initial : Ω → E}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E} {cemetery : E} {v : ℕ → ℝ → E}
    (he : StrictMono e) (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s), slab m s ⟨ω, h⟩ = v m s)
    {δ : ℝ} (hcap : ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) ≤ δ)
    (F : E → ℝ≥0∞) {C : ℝ≥0∞} {p : ℝ}
    (hbound : ∀ m t, t ∈ Ioc (e m : ℝ) (e (m + 1)) →
      F (v m t) ≤ C * ENNReal.ofReal (((e (m + 1) : ℝ) - (e m : ℝ)) ^ (-p)))
    (k : ℕ) :
    (⨆ (u : ℝ) (_ : u ∈ Ioc 0 (5 * δ)),
      F (glueStoppedSlabs T initial slab cemetery ((e k : ℝ) + u).toNNReal ω)) ≤
      C * ⨆ (m : ℕ) (_ : k ≤ m ∧ (e (m + 1) : ℝ) ≤ (e k : ℝ) + 10 * δ),
        ENNReal.ofReal (((e (m + 1) : ℝ) - (e m : ℝ)) ^ (-p)) := by
  refine iSup₂_le fun u hu => ?_
  obtain ⟨m, hkm, hmem, hend⟩ := exists_stoppedEndpoint_Ioc_of_mem_shortWindow he
    hzero hcof hcap k hu
  have hindex : k ≤ m ∧ (e (m + 1) : ℝ) ≤ (e k : ℝ) + 10 * δ :=
    ⟨hkm, by linarith only [hend, hu.1, hu.2]⟩
  rw [glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv hmem]
  refine (hbound m _ hmem).trans ?_
  apply mul_le_mul_right
  exact le_iSup₂_of_le m hindex le_rfl

/-- Just to the left of a time in the `m`-th interval, the glued path is the `m`-th slab path.
This covers restart endpoints `t = e (m + 1)`. -/
theorem eventually_glueStoppedSlabs_toNNReal_eq_nhdsLT {initial : Ω → E}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E} {cemetery : E} {v : ℕ → ℝ → E}
    (he : StrictMono e) (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    {m : ℕ} {t : ℝ} (ht : t ∈ Ioc (e m : ℝ) (e (m + 1))) :
    ∀ᶠ s in 𝓝[<] t, glueStoppedSlabs T initial slab cemetery s.toNNReal ω = v m s := by
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv ⟨hs.1, hs.2.le.trans ht.2⟩

/-- Just to the right of a time in `[e m, e (m + 1))`, the glued path is the `m`-th slab path.
This covers the left endpoint `t = e m`, including `t = 0`. -/
theorem eventually_glueStoppedSlabs_toNNReal_eq_nhdsGT {initial : Ω → E}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → E} {cemetery : E} {v : ℕ → ℝ → E}
    (he : StrictMono e) (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    {m : ℕ} {t : ℝ} (ht : t ∈ Ico (e m : ℝ) (e (m + 1))) :
    ∀ᶠ s in 𝓝[>] t, glueStoppedSlabs T initial slab cemetery s.toNNReal ω = v m s := by
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  exact glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv ⟨ht.1.trans_lt hs.1, hs.2.le⟩

/-- A slab path with a right limit at its left endpoint and right continuity inside its
interval has right limits on the whole half-open interval. -/
theorem exists_isRightLimitNegHolder_of_Ico {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} {u : ℝ → TestDual F} {a b : ℝ}
    (hstart : ∃ w, IsRightLimitNegHolder α u a w)
    (hint : ∀ t ∈ Ioo a b, u t ∈ negHolderSpace α ∧
      Tendsto (fun s => negHolderNorm α (u s - u t)) (𝓝[>] t) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ico a b) : ∃ w, IsRightLimitNegHolder α u t w := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    exact hstart
  · exact ⟨u t, hint t ⟨h, ht.2⟩⟩

/-- Left continuity on `(0, ∞)` and right limits on `[0, ∞)` of the real-time glued path,
from interval-wise regularity of the actual slab values (internal helper). -/
theorem glueStoppedSlabs_toNNReal_leftCts_rightLim {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} {initial : Ω → TestDual F}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → TestDual F} {cemetery : TestDual F}
    {v : ℕ → ℝ → TestDual F}
    (he : StrictMono e) (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    (hleft : ∀ m, ∀ t ∈ Ioc (e m : ℝ) (e (m + 1)),
      Tendsto (fun s => negHolderNorm α (v m s - v m t)) (𝓝[<] t) (𝓝 0))
    (hint : ∀ m, ∀ t ∈ Ioo (e m : ℝ) (e (m + 1)), v m t ∈ negHolderSpace α ∧
      Tendsto (fun s => negHolderNorm α (v m s - v m t)) (𝓝[>] t) (𝓝 0))
    (hstart : ∀ m, ∃ w, IsRightLimitNegHolder α (v m) (e m) w) :
    (∀ t : ℝ, 0 < t →
      Tendsto (fun s : ℝ => negHolderNorm α
        (glueStoppedSlabs T initial slab cemetery s.toNNReal ω -
          glueStoppedSlabs T initial slab cemetery t.toNNReal ω)) (𝓝[<] t) (𝓝 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ w, IsRightLimitNegHolder α
      (fun s : ℝ => glueStoppedSlabs T initial slab cemetery s.toNNReal ω) t w) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨m, hm⟩ := exists_stoppedEndpoint_Ioc hzero hcof ht
    have hmem : t ∈ Ioc (e m : ℝ) (e (m + 1)) := hm
    have hev := eventually_glueStoppedSlabs_toNNReal_eq_nhdsLT
      (initial := initial) (cemetery := cemetery) he hT hv hmem
    rw [glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv hmem]
    refine (hleft m t hmem).congr' (hev.mono fun s hs => ?_)
    exact congrArg (fun x => negHolderNorm α (x - v m t)) hs.symm
  · obtain ⟨m, hm⟩ := exists_stoppedEndpoint_Ico he hzero hcof ht
    have hmem : t ∈ Ico (e m : ℝ) (e (m + 1)) := hm
    obtain ⟨w, hw, hlim⟩ := exists_isRightLimitNegHolder_of_Ico (hstart m) (hint m) hmem
    have hev := eventually_glueStoppedSlabs_toNNReal_eq_nhdsGT
      (initial := initial) (cemetery := cemetery) he hT hv hmem
    refine ⟨w, hw, hlim.congr' (hev.mono fun s hs => ?_)⟩
    exact congrArg (fun x => negHolderNorm α (x - w)) hs.symm

end YangMillsGlobal

end

/-! ## Completing the negative Hölder path at exceptional outcomes -/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace YangMillsGlobal

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- On a null event, preserve the initial value at time zero and use the zero
path at strictly positive times. This gives the path regularity and tested adaptedness
needed for the global stopped pasting. -/
theorem exists_tested_adapted_negHolder_path_modification {α : ℝ} (hα : α < 0)
    (hcomplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (X : Ω → ℝ → TestDual E) (x₀ : TestDual E)
    (hinit : ∀ ω, X ω 0 = x₀)
    (hadapted : ∀ (t : ℝ≥0) (φ : testFunctions),
      Measurable[𝓕 t, borel E] (fun ω => X ω t φ))
    (hpath : ∀ᵐ ω ∂P,
      (∀ t : ℝ, 0 < t →
        Tendsto (fun s => negHolderNorm α (X ω s - X ω t)) (𝓝[<] t) (𝓝 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ v, IsRightLimitNegHolder α (X ω) t v)) :
    ∃ U : Ω → ℝ → TestDual E, (U =ᵐ[P] X) ∧ (∀ ω, U ω 0 = x₀) ∧
      (∀ (t : ℝ≥0) (φ : testFunctions), Measurable[𝓕 t, borel E] (fun ω => U ω t φ)) ∧
      ∀ ω, (∀ t : ℝ, 0 < t →
        Tendsto (fun s => negHolderNorm α (U ω s - U ω t)) (𝓝[<] t) (𝓝 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ v, IsRightLimitNegHolder α (U ω) t v) := by
  let Q (u : ℝ → TestDual E) : Prop :=
    (∀ t : ℝ, 0 < t →
      Tendsto (fun s => negHolderNorm α (u s - u t)) (𝓝[<] t) (𝓝 0)) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ v, IsRightLimitNegHolder α u t v)
  let c : ℝ → TestDual E := fun t => if t = 0 then x₀ else 0
  have hc (t : ℝ) (ht : 0 < t) : c t = 0 := ite_eq_right ht.ne'
  have hzeroNorm : negHolderNorm (E := E) α 0 = 0 := by
    have h := (isRepresentedBy_torusContinuousTestDual (0 : C(Torus2, E))).negHolderNorm_le hα 0
    exact le_antisymm (by simpa only [map_zero, norm_zero, ENNReal.ofReal_zero] using h) zero_le
  have hzeroSpace : (0 : TestDual E) ∈ negHolderSpace α := by
    simpa only [map_zero] using
      torusContinuousTestDual_mem_negHolderSpace hα (0 : C(Torus2, E))
  have hQc : Q c := by
    refine ⟨fun t ht => ?_, fun t ht => ⟨0, hzeroSpace, ?_⟩⟩
    · have he0 : ∀ᶠ s : ℝ in 𝓝 t, 0 < s := Ioi_mem_nhds ht
      have he : ∀ᶠ s in 𝓝[<] t, 0 < s := he0.filter_mono nhdsWithin_le_nhds
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (he.mono fun s hs => ?_)
      change 0 = negHolderNorm α (c s - c t)
      rw [hc t ht, hc s hs, sub_zero, hzeroNorm]
    · have he : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (he.mono fun s hs => ?_)
      change 0 = negHolderNorm α (c s - 0)
      rw [hc s (ht.trans_lt hs), sub_zero, hzeroNorm]
  let U := nullModification (fun ω => Q (X ω)) c X
  have hgood : ∀ᵐ ω ∂P, Q (X ω) := hpath
  refine ⟨U, nullModification_ae_eq hgood, nullModification_zero hinit (ite_eq_left rfl),
    fun t φ => ?_, fun ω => ?_⟩
  · let : MeasurableSpace E := borel E
    exact adapted_test_nullModification_of_complete (good := fun ω => Q (X ω))
      (c := c) (X := X) (fun u : TestDual E => u φ) hcomplete hgood
      (fun r => hadapted r φ) t
  · exact nullModification_path (Q := Q) (good := fun ω => Q (X ω)) (X := X)
      (fun _ h => h) hQc ω

end YangMillsGlobal

end

/-! ## Local negative Hölder bounds -/

public section

open Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Ω F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} {e : ℕ → ℝ≥0}

/-- Uniform bounds on finitely many slabs give a local bound for the glued path. -/
theorem glueStoppedSlabs_toNNReal_isLocBddNegHolder {α : ℝ} (hα : α < 0)
    {initial : Ω → TestDual F}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → TestDual F} {cemetery : TestDual F}
    {v : ℕ → ℝ → TestDual F}
    (he : StrictMono e) (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    (hinit : initial ω ∈ negHolderSpace α)
    (hmem : ∀ m, ∀ t ∈ Ioc (e m : ℝ) (e (m + 1)), v m t ∈ negHolderSpace α)
    (hbdd : ∀ m, ∃ C : ℝ≥0, ∀ t ∈ Ioc (e m : ℝ) (e (m + 1)),
      negHolderNorm α (v m t) ≤ C) :
    IsLocBddNegHolder α (fun s : ℝ => glueStoppedSlabs T initial slab cemetery s.toNNReal ω) := by
  classical
  choose C hC using hbdd
  have hinit_fin : negHolderNorm α (initial ω) < ⊤ :=
    lt_top_iff_ne_top.mpr (negHolderNorm_ne_top_of_mem_negHolderSpace hα hinit)
  refine ⟨fun t ht => ?_, fun b => ?_⟩
  · rcases ht.eq_or_lt with h | h
    · subst t
      simpa only [Real.toNNReal_zero, glueStoppedSlabs_zero] using hinit
    · obtain ⟨m, hm⟩ := exists_stoppedEndpoint_Ioc hzero hcof h
      change glueStoppedSlabs T initial slab cemetery t.toNNReal ω ∈ negHolderSpace α
      rw [glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv hm]
      exact hmem m t hm
  · obtain ⟨N, hN⟩ := hcof b.toNNReal
    let M := (Finset.range N).sup C
    have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
        negHolderNorm α (glueStoppedSlabs T initial slab cemetery t.toNNReal ω) ≤
          max (negHolderNorm α (initial ω)) (M : ℝ≥0∞) := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        rw [Real.toNNReal_zero, glueStoppedSlabs_zero]
        exact le_max_left _ _
      · obtain ⟨m, hm⟩ := exists_stoppedEndpoint_Ioc hzero hcof h
        have hb : 0 ≤ b := ht.1.trans ht.2
        have hbound : (b.toNNReal : ℝ) ≤ (e N : ℝ) := NNReal.coe_le_coe.mpr hN
        rw [Real.coe_toNNReal b hb] at hbound
        have htN : t ≤ (e N : ℝ) := ht.2.trans hbound
        have hmN : m < N := he.lt_iff_lt.mp (NNReal.coe_lt_coe.mp (hm.1.trans_le htN))
        have hCM : C m ≤ M := Finset.le_sup (f := C) (Finset.mem_range.mpr hmN)
        rw [glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hT hv hm]
        exact (hC m t hm).trans ((ENNReal.coe_le_coe.mpr hCM).trans (le_max_right _ _))
    exact (iSup₂_le hB).trans_lt (max_lt hinit_fin ENNReal.coe_lt_top)

end YangMillsGlobal

end

/-! ## Measurable pasting and its restart values -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℕ → Ω → WithTop ℝ≥0}
  {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → TestDual E}

omit [CompleteSpace E] in
/-- The glued path has the same right limit at a restart as the following slab. -/
theorem glueStoppedSlabs_toNNReal_rightLimit_at_start [CompleteSpace E] {T : ℕ → Ω → WithTop ℝ≥0}
    {slab : ∀ m t, stoppedSlab (T m) (T (m + 1)) t → TestDual E}
    {α : ℝ}
    {ω : Ω} {e : ℕ → ℝ≥0} {v : ℕ → ℝ → TestDual E}
    {initial : Ω → TestDual E} {cemetery : TestDual E}
    (he : StrictMono e) (hT : ∀ m, T m ω = (e m : WithTop ℝ≥0))
    (hv : ∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
      slab m s ⟨ω, h⟩ = v m s)
    {m : ℕ} {w : TestDual E} (hstart : IsRightLimitNegHolder α (v m) (e m) w) :
    IsRightLimitNegHolder α
      (fun s : ℝ => glueStoppedSlabs T initial slab cemetery s.toNNReal ω) (e m) w := by
  have hm : (e m : ℝ) ∈ Ico (e m : ℝ) (e (m + 1)) :=
    ⟨le_rfl, NNReal.coe_lt_coe.mpr (he (Nat.lt_succ_self m))⟩
  have hslab := eventually_glueStoppedSlabs_toNNReal_eq_nhdsGT
    (initial := initial) (cemetery := cemetery) he hT hv hm
  refine ⟨hstart.1, hstart.2.congr' (hslab.mono fun s hs => ?_)⟩
  exact congrArg (fun x => negHolderNorm α (x - w)) hs.symm

variable [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Given adapted slabs whose physical-time paths are regular and locally bounded on
a common full-measure event, construct their pasted process on the complete filtration.
It agrees almost surely as a whole path with the original stopped gluing. -/
theorem exists_tested_adapted_stoppedPasting {α : ℝ} (hα : α < 0)
    (hcomplete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s)
    (hT : ∀ m, IsStoppingTime 𝓕 (T m))
    (x₀ : TestDual E) (hx₀ : x₀ ∈ negHolderSpace α)
    (v : Ω → ℕ → ℝ → TestDual E)
    (hadapted : ∀ (m : ℕ) (t : ℝ≥0) (φ : testFunctions),
      Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab (T m) (T (m + 1)) t → Ω), borel E]
        (fun ω => slab m t ω φ))
    (hpaths : ∀ᵐ ω ∂P, ∃ e : ℕ → ℝ≥0,
      StrictMono e ∧ e 0 = 0 ∧ (∀ r : ℝ≥0, ∃ m, r ≤ e m) ∧
      (∀ m, T m ω = (e m : WithTop ℝ≥0)) ∧
      (∀ m (s : ℝ≥0) (h : ω ∈ stoppedSlab (T m) (T (m + 1)) s),
        slab m s ⟨ω, h⟩ = v ω m s) ∧
      (∀ m, ∀ t ∈ Ioc (e m : ℝ) (e (m + 1)), v ω m t ∈ negHolderSpace α ∧
        Tendsto (fun s => negHolderNorm α (v ω m s - v ω m t)) (𝓝[<] t) (𝓝 0)) ∧
      (∀ m, ∀ t ∈ Ioo (e m : ℝ) (e (m + 1)),
        Tendsto (fun s => negHolderNorm α (v ω m s - v ω m t)) (𝓝[>] t) (𝓝 0)) ∧
      (∀ m, ∃ w, IsRightLimitNegHolder α (v ω m) (e m) w) ∧
      (∀ m, ∃ C : ℝ≥0, ∀ t ∈ Ioc (e m : ℝ) (e (m + 1)), negHolderNorm α (v ω m t) ≤ C)) :
    ∃ U : Ω → ℝ → TestDual E,
      (U =ᵐ[P] fun ω s => glueStoppedSlabs T (fun _ => x₀) slab 0 s.toNNReal ω) ∧
      (∀ ω, U ω 0 = x₀) ∧
      (∀ (t : ℝ≥0) (φ : testFunctions), Measurable[𝓕 t, borel E] (fun ω => U ω t φ)) ∧
      (∀ ω, (∀ t : ℝ, 0 < t →
        Tendsto (fun s => negHolderNorm α (U ω s - U ω t)) (𝓝[<] t) (𝓝 0)) ∧
        (∀ t : ℝ, 0 ≤ t → ∃ w, IsRightLimitNegHolder α (U ω) t w)) ∧
      ∀ᵐ ω ∂P, IsLocBddNegHolder α (U ω) := by
  let X (ω : Ω) (s : ℝ) := glueStoppedSlabs T (fun _ => x₀) slab 0 s.toNNReal ω
  have hzero (ω : Ω) : X ω 0 = x₀ := by
    simp only [X, Real.toNNReal_zero, glueStoppedSlabs_zero]
  have htest (t : ℝ≥0) (φ : testFunctions) :
      Measurable[𝓕 t, borel E] (fun ω => X ω t φ) := by
    let : MeasurableSpace E := borel E
    simpa only [X, Real.toNNReal_coe] using
      adapted_map_glueStoppedSlabs (initial := fun _ => x₀) (slab := slab) (cemetery := 0)
        (fun u : TestDual E => u φ) hT measurable_const (fun m s => hadapted m s φ) t
  have hregular : ∀ᵐ ω ∂P,
      ((∀ t : ℝ, 0 < t →
          Tendsto (fun s => negHolderNorm α (X ω s - X ω t)) (𝓝[<] t) (𝓝 0)) ∧
        (∀ t : ℝ, 0 ≤ t → ∃ w, IsRightLimitNegHolder α (X ω) t w)) ∧
      IsLocBddNegHolder α (X ω) := by
    filter_upwards [hpaths] with ω hω
    obtain ⟨e, he, h0, hcof, heq, hv, hleft, hright, hstart, hbdd⟩ := hω
    have hmem m t (ht : t ∈ Ioc (e m : ℝ) (e (m + 1))) := (hleft m t ht).1
    exact ⟨glueStoppedSlabs_toNNReal_leftCts_rightLim (initial := fun _ => x₀) (cemetery := 0)
      he h0 hcof heq hv (fun m t ht => (hleft m t ht).2)
      (fun m t ht => ⟨hmem m t ⟨ht.1, ht.2.le⟩, hright m t ht⟩) hstart,
      glueStoppedSlabs_toNNReal_isLocBddNegHolder (initial := fun _ => x₀) (cemetery := 0)
        hα he h0 hcof heq hv hx₀ hmem hbdd⟩
  obtain ⟨U, hU, hUzero, hUtest, hUreg⟩ :=
    exists_tested_adapted_negHolder_path_modification hα hcomplete X x₀ hzero htest
      (hregular.mono fun _ h => h.1)
  refine ⟨U, hU, hUzero, hUtest, hUreg, ?_⟩
  filter_upwards [hU, hregular] with ω heq hω
  rw [heq]
  exact hω.2

end YangMillsGlobal

end
