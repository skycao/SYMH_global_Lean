module

public import Mathlib.Probability.Process.Stopping

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Supremum lifetime of a capped certificate (internal helper)

For the lifetime of the paper at L13452–13461: the supremum of the positive
certified lengths up to a planned cap, with value zero when no length is certified.
A strict sublevel at a horizon `T` with `0 < T ≤ cap` (the cap itself allowed) misses
the certificate at `T` (L13477–13482). Under a right-continuous filtration, adapted
capped certificates that are stable downward give a stopping time.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

variable {Ω : Type*} {cap T : ℝ≥0} {good : ℝ≥0 → Set Ω} {ω : Ω}

/-- The supremum of the positive certified lengths not exceeding the planned cap.
It is zero when no positive length up to the cap is certified. -/
@[expose] noncomputable def certifiedLifetime (cap : ℝ≥0) (good : ℝ≥0 → Set Ω)
    (ω : Ω) : ℝ≥0 :=
  sSup {S : ℝ≥0 | 0 < S ∧ S ≤ cap ∧ ω ∈ good S}

private theorem bddAbove_certifiedLengths (cap : ℝ≥0) (good : ℝ≥0 → Set Ω) (ω : Ω) :
    BddAbove {S : ℝ≥0 | 0 < S ∧ S ≤ cap ∧ ω ∈ good S} :=
  ⟨cap, fun _ hS => hS.2.1⟩

/-- The lifetime never exceeds the planned cap. -/
theorem certifiedLifetime_le_cap : certifiedLifetime cap good ω ≤ cap :=
  csSup_le' fun _ hS => hS.2.1

/-- A certified positive length up to the cap is a lower bound for the lifetime. -/
theorem le_certifiedLifetime (hT0 : 0 < T) (hTcap : T ≤ cap) (hT : ω ∈ good T) :
    T ≤ certifiedLifetime cap good ω :=
  le_csSup (bddAbove_certifiedLengths cap good ω) ⟨hT0, hTcap, hT⟩

/-- Empty default: with no certified positive length the lifetime is zero. -/
theorem certifiedLifetime_eq_zero (h : ¬ ∃ S, 0 < S ∧ S ≤ cap ∧ ω ∈ good S) :
    certifiedLifetime cap good ω = 0 :=
  le_antisymm (csSup_le' fun S hS => (h ⟨S, hS⟩).elim) zero_le

/-- The lifetime is positive exactly when some positive length up to the cap is certified. -/
theorem certifiedLifetime_pos_iff :
    0 < certifiedLifetime cap good ω ↔ ∃ S, 0 < S ∧ S ≤ cap ∧ ω ∈ good S := by
  constructor
  · intro hpos
    by_contra h
    rw [certifiedLifetime_eq_zero h] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨S, hS0, hScap, hS⟩
    exact hS0.trans_le (le_certifiedLifetime hS0 hScap hS)

/-- Internal (#100; TeX L13452–13461). Closedness after adjoining zero
ensures that a positive supremum lifetime is certified at the endpoint. -/
@[expose] def certifiedLifetime_attained_of_isClosed_internal : Prop :=
  ∀ {X : Type*} {cap : ℝ≥0} {good : ℝ≥0 → Set X} {x : X},
    IsClosed {t : ℝ≥0 | t = 0 ∨ (t ≤ cap ∧ x ∈ good t)} →
    0 < certifiedLifetime cap good x → x ∈ good (certifiedLifetime cap good x)

/-- Internal (#100; TeX L13452–13461). The supremum of the positive certified
lengths lies in their closure, and positivity excludes the adjoined zero. -/
theorem certifiedLifetime_attained_of_isClosed_internal_thm :
    certifiedLifetime_attained_of_isClosed_internal := by
  intro X cap good x hclosed hpos
  have hnonempty : {t : ℝ≥0 | 0 < t ∧ t ≤ cap ∧ x ∈ good t}.Nonempty :=
    certifiedLifetime_pos_iff.mp hpos
  have hsubset : {t : ℝ≥0 | 0 < t ∧ t ≤ cap ∧ x ∈ good t} ⊆
      {t : ℝ≥0 | t = 0 ∨ (t ≤ cap ∧ x ∈ good t)} := fun _ ht => Or.inr ht.2
  have hmem := closure_minimal hsubset hclosed
    (csSup_mem_closure hnonempty (bddAbove_certifiedLengths cap good x))
  exact (hmem.resolve_left hpos.ne').2

/-- Cap-equality case: a certificate at the positive cap gives lifetime equal to the cap. -/
theorem certifiedLifetime_eq_cap (hcap : 0 < cap) (h : ω ∈ good cap) :
    certifiedLifetime cap good ω = cap :=
  le_antisymm certifiedLifetime_le_cap (le_certifiedLifetime hcap le_rfl h)

/-- A strict sublevel at a horizon `0 < T ≤ cap` lies in the complement of the
certificate at `T`. The horizon may equal the cap. -/
theorem certifiedLifetime_lt_subset_compl (hT0 : 0 < T) (hTcap : T ≤ cap) :
    {ω | certifiedLifetime cap good ω < T} ⊆ (good T)ᶜ := by
  intro ω hlt hT
  exact absurd hlt (not_lt.mpr (le_certifiedLifetime hT0 hTcap hT))

/-- If the certificate at `T` contains a local event intersected with a non-strict
norm bound, the strict sublevel at `T` lies in the union of failure of the event
and a strict exceedance of the bound. -/
theorem certifiedLifetime_lt_subset_union {β : Type*} [LinearOrder β] {E : Set Ω}
    {N : Ω → β} {c : β} (hT0 : 0 < T) (hTcap : T ≤ cap)
    (hcert : E ∩ {ω | N ω ≤ c} ⊆ good T) :
    {ω | certifiedLifetime cap good ω < T} ⊆ Eᶜ ∪ {ω | c < N ω} := by
  intro ω hlt
  rw [mem_union]
  by_cases hE : ω ∈ E
  · right
    change c < N ω
    by_contra hN
    exact certifiedLifetime_lt_subset_compl hT0 hTcap hlt (hcert ⟨hE, not_lt.mp hN⟩)
  · left
    exact hE

/-- Fixed-input tail: the outer measure of the strict sublevel is at most the sum of
the failure of the local event and the strict norm exceedance. -/
theorem measure_certifiedLifetime_lt_le {β : Type*} [LinearOrder β] [MeasurableSpace Ω]
    (P : Measure Ω) {E : Set Ω} {N : Ω → β} {c : β} (hT0 : 0 < T) (hTcap : T ≤ cap)
    (hcert : E ∩ {ω | N ω ≤ c} ⊆ good T) :
    P {ω | certifiedLifetime cap good ω < T} ≤ P Eᶜ + P {ω | c < N ω} :=
  (measure_mono (certifiedLifetime_lt_subset_union hT0 hTcap hcert)).trans
    (measure_union_le _ _)

private theorem le_certifiedLifetime_iff_forall_rat
    (hdown : ∀ S U : ℝ≥0, 0 < S → S ≤ U → U ≤ cap → ω ∈ good U → ω ∈ good S)
    (t : ℝ≥0) :
    t ≤ certifiedLifetime cap good ω ↔
      ∀ q : ℚ, 0 < Real.toNNReal (q : ℝ) → Real.toNNReal (q : ℝ) < t →
        Real.toNNReal (q : ℝ) ≤ cap ∧ ω ∈ good (Real.toNNReal (q : ℝ)) := by
  constructor
  · intro ht q hq0 hqt
    have ht' : Real.toNNReal (q : ℝ) < sSup {S : ℝ≥0 | 0 < S ∧ S ≤ cap ∧ ω ∈ good S} :=
      hqt.trans_le ht
    obtain ⟨U, ⟨_, hUcap, hU⟩, hqU⟩ := exists_lt_of_lt_csSup' ht'
    exact ⟨hqU.le.trans hUcap, hdown _ U hq0 hqU.le hUcap hU⟩
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hr : (certifiedLifetime cap good ω : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
    obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn hr
    have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg _).trans hlq.le
    have hlq' : certifiedLifetime cap good ω < Real.toNNReal (q : ℝ) :=
      NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hlq)
    have hqt' : Real.toNNReal (q : ℝ) < t :=
      NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hq0]; exact hqt)
    have hpos : 0 < Real.toNNReal (q : ℝ) := zero_le.trans_lt hlq'
    obtain ⟨hqcap, hq⟩ := h q hpos hqt'
    exact absurd (le_certifiedLifetime hpos hqcap hq) (not_le.mpr hlq')

/-- Under a right-continuous filtration, the supremum lifetime is a stopping time when
each capped certificate is adapted and each outcome's positive certified lengths are
stable downward. -/
theorem isStoppingTime_certifiedLifetime {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (hadapted : ∀ S : ℝ≥0, 0 < S → S ≤ cap → MeasurableSet[𝓕 S] (good S))
    (hdown : ∀ (ω : Ω) (S U : ℝ≥0), 0 < S → S ≤ U → U ≤ cap → ω ∈ good U → ω ∈ good S) :
    IsStoppingTime 𝓕 (fun ω => (certifiedLifetime cap good ω : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let u (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)
  let D (q : ℚ) : Set Ω := {ω | 0 < u q → u q < t → u q ≤ cap ∧ ω ∈ good (u q)}
  have hD (q : ℚ) : MeasurableSet[𝓕 t] (D q) := by
    by_cases hq : 0 < u q ∧ u q < t
    · by_cases hcap : u q ≤ cap
      · have heq : D q = good (u q) := Set.ext fun ω =>
          ⟨fun h => (h hq.1 hq.2).2,
           fun h => (fun _ _ => ⟨hcap, h⟩ :
             0 < u q → u q < t → u q ≤ cap ∧ ω ∈ good (u q))⟩
        rw [heq]
        exact 𝓕.mono hq.2.le _ (hadapted (u q) hq.1 hcap)
      · have heq : D q = ∅ := Set.ext fun ω =>
          ⟨fun h => hcap (h hq.1 hq.2).1, fun h => False.elim h⟩
        rw [heq]
        let : MeasurableSpace Ω := 𝓕 t
        exact MeasurableSet.empty
    · have heq : D q = univ := Set.ext fun ω =>
        ⟨fun _ => trivial,
         fun _ => (fun h0 ht => (hq ⟨h0, ht⟩).elim :
           0 < u q → u q < t → u q ≤ cap ∧ ω ∈ good (u q))⟩
      rw [heq]
      let : MeasurableSpace Ω := 𝓕 t
      exact MeasurableSet.univ
  have heq : {ω | (certifiedLifetime cap good ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0)} =
      (⋂ q, D q)ᶜ := by
    ext ω
    change (certifiedLifetime cap good ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0) ↔
      ¬ ω ∈ ⋂ q, D q
    rw [mem_iInter, WithTop.coe_lt_coe, ← not_le]
    exact not_congr (le_certifiedLifetime_iff_forall_rat (hdown ω) t)
  change MeasurableSet[𝓕 t]
    {ω | (certifiedLifetime cap good ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0)}
  rw [heq]
  let : MeasurableSpace Ω := 𝓕 t
  exact (MeasurableSet.iInter hD).compl

/-- The capped certificate lifetime is jointly measurable in any input and sample
encoded by `Ω`, when the cap and every positive rational section are measurable. -/
theorem measurable_certifiedLifetime {mΩ : MeasurableSpace Ω} {cap : Ω → ℝ≥0}
    (hcap : Measurable cap)
    (hgood : ∀ q : ℚ, 0 < q → MeasurableSet (good (Real.toNNReal (q : ℝ))))
    (hdown : ∀ (ω : Ω) (S U : ℝ≥0), 0 < S → S ≤ U → U ≤ cap ω →
      ω ∈ good U → ω ∈ good S) :
    Measurable (fun ω => certifiedLifetime (cap ω) good ω) := by
  apply measurable_of_Iio
  intro t
  let u (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)
  let D (q : ℚ) : Set Ω := {ω | 0 < u q → u q < t → u q ≤ cap ω ∧ ω ∈ good (u q)}
  have hD (q : ℚ) : MeasurableSet (D q) := by
    by_cases hq : 0 < u q ∧ u q < t
    · have hqpos : 0 < q := by
        exact_mod_cast (Real.toNNReal_pos.mp hq.1)
      have hset : D q = {ω | u q ≤ cap ω} ∩ good (u q) := by
        ext ω
        simp [D, hq.1, hq.2]
      rw [hset]
      exact (measurableSet_le measurable_const hcap).inter (hgood q hqpos)
    · have hset : D q = univ := by
        ext ω
        exact ⟨fun _ => trivial, fun _ h0 ht => (hq ⟨h0, ht⟩).elim⟩
      rw [hset]
      exact MeasurableSet.univ
  have hset : (fun ω => certifiedLifetime (cap ω) good ω) ⁻¹' Iio t = (⋂ q, D q)ᶜ := by
    ext ω
    change certifiedLifetime (cap ω) good ω < t ↔ ¬ ω ∈ ⋂ q, D q
    rw [mem_iInter, ← not_le]
    exact not_congr (le_certifiedLifetime_iff_forall_rat (hdown ω) t)
  rw [hset]
  exact (MeasurableSet.iInter hD).compl

end YangMillsGlobal
