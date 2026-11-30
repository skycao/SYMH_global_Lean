/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import YangMillsGlobal.YMFlow.ContinuationBounds
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.LocalSmooth
import YangMillsGlobal.YMFlow.SmoothUniqueness

/-! # Global smooth Yang–Mills flow by continuation on overlapping time intervals -/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem restrictFlow {S : YMHSetting n 𝔤 V} {I J : Set ℝ}
    {U : ℝ → Torus2 → OneFormVal 𝔤} (hU : IsYMFlowOn S J U) (sub : I ⊆ J) :
    IsYMFlowOn S I U :=
  ⟨hU.1.mono (Set.prod_mono sub (fun _ hx => hx)), fun s hs => hU.2 s (interior_mono sub hs)⟩

/-- Uniqueness on the half-line follows by comparing the flows on each interval `[0, t]`. -/
theorem isSmoothYMFlowFrom_unique_on_Ici (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤} :
    ∀ B B', IsSmoothYMFlowFrom S A B → IsSmoothYMFlowFrom S A B' →
      ∀ t ∈ Set.Ici (0 : ℝ), B t = B' t := by
  intro B B' hB hB' t ht
  have sub : Set.Icc 0 t ⊆ Set.Ici 0 := fun _ hs => hs.1
  exact isYMFlowOn_Icc_unique S (restrictFlow hB.1 sub) (restrictFlow hB'.1 sub)
    (hB.2.trans hB'.2.symm) t ⟨ht, le_rfl⟩

/-- The equation and smoothness can both be checked on relative time neighborhoods. -/
theorem IsYMFlowOn.of_locally_eqOn {S : YMHSetting n 𝔤 V} {I : Set ℝ}
    {B : ℝ → Torus2 → OneFormVal 𝔤}
    (h : ∀ t ∈ I, ∃ O : Set ℝ, IsOpen O ∧ t ∈ O ∧
      ∃ U, IsYMFlowOn S (I ∩ O) U ∧ Set.EqOn B U (I ∩ O)) : IsYMFlowOn S I B := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro q hq
    obtain ⟨O, ho, hqO, U, hU, heq⟩ := h q.1 hq.1
    refine ⟨Prod.fst ⁻¹' O, ho.preimage continuous_fst, hqO, ?_⟩
    apply ContDiffOn.congr (f := fun p : ℝ × (Fin 2 → ℝ) => U p.1 (torusProj p.2))
    · exact hU.1.mono (fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
    · exact fun _ hp => congrFun (heq ⟨hp.1.1, hp.2⟩) _
  · intro t ht x
    obtain ⟨O, ho, hO, U, hU, heq⟩ := h t (interior_subset ht)
    have hloc : t ∈ interior (I ∩ O) := by
      rw [interior_inter, ho.interior_eq]
      exact ⟨ht, hO⟩
    rw [heq (interior_subset hloc)]
    apply (hU.2 t hloc x).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hloc] with s hs
    exact congrFun (heq hs) x

/-- Restart before the previous endpoint. The open overlap supplies smoothness across the join. -/
private theorem extendFlowOnOverlap (S : YMHSetting n 𝔤 V) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) {U V' : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsYMFlowOn S (Set.Icc 0 b) U) (hV : IsYMFlowOn S (Set.Icc a c) V')
    (hstart : U a = V' a) :
    ∃ B, IsYMFlowOn S (Set.Icc 0 c) B ∧ B 0 = U 0 := by
  have agree := isYMFlowOn_Icc_unique S (restrictFlow hU (Set.Icc_subset_Icc_left ha))
    (restrictFlow hV (Set.Icc_subset_Icc_right hbc)) hstart
  let B (t : ℝ) := if t ≤ a then U t else V' t
  refine ⟨B, IsYMFlowOn.of_locally_eqOn ?_, ite_eq_left ha⟩
  intro t ht
  by_cases htb : t < b
  · refine ⟨Set.Iio b, isOpen_Iio, htb, U, restrictFlow hU ?_, ?_⟩
    · exact fun _ hs => ⟨hs.1.1, le_of_lt hs.2⟩
    · intro s hs
      by_cases hsa : s ≤ a
      · exact ite_eq_left hsa
      · exact (ite_eq_right hsa).trans (agree s ⟨le_of_not_ge hsa, le_of_lt hs.2⟩).symm
  · refine ⟨Set.Ioi a, isOpen_Ioi, hab.trans_le (le_of_not_gt htb), V', restrictFlow hV ?_, ?_⟩
    · exact fun _ hs => ⟨le_of_lt hs.2, hs.1.2⟩
    · exact fun _ hs => ite_eq_right (not_le_of_gt hs.2)

/-- Translate a closed-slab Yang–Mills flow to a new initial time. -/
theorem IsYMFlowOn.timeShift_Icc {S : YMHSetting n 𝔤 V} {d : ℝ}
    {U : ℝ → Torus2 → OneFormVal 𝔤}
    (hU : IsYMFlowOn S (Set.Icc 0 d) U) (a : ℝ) :
    IsYMFlowOn S (Set.Icc a (a + d)) (fun t => U (t - a)) := by
  constructor
  · apply ContDiffOn.comp (f := fun p : ℝ × (Fin 2 → ℝ) => (p.1 - a, p.2)) hU.1 (by fun_prop)
    intro p hp
    exact ⟨⟨sub_nonneg.mpr hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  · intro t ht x
    rw [interior_Icc] at ht
    have ht' : t - a ∈ interior (Set.Icc 0 d) := by
      rw [interior_Icc]
      exact ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
    simpa [Function.comp_def] using ((hU.2 _ ht' x).scomp t ((hasDerivAt_id t).sub_const a))

/-- A common positive local lifespan lets us reach a finite horizon by restarting at most
half a lifespan beyond each previous restart. The predicate describes admissible restart data. -/
private theorem reachFiniteHorizon (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) (P : (Torus2 → OneFormVal 𝔤) → Prop)
    (hA : P A) (hlocal : ∀ C, P C → ∃ U, IsYMFlowOn S (Set.Icc 0 δ) U ∧ U 0 = C)
    (hslice : ∀ b ∈ Set.Icc (0 : ℝ) H, ∀ U, IsYMFlowOn S (Set.Icc 0 b) U →
      U 0 = A → P (U b)) : ∃ U, IsYMFlowOn S (Set.Icc 0 H) U ∧ U 0 = A := by
  let r (k : ℕ) := min H ((k : ℝ) * (δ / 2))
  have hr (k : ℕ) : r k ∈ Set.Icc (0 : ℝ) H :=
    ⟨le_min hH.le (mul_nonneg (Nat.cast_nonneg _) (by positivity)), min_le_left _ _⟩
  have flows (k : ℕ) : ∃ U, IsYMFlowOn S (Set.Icc 0 (r k + δ)) U ∧ U 0 = A := by
    induction k with
    | zero =>
      simpa [r, min_eq_right hH.le] using hlocal A hA
    | succ k ih =>
      obtain ⟨U, hU, hzero⟩ := ih
      have hstep : r (k + 1) ≤ r k + δ / 2 := by
        dsimp [r]
        rw [← min_add_add_right]
        push_cast
        apply le_min
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by ring_nf; exact le_rfl)
      have hstart : r (k + 1) < r k + δ := by linarith
      have hmono : r k ≤ r (k + 1) := by
        apply min_le_min_left
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      obtain ⟨W, hW, hWzero⟩ := hlocal _ (hslice _ (hr _) U
        (restrictFlow hU (Set.Icc_subset_Icc_right hstart.le)) hzero)
      have hmatch : U (r (k + 1)) = W (r (k + 1) - r (k + 1)) := by simp [hWzero]
      obtain ⟨B, hB, hBzero⟩ := extendFlowOnOverlap S (hr _).1 hstart
        (by linarith : r k + δ ≤ r (k + 1) + δ) hU (hW.timeShift_Icc _) hmatch
      exact ⟨B, hB, hBzero.trans hzero⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (H / (δ / 2))
  have hreach : H ≤ (k : ℝ) * (δ / 2) := ((div_lt_iff₀ (by positivity)).mp hk).le
  obtain ⟨U, hU, hzero⟩ := flows k
  have hfin : H ≤ r k + δ := by simp [r, min_eq_left hreach, hδ.le]
  exact ⟨U, restrictFlow hU (Set.Icc_subset_Icc_right hfin), hzero⟩

/-- Flows with the same datum on arbitrarily long compact intervals define one smooth flow.
Interval uniqueness gives compatibility without requiring any coherence of the chosen flows. -/
private theorem smoothYMFlowFrom_of_finite_intervals (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤)
    (h : ∀ T : Set.Ioi (0 : ℝ), ∃ U, IsYMFlowOn S (Set.Icc 0 T.val) U ∧ U 0 = A) :
    ∃ B, IsSmoothYMFlowFrom S A B := by
  choose U hU hzero using h
  let horizon (t : ℝ) : Set.Ioi (0 : ℝ) :=
    ⟨max t 0 + 1, (le_max_right t 0).trans_lt (lt_add_one _)⟩
  have later (t : ℝ) : t < (horizon t).val := lt_of_le_of_lt (le_max_left t 0) (lt_add_one _)
  let B (t : ℝ) := U (horizon t) t
  have agree (T : Set.Ioi (0 : ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T.val) :
      B s = U T s := by
    have h₁ : IsYMFlowOn S (Set.Icc 0 s) (U (horizon s)) :=
      restrictFlow (hU (horizon s)) (Set.Icc_subset_Icc_right (later s).le)
    have h₂ : IsYMFlowOn S (Set.Icc 0 s) (U T) :=
      restrictFlow (hU T) (Set.Icc_subset_Icc_right hs.2)
    exact isYMFlowOn_Icc_unique S h₁ h₂ ((hzero _).trans (hzero _).symm) s ⟨hs.1, le_rfl⟩
  refine ⟨B, IsYMFlowOn.of_locally_eqOn ?_, hzero (horizon 0)⟩
  intro t _
  let T := horizon t
  refine ⟨Set.Iio T.val, isOpen_Iio, later t, U T, restrictFlow (hU T) ?_, ?_⟩
  · exact fun _ hs => ⟨hs.1, le_of_lt hs.2⟩
  · exact fun _ hs => agree T ⟨hs.1, le_of_lt hs.2⟩

/-- Smooth initial data generate a Yang–Mills flow on the entire nonnegative half-line. -/
theorem yangMillsGlobalSmooth (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj)) : ∃ B, IsSmoothYMFlowFrom S A B := by
  apply smoothYMFlowFrom_of_finite_intervals
  intro H
  obtain ⟨M, _, hbnd⟩ := smoothFlowC1Bound S H A H.2 hA
  obtain ⟨K, hK, hA₀, hA₁⟩ := exists_smooth_initial_c1_bound hA
  let R := max K M
  obtain ⟨δ, hδ, _, hδflow⟩ := yangMillsLocalSmooth S R (hK.trans (le_max_left _ _))
  let P (C : Torus2 → OneFormVal 𝔤) := ContDiff ℝ (⊤ : ℕ∞) (C ∘ torusProj) ∧ ConnC1Bound R C
  have hPA : P A := ⟨hA, fun x => (hA₀ x).trans (le_max_left _ _),
    fun x j => (hA₁ x j).trans (le_max_left _ _)⟩
  apply reachFiniteHorizon S A H.2 hδ P hPA
  · rintro C ⟨hC, hbound⟩
    exact hδflow C hC hbound
  · intro b hb U hU hzero
    rcases eq_or_lt_of_le hb.1 with rfl | hpos
    · simpa only [hzero] using hPA
    · have ht : b ∈ Set.Icc (0:ℝ) b := ⟨hpos.le, le_rfl⟩
      have hs := contDiff_torus_slice hU.1 ht
      obtain ⟨hf, hd⟩ := hbnd b U hpos hb.2 hU hzero b ht
      exact ⟨hs, fun x => (hf x).trans (le_max_right _ _),
        fun x j => (hd x j).trans (le_max_right _ _)⟩

end YangMillsGlobal

end
