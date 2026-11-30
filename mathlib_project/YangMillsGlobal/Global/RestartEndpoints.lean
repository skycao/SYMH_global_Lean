/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryIteration
public import YangMillsGlobal.Global.LifetimeBounds
public import YangMillsGlobal.Noise.StoppedWiener

/-!
# Finite restarts of the ordinary iteration (internal helpers)

For `defn:time_steps` (`Yang-Mills_Global.tex` L13657–13662): endpoints
t_{m+1} = t_m + τ_{m+1}, where each τ_{m+1} is a stopping time for the
elapsed-time filtration at t_m. They are stopping times, they are the
finite sums of the durations, and restarting the restarted noise is
restarting at the absolute time.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace YangMillsGlobal

section Shift

variable {Ω Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {W : Ω → ℝ → TestDual Y} {τ : Ω → WithTop ℝ≥0} {ω : Ω}

/-- The restarted noise vanishes on the infinite-time event. -/
theorem shiftNoise_apply_of_eq_top (h : τ ω = ⊤) (t : ℝ) :
    shiftNoise W τ ω t = 0 := by
  unfold shiftNoise
  rw [h]

/-- At a finite restart time the restarted noise is the increment. -/
theorem shiftNoise_apply_of_eq_coe {r : ℝ≥0} (h : τ ω = r) (t : ℝ) :
    shiftNoise W τ ω t = W ω ((r : ℝ) + t) - W ω r := by
  simp [shiftNoise, h]

/-- Restarting the restarted noise after the elapsed time `τ` is restarting the
original noise at the absolute time `σ + τ` (L13657–13662). Both sides vanish
when either time is infinite, and the identity holds for every real `t`. -/
theorem shiftNoise_shiftNoise (W : Ω → ℝ → TestDual Y) (σ τ : Ω → WithTop ℝ≥0) :
    shiftNoise (shiftNoise W σ) τ = shiftNoise W (fun ω => σ ω + τ ω) := by
  funext ω t
  by_cases hσ : σ ω = ⊤
  · have hs : σ ω + τ ω = ⊤ := by rw [hσ, WithTop.top_add]
    rw [shiftNoise_apply_of_eq_top (W := W) (τ := fun ω => σ ω + τ ω) hs]
    by_cases hτ : τ ω = ⊤
    · exact shiftNoise_apply_of_eq_top hτ t
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hτ
      rw [shiftNoise_apply_of_eq_coe hv.symm, shiftNoise_apply_of_eq_top hσ,
        shiftNoise_apply_of_eq_top hσ, sub_zero]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hσ
    by_cases hτ : τ ω = ⊤
    · have hs : σ ω + τ ω = ⊤ := by rw [hτ, WithTop.add_top]
      rw [shiftNoise_apply_of_eq_top hτ,
        shiftNoise_apply_of_eq_top (W := W) (τ := fun ω => σ ω + τ ω) hs]
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hτ
      have hs : σ ω + τ ω = ((u + v : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← hu, ← hv, WithTop.coe_add]
      rw [shiftNoise_apply_of_eq_coe hv.symm, shiftNoise_apply_of_eq_coe hu.symm,
        shiftNoise_apply_of_eq_coe hu.symm,
        shiftNoise_apply_of_eq_coe (W := W) (τ := fun ω => σ ω + τ ω) hs,
        NNReal.coe_add]
      simp only [add_assoc, sub_sub_sub_cancel_right]

end Shift

section Iteration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {T d : ℕ → Ω → WithTop ℝ≥0}

/-- Finite restart: if `T 0 = 0`, `T (m+1) = T m + d m`, and each duration is a
stopping time for the elapsed-time filtration at `T m`, then every endpoint is an
`𝓕`-stopping time (`defn:time_steps`, L13657–13661). -/
theorem isStoppingTime_restartEndpoints [𝓕.IsRightContinuous]
    (hzero : ∀ ω, T 0 ω = 0) (hstep : ∀ m ω, T (m + 1) ω = T m ω + d m ω)
    (hd : ∀ m (hm : IsStoppingTime 𝓕 (T m)),
      IsStoppingTime (stoppedTimeShiftFiltration hm) (d m)) :
    ∀ m, IsStoppingTime 𝓕 (T m) := by
  intro m
  induction m with
  | zero =>
    intro t
    have h : {ω | T 0 ω ≤ (t : WithTop ℝ≥0)} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, hzero]
      exact zero_le
    rw [h]
    let : MeasurableSpace Ω := 𝓕 t
    exact MeasurableSet.univ
  | succ m ih =>
    have heq : T (m + 1) = fun ω => T m ω + d m ω := funext (hstep m)
    rw [heq]
    exact isStoppingTime_add_stoppedTimeShift ih (hd m ih)

omit mΩ in
/-- Elapsed-time identity: each endpoint is the finite sum of the durations. -/
theorem restartEndpoint_eq_sum (hzero : ∀ ω, T 0 ω = 0)
    (hstep : ∀ m ω, T (m + 1) ω = T m ω + d m ω) (m : ℕ) (ω : Ω) :
    T m ω = ∑ j ∈ Finset.range m, d j ω := by
  induction m with
  | zero => simp [hzero]
  | succ m ih => rw [hstep, ih, Finset.sum_range_succ]

omit mΩ in
/-- The noise restarted at `T (m+1)` is the noise restarted at `T m`, restarted
again after the elapsed duration `d m` (the shifts 𝒯_{t_m} at L13660). -/
theorem shiftNoise_restartEndpoint_succ {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (W : Ω → ℝ → TestDual Y)
    (hstep : ∀ m ω, T (m + 1) ω = T m ω + d m ω) (m : ℕ) :
    shiftNoise W (T (m + 1)) = shiftNoise (shiftNoise W (T m)) (d m) := by
  rw [shiftNoise_shiftNoise]
  congr 1
  funext ω
  exact hstep m ω

/-- The restarted noise is adapted to the elapsed-time filtration. -/
theorem IsCylindricalWiener.measurable_shiftNoise_stoppedTimeShift {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {P : Measure Ω} {W : Ω → ℝ → TestDual Y} {σ : Ω → WithTop ℝ≥0}
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ) (r : ℝ≥0)
    (φ : testFunctions) :
    Measurable[stoppedTimeShiftFiltration hσ r, borel Y]
      (fun ω => shiftNoise W σ ω r φ) :=
  hW.measurable_shiftNoise_at_delay hσ r φ

/-- Adding a finite elapsed time `u - t` to the delay and to the bound gives the
same event, including on paths where the start is `⊤`. -/
private theorem add_delay_le_iff (x : WithTop ℝ≥0) {r t u : ℝ≥0} (hu : t < u) :
    x + ((r + (u - t) : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) ↔
      x + (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
  by_cases hx : x = ⊤
  · rw [hx, WithTop.top_add, WithTop.top_add]
    have hu' : ¬ (⊤ : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
      not_le_of_gt (WithTop.coe_lt_top u)
    have ht' : ¬ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
      not_le_of_gt (WithTop.coe_lt_top t)
    exact iff_of_false hu' ht'
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
  calc s + (r + (u - t)) ≤ u ↔ s + r + (u - t) ≤ t + (u - t) := by
        rw [add_tsub_cancel_of_le hu.le, add_assoc]
    _ ↔ s + r ≤ t := add_le_add_iff_right _

/-- The elapsed-time filtration at a stopping time inherits right continuity
from the original filtration. -/
theorem isRightContinuous_stoppedTimeShiftFiltration [𝓕.IsRightContinuous]
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    (stoppedTimeShiftFiltration hσ).IsRightContinuous := by
  refine ⟨fun r => ?_⟩
  intro A hA
  rw [Filtration.rightCont_eq] at hA
  have hq (q : ℝ≥0) (hrq : r < q) :
      MeasurableSet[(isStoppingTime_nnreal_constDelay hσ q).measurableSpace] A := by
    have hle : (⨅ j > r, stoppedTimeShiftFiltration hσ j) ≤
        stoppedTimeShiftFiltration hσ q := iInf₂_le q hrq
    exact hle A hA
  refine And.intro (hq (r + 1) (lt_add_one r)).1 fun t => ?_
  change MeasurableSet[𝓕 t] (A ∩ {ω | σ ω + (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun u => ?_
  refine MeasurableSpace.measurableSet_iInf.mpr fun hu => ?_
  have hset : {ω | σ ω + ((r + (u - t) : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
      {ω | σ ω + (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    exact add_delay_le_iff (σ ω) hu
  have h : MeasurableSet[𝓕 u]
      (A ∩ {ω | σ ω + ((r + (u - t) : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)}) :=
    (hq (r + (u - t)) (lt_add_of_pos_right r (tsub_pos_of_lt hu))).2 u
  rwa [hset] at h

/-- A certified local duration is a stopping time on the elapsed clock. -/
theorem isStoppingTime_certifiedLifetime_elapsed [𝓕.IsRightContinuous]
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    {cap : ℝ≥0} {good : ℝ≥0 → Set Ω}
    (hadapted : ∀ S : ℝ≥0, 0 < S → S ≤ cap →
      MeasurableSet[stoppedTimeShiftFiltration hσ S] (good S))
    (hdown : ∀ (ω : Ω) (S U : ℝ≥0), 0 < S → S ≤ U → U ≤ cap →
      ω ∈ good U → ω ∈ good S) :
    IsStoppingTime (stoppedTimeShiftFiltration hσ)
      (fun ω => (certifiedLifetime cap good ω : WithTop ℝ≥0)) := by
  let := isRightContinuous_stoppedTimeShiftFiltration hσ
  exact isStoppingTime_certifiedLifetime hadapted hdown

end Iteration

end YangMillsGlobal

end
