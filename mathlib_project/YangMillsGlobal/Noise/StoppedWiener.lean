/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Noise.ShiftNoise
public import YangMillsGlobal.Frozen.Section11.TestedWienerPathEval

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Tested cylindrical Wiener laws at shifted times

Finite collections of real test pairings retain their joint laws under
deterministic shifts. Countable stopping times and dyadic approximation
extend the laws and independence from the past to an almost surely finite
stopping time.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace YangMillsGlobal

variable {Ω Y : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}

omit mΩ in
theorem stoppingTime_le_add_delay (τ : Ω → WithTop ℝ≥0) (r : Ω → ℝ≥0) :
    τ ≤ fun ω => τ ω + (r ω : WithTop ℝ≥0) := by
  intro ω
  let x : ℝ≥0∞ := τ ω
  exact (le_self_add : x ≤ x + (r ω : ℝ≥0∞))

/-- A nonnegative delay known in the stopped history gives another stopping time. -/
theorem stoppingTime_add_stoppedDelay {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {r : Ω → ℝ≥0} (hr : Measurable[hτ.measurableSpace] r) :
    IsStoppingTime 𝓕 (fun ω => τ ω + (r ω : WithTop ℝ≥0)) := by
  let : MeasurableSpace Ω := hτ.measurableSpace
  let U : Ω → ℝ≥0∞ := τ
  have hU : Measurable U := hτ.measurable
  have hsum : Measurable (fun ω => U ω + (r ω : ℝ≥0∞)) :=
    hU.add (measurable_coe_nnreal_ennreal.comp hr)
  intro t
  let A : Set Ω := {ω | τ ω + (r ω : WithTop ℝ≥0) ≤ t}
  have hmA : MeasurableSet A := hsum measurableSet_Iic
  have heq : A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} = A :=
    inter_eq_left.mpr fun ω hω => (stoppingTime_le_add_delay τ r ω).trans hω
  change MeasurableSet[𝓕 t] A
  rw [← heq]
  exact hmA.2 t

/-- Adding a deterministic nonnegative delay preserves the stopping-time property. -/
theorem stoppingTime_add_delay {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (r : ℝ≥0) :
    IsStoppingTime 𝓕 (fun ω => τ ω + (r : WithTop ℝ≥0)) := by
  have hr : Measurable[hτ.measurableSpace] (fun _ : Ω => r) := by
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact measurable_const
  exact stoppingTime_add_stoppedDelay hτ hr

/-- A tested noise process is progressively measurable. -/
theorem IsCylindricalWiener.tested_progressive (hW : IsCylindricalWiener 𝓕 P W)
    (φ : testFunctions) :
    IsStronglyProgressive 𝓕 (fun (t : ℝ≥0) ω => W ω t φ) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hadapted : Adapted 𝓕 (fun (t : ℝ≥0) ω => W ω t φ) := fun t => hW.adapted t φ
  exact hadapted.stronglyAdapted.isStronglyProgressive_of_continuous
    (fun ω => hW.continuous ω φ)

/-- The tested shifted value at a delay known in the stopped history is measurable in the
history at the delayed time. -/
theorem IsCylindricalWiener.measurable_shiftNoise_at_stoppedDelay
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {r : Ω → ℝ≥0} (hr : Measurable[hτ.measurableSpace] r) (φ : testFunctions) :
    Measurable[(stoppingTime_add_stoppedDelay hτ hr).measurableSpace, borel Y]
      (fun ω => shiftNoise W τ ω (r ω) φ) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let U : ℝ≥0 → Ω → Y := fun t ω => W ω t φ
  let π : Ω → WithTop ℝ≥0 := fun ω => τ ω + (r ω : WithTop ℝ≥0)
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay hτ hr
  have hprog : IsStronglyProgressive 𝓕 U := hW.tested_progressive φ
  have hle := hτ.measurableSpace_mono hπ (stoppingTime_le_add_delay τ r)
  have ht : MeasurableSet[hπ.measurableSpace] {ω | τ ω = ⊤} :=
    hle _ ((measurableSet_singleton _).preimage hτ.measurable)
  have hp : Measurable[hπ.measurableSpace] (stoppedValue U π) := measurable_stoppedValue hprog hπ
  have hs : Measurable[hπ.measurableSpace] (stoppedValue U τ) :=
    (measurable_stoppedValue hprog hτ).mono hle le_rfl
  have heq : (fun ω => shiftNoise W τ ω (r ω) φ) =
      fun ω => if τ ω = ⊤ then 0 else stoppedValue U π ω - stoppedValue U τ ω := by
    funext ω
    by_cases h : τ ω = ⊤
    · rw [ite_eq_left h]
      unfold shiftNoise
      rw [h]
      rfl
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp h
      have hπu : π ω = (↑(u + r ω) : WithTop ℝ≥0) := by
        change τ ω + (r ω : WithTop ℝ≥0) = (↑(u + r ω) : WithTop ℝ≥0)
        rw [← hu]
        exact (WithTop.coe_add u (r ω)).symm
      rw [ite_eq_right h]
      unfold shiftNoise stoppedValue
      rw [← hu, hπu]
      change W ω ((u : ℝ) + r ω) φ - W ω u φ = W ω (↑(u + r ω) : ℝ) φ - W ω u φ
      rw [NNReal.coe_add]
  rw [heq]
  exact Measurable.ite ht measurable_const (hp.sub hs)

/-- A deterministic delay is a special case of a delay known in the stopped history. -/
theorem IsCylindricalWiener.measurable_shiftNoise_at_delay (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (r : ℝ≥0) (φ : testFunctions) :
    Measurable[(stoppingTime_add_delay hτ r).measurableSpace, borel Y]
      (fun ω => shiftNoise W τ ω r φ) := by
  have hr : Measurable[hτ.measurableSpace] (fun _ : Ω => r) := by
    let : MeasurableSpace Ω := hτ.measurableSpace
    exact measurable_const
  exact hW.measurable_shiftNoise_at_stoppedDelay hτ hr φ

/-- The tested shifted value is measurable on the initial probability space. -/
theorem IsCylindricalWiener.measurable_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (r : ℝ≥0) (φ : testFunctions) :
    Measurable[mΩ, borel Y] (fun ω => shiftNoise W τ ω r φ) :=
  (hW.measurable_shiftNoise_at_delay hτ r φ).mono
    (stoppingTime_add_delay hτ r).measurableSpace_le le_rfl

omit mΩ [FiniteDimensional ℝ Y] in
/-- The shifted noise starts at zero, including on the infinite-time event. -/
theorem shiftNoise_zero {τ : Ω → WithTop ℝ≥0} (ω : Ω) : shiftNoise W τ ω 0 = 0 := by
  rcases h : τ ω with _ | t
  · unfold shiftNoise
    rw [h]
  · simp [shiftNoise, h]

/-- Each path of the shifted process is continuous when evaluated against a test function. -/
theorem IsCylindricalWiener.continuous_shiftNoise (hW : IsCylindricalWiener 𝓕 P W)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (φ : testFunctions) :
    Continuous fun t : ℝ≥0 => shiftNoise W τ ω t φ := by
  rcases h : τ ω with _ | r
  · have heq : (fun t : ℝ≥0 => shiftNoise W τ ω t φ) = fun _ => 0 := by
      funext t
      unfold shiftNoise
      rw [h]
      rfl
    rw [heq]
    exact continuous_const
  · have hc : Continuous fun t : ℝ≥0 => W ω (↑(r + t) : ℝ) φ - W ω r φ :=
      ((hW.continuous ω φ).comp (continuous_const.add continuous_id :
        Continuous (fun t : ℝ≥0 => r + t))).sub continuous_const
    simpa [shiftNoise, h, NNReal.coe_add] using hc

/-- The vector of real pairings of one increment with finitely many cylindrical tests. -/
@[expose] noncomputable def testedWienerIncrement {n : ℕ}
    (W : Ω → ℝ → TestDual Y) (s t : ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  fun ω => WithLp.toLp 2 (fun i => inner ℝ (W ω t (φ i) - W ω s (φ i)) (v i))

/-- A finite vector of tested increments is measurable in the history at the upper time. -/
theorem IsCylindricalWiener.measurable_testedWienerIncrement (hW : IsCylindricalWiener 𝓕 P W)
    {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Measurable[𝓕 t] (testedWienerIncrement W s t φ v) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hd (i : Fin n) : Measurable[𝓕 t, borel Y]
      (fun ω => W ω t (φ i) - W ω s (φ i)) := by
    have ht := hW.adapted t (φ i)
    have hs := (hW.adapted s (φ i)).mono (𝓕.mono hst) le_rfl
    let : MeasurableSpace Ω := 𝓕 t
    exact ht.sub hs
  let : MeasurableSpace Ω := 𝓕 t
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply Measurable.of_eval
  intro i
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => v i)).measurable.comp
    (hd i)

/-- The entire tested vector, with one common increment interval, is independent of the past. -/
theorem IsCylindricalWiener.indep_testedWienerIncrement (hW : IsCylindricalWiener 𝓕 P W)
    {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Indep ((inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
      (testedWienerIncrement W s t φ v)) (𝓕 s) P := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply indep_of_indep_of_le_left (hW.indep s t hst)
  apply measurable_iff_comap_le.mp
  let m (ψ : testFunctions) : MeasurableSpace Ω :=
    (borel Y).comap (fun ω => W ω t ψ - W ω s ψ)
  let : MeasurableSpace Ω := ⨆ ψ, m ψ
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply Measurable.of_eval
  intro i
  have hd : Measurable[⨆ ψ, m ψ, borel Y]
      (fun ω => W ω t (φ i) - W ω s (φ i)) :=
    measurable_iff_comap_le.mpr (le_iSup m (φ i))
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => v i)).measurable.comp hd

omit mΩ [FiniteDimensional ℝ Y] in
/-- An inner product of the tested vector is the corresponding weighted sum of its tests. -/
theorem testedWienerIncrement_inner {n : ℕ} (s t : ℝ≥0) (φ : Fin n → testFunctions)
    (v : Fin n → Y) (a : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    inner ℝ (testedWienerIncrement W s t φ v ω) a =
      ∑ i, inner ℝ (W ω t (φ i) - W ω s (φ i)) (a i • v i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right, RCLike.inner_apply]
  simp [testedWienerIncrement]

/-- Equality of durations gives equality of the joint finite vector laws. -/
theorem IsCylindricalWiener.map_testedWienerIncrement_eq (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {n : ℕ} {s t u z : ℝ≥0} (hst : s ≤ t) (huz : u ≤ z)
    (hd : (t : ℝ) - s = (z : ℝ) - u) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    P.map (testedWienerIncrement W s t φ v) = P.map (testedWienerIncrement W u z φ v) := by
  apply Measure.ext_of_charFun
  funext a
  have hs := (hW.measurable_testedWienerIncrement hst φ v).mono (𝓕.le t) le_rfl
  have hu := (hW.measurable_testedWienerIncrement huz φ v).mono (𝓕.le z) le_rfl
  rw [charFun_map_eq_charFun_map_inner_one hs.aemeasurable,
    charFun_map_eq_charFun_map_inner_one hu.aemeasurable]
  simp_rw [testedWienerIncrement_inner]
  rw [hW.gaussian s t hst, hW.gaussian u z huz, hd]

/-- A collection of measurable spaces is independent when each is independent of a history
containing the earlier spaces. -/
theorem iIndep_of_indep_prior {ι : Type*} [LinearOrder ι] [IsProbabilityMeasure P]
    {m h : ι → MeasurableSpace Ω}
    (hle : ∀ {i j}, j < i → m j ≤ h i) (hind : ∀ i, Indep (m i) (h i) P) :
    iIndep m P := by
  rw [iIndep_iff]
  intro S f hf
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hlt ih =>
    have hi : i ∉ S := fun hi => lt_irrefl i (hlt i hi)
    have hfS : ∀ j ∈ S, MeasurableSet[m j] (f j) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hpast : MeasurableSet[h i] (⋂ j ∈ S, f j) :=
      MeasurableSet.biInter S.finite_toSet.countable fun j hj => hle (hlt j hj) _ (hfS j hj)
    have h := (Indep_iff _ _ P).mp (hind i) (f i) (⋂ j ∈ S, f j)
      (hf i (Finset.mem_insert_self i S)) hpast
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, h, ih hfS]

variable {k n : ℕ}

/-- Consecutive increments at an ordered collection of deterministic times, under a common family
of tests. -/
@[expose] noncomputable def testedWienerSteps (W : Ω → ℝ → TestDual Y)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Fin k → Ω → EuclideanSpace ℝ (Fin n) :=
  fun i => testedWienerIncrement W (u i.castSucc) (u i.succ) φ v

private theorem testedWienerSteps_with_initial_history (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    iIndep (Fin.cases (𝓕 (u 0)) fun i =>
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (testedWienerSteps W u φ v i)) P := by
  let h : Fin (k + 1) → MeasurableSpace Ω := Fin.cases ⊥ fun i => 𝓕 (u i.castSucc)
  apply iIndep_of_indep_prior (h := h)
  · intro i j hj
    refine Fin.cases ?_ (fun i => ?_) i hj
    · exact fun hj => (Fin.not_lt_zero j hj).elim
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => 𝓕.mono (hu (Fin.zero_le i.castSucc))
      · intro hj
        have hij : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr
          (Fin.succ_lt_succ_iff.mp hj)
        exact (measurable_iff_comap_le.mp
          (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ j)) φ v)).trans
          (𝓕.mono (hu hij))
  · exact Fin.cases (indep_bot_right (𝓕 (u 0))) (fun i =>
      hW.indep_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) φ v)

/-- Tested consecutive deterministic increments are jointly independent. -/
theorem IsCylindricalWiener.iIndepFun_testedWienerSteps (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    iIndepFun (testedWienerSteps W u φ v) P :=
  (iIndepFun_iff_iIndep _ _ P).mpr
    ((testedWienerSteps_with_initial_history hW hu φ v).precomp (Fin.succ_injective k))

/-- The joint vector of deterministic increments is independent of the history at the first time. -/
theorem IsCylindricalWiener.indep_testedWienerSteps (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Indep ((inferInstance : MeasurableSpace (Fin k → EuclideanSpace ℝ (Fin n))).comap
      (fun ω i => testedWienerSteps W u φ v i ω)) (𝓕 (u 0)) P := by
  let m : Fin (k + 1) → MeasurableSpace Ω := Fin.cases (𝓕 (u 0)) fun i =>
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
      (testedWienerSteps W u φ v i)
  have hm (i : Fin (k + 1)) : m i ≤ mΩ := Fin.cases (𝓕.le (u 0)) (fun i =>
    (measurable_iff_comap_le.mp
      (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) φ v)).trans
      (𝓕.le (u i.succ))) i
  have hd : Disjoint (Set.range (Fin.succ : Fin k → Fin (k + 1))) {0} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  have h := indep_iSup_of_disjoint hm (testedWienerSteps_with_initial_history hW hu φ v) hd
  rw [iSup_singleton] at h
  apply indep_of_indep_of_le_left h
  apply measurable_iff_comap_le.mp
  let : MeasurableSpace Ω := ⨆ i ∈ Set.range (Fin.succ : Fin k → Fin (k + 1)), m i
  exact Measurable.of_eval fun i => measurable_iff_comap_le.mpr
    (le_iSup_of_le i.succ (le_iSup_of_le (Set.mem_range_self i) le_rfl))

/-- Equality of consecutive durations gives equality of the complete joint tested increment law. -/
theorem IsCylindricalWiener.map_testedWienerSteps_eq (hW : IsCylindricalWiener 𝓕 P W)
    [IsProbabilityMeasure P] {u z : Fin (k + 1) → ℝ≥0} (hu : Monotone u) (hz : Monotone z)
    (hd : ∀ i : Fin k, (u i.succ : ℝ) - u i.castSucc = (z i.succ : ℝ) - z i.castSucc)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    P.map (fun ω i => testedWienerSteps W u φ v i ω) =
      P.map (fun ω i => testedWienerSteps W z φ v i ω) := by
  have hmeas {t : Fin (k + 1) → ℝ≥0} (ht : Monotone t) (i : Fin k) :
      AEMeasurable (testedWienerSteps W t φ v i) P :=
    ((hW.measurable_testedWienerIncrement (ht (Fin.castSucc_le_succ i)) φ v).mono
      (𝓕.le (t i.succ)) le_rfl).aemeasurable
  rw [(hW.iIndepFun_testedWienerSteps hu φ v).map_fun_eq_pi_map (hmeas hu),
    (hW.iIndepFun_testedWienerSteps hz φ v).map_fun_eq_pi_map (hmeas hz)]
  apply congrArg Measure.pi
  funext i
  exact hW.map_testedWienerIncrement_eq (hu (Fin.castSucc_le_succ i))
    (hz (Fin.castSucc_le_succ i)) (hd i) φ v

section CountableStopping

variable {E : Type*} [mE : MeasurableSpace E]

/-- Transfer a common finite-dimensional law across the measurable fibers of a countably valued
stopping time. The restriction retains arbitrary events in the stopped history. -/
theorem map_restrict_countable_stoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (range τ).Countable) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {X : Ω → E} {Xr : ℝ≥0 → Ω → E} {ν : Measure E}
    (hm : Measurable X) (hmr : ∀ r, Measurable (Xr r))
    (hind : ∀ r, Indep (mE.comap (Xr r)) (𝓕 r) P) (hlaw : ∀ r, P.map (Xr r) = ν)
    (heq : ∀ r, EqOn X (Xr r) {ω | τ ω = (r : WithTop ℝ≥0)})
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map X = P A • ν := by
  classical
  let R : Set ℝ≥0 := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ⁻¹' range τ
  let : Countable R := (hcount.preimage WithTop.coe_injective).to_subtype
  let B (r : R) : Set Ω := A ∩ {ω | τ ω = (r.val : WithTop ℝ≥0)}
  have hmB (r : R) : MeasurableSet[𝓕 r.val] (B r) :=
    (hτ.measurableSet_inter_eq_iff A r.val).mp (hA.inter (hτ.measurableSet_eq' r.val))
  have hmB' (r : R) : MeasurableSet (B r) := 𝓕.le _ _ (hmB r)
  have hdisj : Pairwise (Disjoint on B) := by
    intro r z hrz
    change Disjoint (B r) (B z)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hrz (Subtype.ext (WithTop.coe_injective (h₁.2.symm.trans h₂.2)))
  have hcover : (⋃ r, B r) =ᵐ[P] A := by
    filter_upwards [hfin] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω
    have hrR : r ∈ R := ⟨ω, hr.symm⟩
    change (ω ∈ ⋃ r, B r) = (ω ∈ A)
    simp only [mem_iUnion, B, mem_inter_iff, mem_ofPred_eq]
    apply propext
    exact ⟨fun ⟨_, hωA, _⟩ => hωA, fun hωA => ⟨⟨r, hrR⟩, hωA, hr.symm⟩⟩
  ext C hC
  let D := X ⁻¹' C
  have hmD : MeasurableSet D := hm hC
  have hdisj' : Pairwise (Disjoint on fun r => D ∩ B r) := fun r z h =>
    (hdisj h).mono inter_subset_right inter_subset_right
  have hcover' : (⋃ r, D ∩ B r) =ᵐ[P] (D ∩ A) := by
    rw [← inter_iUnion]
    exact Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hcover
  have hfiber (r : R) : P (D ∩ B r) = ν C * P (B r) := by
    have hset : D ∩ B r = (Xr r.val ⁻¹' C) ∩ B r := by
      ext ω
      simp only [D, mem_inter_iff, mem_preimage, and_congr_left_iff]
      intro hω
      rw [heq r.val hω.2]
    rw [hset, (Indep_iff _ _ P).mp (hind r.val) _ _ ⟨C, hC, rfl⟩ (hmB r),
      ← Measure.map_apply (hmr r.val) hC, hlaw r.val]
  rw [Measure.map_apply hm hC, Measure.restrict_apply hmD, Measure.smul_apply,
    smul_eq_mul, ← measure_congr hcover', measure_iUnion hdisj' (fun r => hmD.inter (hmB' r))]
  simp_rw [hfiber]
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hmB', measure_congr hcover, mul_comm]

end CountableStopping

section DyadicStopping

/-- The next point of the dyadic grid of mesh (2^{-n}), retaining grid points. -/
@[expose] noncomputable def dyadicUpper (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  (⌈(2 : ℝ≥0) ^ n * r⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Round a stopping time above to the dyadic grid, preserving the infinite-time event. -/
@[expose] noncomputable def dyadicStopping (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    Ω → WithTop ℝ≥0 := fun ω => (τ ω).map (dyadicUpper n)

private theorem dyadicUpper_le_iff (n : ℕ) (r t : ℝ≥0) :
    dyadicUpper n r ≤ t ↔ r ≤ (⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
  unfold dyadicUpper
  rw [div_le_iff₀ hq, le_div_iff₀ hq, mul_comm t, mul_comm r]
  exact (Nat.le_floor_iff (zero_le : 0 ≤ (2 : ℝ≥0) ^ n * t)).symm.trans Nat.ceil_le

theorem isStoppingTime_dyadicStopping (n : ℕ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (dyadicStopping n τ) := by
  intro t
  let a : ℝ≥0 := (⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
  have hat : a ≤ t := (div_le_iff₀ hq).mpr (by rw [mul_comm t]; exact Nat.floor_le zero_le)
  have heq : {ω | dyadicStopping n τ ω ≤ (t : WithTop ℝ≥0)} = {ω | τ ω ≤ (a : WithTop ℝ≥0)} := by
    ext ω
    by_cases h : τ ω = ⊤
    · simp only [mem_ofPred_eq, dyadicStopping, h, WithTop.map_top, WithTop.not_top_le_coe]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
      simpa only [mem_ofPred_eq, dyadicStopping, ← hr, WithTop.map_coe, WithTop.coe_le_coe]
        using dyadicUpper_le_iff n r t
  rw [heq]
  exact 𝓕.mono hat _ (hτ a)

omit mΩ in
theorem countable_range_dyadicStopping (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    (range (dyadicStopping n τ)).Countable := by
  refine ((countable_range (fun j : ℕ => ((j : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) :
    ℕ → WithTop ℝ≥0)).insert ⊤).mono ?_
  rintro _ ⟨ω, rfl⟩
  by_cases h : τ ω = ⊤
  · simp [dyadicStopping, h]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
    exact mem_insert_of_mem _ ⟨⌈(2 : ℝ≥0) ^ n * r⌉₊, by
      simp only [dyadicStopping, ← hr, WithTop.map_coe, dyadicUpper]⟩

omit mΩ in
theorem dyadicStopping_ne_top_iff (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dyadicStopping n τ ω ≠ ⊤ ↔ τ ω ≠ ⊤ := by
  by_cases h : τ ω = ⊤
  · simp [dyadicStopping, h]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
    simp only [dyadicStopping, ← hr, WithTop.map_coe]
    exact iff_of_true WithTop.coe_ne_top WithTop.coe_ne_top

omit mΩ in
theorem le_dyadicStopping (n : ℕ) (τ : Ω → WithTop ℝ≥0) : τ ≤ dyadicStopping n τ := by
  intro ω
  by_cases h : τ ω = ⊤
  · simp [dyadicStopping, h]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
    have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
    simp only [dyadicStopping, ← hr, WithTop.map_coe, WithTop.coe_le_coe, dyadicUpper]
    rw [le_div_iff₀ hq, mul_comm r]
    exact Nat.le_ceil _

omit mΩ in
theorem tendsto_dyadicStopping_untopA (τ : Ω → WithTop ℝ≥0) (ω : Ω) (h : τ ω ≠ ⊤) :
    Tendsto (fun n => (dyadicStopping n τ ω).untopA) atTop (𝓝 (τ ω).untopA) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
  simp only [dyadicStopping, ← hr, WithTop.map_coe]
  change Tendsto (fun n => dyadicUpper n r) atTop (𝓝 r)
  have hzero : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hupper : Tendsto (fun n : ℕ => r + (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 r) := by
    simpa only [← inv_pow, one_div, add_zero] using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    have hle := le_dyadicStopping n τ ω
    simpa only [← hr, dyadicStopping, WithTop.map_coe, WithTop.coe_le_coe] using hle
  · intro n
    have hq : 0 < (2 : ℝ≥0) ^ n := by positivity
    dsimp [dyadicUpper]
    rw [div_le_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne', mul_comm r]
    exact (Nat.ceil_lt_add_one zero_le).le

end DyadicStopping

section RestartLaw

private theorem coe_untopA_of_ne_top {r : WithTop ℝ≥0} (hr : r ≠ ⊤) :
    (r.untopA : WithTop ℝ≥0) = r := by
  rw [WithTop.untopA_eq_untop hr, WithTop.coe_untop]

private theorem map_eq_of_ae_tendsto_of_map_eq {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E] [IsFiniteMeasure P]
    {ν : Measure E} [IsFiniteMeasure ν] {X : Ω → E} {Xn : ℕ → Ω → E}
    (hX : Measurable X) (hXn : ∀ n, Measurable (Xn n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω)))
    (hmap : ∀ n, P.map (Xn n) = ν) : P.map X = ν := by
  let μ' : FiniteMeasure E := ⟨P.map X, inferInstance⟩
  let ν' : FiniteMeasure E := ⟨ν, inferInstance⟩
  have h : μ' = ν' := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change ∫ x, f x ∂P.map X = ∫ x, f x ∂ν
    rw [integral_map hX.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have hint (n : ℕ) : (∫ ω, f (Xn n ω) ∂P) = ∫ x, f x ∂ν := by
      rw [← hmap n, integral_map (hXn n).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
    have hconv := tendsto_integral_of_dominated_convergence
      (μ := P) (F := fun n ω => f (Xn n ω)) (f := fun ω => f (X ω)) (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hXn n)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun n => Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm _)
      (hlim.mono fun ω hω => f.continuous.continuousAt.tendsto.comp hω)
    simp only [hint] at hconv
    exact (tendsto_nhds_unique tendsto_const_nhds hconv).symm
  exact congrArg Subtype.val h

/-- The tested increment array of the stopped and restarted process is measurable. -/
theorem IsCylindricalWiener.measurable_testedWienerSteps_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (u : Fin (k + 1) → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Measurable (fun ω i => testedWienerSteps (shiftNoise W τ) u φ v i ω) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply Measurable.of_eval
  intro j
  have h : Measurable (fun ω => shiftNoise W τ ω (u i.succ) (φ j) -
      shiftNoise W τ ω (u i.castSucc) (φ j)) :=
    (hW.measurable_shiftNoise hτ (u i.succ) (φ j)).sub
      (hW.measurable_shiftNoise hτ (u i.castSucc) (φ j))
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => v j)).measurable.comp h

omit mΩ [FiniteDimensional ℝ Y] in
private theorem testedWienerSteps_shiftNoise_eq {τ : Ω → WithTop ℝ≥0}
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y)
    {ω : Ω} {r : ℝ≥0} (hr : τ ω = (r : WithTop ℝ≥0)) :
    (fun i => testedWienerSteps (shiftNoise W τ) u φ v i ω) =
      fun i => testedWienerSteps W (fun j => r + u j) φ v i ω := by
  have hs (t : ℝ≥0) (ψ : testFunctions) :
      shiftNoise W τ ω t ψ = W ω (↑(r + t) : ℝ) ψ - W ω r ψ := by
    unfold shiftNoise
    rw [hr, NNReal.coe_add]
    rfl
  funext i
  unfold testedWienerSteps testedWienerIncrement
  apply congrArg (WithLp.toLp 2)
  funext j
  rw [hs, hs, sub_sub_sub_cancel_right]

private theorem continuous_translatedWienerSteps (hW : IsCylindricalWiener 𝓕 P W)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) (ω : Ω) :
    Continuous (fun (r : ℝ≥0) (i : Fin k) =>
      testedWienerSteps W (fun j => r + u j) φ v i ω) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro j
  change Continuous fun r : ℝ≥0 =>
    inner ℝ (W ω (↑(r + u i.succ) : ℝ) (φ j) -
      W ω (↑(r + u i.castSucc) : ℝ) (φ j)) (v j)
  exact (((hW.continuous ω (φ j)).comp (continuous_id.add continuous_const)).sub
    ((hW.continuous ω (φ j)).comp (continuous_id.add continuous_const))).inner continuous_const

/-- The joint law of tested increments at ordered relative times is unchanged under an a.s. finite
restart. Restricting the original probability measure to a stopped-history event multiplies the
law by that event's probability. -/
theorem IsCylindricalWiener.map_restrict_testedWienerSteps_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → Y)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (fun ω i => testedWienerSteps (shiftNoise W τ) u φ v i ω) =
      P A • (P.map (fun ω i => testedWienerSteps W u φ v i ω)) := by
  let Xr (r : ℝ≥0) (ω : Ω) (i : Fin k) :=
    testedWienerSteps W (fun j => r + u j) φ v i ω
  have ht (r : ℝ≥0) : Monotone (fun j => r + u j) := fun _ _ hij => add_le_add_right (hu hij) r
  have hmr (r : ℝ≥0) : Measurable (Xr r) := Measurable.of_eval fun i =>
    (hW.measurable_testedWienerIncrement (ht r (Fin.castSucc_le_succ i)) φ v).mono
      (𝓕.le (r + u i.succ)) le_rfl
  have hind (r : ℝ≥0) : Indep ((inferInstance : MeasurableSpace
      (Fin k → EuclideanSpace ℝ (Fin n))).comap (Xr r)) (𝓕 r) P :=
    indep_of_indep_of_le_right (hW.indep_testedWienerSteps (ht r) φ v)
      (𝓕.mono (le_self_add : r ≤ r + u 0))
  have hmap (r : ℝ≥0) : P.map (Xr r) = P.map (fun ω i => testedWienerSteps W u φ v i ω) := by
    apply hW.map_testedWienerSteps_eq (ht r) hu _ φ v
    intro i
    simp only [NNReal.coe_add]
    ring
  have hτn (j : ℕ) := isStoppingTime_dyadicStopping j hτ
  have hmeas (j : ℕ) := hW.measurable_testedWienerSteps_shiftNoise (hτn j) u φ v
  let : IsFiniteMeasure (P A • P.map (fun ω i => testedWienerSteps W u φ v i ω)) :=
    ⟨by simpa only [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top (measure_lt_top P A) (measure_lt_top (P.map _) univ)⟩
  apply map_eq_of_ae_tendsto_of_map_eq (hXn := hmeas)
    (hW.measurable_testedWienerSteps_shiftNoise hτ u φ v)
  · filter_upwards [ae_restrict_of_ae hfin] with ω hω
    have hpath := (continuous_translatedWienerSteps hW u φ v ω).continuousAt.tendsto.comp
      (tendsto_dyadicStopping_untopA τ ω hω)
    have heq (j : ℕ) : (fun i => testedWienerSteps (shiftNoise W (dyadicStopping j τ))
        u φ v i ω) = Xr (dyadicStopping j τ ω).untopA ω :=
      testedWienerSteps_shiftNoise_eq u φ v
        (coe_untopA_of_ne_top ((dyadicStopping_ne_top_iff j τ ω).mpr hω)).symm
    rw [show (fun j i => testedWienerSteps (shiftNoise W (dyadicStopping j τ)) u φ v i ω) =
      (fun j => Xr (dyadicStopping j τ ω).untopA ω) from funext heq,
      testedWienerSteps_shiftNoise_eq u φ v (coe_untopA_of_ne_top hω).symm]
    exact hpath
  · intro j
    exact map_restrict_countable_stoppingTime (hτn j) (countable_range_dyadicStopping j τ)
      (hfin.mono fun ω hω => (dyadicStopping_ne_top_iff j τ ω).mpr hω)
      (hmeas j) hmr hind hmap
      (fun r _ hr => testedWienerSteps_shiftNoise_eq u φ v hr)
      (hτ.measurableSpace_mono (hτn j) (le_dyadicStopping j τ) _ hA)

/-- The joint tested increment vector is independent of the stopped history. -/
theorem IsCylindricalWiener.indep_testedWienerSteps_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u)
    (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Indep ((inferInstance : MeasurableSpace (Fin k → EuclideanSpace ℝ (Fin n))).comap
      (fun ω i => testedWienerSteps (shiftNoise W τ) u φ v i ω)) hτ.measurableSpace P := by
  let X (ω : Ω) (i : Fin k) := testedWienerSteps (shiftNoise W τ) u φ v i ω
  have hmeas : Measurable X := hW.measurable_testedWienerSteps_shiftNoise hτ u φ v
  have hall := hW.map_restrict_testedWienerSteps_shiftNoise hτ hfin hu φ v
    (A := univ) (@MeasurableSet.univ _ hτ.measurableSpace)
  have hmap : P.map X = P.map (fun ω i => testedWienerSteps W u φ v i ω) := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using hall
  rw [Indep_iff]
  rintro _ A ⟨C, hC, rfl⟩ hA
  have h := hW.map_restrict_testedWienerSteps_shiftNoise hτ hfin hu φ v hA
  rw [← hmap] at h
  have hC' : ((P.restrict A).map X) C = (P A • P.map X) C :=
    congrArg (fun μ : Measure (Fin k → EuclideanSpace ℝ (Fin n)) => μ C) h
  rw [Measure.map_apply hmeas hC, Measure.restrict_apply (hmeas hC), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hmeas hC, mul_comm] at hC'
  exact hC'

/-- Joint finite tested values at a family of nonnegative times. -/
@[expose] noncomputable def testedWienerValues (W : Ω → ℝ → TestDual Y)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Ω → Fin (k + 1) → EuclideanSpace ℝ (Fin n) :=
  fun ω j => WithLp.toLp 2 (fun i => inner ℝ (W ω (u j) (φ i)) (v i))

/-- Reconstruct the finite values from the consecutive increments and a zero initial value. -/
@[expose] noncomputable def cumulativeTestedWienerSteps
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.range j.val, if hi : i < k then x ⟨i, hi⟩ else 0

/-- Taking consecutive partial sums of a finite tested increment array is measurable. -/
theorem measurable_cumulativeTestedWienerSteps :
    Measurable (cumulativeTestedWienerSteps (k := k) (n := n)) := by
  apply Measurable.of_eval
  intro j
  unfold cumulativeTestedWienerSteps
  apply Finset.measurable_sum
  intro i _
  split_ifs with hi
  · exact measurable_pi_apply (⟨i, hi⟩ : Fin k)
  · exact measurable_const

omit mΩ [FiniteDimensional ℝ Y] in
private theorem steps_eq_sub_values (u : Fin (k + 1) → ℝ≥0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) (i : Fin k) (ω : Ω) :
    testedWienerSteps W u φ v i ω =
      testedWienerValues W u φ v ω i.succ - testedWienerValues W u φ v ω i.castSucc := by
  change WithLp.toLp 2 _ = WithLp.toLp 2 _
  apply congrArg (WithLp.toLp 2)
  funext j
  exact inner_sub_left _ _ _

omit mΩ [FiniteDimensional ℝ Y] in
/-- The consecutive increments recover each tested value by telescoping from zero. -/
theorem cumulativeTestedWienerSteps_eq_testedWienerValues
    (u : Fin (k + 1) → ℝ≥0) (h0 : u 0 = 0)
    (φ : Fin n → testFunctions) (v : Fin n → Y) (hW0 : ∀ ω, W ω 0 = 0) :
    cumulativeTestedWienerSteps ∘ (fun ω i => testedWienerSteps W u φ v i ω) =
      testedWienerValues W u φ v := by
  funext ω j
  let f (i : ℕ) := if hi : i < k + 1 then testedWienerValues W u φ v ω ⟨i, hi⟩ else 0
  have h0' : f 0 = 0 := by
    dsimp [f]
    change WithLp.toLp 2 (fun i => inner ℝ (W ω (u 0) (φ i)) (v i)) = 0
    simp [h0, hW0]
    rfl
  have hj : f j.val = testedWienerValues W u φ v ω j := by
    simp only [f, dite_eq_left j.isLt]
  change cumulativeTestedWienerSteps (fun i => testedWienerSteps W u φ v i ω) j = _
  unfold cumulativeTestedWienerSteps
  trans ∑ i ∈ Finset.range j.val, (f (i + 1) - f i)
  · apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j.val := Finset.mem_range.mp hi
    have hik : i < k := Nat.lt_of_succ_lt_succ ((Nat.succ_le_of_lt hij).trans_lt j.isLt)
    have hi' : i < k + 1 := hij.trans j.isLt
    have hsucc : i + 1 < k + 1 := (Nat.succ_le_of_lt hij).trans_lt j.isLt
    rw [dite_eq_left hik]
    change testedWienerSteps W u φ v ⟨i, hik⟩ ω = f (i + 1) - f i
    rw [steps_eq_sub_values]
    simp only [f, dite_eq_left hsucc, dite_eq_left hi']
    rfl
  · rw [Finset.sum_range_sub, h0', sub_zero, hj]

/-- For an ordered finite collection beginning at zero, restarting at an almost surely finite
stopping time preserves the whole joint law of the tested relative-time values, conditionally
on the stopped history. Any finite collection of relative times can be put in this form. -/
theorem IsCylindricalWiener.map_restrict_testedWienerValues_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {u : Fin (k + 1) → ℝ≥0} (hu : Monotone u) (h0 : u 0 = 0)
    (φ : Fin n → testFunctions) (v : Fin n → Y)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (testedWienerValues (shiftNoise W τ) u φ v) =
      P A • P.map (testedWienerValues W u φ v) := by
  have hmeas : Measurable (fun ω i => testedWienerSteps W u φ v i ω) :=
    Measurable.of_eval fun i =>
      (hW.measurable_testedWienerIncrement (hu (Fin.castSucc_le_succ i)) φ v).mono
        (𝓕.le (u i.succ)) le_rfl
  have hmShift := hW.measurable_testedWienerSteps_shiftNoise hτ u φ v
  rw [← cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ v (fun ω => shiftNoise_zero ω),
    ← cumulativeTestedWienerSteps_eq_testedWienerValues u h0 φ v hW.zero,
    ← Measure.map_map measurable_cumulativeTestedWienerSteps hmShift,
    ← Measure.map_map measurable_cumulativeTestedWienerSteps hmeas,
    hW.map_restrict_testedWienerSteps_shiftNoise hτ hfin hu φ v hA,
    Measure.map_smul _ measurable_cumulativeTestedWienerSteps.aemeasurable]

/-- All values in a finite deterministic schedule are jointly measurable. -/
theorem IsCylindricalWiener.measurable_testedWienerValues (hW : IsCylindricalWiener 𝓕 P W)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Measurable (testedWienerValues W u φ v) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply Measurable.of_eval
  intro j
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => v j)).measurable.comp
    ((hW.adapted (u i) (φ j)).mono (𝓕.le (u i)) le_rfl)

/-- All tested values of the restarted noise in a finite schedule are jointly measurable. -/
theorem IsCylindricalWiener.measurable_testedWienerValues_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (u : Fin (k + 1) → ℝ≥0) (φ : Fin n → testFunctions) (v : Fin n → Y) :
    Measurable (testedWienerValues (shiftNoise W τ) u φ v) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply Measurable.of_eval
  intro j
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => v j)).measurable.comp
    (hW.measurable_shiftNoise hτ (u i) (φ j))

end RestartLaw

/-- Two finite families of nonnegative times can be included in one ordered schedule starting at
zero. -/
theorem exists_orderedWienerSchedule {ι κ : Type*} [Finite ι] [Finite κ]
    (a : ι → ℝ≥0) (b : κ → ℝ≥0) :
    ∃ (k : ℕ) (u : Fin (k + 1) → ℝ≥0), Monotone u ∧ u 0 = 0 ∧
      ∃ (ia : ι → Fin (k + 1)) (ib : κ → Fin (k + 1)), u ∘ ia = a ∧ u ∘ ib = b := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let T := insert (0 : ℝ≥0) (Finset.univ.image a ∪ Finset.univ.image b)
  have hz : 0 ∈ T := Finset.mem_insert_self _ _
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨0, hz⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := T.orderIsoOfFin hk
  let u (i : Fin (k + 1)) := (e i).val
  have hu : Monotone u := fun _ _ h => e.monotone h
  have h0 : u 0 = 0 := by
    apply le_antisymm _ zero_le
    calc
      u 0 ≤ u (e.symm ⟨0, hz⟩) := hu (Fin.zero_le _)
      _ = 0 := congrArg Subtype.val (e.apply_symm_apply ⟨0, hz⟩)
  have ha (i : ι) : a i ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hb (j : κ) : b j ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨k, u, hu, h0, fun i => e.symm ⟨a i, ha i⟩, fun j => e.symm ⟨b j, hb j⟩, ?_, ?_⟩
  · funext i
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a i, ha i⟩)
  · funext j
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b j, hb j⟩)

/-- A constant law under all history restrictions gives independence from that history. -/
theorem indep_of_map_restrict_law {E : Type*} [mE : MeasurableSpace E]
    [IsProbabilityMeasure P] {M : Set.Iic mΩ} {X : Ω → E} (hX : Measurable X) {ν : Measure E}
    (hlaw : ∀ {A : Set Ω}, MeasurableSet[M.val] A → (P.restrict A).map X = P A • ν) :
    Indep (mE.comap X) M.val P := by
  have hmap : P.map X = ν := by simpa using hlaw (@MeasurableSet.univ Ω M.val)
  rw [Indep_iff]
  rintro _ A ⟨C, hC, rfl⟩ hA
  have h := congrArg (fun μ : Measure E => μ C) (hlaw hA)
  change ((P.restrict A).map X) C = (P A • ν) C at h
  rw [Measure.map_apply hX hC, Measure.restrict_apply (hX hC), Measure.smul_apply, smul_eq_mul,
    ← hmap, Measure.map_apply hX hC, mul_comm] at h
  exact h

/-- A finite measure on a product space is determined by the laws of its finite restrictions. -/
theorem measure_eq_of_map_finset_restrict {I : Type*} {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] {μ ν : Measure ((i : I) → E i)} [IsFiniteMeasure μ]
    (h : ∀ T : Finset I, μ.map T.restrict = ν.map T.restrict) : μ = ν := by
  refine ext_of_generate_finite (measurableCylinders E) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ ?_
  · intro s hs
    obtain ⟨T, C, hC, rfl⟩ := (mem_measurableCylinders _).mp hs
    have he := congrArg (fun ξ : Measure ((i : T) → E i) => ξ C) (h T)
    simpa only [Measure.map_apply (Finset.measurable_restrict T) hC, cylinder] using he
  · have he := congrArg (fun ξ : Measure ((i : (∅ : Finset I)) → E i) => ξ univ) (h ∅)
    simpa only [Measure.map_apply (Finset.measurable_restrict (∅ : Finset I)) MeasurableSet.univ,
      preimage_univ] using he


/-- All scalar path evaluations are measurable. -/
theorem IsCylindricalWiener.measurable_testedWienerPath (hW : IsCylindricalWiener 𝓕 P W) :
    Measurable (testedWienerPath W) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => i.2.2)).measurable.comp
    ((hW.adapted i.1 i.2.1).mono (𝓕.le i.1) le_rfl)

/-- The restarted scalar path evaluations are measurable. -/
theorem IsCylindricalWiener.measurable_testedWienerPath_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (testedWienerPath (shiftNoise W τ)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  apply Measurable.of_eval
  intro i
  exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => i.2.2)).measurable.comp
    (hW.measurable_shiftNoise hτ i.1 i.2.1)

/-- The joint law of all cylindrical tests is preserved by restarting at an a.s. finite
stopping time, and the restarted path is independent of the stopped history. -/
theorem IsCylindricalWiener.map_restrict_testedWienerPath_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (P.restrict A).map (testedWienerPath (shiftNoise W τ)) =
      P A • P.map (testedWienerPath W) := by
  classical
  apply measure_eq_of_map_finset_restrict
  intro T
  let e := Fintype.equivFin (↑T)
  let r (i : Fin (Fintype.card (↑T))) := (e.symm i).val.1
  let φ (i : Fin (Fintype.card (↑T))) := (e.symm i).val.2.1
  let v (i : Fin (Fintype.card (↑T))) := (e.symm i).val.2.2
  obtain ⟨k, u, hu, h0, a, _, hr, _⟩ := exists_orderedWienerSchedule r (fun _ : Fin 0 => (0 : ℝ≥0))
  let Q (x : Fin (k + 1) → EuclideanSpace ℝ (Fin (Fintype.card (↑T)))) (j : T) :=
    x (a (e j)) (e j)
  have hmQ : Measurable Q := Measurable.of_eval fun j =>
    (measurable_pi_apply (e j)).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply _))
  have heq (U : Ω → ℝ → TestDual Y) :
      Q ∘ testedWienerValues U u φ v = T.restrict ∘ testedWienerPath U := by
    funext ω j
    have hj := congrFun hr (e j)
    change u (a (e j)) = r (e j) at hj
    simp [Q, testedWienerValues, testedWienerPath, Function.comp_apply, hj, r, φ, v]
  rw [Measure.map_map (Finset.measurable_restrict T) (hW.measurable_testedWienerPath_shiftNoise hτ),
    Measure.map_smul _ (Finset.measurable_restrict T).aemeasurable,
    Measure.map_map (Finset.measurable_restrict T) hW.measurable_testedWienerPath,
    ← heq (shiftNoise W τ), ← heq W,
    ← Measure.map_map hmQ (hW.measurable_testedWienerValues_shiftNoise hτ u φ v),
    ← Measure.map_map hmQ (hW.measurable_testedWienerValues u φ v),
    hW.map_restrict_testedWienerValues_shiftNoise hτ hfin hu h0 φ v hA,
    Measure.map_smul _ hmQ.aemeasurable]

/-- The entire tested restart is independent of the stopped history. -/
theorem IsCylindricalWiener.indep_testedWienerPath_shiftNoise
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    Indep ((inferInstance : MeasurableSpace ((ℝ≥0 × testFunctions × Y) → ℝ)).comap
      (testedWienerPath (shiftNoise W τ))) hτ.measurableSpace P :=
  indep_of_map_restrict_law (M := ⟨hτ.measurableSpace, hτ.measurableSpace_le⟩)
    (hW.measurable_testedWienerPath_shiftNoise hτ)
    (fun hA => hW.map_restrict_testedWienerPath_shiftNoise hτ hfin hA)

end YangMillsGlobal
