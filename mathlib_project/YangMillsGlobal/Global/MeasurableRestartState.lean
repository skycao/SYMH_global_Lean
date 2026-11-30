/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryRestart
public import YangMillsGlobal.Global.LifetimeBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Find

/-!
# Measurable composition of ordinary restarts (internal helpers)

For `defn:time_steps` and `rmk:iteration_measurability` (`Yang-Mills_Global.tex`
L13651–13678, L13700–13711). A fixed-input duration whose strict sublevels at `r` read
the tested path only on `[0, r]`, and an endpoint output with the same property, give at
a restart from a history-measurable state an absolute stopping time and an endpoint
state measurable in its stopped history. Iterating gives stopping-time endpoints and
stopped-history-measurable incoming states.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

/-- If two inputs have the same positive certificates below `r`, a strict sublevel of
the certified lifetime at `r` transfers from the first to the second. -/
theorem certifiedLifetime_lt_of_good_iff {α : Type*} {cap r : ℝ≥0} {good : ℝ≥0 → Set α}
    {x x' : α}
    (hdown : ∀ S U : ℝ≥0, 0 < S → S ≤ U → U ≤ cap → x' ∈ good U → x' ∈ good S)
    (hloc : ∀ S : ℝ≥0, 0 < S → S < r → (x ∈ good S ↔ x' ∈ good S))
    (h : certifiedLifetime cap good x < r) : certifiedLifetime cap good x' < r := by
  by_contra hr
  rw [not_lt] at hr
  obtain ⟨q, hxq, hqr⟩ := exists_between h
  have hq0 : 0 < q := zero_le.trans_lt hxq
  have hq' : q < sSup {S : ℝ≥0 | 0 < S ∧ S ≤ cap ∧ x' ∈ good S} := hqr.trans_le hr
  obtain ⟨U, ⟨_, hUcap, hU⟩, hqU⟩ := exists_lt_of_lt_csSup' hq'
  have hgood : x ∈ good q := (hloc q hq0 hqr).mpr (hdown q U hq0 hqU.le hUcap hU)
  exact (le_certifiedLifetime hq0 (hqU.le.trans hUcap) hgood).not_gt hxq

variable {Ω Y H Z : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace H] [MeasurableSpace Z]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  {σ : Ω → WithTop ℝ≥0} {θ : Ω → H}
  {D : H × TestedWienerPath Y → ℝ≥0} {K : H × TestedWienerPath Y → Z}

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace H] in
/-- Strict causality of a duration fixes its value below the agreement horizon. -/
theorem eq_of_lt_of_strictCausal
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    {b : H} {x x' : TestedWienerPath Y} {r : ℝ≥0}
    (hagree : ∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) (h : D (b, x) < r) :
    D (b, x') = D (b, x) := by
  have h' : D (b, x') < r := hD b x x' r hagree h
  rcases lt_trichotomy (D (b, x')) (D (b, x)) with hlt | heq | hgt
  · exact absurd (hD b x' x (D (b, x)) (fun i hi => (hagree i (hi.trans h.le)).symm) hlt)
      (lt_irrefl _)
  · exact heq
  · exact absurd (hD b x x' (D (b, x')) (fun i hi => hagree i (hi.trans h'.le)) hgt)
      (lt_irrefl _)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace H] [MeasurableSpace Z] in
/-- A causal relative-time flow evaluated at a strictly causal duration is strictly causal. -/
theorem strictCausal_flow_at_duration {F : ℝ≥0 → H × TestedWienerPath Y → Z}
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    (hF : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      F r (b, x') = F r (b, x)) :
    ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → F (D (b, x')) (b, x') = F (D (b, x)) (b, x) := by
  intro b x x' r hagree h
  rw [eq_of_lt_of_strictCausal hD hagree h]
  exact hF b x x' (D (b, x)) fun i hi => hagree i (hi.trans h.le)

omit mΩ [FiniteDimensional ℝ Y] in
/-- Before the remaining time `u - s`, the restarted and clipped paths agree. -/
theorem testedWienerPath_shiftNoise_eq_clipped {u s : ℝ≥0} {ω : Ω} (hs : σ ω = s)
    (hsu : s ≤ u) (i : ℝ≥0 × testFunctions × Y) (hi : i.1 ≤ u - s) :
    testedWienerPath (shiftNoise W σ) ω i = clippedOrdinaryRestartPath W σ u ω i := by
  refine (clippedOrdinaryRestartPath_eq_shiftNoise i ?_).symm
  rw [hs, ← WithTop.coe_add, WithTop.coe_le_coe]
  calc s + i.1 ≤ s + (u - s) := by gcongr
    _ = u := add_tsub_cancel_of_le hsu

omit mΩ [FiniteDimensional ℝ Y] [MeasurableSpace H] in
/-- The strict endpoint event before `u` is read from the clipped path. -/
theorem shiftNoise_add_lt_iff_clipped {u : ℝ≥0} {ω : Ω} {b : H}
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r) :
    σ ω + (D (b, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0) < u ↔
      σ ω + (D (b, clippedOrdinaryRestartPath W σ u ω) : WithTop ℝ≥0) < u := by
  by_cases htop : σ ω = ⊤
  · rw [htop, WithTop.top_add, WithTop.top_add]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hs, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
  by_cases hsu : s ≤ u
  · have hagree := testedWienerPath_shiftNoise_eq_clipped (W := W) hs.symm hsu
    rw [← lt_tsub_iff_left, ← lt_tsub_iff_left]
    exact ⟨hD b _ _ _ hagree, hD b _ _ _ fun i hi => (hagree i hi).symm⟩
  · exact iff_of_false (fun h => hsu (le_self_add.trans h.le))
      (fun h => hsu (le_self_add.trans h.le))

omit mΩ [FiniteDimensional ℝ Y] [MeasurableSpace H] [MeasurableSpace Z] in
/-- On the strict endpoint event before `u`, the endpoint output is read from the
clipped path. -/
theorem clipped_eq_of_shiftNoise_add_lt {u : ℝ≥0} {ω : Ω} {b : H}
    (hK : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → K (b, x') = K (b, x))
    (h : σ ω + (D (b, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0) < u) :
    K (b, clippedOrdinaryRestartPath W σ u ω) =
      K (b, testedWienerPath (shiftNoise W σ) ω) := by
  have htop : σ ω ≠ ⊤ := by
    intro he
    rw [he, WithTop.top_add] at h
    exact not_lt_of_ge le_top h
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hs, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
  exact hK b _ _ (u - s) (testedWienerPath_shiftNoise_eq_clipped hs.symm
    (le_self_add.trans h.le)) (lt_tsub_iff_left.mpr h)

/-- On the started event, every event in the incoming stopped history is observable
at `t`. -/
theorem stoppedHistory_comap_le_on_started (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) :
    hσ.measurableSpace.comap (Subtype.val : {ω | σ ω ≤ (t : WithTop ℝ≥0)} → Ω) ≤
      (𝓕 t).comap (Subtype.val : {ω | σ ω ≤ (t : WithTop ℝ≥0)} → Ω) := by
  rintro B ⟨A, hA, rfl⟩
  exact ⟨A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}, hA.2 t, by ext x; exact and_iff_left x.property⟩

/-- An event in the incoming data and the clipped path is observable at `t` on the
started event. -/
theorem IsCylindricalWiener.measurableSet_clippedOrdinaryRestart_inter_started
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {C : Set (H × TestedWienerPath Y)} (hC : MeasurableSet C) :
    MeasurableSet[𝓕 t] ({ω | (θ ω, clippedOrdinaryRestartPath W σ t ω) ∈ C} ∩
      {ω | σ ω ≤ (t : WithTop ℝ≥0)}) := by
  let S : Set Ω := {ω | σ ω ≤ (t : WithTop ℝ≥0)}
  have hS : MeasurableSet[𝓕 t] S := hσ t
  have hs : Measurable[hσ.measurableSpace.comap (Subtype.val : S → Ω), hσ.measurableSpace]
      (Subtype.val : S → Ω) := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact measurable_subtype_coe
  have hθS : Measurable[(𝓕 t).comap (Subtype.val : S → Ω)] (fun ω : S => θ ω.val) :=
    (hθ.comp hs).mono (stoppedHistory_comap_le_on_started hσ t) le_rfl
  have hXS : Measurable[(𝓕 t).comap (Subtype.val : S → Ω)]
      (fun ω : S => clippedOrdinaryRestartPath W σ t ω.val) := by
    have hX := hW.measurable_clippedOrdinaryRestartPath hσ t
    let : MeasurableSpace Ω := 𝓕 t
    exact hX.comp measurable_subtype_coe
  have hpre := (hθS.prodMk hXS) hC
  have himg : MeasurableSet[𝓕 t] (Subtype.val ''
      ((fun ω : S => (θ ω.val, clippedOrdinaryRestartPath W σ t ω.val)) ⁻¹' C)) := by
    let : MeasurableSpace Ω := 𝓕 t
    exact hS.subtype_image hpre
  convert himg using 1
  ext ω
  constructor
  · rintro ⟨hx, hω⟩
    exact ⟨⟨ω, hω⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.property⟩

/-- A strictly causal duration restarted from a history-measurable state ends at a
stopping time. -/
theorem IsCylindricalWiener.isStoppingTime_ordinaryRestartEndpoint [𝓕.IsRightContinuous]
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ)
    (hθ : Measurable[hσ.measurableSpace] θ) (hDm : Measurable D)
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r) :
    IsStoppingTime 𝓕 (fun ω =>
      σ ω + (D (θ ω, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0)) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro u
  let U : Ω → ℝ≥0∞ := σ
  have hU : Measurable[hσ.measurableSpace] U := hσ.measurable
  have hθU : Measurable[hσ.measurableSpace] (fun ω => (θ ω, U ω)) := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact hθ.prodMk hU
  let C : Set ((H × ℝ≥0∞) × TestedWienerPath Y) :=
    {p | p.1.2 + (D (p.1.1, p.2) : ℝ≥0∞) < (u : ℝ≥0∞)}
  have hC : MeasurableSet C := measurableSet_lt
    ((measurable_snd.comp measurable_fst).add (measurable_coe_nnreal_ennreal.comp
      (hDm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    measurable_const
  convert hW.measurableSet_clippedOrdinaryRestart_inter_started hσ u hθU hC using 1
  ext ω
  change σ ω + (D (θ ω, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0) < u ↔
    σ ω + (D (θ ω, clippedOrdinaryRestartPath W σ u ω) : WithTop ℝ≥0) < u ∧
      σ ω ≤ (u : WithTop ℝ≥0)
  rw [shiftNoise_add_lt_iff_clipped hD]
  exact ⟨fun h => ⟨h, (stoppingTime_le_add_delay σ
    (fun ω => D (θ ω, clippedOrdinaryRestartPath W σ u ω)) ω).trans h.le⟩, And.left⟩

/-- The endpoint output of a strictly causal restart is measurable in the stopped
history at the endpoint. -/
theorem IsCylindricalWiener.measurable_ordinaryRestartEndpointState [𝓕.IsRightContinuous]
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ)
    (hθ : Measurable[hσ.measurableSpace] θ) (hDm : Measurable D)
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    (hKm : Measurable K)
    (hK : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → K (b, x') = K (b, x)) :
    Measurable[(hW.isStoppingTime_ordinaryRestartEndpoint hσ hθ hDm hD).measurableSpace]
      (fun ω => K (θ ω, testedWienerPath (shiftNoise W σ) ω)) := by
  have hπ := hW.isStoppingTime_ordinaryRestartEndpoint hσ hθ hDm hD
  have hθ' : Measurable[⨆ t, 𝓕 t] θ := fun A hA => (hθ hA).1
  have hX : Measurable[⨆ t, 𝓕 t] (testedWienerPath (shiftNoise W σ)) := by
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    have hEval (i : ℝ≥0 × testFunctions × Y) :
        Measurable[(⨆ t, 𝓕 t), borel Y] (fun ω => shiftNoise W σ ω i.1 i.2.1) :=
      fun A hA => (hW.measurable_shiftNoise_at_delay hσ i.1 i.2.1 hA).1
    let : MeasurableSpace Ω := ⨆ t, 𝓕 t
    apply Measurable.of_eval
    intro i
    exact (continuous_id.inner (continuous_const : Continuous fun _ : Y => i.2.2)).measurable.comp
      (hEval i)
  have hGlobal : Measurable[⨆ t, 𝓕 t]
      (fun ω => K (θ ω, testedWienerPath (shiftNoise W σ) ω)) := by
    let : MeasurableSpace Ω := ⨆ t, 𝓕 t
    exact hKm.comp (hθ'.prodMk hX)
  intro B hB
  refine ⟨hGlobal hB, fun t => ?_⟩
  apply Filtration.IsRightContinuous.measurableSet
  rw [Filtration.rightCont_eq]
  refine MeasurableSpace.measurableSet_iInf.mpr fun u => ?_
  refine MeasurableSpace.measurableSet_iInf.mpr fun hu => ?_
  let U : Ω → ℝ≥0∞ := σ
  have hU : Measurable[hσ.measurableSpace] U := hσ.measurable
  have hθU : Measurable[hσ.measurableSpace] (fun ω => (θ ω, U ω)) := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact hθ.prodMk hU
  let C : Set ((H × ℝ≥0∞) × TestedWienerPath Y) :=
    {p | K (p.1.1, p.2) ∈ B ∧ p.1.2 + (D (p.1.1, p.2) : ℝ≥0∞) < (u : ℝ≥0∞)}
  have hpair : Measurable (fun p : (H × ℝ≥0∞) × TestedWienerPath Y => (p.1.1, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hC : MeasurableSet C := (hB.preimage (hKm.comp hpair)).inter
    (measurableSet_lt ((measurable_snd.comp measurable_fst).add
      (measurable_coe_nnreal_ennreal.comp (hDm.comp hpair))) measurable_const)
  convert (hW.measurableSet_clippedOrdinaryRestart_inter_started hσ u hθU hC).inter
    (𝓕.mono hu.le _ (hπ t)) using 1
  ext ω
  change K (θ ω, testedWienerPath (shiftNoise W σ) ω) ∈ B ∧
      σ ω + (D (θ ω, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0) ≤ t ↔
    ((K (θ ω, clippedOrdinaryRestartPath W σ u ω) ∈ B ∧
      σ ω + (D (θ ω, clippedOrdinaryRestartPath W σ u ω) : WithTop ℝ≥0) < u) ∧
        σ ω ≤ (u : WithTop ℝ≥0)) ∧
      σ ω + (D (θ ω, testedWienerPath (shiftNoise W σ) ω) : WithTop ℝ≥0) ≤ t
  constructor
  · rintro ⟨hKB, hle⟩
    have hlt := hle.trans_lt (WithTop.coe_lt_coe.mpr hu)
    have hσu := (stoppingTime_le_add_delay σ
      (fun ω => D (θ ω, testedWienerPath (shiftNoise W σ) ω)) ω).trans hlt.le
    refine ⟨⟨⟨?_, (shiftNoise_add_lt_iff_clipped hD).mp hlt⟩, hσu⟩, hle⟩
    rw [clipped_eq_of_shiftNoise_add_lt hK hlt]
    exact hKB
  · rintro ⟨⟨⟨hKB, hlt⟩, -⟩, hle⟩
    refine ⟨?_, hle⟩
    rw [← clipped_eq_of_shiftNoise_add_lt hK ((shiftNoise_add_lt_iff_clipped hD).mpr hlt)]
    exact hKB

/-- Composition of ordinary restarts: iterating a strictly causal duration and next-state
map on the restarted noise gives stopping-time endpoints, with each incoming state
measurable in its stopped history. -/
theorem IsCylindricalWiener.exists_measurable_ordinaryRestartChain [𝓕.IsRightContinuous]
    (hW : IsCylindricalWiener 𝓕 P W) {T : ℕ → Ω → WithTop ℝ≥0} {state : ℕ → Ω → H}
    {next : H × TestedWienerPath Y → H} (hDm : Measurable D)
    (hD : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → D (b, x') < r)
    (hnextm : Measurable next)
    (hnext : ∀ b x x' (r : ℝ≥0), (∀ i : ℝ≥0 × testFunctions × Y, i.1 ≤ r → x i = x' i) →
      D (b, x) < r → next (b, x') = next (b, x))
    (hzero : ∀ ω, T 0 ω = 0) (hinit : Measurable[𝓕 0] (state 0))
    (hstep : ∀ m ω, T (m + 1) ω =
      T m ω + (D (state m ω, testedWienerPath (shiftNoise W (T m)) ω) : WithTop ℝ≥0))
    (hstate : ∀ m ω, state (m + 1) ω =
      next (state m ω, testedWienerPath (shiftNoise W (T m)) ω)) :
    ∀ m, ∃ hT : IsStoppingTime 𝓕 (T m), Measurable[hT.measurableSpace] (state m) := by
  intro m
  induction m with
  | zero =>
    have hT0 : IsStoppingTime 𝓕 (T 0) := by
      intro t
      have h : {ω | T 0 ω ≤ (t : WithTop ℝ≥0)} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true, hzero]
        exact zero_le
      rw [h]
      let : MeasurableSpace Ω := 𝓕 t
      exact MeasurableSet.univ
    refine ⟨hT0, fun B hB => ⟨(hinit.mono (le_iSup (fun t => 𝓕 t) 0) le_rfl) hB, fun t => ?_⟩⟩
    have h : state 0 ⁻¹' B ∩ {ω | T 0 ω ≤ (t : WithTop ℝ≥0)} = state 0 ⁻¹' B := by
      refine inter_eq_left.mpr fun ω _ => ?_
      change T 0 ω ≤ (t : WithTop ℝ≥0)
      rw [hzero]
      exact zero_le
    rw [h]
    exact 𝓕.mono zero_le _ (hinit hB)
  | succ m ih =>
    obtain ⟨hTm, hm⟩ := ih
    have heqT : T (m + 1) = fun ω =>
        T m ω + (D (state m ω, testedWienerPath (shiftNoise W (T m)) ω) : WithTop ℝ≥0) :=
      funext (hstep m)
    have heqS : state (m + 1) = fun ω =>
        next (state m ω, testedWienerPath (shiftNoise W (T m)) ω) :=
      funext (hstate m)
    rw [heqT, heqS]
    exact ⟨hW.isStoppingTime_ordinaryRestartEndpoint hTm hm hDm hD,
      hW.measurable_ordinaryRestartEndpointState hTm hm hDm hD hnextm hnext⟩

/-- Internal (#100; TeX L13668–13678). The least admissible positive integer
is a measurable function of the energy and the two rough norms. -/
@[expose] def measurable_leastRestartIndex_internal : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {E A H : X → ℝ≥0∞} {a : ℝ},
    0 < a → Measurable E → Measurable A → Measurable H →
    ∃ L : X → ℕ, Measurable L ∧
      ∀ x, E x < ⊤ → A x < ⊤ → H x < ⊤ →
        IsLeast {k : ℕ | 1 ≤ k ∧ E x ^ (1 / 10 : ℝ) ≤ (k : ℝ≥0∞) ∧
          max (A x) (H x) ≤ (k : ℝ≥0∞) ^ a} (L x)

/-- Internal (#100; TeX L13668–13678). Select the first successful test, using
zero if no test succeeds. Each fiber excludes the finitely many earlier tests. -/
theorem measurable_leastRestartIndex_internal_thm : measurable_leastRestartIndex_internal := by
  classical
  intro X mX E A H a ha hE hA hH
  let test (k : ℕ) : Set X := {x | 1 ≤ k ∧ E x ^ (1 / 10 : ℝ) ≤ (k : ℝ≥0∞) ∧
    max (A x) (H x) ≤ (k : ℝ≥0∞) ^ a}
  have htest (k : ℕ) : MeasurableSet (test k) := by
    by_cases hk : 1 ≤ k
    · have henergy : Measurable (fun x => E x ^ (1 / 10 : ℝ)) :=
        ENNReal.continuous_rpow_const.measurable.comp hE
      simpa only [test, hk, ofPred_and, ofPred_true, univ_inter] using
        (measurableSet_le henergy (measurable_const (a := (k : ℝ≥0∞)))).inter
          (measurableSet_le (hA.max hH) (measurable_const (a := (k : ℝ≥0∞) ^ a)))
    · simp [test, hk]
  let candidate (k : ℕ) : Set X := test k ∪ if k = 0 then (⋃ j, test j)ᶜ else ∅
  have hcandidate (k : ℕ) : MeasurableSet (candidate k) := by
    apply (htest k).union
    split
    · exact (MeasurableSet.iUnion htest).compl
    · exact MeasurableSet.empty
  have hexists (x : X) : ∃ k, x ∈ candidate k := by
    by_cases hx : x ∈ ⋃ j, test j
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨k, Or.inl hk⟩
    · refine ⟨0, Or.inr ?_⟩
      rw [ite_eq_left rfl]
      exact hx
  let L (x : X) := Nat.find (hexists x)
  refine ⟨L, measurable_to_countable' fun k => ?_, ?_⟩
  · have hfiber : L ⁻¹' {k} = candidate k \ ⋃ (j : ℕ) (_ : j < k), candidate j := by
      ext x
      simp only [L, mem_preimage, mem_singleton_iff, Nat.find_eq_iff, mem_sdiff,
        mem_iUnion, not_exists]
    rw [hfiber]
    exact (hcandidate k).diff ((finite_Iio k).measurableSet_biUnion fun j _ => hcandidate j)
  · intro x hEx hAx hHx
    let bound := max 1 (max (E x ^ (1 / 10 : ℝ)) ((max (A x) (H x)) ^ a⁻¹))
    have hbound : bound < ⊤ :=
      max_lt_iff.mpr ⟨ENNReal.one_lt_top, max_lt_iff.mpr
        ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) hEx.ne,
         ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ha.le) (max_lt_iff.mpr ⟨hAx, hHx⟩).ne⟩⟩
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hbound.ne
    have hk' := max_le_iff.mp hk.le
    have hnorm := max_le_iff.mp hk'.2
    have htestk : x ∈ test k :=
      ⟨by exact_mod_cast hk'.1, hnorm.1, (ENNReal.rpow_inv_le_iff ha).mp hnorm.2⟩
    have hx : x ∈ ⋃ j, test j := mem_iUnion.mpr ⟨k, htestk⟩
    have hiff (j : ℕ) : x ∈ candidate j ↔ x ∈ test j := by
      simp only [candidate, mem_union]
      apply or_iff_left
      split
      · exact fun h => h hx
      · exact notMem_empty x
    exact ⟨(hiff _).mp (Nat.find_spec (hexists x)), fun j hj =>
      Nat.find_min' (hexists x) ((hiff j).mpr hj)⟩

/-- Internal (#100; TeX L13379–13395). Express the integer restart bound in the
real-power form used by A-023. -/
theorem restartIndex_rpow_eq_ofReal_internal (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (k : ℝ≥0∞) ^ a = ENNReal.ofReal ((k : ℝ) ^ a) := by
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg k) ha

end YangMillsGlobal

end
