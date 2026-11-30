/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Main.IsSmoothRoughSplit
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunEnergyENN
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTReal
public import YangMillsGlobal.Frozen.Section11.ModifiedPublicRunTau
public import YangMillsGlobal.Frozen.Section11.ModifiedTimeSteps
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
public import YangMillsGlobal.Global.OrdinaryRestartResponse

import Mathlib.Tactic.Linarith
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.ModifiedRestart
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryCloseAndSelectThree
import YangMillsGlobal.Global.StoppedPasting
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable observables of stopped restart states -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

open Modified

/-- Internal (#95; Job 4/M2). The two plus fields of an admissible state represent their
canonical distributions. -/
theorem restartState_plus_isRepresentedBy_internal {S : YMHSetting n 𝔤 V}
    {ϰ a ε₀ δ γ₀ : ℝ} (b : RestartState S ϰ a ε₀ δ γ₀) :
    IsRepresentedBy (restartResponseTestDual b.val.1.Aplus) b.val.1.Aplus ∧
    IsRepresentedBy (restartResponseTestDual b.val.1.Hplus) b.val.1.Hplus :=
  ⟨isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus
      (continuous_of_continuous_comp_torusProj b.property.2.1.continuous)),
    isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus
      (continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous))⟩

/-- Internal (#95; Job 4/M2). The state coordinates give measurable plus point evaluations
and measurable tests of the four distributions. -/
private theorem measurable_restartState_fields_internal {S : YMHSetting n 𝔤 V}
    {ϰ a ε₀ δ γ₀ : ℝ} {X : Type*} [mX : MeasurableSpace X]
    (b : X → RestartState S ϰ a ε₀ δ γ₀) (hb : Measurable b) :
    let z := fun x => (b x).val.1
    (∀ y : Torus2,
      Measurable[mX, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[mX, borel V] (fun x => (z x).Hplus y)) ∧
    (∀ φ : testFunctions,
      Measurable[mX, borel Conn] (fun x => restartResponseTestDual (z x).Aplus φ) ∧
      Measurable[mX, borel Conn] (fun x => (z x).Aminus φ) ∧
      Measurable[mX, borel V] (fun x => restartResponseTestDual (z x).Hplus φ) ∧
      Measurable[mX, borel V] (fun x => (z x).Hminus φ)) := by
  borelize Conn V
  let coords (s : RestartState S ϰ a ε₀ δ γ₀) :=
    (s.val.2, s.val.1.Aplus, s.val.1.Hplus, (fun φ : testFunctions => s.val.1.Aminus φ),
      (fun φ : testFunctions => s.val.1.Hminus φ))
  have hCoords : Measurable (fun x => coords (b x)) := (comap_measurable coords).comp hb
  have hAp (y : Torus2) : Measurable (fun x => (b x).val.1.Aplus y) :=
    (measurable_pi_apply y).comp hCoords.snd.fst
  have hHp (y : Torus2) : Measurable (fun x => (b x).val.1.Hplus y) :=
    (measurable_pi_apply y).comp hCoords.snd.snd.fst
  have hAj : Measurable (fun p : X × Torus2 => (b p.1).val.1.Aplus p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => (b x).val.1.Aplus y)
      (fun x => continuous_of_continuous_comp_torusProj (b x).property.2.1.continuous) hAp).comp
      measurable_swap
  have hHj : Measurable (fun p : X × Torus2 => (b p.1).val.1.Hplus p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => (b x).val.1.Hplus y)
      (fun x => continuous_of_continuous_comp_torusProj (b x).property.2.2.1.continuous) hHp).comp
      measurable_swap
  exact ⟨fun y => ⟨hAp y, hHp y⟩, fun φ =>
    ⟨measurable_restartResponseTestDual hAj φ,
      (measurable_pi_apply φ).comp hCoords.snd.snd.snd.fst,
      measurable_restartResponseTestDual hHj φ,
      (measurable_pi_apply φ).comp hCoords.snd.snd.snd.snd⟩⟩

/-- Internal (#95; Job 4/M2). The plus point evaluations, four distribution tests, energy,
and two rough norms are measurable on a measurable family of admissible states. -/
theorem measurable_restartState_observables_internal (S : YMHSetting n 𝔤 V)
    {γ₀ γ₁ a ϰ ε₀ δ : ℝ} (ha : 0 < a) (hκ : 0 < kappaOf ϰ)
    (hκ' : kappaOf ϰ < 1 / 2) (hε : ε₀ ∈ Ioc (0 : ℝ) 1) (hδ : 0 < δ)
    {X : Type*} [mX : MeasurableSpace X] (b : X → RestartState S ϰ a ε₀ δ γ₀)
    (hb : Measurable b) :
    let z := fun x => (b x).val.1
    (∀ y : Torus2,
      Measurable[mX, borel Conn] (fun x => (z x).Aplus y) ∧
      Measurable[mX, borel V] (fun x => (z x).Hplus y)) ∧
    (∀ φ : testFunctions,
      Measurable[mX, borel Conn] (fun x => restartResponseTestDual (z x).Aplus φ) ∧
      Measurable[mX, borel Conn] (fun x => (z x).Aminus φ) ∧
      Measurable[mX, borel V] (fun x => restartResponseTestDual (z x).Hplus φ) ∧
      Measurable[mX, borel V] (fun x => (z x).Hminus φ)) ∧
    Measurable (fun x => covEnergy S (rOf ϰ) γ₁ 3 (z x).Aplus (z x).Hplus) ∧
    Measurable (fun x => globalCovHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
      ε₀ δ (rOf ϰ) γ₀ (z x).Aplus (z x).Aminus) ∧
    Measurable (fun x => globalCovHolderNorm S (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
      ε₀ δ (rOf ϰ) γ₀ (z x).Aplus (z x).Hminus) := by
  dsimp only
  obtain ⟨hPoint, hTest⟩ := measurable_restartState_fields_internal b hb
  let z := fun x => (b x).val.1
  have hLittle (x : X) : (z x).Aminus ∈ negHolderSpace (-kappaOf ϰ) ∧
      (z x).Hminus ∈ negHolderSpace (-kappaOf ϰ) := by
    have hLevel : ((b x).val.2 : ℝ≥0∞) ^ a ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg ha.le (ENNReal.natCast_ne_top _)).ne
    exact ⟨mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
        (ne_top_of_le_ne_top hLevel (b x).property.2.2.2.1),
      mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
        (ne_top_of_le_ne_top hLevel (b x).property.2.2.2.2)⟩
  have hEnergy := measurable_ordinaryEndpointEnergy_internal S (rOf ϰ) γ₁ z
    (fun x => (b x).property.2.1)
    (fun x => continuous_of_continuous_comp_torusProj (b x).property.2.2.1.continuous) hPoint
  have hNorm := measurable_ordinaryEndpointRoughNorms_of_little_internal S (γ₀ := γ₀)
    hκ hκ' hε.1 hε.2 hδ z (fun x => (b x).property.2.1) (fun y => (hPoint y).1)
    (fun x => (hLittle x).1) (fun x => (hLittle x).2)
    (fun φ => (hTest φ).2.1) (fun φ => (hTest φ).2.2.2)
  exact ⟨hPoint, hTest, hEnergy, hNorm⟩

/-- Internal (#95; stopped tests). Every subset of the disagreement set is measurable in the
stopped σ-algebra by completeness at time zero. -/
private theorem measurable_stopped_of_ae_eq_internal {Ω E : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hcomplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    {f g : Ω → E} (hg : Measurable[hτ.measurableSpace] g) (hfg : f =ᵐ[P] g) :
    Measurable[hτ.measurableSpace] f := by
  let : MeasurableSpace Ω := hτ.measurableSpace
  intro s hs
  let N : Set Ω := {ω | f ω ≠ g ω}
  have hN : P N = 0 := ae_iff.mp hfg
  have hNull (t : Set Ω) (ht : t ⊆ N) : MeasurableSet t :=
    hτ.le_measurableSpace_of_const_le (i := 0) (fun _ => zero_le) t
      (hcomplete t (measure_mono_null ht hN))
  have hPreimage : f ⁻¹' s = (g ⁻¹' s \ N) ∪ (f ⁻¹' s ∩ N) := by
    ext ω
    by_cases h : f ω = g ω <;> simp [N, h]
  rw [hPreimage]
  exact ((hg hs).diff (hNull N Subset.rfl)).union (hNull _ inter_subset_right)

/-- Internal (#95; Job 4/M2). Almost-sure agreement with a measurable stopped state gives
measurability of all four stopped tests when the filtration contains all null sets at zero. -/
theorem measurable_stoppedRestartStateTests_internal (S : YMHSetting n 𝔤 V)
    {ϰ a ε₀ δ γ₀ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hcomplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (b : Ω → RestartState S ϰ a ε₀ δ γ₀) (hb : Measurable[hτ.measurableSpace] b)
    (Asmooth Arough : Ω → ℝ → TestDual Conn) (Φsmooth Φrough : Ω → ℝ → TestDual V)
    (hEnd : ∀ᵐ ω ∂P,
      let z := (b ω).val.1
      let t := ((τ ω).untopA : ℝ)
      IsRepresentedBy (Asmooth ω t) z.Aplus ∧ Arough ω t = z.Aminus ∧
      IsRepresentedBy (Φsmooth ω t) z.Hplus ∧ Φrough ω t = z.Hminus) :
    ∀ φ : testFunctions,
      Measurable[hτ.measurableSpace, borel Conn] (fun ω => Asmooth ω ((τ ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel Conn] (fun ω => Arough ω ((τ ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel V] (fun ω => Φsmooth ω ((τ ω).untopA : ℝ) φ) ∧
      Measurable[hτ.measurableSpace, borel V] (fun ω => Φrough ω ((τ ω).untopA : ℝ) φ) := by
  borelize Conn V
  have hTests := (measurable_restartState_fields_internal (mX := hτ.measurableSpace) b hb).2
  intro φ
  obtain ⟨hAs, hAr, hΦs, hΦr⟩ := hTests φ
  refine ⟨measurable_stopped_of_ae_eq_internal hτ hcomplete hAs (hEnd.mono fun ω h => ?_),
    measurable_stopped_of_ae_eq_internal hτ hcomplete hAr (hEnd.mono fun _ h => ?_),
    measurable_stopped_of_ae_eq_internal hτ hcomplete hΦs (hEnd.mono fun ω h => ?_),
    measurable_stopped_of_ae_eq_internal hτ hcomplete hΦr (hEnd.mono fun _ h => ?_)⟩
  · exact (h.1 φ).trans (((restartState_plus_isRepresentedBy_internal (b ω)).1 φ).symm)
  · exact congrArg (fun d : TestDual Conn => d φ) h.2.1
  · exact (h.2.2.1 φ).trans (((restartState_plus_isRepresentedBy_internal (b ω)).2 φ).symm)
  · exact congrArg (fun d : TestDual V => d φ) h.2.2.2

/-- Internal (#95; Job 6). Subtraction is bounded by the sum of the negative Hölder norms. -/
private theorem split_negHolderNorm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {u v : TestDual E}
    (hu : IsDistribution u) (hv : IsDistribution v) :
    negHolderNorm α (u - v) ≤ negHolderNorm α u + negHolderNorm α v := by
  rw [sub_eq_add_neg, ← negHolderNorm_neg α v]
  exact negHolderNorm_add_le_of_isDistribution hα hu hv.neg

/-- Internal (#95; Job 6). Subtract the smooth approximants in the little Hölder space. -/
private theorem split_sub_mem_negHolderSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} (hα : α < 0) {u v : TestDual E}
    (hu : u ∈ negHolderSpace α) (hv : v ∈ negHolderSpace α) :
    u - v ∈ negHolderSpace α := by
  obtain ⟨hu, f, a, ha, hA⟩ := hu
  obtain ⟨hv, g, b, hb, hB⟩ := hv
  have hf j := integrable_of_continuous_torus
    (continuous_of_continuous_comp_torusProj (ha j).1.continuous)
  have hg j := integrable_of_continuous_torus
    (continuous_of_continuous_comp_torusProj (hb j).1.continuous)
  refine ⟨hu.sub hv, f - g, a - b, fun j =>
    ⟨(ha j).1.sub (hb j).1, (ha j).2.sub (hb j).2 (hf j) (hg j)⟩, ?_⟩
  have hsum := hA.add hB
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro j
  change negHolderNorm α (u - v - (a j - b j)) ≤
    negHolderNorm α (u - a j) + negHolderNorm α (v - b j)
  rw [sub_sub_sub_comm]
  exact split_negHolderNorm_sub_le hα
    (hu.sub ((ha j).2.isDistribution (hf j))) (hv.sub ((hb j).2.isDistribution (hg j)))

/-- Internal (#95; Job 6). The two parts are bounded on the positive slab with its
terminal values included. -/
private theorem negHolderSlabParts_bounded_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} (hα : α < 0) {total smooth : ℝ → TestDual E}
    {p q : TestDual E}
    (hm : ∀ t ∈ Ioo (0 : ℝ) T,
      total t ∈ negHolderSpace α ∧ smooth t ∈ negHolderSpace α)
    (hp : p ∈ negHolderSpace α) (hq : q ∈ negHolderSpace α)
    (Btotal Bsmooth : ℝ≥0)
    (hb : ∀ t ∈ Ioo (0 : ℝ) T,
      negHolderNorm α (total t) ≤ (Btotal : ℝ≥0∞) ∧
        negHolderNorm α (smooth t) ≤ (Bsmooth : ℝ≥0∞)) :
    let plus : ℝ → TestDual E := fun t => if t = T then p else smooth t
    let minus : ℝ → TestDual E := fun t => if t = T then q else total t - smooth t
    (∀ t ∈ Ioc (0 : ℝ) T, plus t ∈ negHolderSpace α ∧ minus t ∈ negHolderSpace α) ∧
    ∃ Cp Cq : ℝ≥0, ∀ t ∈ Ioc (0 : ℝ) T,
      negHolderNorm α (plus t) ≤ (Cp : ℝ≥0∞) ∧
        negHolderNorm α (minus t) ≤ (Cq : ℝ≥0∞) := by
  have hpfin := negHolderNorm_ne_top_of_mem_negHolderSpace hα hp
  have hqfin := negHolderNorm_ne_top_of_mem_negHolderSpace hα hq
  dsimp only
  constructor
  · intro t ht
    by_cases he : t = T
    · simpa only [ite_eq_left he] using And.intro hp hq
    · obtain ⟨hUt, hSt⟩ := hm t ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
      simpa only [ite_eq_right he] using And.intro hSt (split_sub_mem_negHolderSpace hα hUt hSt)
  · refine ⟨max Bsmooth (negHolderNorm α p).toNNReal,
      max (Btotal + Bsmooth) (negHolderNorm α q).toNNReal, ?_⟩
    intro t ht
    by_cases he : t = T
    · simp only [ite_eq_left he]
      exact ⟨(ENNReal.coe_toNNReal hpfin).ge.trans (ENNReal.coe_le_coe.mpr (le_max_right _ _)),
        (ENNReal.coe_toNNReal hqfin).ge.trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))⟩
    · simp only [ite_eq_right he]
      have hi : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
      obtain ⟨hUt, hSt⟩ := hm t hi
      obtain ⟨hBtotal, hBsmooth⟩ := hb t hi
      refine ⟨hBsmooth.trans (ENNReal.coe_le_coe.mpr (le_max_left _ _)), ?_⟩
      calc
        negHolderNorm α (total t - smooth t) ≤
            negHolderNorm α (total t) + negHolderNorm α (smooth t) :=
          split_negHolderNorm_sub_le hα hUt.1 hSt.1
        _ ≤ ((Btotal : ℝ≥0∞) + (Bsmooth : ℝ≥0∞)) := add_le_add hBtotal hBsmooth
        _ ≤ (↑(max (Btotal + Bsmooth) (negHolderNorm α q).toNNReal) : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]
          exact ENNReal.coe_le_coe.mpr (le_max_left _ _)

/-- Internal (#95; Job 6). Admissibility gives little Hölder membership of
all four terminal parts. -/
private theorem restartState_parts_mem_negHolder_internal
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (ha : 0 ≤ a) (hκ : 0 < kappaOf ϰ) (b : RestartState S ϰ a ε δ γ₀) :
    let z := b.val.1
    restartResponseTestDual z.Aplus ∈ negHolderSpace (-kappaOf ϰ) ∧
      z.Aminus ∈ negHolderSpace (-kappaOf ϰ) ∧
      restartResponseTestDual z.Hplus ∈ negHolderSpace (-kappaOf ϰ) ∧
      z.Hminus ∈ negHolderSpace (-kappaOf ϰ) := by
  have hLevel : (b.val.2 : ℝ≥0∞) ^ a ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg ha (ENNReal.natCast_ne_top _)).ne
  obtain ⟨hA, hH⟩ := restartState_plus_isRepresentedBy_internal b
  let fA : C(Torus2, Conn) := ⟨b.val.1.Aplus,
    continuous_of_continuous_comp_torusProj b.property.2.1.continuous⟩
  let fH : C(Torus2, V) := ⟨b.val.1.Hplus,
    continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous⟩
  exact ⟨hA.mem_negHolderSpace (neg_neg_of_pos hκ) fA,
    mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
      (ne_top_of_le_ne_top hLevel b.property.2.2.2.1),
    hH.mem_negHolderSpace (neg_neg_of_pos hκ) fH,
    mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
      (ne_top_of_le_ne_top hLevel b.property.2.2.2.2)⟩

/-- Internal (#95; Job 6). A constant fallback preserves the almost-sure path
and provides local bounds at every outcome. -/
private theorem nullModification_const_isLocBddNegHolder_internal
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {α : ℝ} (hα : α < 0)
    {good : Ω → Prop} {X : Ω → ℝ → TestDual E} {x₀ : TestDual E}
    (hx₀ : x₀ ∈ negHolderSpace α) (hgood : ∀ᵐ ω ∂P, good ω)
    (hX : ∀ ω, good ω → IsLocBddNegHolder α (X ω)) :
    (∀ ω, IsLocBddNegHolder α (nullModification good (fun _ => x₀) X ω)) ∧
      nullModification good (fun _ => x₀) X =ᵐ[P] X := by
  have hc : IsLocBddNegHolder α (fun _ => x₀) :=
    ⟨fun _ _ => hx₀, fun _ => (iSup₂_le fun _ _ => le_rfl).trans_lt
      (lt_top_iff_ne_top.mpr (negHolderNorm_ne_top_of_mem_negHolderSpace hα hx₀))⟩
  exact ⟨nullModification_path hX hc, nullModification_ae_eq hgood⟩

/-- Internal (#95; Job 6). Membership and a uniform norm bound on a relative slab. -/
private def BoundedSplitSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (T : ℝ≥0) (u : ℝ≥0 → TestDual E) : Prop :=
  (∀ s ∈ Ioc 0 T, u s ∈ negHolderSpace α) ∧
    ∃ C : ℝ≥0, ∀ s ∈ Ioc 0 T, negHolderNorm α (u s) ≤ (C : ℝ≥0∞)

/-- Internal (#95; Job 6). Read the bounds for the terminal-value patch at the
nonnegative elapsed times of the split. -/
private theorem boundedSplitSlab_pair_of_closedTraces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℝ} {T : ℝ≥0} (hα : α < 0) {total smooth : ℝ → TestDual E}
    (hTotal : IsContNegHolderOn α (Icc 0 (T : ℝ)) total)
    (hSmooth : IsContNegHolderOn α (Icc 0 (T : ℝ)) smooth)
    {plus minus : ℝ≥0 → TestDual E}
    (hp : plus T ∈ negHolderSpace α) (hq : minus T ∈ negHolderSpace α)
    (hInterior : ∀ s ∈ Ioo 0 T, plus s = smooth s ∧ minus s = total s - smooth s)
    (hBound : ∀ {u : ℝ → TestDual E}, IsContNegHolderOn α (Icc 0 (T : ℝ)) u →
      ∃ C : ℝ≥0, ∀ t ∈ Icc 0 (T : ℝ), negHolderNorm α (u t) ≤ (C : ℝ≥0∞)) :
    BoundedSplitSlab α T plus ∧ BoundedSplitSlab α T minus := by
  obtain ⟨Btotal, hBtotal⟩ := hBound hTotal
  obtain ⟨Bsmooth, hBsmooth⟩ := hBound hSmooth
  obtain ⟨hmem, Cp, Cq, hbdd⟩ := negHolderSlabParts_bounded_internal hα
    (fun t ht => ⟨hTotal.1 t ⟨ht.1.le, ht.2.le⟩, hSmooth.1 t ⟨ht.1.le, ht.2.le⟩⟩)
    hp hq Btotal Bsmooth (fun t ht => ⟨hBtotal t ⟨ht.1.le, ht.2.le⟩,
      hBsmooth t ⟨ht.1.le, ht.2.le⟩⟩)
  have hEq (s : ℝ≥0) (hs : s ∈ Ioc 0 T) :
      (if (s : ℝ) = T then plus T else smooth s) = plus s ∧
        (if (s : ℝ) = T then minus T else total s - smooth s) = minus s := by
    rcases hs.2.eq_or_lt with he | he
    · subst s
      simp
    · have hne : (s : ℝ) ≠ (T : ℝ) := (NNReal.coe_lt_coe.mpr he).ne
      obtain ⟨hP, hQ⟩ := hInterior s ⟨hs.1, he⟩
      simpa only [ite_eq_right hne] using And.intro hP.symm hQ.symm
  refine ⟨⟨fun s hs => ?_, Cp, fun s hs => ?_⟩, ⟨fun s hs => ?_, Cq, fun s hs => ?_⟩⟩
  · exact (hEq s hs).1 ▸ (hmem s ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩).1
  · exact (hEq s hs).1 ▸ (hbdd s ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩).1
  · exact (hEq s hs).2 ▸ (hmem s ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩).2
  · exact (hEq s hs).2 ▸ (hbdd s ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩).2

/-- Internal (#95; Job 6). The literal relative split gives the four slab paths
by evaluation at elapsed nonnegative time. -/
private noncomputable def glueRelativeSplitSlabs
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℕ → Ω → WithTop ℝ≥0) (x₀ : TestDual E)
    (v : ℕ → Ω → ℝ≥0 → TestDual E) (ω : Ω) (t : ℝ) : TestDual E :=
  glueStoppedSlabs θ (fun _ => x₀)
    (fun m s p => v m p.1 (s - (θ m p.1).untopD 0)) 0 t.toNNReal ω

/-- Internal (#95; Job 6). Translate between the real slab and its nonnegative
elapsed times. -/
private theorem split_elapsed_mem_Ioc {r s T : ℝ≥0} {t : ℝ}
    (hinc : (s : ℝ) - (r : ℝ) = T) (ht : t ∈ Ioc (r : ℝ) (s : ℝ)) :
    (t - (r : ℝ)).toNNReal ∈ Ioc 0 T := by
  have hpos : 0 < t - (r : ℝ) := sub_pos.mpr ht.1
  refine ⟨Real.toNNReal_pos.mpr hpos, NNReal.coe_le_coe.mp ?_⟩
  rw [Real.coe_toNNReal _ hpos.le, ← hinc]
  exact sub_le_sub_right ht.2 _

/-- Internal (#95; Job 6). Uniform slab bounds pass to local bounds on the
physical path of one component. -/
private theorem glueRelativeSplitSlabs_isLocBdd
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {θ : ℕ → Ω → WithTop ℝ≥0} {x₀ : TestDual E}
    {v : ℕ → Ω → ℝ≥0 → TestDual E} {ω : Ω} {e d : ℕ → ℝ≥0} {α : ℝ}
    (hα : α < 0) (hx₀ : x₀ ∈ negHolderSpace α) (he : StrictMono e)
    (hzero : e 0 = 0) (hcof : ∀ r : ℝ≥0, ∃ m, r ≤ e m)
    (hθ : ∀ m, θ m ω = (e m : WithTop ℝ≥0))
    (hinc : ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) = d m)
    (hv : ∀ m, BoundedSplitSlab α (d m) (v m ω)) :
    IsLocBddNegHolder α (glueRelativeSplitSlabs θ x₀ v ω) := by
  unfold glueRelativeSplitSlabs
  refine glueStoppedSlabs_toNNReal_isLocBddNegHolder hα
    (v := fun m t => v m ω (t - (e m : ℝ)).toNNReal) he hzero hcof hθ
    (fun m s hs => ?_) hx₀ (fun m t ht => (hv m).1 _ (split_elapsed_mem_Ioc (hinc m) ht))
    (fun m => ?_)
  · have hle : e m ≤ s := (WithTop.coe_lt_coe.mp (hθ m ▸ hs.1)).le
    rw [hθ, WithTop.untopD_coe, ← NNReal.coe_sub hle, Real.toNNReal_coe]
  · obtain ⟨C, hC⟩ := (hv m).2
    exact ⟨C, fun t ht => hC _ (split_elapsed_mem_Ioc (hinc m) ht)⟩

/-- Internal (#95; Job 6). Readback on each closed-right slab holds on the
finite strictly increasing clock. -/
private theorem glueRelativeSplitSlabs_read
    {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℕ → Ω → WithTop ℝ≥0} {x₀ : TestDual E}
    {v : ℕ → Ω → ℝ≥0 → TestDual E} {ω : Ω} {e d : ℕ → ℝ≥0}
    (he : StrictMono e) (hθ : ∀ m, θ m ω = (e m : WithTop ℝ≥0))
    (hinc : ∀ m, (e (m + 1) : ℝ) - (e m : ℝ) = d m)
    (m : ℕ) (s : ℝ≥0) (hs : s ∈ Ioc 0 (d m)) :
    glueRelativeSplitSlabs θ x₀ v ω ((e m : ℝ) + (s : ℝ)) = v m ω s := by
  have ht : (e m : ℝ) + (s : ℝ) ∈ Ioc (e m : ℝ) (e (m + 1) : ℝ) := by
    have hpos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
    have hle : (s : ℝ) ≤ (d m : ℝ) := NNReal.coe_le_coe.mpr hs.2
    rw [← hinc m] at hle
    exact ⟨by linarith, by linarith⟩
  unfold glueRelativeSplitSlabs
  rw [glueStoppedSlabs_toNNReal_eq_of_mem_Ioc he hθ
    (v := fun m t => v m ω (t - (e m : ℝ)).toNNReal) (fun m t ht => ?_) ht]
  · rw [add_sub_cancel_left, Real.toNNReal_coe]
  · have hle : e m ≤ t := (WithTop.coe_lt_coe.mp (hθ m ▸ ht.1)).le
    rw [hθ, WithTop.untopD_coe, ← NNReal.coe_sub hle, Real.toNNReal_coe]

/-- Internal (#95; Job 6). Slice an integrable torus field from the prepared
positive-time cylinder. -/
private theorem split_integrable_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → Torus2 → E}
    (hf : ContinuousOn (Function.uncurry f) (Ioc (0 : ℝ) T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) T) : Integrable (f s) := by
  apply integrable_of_continuous_torus
  exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
    (fun y => ⟨hs, mem_univ y⟩))

/-- Internal (#95; Job 6). Both ordinary plus fields are integrable at
each positive slice of the closed step. -/
private theorem closedStep_plus_integrable
    {S : YMHSetting n 𝔤 V} {ϰ T : ℝ} {cap : ℝ≥0}
    {z : Split 𝔤 V} {d : Prepared S} {u : StepPath S}
    {χ ρ : ℝ → ℝ} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    (hcap : T ≤ (cap : ℝ)) (hprep : IsPrepared S ϰ cap z d)
    (hclosed : IsClosedStep S ϰ T χ ρ d w u) :
    ∀ s ∈ Ioc (0 : ℝ) T, Integrable (u.state s).Aplus ∧ Integrable (u.state s).Hplus := by
  obtain ⟨_, _, _, _, _, _, _, _, hFlow, _, _, _, hSol, _, _, _⟩ := hprep
  have hContA := (continuousOn_torus_slab_of_lift
    (f := Function.uncurry d.B) hFlow.1.2.1.1.continuousOn).add
    (continuousOn_torus_slab_of_lift (f := Function.uncurry d.C) hSol.2.1.1.continuousOn)
  have hContH := continuousOn_torus_slab_of_lift
    (f := Function.uncurry d.H) hSol.2.2.1.1.continuousOn
  intro s hs
  have hSlice := hclosed.2.2.2.2.2.2.2 s hs
  rw [hSlice.1, hSlice.2.1]
  exact ⟨split_integrable_slice (f := d.B + d.C) hContA ⟨hs.1, hs.2.trans hcap⟩,
    split_integrable_slice hContH ⟨hs.1, hs.2.trans hcap⟩⟩

/-- Internal (#95; Job 6). A represented ordinary plus field identifies
both parts with the trace and the complementary difference. -/
private theorem representedSplit_matches_trace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2 → E} {total rough trace : TestDual E}
    (hf : Integrable f) (hpart : IsRepresentedBy (total - rough) f)
    (htrace : IsRepresentedBy trace f) :
    restartResponseTestDual f = trace ∧ rough = total - trace := by
  refine ⟨(isRepresentedBy_restartResponseTestDual hf).testDual_eq htrace, ?_⟩
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp (hpart.testDual_eq htrace)).symm

/-- Internal (#95; Job 6). At the endpoint the transfer identity reconstructs
the two totals from the next admissible state. -/
private theorem modifiedSplitAt_endpoint_total
    {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) (τ : ℝ≥0)
    (hAint : Integrable ((D.base.path i).state τ).Aplus)
    (hArep : IsRepresentedBy ((D.base.path i).A τ - ((D.base.path i).state τ).Aminus)
      ((D.base.path i).state τ).Aplus)
    (hHrep : IsRepresentedBy ((D.base.path i).H τ - ((D.base.path i).state τ).Hminus)
      ((D.base.path i).state τ).Hplus)
    {b : RestartState S ϰ a ε δ γ₀} (hb : b.val.1 = modifiedSplitAt D k i τ) :
    (D.base.path i).A τ = restartResponseTestDual b.val.1.Aplus + b.val.1.Aminus ∧
      (D.base.path i).H τ = restartResponseTestDual b.val.1.Hplus + b.val.1.Hminus := by
  have hReps := modifiedSplitAt_represents_total_sub_internal D k i τ hAint hArep hHrep
  dsimp only at hReps
  rw [← hb] at hReps
  obtain ⟨hAend, hHend⟩ := restartState_plus_isRepresentedBy_internal b
  exact ⟨sub_eq_iff_eq_add.mp (hReps.1.testDual_eq hAend),
    sub_eq_iff_eq_add.mp (hReps.2.testDual_eq hHend)⟩

/-- Internal (#95; Job 6). The ordinary closed traces bound the interior
parts, and the next admissible state supplies the terminal ones. -/
private theorem modifiedSplitAt_bounded_and_endpoint
    {S : YMHSetting n 𝔤 V} {C₀ ϰ a ε δ γ₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hκ : 0 < kappaOf ϰ)
    (hκsmall : 2 * kappaOf ϰ < 1 / 2) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (i : Input S ϰ a ε δ γ₀) {τ : ℝ≥0}
    (hτ : 0 < τ) (hcap : τ ≤ stateCap S ϰ a ε δ γ₀ i.1)
    {χ ρ : ℝ → ℝ} {w : ℝ → TestDual (NoiseSpace 𝔤 V)}
    (hclosed : IsClosedStep S ϰ τ χ ρ (D.base.plan i.1) w (D.base.path i))
    (hprep : IsCapPreparation S C₀ ϰ (stateCap S ϰ a ε δ γ₀ i.1) i.1.val.1
      (D.base.plan i.1) (D.base.continuation i.1))
    (hslab : PreparedSlabBounds S C₀ ϰ a γ₀ (stateCap S ϰ a ε δ γ₀ i.1) i.1.val.1
      (D.base.plan i.1))
    {b : RestartState S ϰ a ε δ γ₀} (hb : b.val.1 = modifiedSplitAt D k i τ) :
    let α := -kappaOf ϰ
    let z := modifiedSplitAt D k i
    BoundedSplitSlab α τ (fun s => restartResponseTestDual (z s).Aplus) ∧
      BoundedSplitSlab α τ (fun s => (z s).Aminus) ∧
      BoundedSplitSlab α τ (fun s => restartResponseTestDual (z s).Hplus) ∧
      BoundedSplitSlab α τ (fun s => (z s).Hminus) ∧
      (D.base.path i).A τ = restartResponseTestDual b.val.1.Aplus + b.val.1.Aminus ∧
      (D.base.path i).H τ = restartResponseTestDual b.val.1.Hplus + b.val.1.Hminus := by
  have hα := neg_lt_zero.mpr hκ
  have hτR : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hcapR : (τ : ℝ) ≤ (stateCap S ϰ a ε δ γ₀ i.1 : ℝ) := NNReal.coe_le_coe.mpr hcap
  have hτ₁ := hcapR.trans ((ordinaryRestart_cap_le_epsilon_internal hε.1.le i.1).trans hε.2)
  obtain ⟨Bdet, Hdet, hBdet, _, hHdet, _, hRep⟩ :=
    preparedSmoothParts_have_closedTraces_internal S hC₀ hκ hκsmall hτR hcapR hτ₁ hprep hslab
  have hInt := closedStep_plus_integrable hcapR hprep.1 hclosed
  obtain ⟨_, _, _, hTotalA, hTotalH, _, _, hState⟩ := hclosed
  have hInterior (s : ℝ≥0) (hs : s ∈ Ioo 0 τ) :
      modifiedSplitAt D k i s = (D.base.path i).state s := by
    unfold modifiedSplitAt
    simp only [ne_of_lt (hs.2.trans_le hcap : s < stateCap S ϰ a ε δ γ₀ i.1),
      false_and, and_false, ite_false]
  have hEqA (s : ℝ≥0) (hs : s ∈ Ioo 0 τ) :
      restartResponseTestDual (modifiedSplitAt D k i s).Aplus = Bdet s ∧
        (modifiedSplitAt D k i s).Aminus = (D.base.path i).A s - Bdet s := by
    rw [hInterior s hs]
    have hsr : (s : ℝ) ∈ Ioc (0 : ℝ) (τ : ℝ) :=
      ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2.le⟩
    obtain ⟨hPlus, _, hRepresented, _⟩ := hState s hsr
    have hB : IsRepresentedBy (Bdet s) ((D.base.path i).state s).Aplus :=
      hPlus.symm ▸ (hRep s hsr).1
    exact representedSplit_matches_trace (hInt s hsr).1 hRepresented hB
  have hEqH (s : ℝ≥0) (hs : s ∈ Ioo 0 τ) :
      restartResponseTestDual (modifiedSplitAt D k i s).Hplus = Hdet s ∧
        (modifiedSplitAt D k i s).Hminus = (D.base.path i).H s - Hdet s := by
    rw [hInterior s hs]
    have hsr : (s : ℝ) ∈ Ioc (0 : ℝ) (τ : ℝ) :=
      ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2.le⟩
    obtain ⟨_, hPlus, _, hRepresented⟩ := hState s hsr
    have hH : IsRepresentedBy (Hdet s) ((D.base.path i).state s).Hplus :=
      hPlus.symm ▸ (hRep s hsr).2
    exact representedSplit_matches_trace (hInt s hsr).2 hRepresented hH
  obtain ⟨hpA, hqA, hpH, hqH⟩ := restartState_parts_mem_negHolder_internal ha hκ b
  rw [hb] at hpA hqA hpH hqH
  have hBoundsA := boundedSplitSlab_pair_of_closedTraces (E := Conn) (T := τ)
    (total := (D.base.path i).A) (smooth := Bdet)
    (plus := fun s => restartResponseTestDual (modifiedSplitAt D k i s).Aplus)
    (minus := fun s => (modifiedSplitAt D k i s).Aminus)
    hα hTotalA hBdet hpA hqA hEqA (exists_nnreal_bound_of_isContNegHolderOn_Icc_internal hα)
  have hBoundsH := boundedSplitSlab_pair_of_closedTraces (E := V) (T := τ)
    (total := (D.base.path i).H) (smooth := Hdet)
    (plus := fun s => restartResponseTestDual (modifiedSplitAt D k i s).Hplus)
    (minus := fun s => (modifiedSplitAt D k i s).Hminus)
    hα hTotalH hHdet hpH hqH hEqH (exists_nnreal_bound_of_isContNegHolderOn_Icc_internal hα)
  have hτmem : (τ : ℝ) ∈ Ioc (0 : ℝ) (τ : ℝ) := ⟨hτR, le_rfl⟩
  exact ⟨hBoundsA.1, hBoundsA.2, hBoundsH.1, hBoundsH.2,
    modifiedSplitAt_endpoint_total D k i τ
      (hInt τ hτmem).1 (hState τ hτmem).2.2.1 (hState τ hτmem).2.2.2 hb⟩

section ModifiedSplit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

/-- Internal four-part pasting on the same physical clock and total paths.
IsSmoothRoughSplit includes the four local bounds and stopped-test measurability.
The slab identity names the actual modified split through each right endpoint. -/
theorem exists_smoothRoughSplit_of_modifiedTimeSteps_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε δ γ₀ C₀ Krough : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : 0 < a)
    (hκ : 0 < kappaOf ϰ) (hκsmall : 2 * kappaOf ϰ < 1 / 2)
    (hε : ε ∈ Ioc (0 : ℝ) 1)
    (χ ρ : ℝ → ℝ) (P : Measure Ω) (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V))
    (hcomplete : ∀ N : Set Ω, P N = 0 → MeasurableSet[𝓕 0] N)
    (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V)
    (hA₀ : A₀ ∈ negHolderSpace (-kappaOf ϰ))
    (hΦ₀ : Φ₀ ∈ negHolderSpace (-kappaOf ϰ))
    (b₀ : Ω → RestartState S ϰ a ε δ γ₀)
    (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (hRun : modifiedTimeSteps C₀ Krough χ ρ P W b₀ D k R)
    (hdiv : ∀ᵐ ω ∂P, Tendsto (fun m => R.t m ω) atTop (𝓝 ⊤))
    (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (hread : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ Ioc (0 : ℝ) (R.tau D W (m + 1) ω),
      A ω (R.tReal m ω + s) = (D.base.path (R.runInput W m ω)).A s ∧
      Φ ω (R.tReal m ω + s) = (D.base.path (R.runInput W m ω)).H s) :
    ∃ (Asmooth Arough : Ω → ℝ → TestDual (OneFormVal 𝔤))
      (Φsmooth Φrough : Ω → ℝ → TestDual V)
      (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V),
      IsSmoothRoughSplit (kappaOf ϰ) 𝓕 P A Φ R.t Asmooth Arough Φsmooth Φrough fA fΦ ∧
      (∀ ω m, fA ω m = (R.state m ω).val.1.Aplus ∧
        fΦ ω m = (R.state m ω).val.1.Hplus) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ Ioc (0 : ℝ≥0) (R.tauNN D W (m + 1) ω),
        let t := R.tReal m ω + (s : ℝ)
        let z := modifiedSplitAt D k (R.runInput W m ω) s
        Asmooth ω t = restartResponseTestDual z.Aplus ∧ Arough ω t = z.Aminus ∧
          Φsmooth ω t = restartResponseTestDual z.Hplus ∧ Φrough ω t = z.Hminus) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
        let z := (R.state m ω).val.1
        let t := ((R.t m ω).untopA : ℝ)
        IsRepresentedBy (Asmooth ω t) z.Aplus ∧ Arough ω t = z.Aminus ∧
          IsRepresentedBy (Φsmooth ω t) z.Hplus ∧ Φrough ω t = z.Hminus := by
  let e (ω : Ω) (m : ℕ) : ℝ≥0 := (R.t m ω).untopD 0
  let d (ω : Ω) (m : ℕ) : ℝ≥0 := R.tauNN D W (m + 1) ω
  have hSteps : ∀ m, ∀ᵐ ω ∂P, modifiedRunStepData D k χ ρ W R m ω :=
    hRun.1.2.2.2.2
  have hFinite := stoppedClock_eq_coe_untopD_internal R.t (fun m ω => d ω m)
    (congrFun hRun.1.1) hRun.1.2.2.1
  obtain ⟨_, hClock⟩ := stoppedClock_of_positive_durations_internal P R.t
    (fun m ω => d ω m) (congrFun hRun.1.1) hRun.1.2.2.1
    (fun m => (hSteps m).mono fun _ h => h.1) hdiv
  let good (ω : Ω) :=
    (StrictMono (e ω) ∧ e ω 0 = 0 ∧ (∀ r : ℝ≥0, ∃ m, r ≤ e ω m) ∧
      ∀ m, (e ω (m + 1) : ℝ) - (e ω m : ℝ) = (d ω m : ℝ)) ∧
    ∀ m, modifiedRunStepData D k χ ρ W R m ω
  have hGood : ∀ᵐ ω ∂P, good ω := hClock.and (ae_all_iff.mpr hSteps)
  let rel (m : ℕ) (ω : Ω) := modifiedSplitAt D k (R.runInput W m ω)
  let vAs (m : ℕ) (ω : Ω) (s : ℝ≥0) := restartResponseTestDual (rel m ω s).Aplus
  let vAr (m : ℕ) (ω : Ω) (s : ℝ≥0) := (rel m ω s).Aminus
  let vHs (m : ℕ) (ω : Ω) (s : ℝ≥0) := restartResponseTestDual (rel m ω s).Hplus
  let vHr (m : ℕ) (ω : Ω) (s : ℝ≥0) := (rel m ω s).Hminus
  have hNext {ω : Ω} {m : ℕ} (hs : modifiedRunStepData D k χ ρ W R m ω) :
      (R.state (m + 1) ω).val.1 = rel m ω (d ω m) := by
    obtain ⟨_, _, _, _, _, _, _, _, hNext, hSplit, _, _⟩ := hs
    rw [hNext, hSplit]
  have hSlabs {ω : Ω} (hω : good ω) (m : ℕ) :
      BoundedSplitSlab (-kappaOf ϰ) (d ω m) (vAs m ω) ∧
      BoundedSplitSlab (-kappaOf ϰ) (d ω m) (vAr m ω) ∧
      BoundedSplitSlab (-kappaOf ϰ) (d ω m) (vHs m ω) ∧
      BoundedSplitSlab (-kappaOf ϰ) (d ω m) (vHr m ω) ∧
      (D.base.path (R.runInput W m ω)).A (d ω m) =
        restartResponseTestDual (R.state (m + 1) ω).val.1.Aplus +
          (R.state (m + 1) ω).val.1.Aminus ∧
      (D.base.path (R.runInput W m ω)).H (d ω m) =
        restartResponseTestDual (R.state (m + 1) ω).val.1.Hplus +
          (R.state (m + 1) ω).val.1.Hminus := by
    have hs := hω.2 m
    obtain ⟨hp, hcap, _, _, hc, _, _, _, _, _, _, _⟩ := hs
    have hPrep := hRun.2.2.2.2 (R.state m ω)
    exact modifiedSplitAt_bounded_and_endpoint hC₀ ha.le hκ hκsmall hε
      D k (R.runInput W m ω) hp hcap hc hPrep.1 hPrep.2.1 (hNext (hω.2 m))
  have hα := neg_lt_zero.mpr hκ
  have hZeroA : (0 : TestDual Conn) ∈ negHolderSpace (-kappaOf ϰ) := by
    simpa only [map_zero] using
      torusContinuousTestDual_mem_negHolderSpace hα (0 : C(Torus2, Conn))
  have hZeroH : (0 : TestDual V) ∈ negHolderSpace (-kappaOf ϰ) := by
    simpa only [map_zero] using
      torusContinuousTestDual_mem_negHolderSpace hα (0 : C(Torus2, V))
  let As := nullModification good (fun _ => 0) (glueRelativeSplitSlabs R.t 0 vAs)
  let Ar := nullModification good (fun _ => A₀) (glueRelativeSplitSlabs R.t A₀ vAr)
  let Hs := nullModification good (fun _ => 0) (glueRelativeSplitSlabs R.t 0 vHs)
  let Hr := nullModification good (fun _ => Φ₀) (glueRelativeSplitSlabs R.t Φ₀ vHr)
  have hPatchAs := nullModification_const_isLocBddNegHolder_internal hα hZeroA hGood
    (fun ω hω => glueRelativeSplitSlabs_isLocBdd (θ := R.t) (v := vAs)
      hα hZeroA hω.1.1 hω.1.2.1 hω.1.2.2.1
      (hFinite ω) hω.1.2.2.2 (fun m => (hSlabs hω m).1))
  have hPatchAr := nullModification_const_isLocBddNegHolder_internal hα hA₀ hGood
    (fun ω hω => glueRelativeSplitSlabs_isLocBdd (θ := R.t) (v := vAr)
      hα hA₀ hω.1.1 hω.1.2.1 hω.1.2.2.1
      (hFinite ω) hω.1.2.2.2 (fun m => (hSlabs hω m).2.1))
  have hPatchHs := nullModification_const_isLocBddNegHolder_internal hα hZeroH hGood
    (fun ω hω => glueRelativeSplitSlabs_isLocBdd (θ := R.t) (v := vHs)
      hα hZeroH hω.1.1 hω.1.2.1 hω.1.2.2.1
      (hFinite ω) hω.1.2.2.2 (fun m => (hSlabs hω m).2.2.1))
  have hPatchHr := nullModification_const_isLocBddNegHolder_internal hα hΦ₀ hGood
    (fun ω hω => glueRelativeSplitSlabs_isLocBdd (θ := R.t) (v := vHr)
      hα hΦ₀ hω.1.1 hω.1.2.1 hω.1.2.2.1
      (hFinite ω) hω.1.2.2.2 (fun m => (hSlabs hω m).2.2.2.1))
  have hSlabRead : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ Ioc (0 : ℝ≥0) (d ω m),
      let t := R.tReal m ω + (s : ℝ)
      As ω t = vAs m ω s ∧ Ar ω t = vAr m ω s ∧
        Hs ω t = vHs m ω s ∧ Hr ω t = vHr m ω s := by
    filter_upwards [hGood, hPatchAs.2, hPatchAr.2, hPatchHs.2, hPatchHr.2]
      with ω hω hAs hAr hHs hHr
    intro m s hs
    change As ω _ = _ ∧ Ar ω _ = _ ∧ Hs ω _ = _ ∧ Hr ω _ = _
    exact ⟨(congrFun hAs _).trans
        (glueRelativeSplitSlabs_read hω.1.1 (hFinite ω) hω.1.2.2.2 m s hs),
      (congrFun hAr _).trans
        (glueRelativeSplitSlabs_read hω.1.1 (hFinite ω) hω.1.2.2.2 m s hs),
      (congrFun hHs _).trans
        (glueRelativeSplitSlabs_read hω.1.1 (hFinite ω) hω.1.2.2.2 m s hs),
      (congrFun hHr _).trans
        (glueRelativeSplitSlabs_read hω.1.1 (hFinite ω) hω.1.2.2.2 m s hs)⟩
  have hEndpointTime (ω : Ω) (m : ℕ) (hω : good ω) :
      R.tReal m ω + (d ω m : ℝ) = ((R.t (m + 1) ω).untopA : ℝ) := by
    change (e ω m : ℝ) + (d ω m : ℝ) = _
    rw [hFinite ω (m + 1), WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    change (e ω m : ℝ) + (d ω m : ℝ) = (e ω (m + 1) : ℝ)
    linarith [hω.1.2.2.2 m]
  have hEnd : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      let z := (R.state m ω).val.1
      let t := ((R.t m ω).untopA : ℝ)
      IsRepresentedBy (As ω t) z.Aplus ∧ Ar ω t = z.Aminus ∧
        IsRepresentedBy (Hs ω t) z.Hplus ∧ Hr ω t = z.Hminus := by
    filter_upwards [hGood, hSlabRead] with ω hω hreadSlab
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hAtEnd := hreadSlab j (d ω j) ⟨(hω.2 j).1, le_rfl⟩
    change As ω _ = restartResponseTestDual (rel j ω (d ω j)).Aplus ∧
      Ar ω _ = (rel j ω (d ω j)).Aminus ∧
      Hs ω _ = restartResponseTestDual (rel j ω (d ω j)).Hplus ∧
      Hr ω _ = (rel j ω (d ω j)).Hminus at hAtEnd
    rw [hEndpointTime ω j hω, ← hNext (hω.2 j)] at hAtEnd
    obtain ⟨hA, hH⟩ := restartState_plus_isRepresentedBy_internal (R.state (j + 1) ω)
    exact ⟨hAtEnd.1.symm ▸ hA, hAtEnd.2.1, hAtEnd.2.2.1.symm ▸ hH, hAtEnd.2.2.2⟩
  refine ⟨As, Ar, Hs, Hr, fun ω m => (R.state m ω).val.1.Aplus,
    fun ω m => (R.state m ω).val.1.Hplus, ?_, fun _ _ => ⟨rfl, rfl⟩, hSlabRead, hEnd⟩
  refine ⟨.of_forall fun ω => ⟨hPatchAs.1 ω, hPatchAr.1 ω, hPatchHs.1 ω, hPatchHr.1 ω⟩,
    ?_, ?_⟩
  · intro m hm hτ
    exact measurable_stoppedRestartStateTests_internal S P hτ hcomplete (R.state m)
      (hRun.1.2.2.2.1 m).1 As Ar Hs Hr (hEnd.mono fun _ h => h m hm)
  · filter_upwards [hGood, hread, hEnd] with ω hω hreadTotal hEnds
    intro m hm s hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have ht : (R.t (j + 1) ω).untopA = s := by
      rw [hs, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    obtain ⟨hAs, hAr, hHs, hHr⟩ := hEnds (j + 1) hm
    rw [ht] at hAs hAr hHs hHr
    have hPos : (0 : ℝ) < (d ω j : ℝ) := NNReal.coe_pos.mpr (hω.2 j).1
    obtain ⟨hA, hH⟩ := hreadTotal j (d ω j) ⟨hPos, le_rfl⟩
    rw [hEndpointTime ω j hω, ht] at hA hH
    obtain ⟨hAend, hHend⟩ := restartState_plus_isRepresentedBy_internal (R.state (j + 1) ω)
    have hTotals := (hSlabs hω j).2.2.2.2
    exact ⟨(hA.trans hTotals.1).trans (congrArg₂ (· + ·) (hAend.testDual_eq hAs) hAr.symm),
      (hH.trans hTotals.2).trans (congrArg₂ (· + ·) (hHend.testDual_eq hHs) hHr.symm),
      (R.state (j + 1) ω).property.2.1, (R.state (j + 1) ω).property.2.2.1, hAs, hHs⟩

end ModifiedSplit

section EndpointTransport

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#95; M5). The four stopped coordinates recover the indexed split
almost surely at each positive index. -/
private theorem indexedStoppedSplit_ae_eq_internal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : ℕ → Ω → WithTop ℝ≥0) (z : ℕ → Ω → Split 𝔤 V)
    (Arough : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φrough : Ω → ℝ → TestDual V)
    (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V)
    (hplus : ∀ ω m, fA ω m = (z m ω).Aplus ∧ fΦ ω m = (z m ω).Hplus)
    (hrough : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      Arough ω ((θ m ω).untopA : ℝ) = (z m ω).Aminus ∧
      Φrough ω ((θ m ω).untopA : ℝ) = (z m ω).Hminus) :
    ∀ m : ℕ, 1 ≤ m →
      (fun ω => (⟨fA ω m, fΦ ω m, Arough ω ((θ m ω).untopA : ℝ),
        Φrough ω ((θ m ω).untopA : ℝ)⟩ : Split 𝔤 V)) =ᵐ[P] z m := by
  intro m hm
  filter_upwards [hrough] with ω hω
  obtain ⟨hA, hΦ⟩ := hplus ω m
  obtain ⟨hAr, hΦr⟩ := hω m hm
  change (⟨fA ω m, fΦ ω m, Arough ω ((θ m ω).untopA : ℝ),
    Φrough ω ((θ m ω).untopA : ℝ)⟩ : Split 𝔤 V) = z m ω
  rw [hA, hΦ, hAr, hΦr]

/-- Internal transport from indexed states to the actual stopped evaluations.
The plus representatives are state projections at every index and outcome. -/
theorem hardStoppedObservables_eq_indexed_internal
    (S : YMHSetting n 𝔤 V) {ϰ a ε δ γ₀ γ₁ : ℝ} (P : Measure Ω)
    (k : Coefficients) (hγ : k.γ₁ = γ₁) (R : ModifiedPublicRun S ϰ a ε δ γ₀ 𝓕)
    (Arough : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φrough : Ω → ℝ → TestDual V)
    (fA : Ω → ℕ → Torus2 → OneFormVal 𝔤) (fΦ : Ω → ℕ → Torus2 → V)
    (hplus : ∀ ω m, fA ω m = (R.state m ω).val.1.Aplus ∧
      fΦ ω m = (R.state m ω).val.1.Hplus)
    (hrough : ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      Arough ω ((R.t m ω).untopA : ℝ) = (R.state m ω).val.1.Aminus ∧
      Φrough ω ((R.t m ω).untopA : ℝ) = (R.state m ω).val.1.Hminus) :
    (∀ m : ℕ, (fun ω => covEnergy S (rOf ϰ) γ₁ 3 (fA ω m) (fΦ ω m)) = R.XENN k m) ∧
    ∀ m : ℕ, 1 ≤ m →
      ((fun ω => globalCovHolderNormCurv S S.bracket (kappaOf ϰ)
        (-kappaOf ϰ) ε δ (rOf ϰ) γ₀ (fA ω m)
        (Arough ω ((R.t m ω).untopA : ℝ))) =ᵐ[P]
        (fun ω => ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ (R.state m ω).val.1)) ∧
      ((fun ω => globalCovHolderNorm S ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        (kappaOf ϰ) (-kappaOf ϰ) ε δ (rOf ϰ) γ₀ (fA ω m)
        (Φrough ω ((R.t m ω).untopA : ℝ))) =ᵐ[P]
        (fun ω => ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ (R.state m ω).val.1)) := by
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · funext ω
    simp only [ModifiedPublicRun.XENN, hγ, (hplus ω m).1, (hplus ω m).2]
  · have hSplit := indexedStoppedSplit_ae_eq_internal P R.t
      (fun m ω => (R.state m ω).val.1) Arough Φrough fA fΦ hplus hrough m hm
    exact ⟨hSplit.mono fun _ h => congrArg
      (ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀) h,
      hSplit.mono fun _ h => congrArg (ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀) h⟩

end EndpointTransport

end YangMillsGlobal

end
