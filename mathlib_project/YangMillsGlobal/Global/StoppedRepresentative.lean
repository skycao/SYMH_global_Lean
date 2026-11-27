module

public import Mathlib.Probability.Process.Stopping
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Section11.RestartState
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy
public import YangMillsGlobal.Global.OrdinaryRestartResponse

import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.OrdinaryCloseAndSelect
import YangMillsGlobal.Global.OrdinaryCloseAndSelectThree
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Measurable observables of stopped restart states -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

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

end YangMillsGlobal

end
