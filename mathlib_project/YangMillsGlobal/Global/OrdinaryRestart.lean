/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import YangMillsGlobal.Global.OrdinaryIteration
public import YangMillsGlobal.Noise.StoppedWiener
public import YangMillsGlobal.Frozen.Section11.TestedWienerPath

import YangMillsGlobal.Noise.PartialHistory

/-!
# Measurable kernels for an ordinary restart

The stopped cylindrical Wiener law at L13657–13662 transfers a fixed-input
calculation to a restart whose input is measurable in the incoming stopped
history. For adapted slab output, clipping the tested path at the observation
time records only the noise seen by that time.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

variable {Ω Y H Z : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace H] [MeasurableSpace Z]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Ω → ℝ → TestDual Y}
  {σ τ : Ω → WithTop ℝ≥0} {θ : Ω → H}

/-- On each incoming history event, a restart kernel has the law obtained by
sampling the incoming data on that event and independently sampling fresh noise. -/
theorem IsCylindricalWiener.map_restrict_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {K : H × TestedWienerPath Y → Z} (hK : Measurable K)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    (P.restrict A).map (fun ω => K (θ ω, testedWienerPath (shiftNoise W σ) ω)) =
      (((P.restrict A).map θ).prod (P.map (testedWienerPath W))).map K :=
  map_restrict_historyKernel (M := ⟨hσ.measurableSpace, hσ.measurableSpace_le⟩)
    (hW.measurable_testedWienerPath_shiftNoise hσ) hθ
    (fun hB => hW.map_restrict_testedWienerPath_shiftNoise hσ hfin hB) hK hA

/-- A nonnegative restart observable has conditional expectation equal to its
fixed-input integral against the fresh cylindrical Wiener law. -/
theorem IsCylindricalWiener.condLExp_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {K : H × TestedWienerPath Y → ℝ≥0∞} (hK : Measurable K) :
    condLExp hσ.measurableSpace P
        (fun ω => K (θ ω, testedWienerPath (shiftNoise W σ) ω)) =ᵐ[P]
      fun ω => ∫⁻ x, K (θ ω, x) ∂(P.map (testedWienerPath W)) := by
  let ν := P.map (testedWienerPath W)
  let X := testedWienerPath (shiftNoise W σ)
  let g (b : H) := ∫⁻ x, K (b, x) ∂ν
  have hg : Measurable g := hK.lintegral_prod_right' (ν := ν)
  have hθ' : Measurable θ := hθ.mono hσ.measurableSpace_le le_rfl
  have hF : Measurable (fun ω => K (θ ω, X ω)) :=
    hK.comp (hθ'.prodMk (hW.measurable_testedWienerPath_shiftNoise hσ))
  refine (ae_eq_condLExp hσ.measurableSpace_le P
    (fun ω => K (θ ω, X ω)) (hg.comp hθ) ?_).symm
  intro A hA
  calc
    ∫⁻ ω in A, g (θ ω) ∂P = ∫⁻ b, g b ∂((P.restrict A).map θ) :=
      (lintegral_map hg hθ').symm
    _ = ∫⁻ z, K z ∂(((P.restrict A).map θ).prod ν) :=
      (lintegral_prod K hK.aemeasurable).symm
    _ = ∫⁻ r, r ∂((((P.restrict A).map θ).prod ν).map K) :=
      (lintegral_map measurable_id hK).symm
    _ = ∫⁻ ω in A, K (θ ω, X ω) ∂P := by
      rw [← hW.map_restrict_ordinaryRestart hσ hfin hθ hK hA]
      exact lintegral_map measurable_id hF

/-- Conditional restart probabilities are the probabilities of the corresponding
fixed-input sections. -/
theorem IsCylindricalWiener.condLExp_indicator_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {C : Set (H × TestedWienerPath Y)} (hC : MeasurableSet C) :
    condLExp hσ.measurableSpace P
        (((fun ω => (θ ω, testedWienerPath (shiftNoise W σ) ω)) ⁻¹' C).indicator 1) =ᵐ[P]
      fun ω => (P.map (testedWienerPath W)) ((Prod.mk (θ ω)) ⁻¹' C) := by
  classical
  have hK : Measurable (C.indicator (1 : H × TestedWienerPath Y → ℝ≥0∞)) :=
    measurable_const.indicator hC
  let X := testedWienerPath (shiftNoise W σ)
  have hleft : (fun ω => C.indicator (1 : H × TestedWienerPath Y → ℝ≥0∞) (θ ω, X ω)) =
      ((fun ω => (θ ω, X ω)) ⁻¹' C).indicator 1 := by
    funext ω
    by_cases hw : (θ ω, X ω) ∈ C <;> simp [hw]
  have hright (ω : Ω) :
      (∫⁻ x, C.indicator (1 : H × TestedWienerPath Y → ℝ≥0∞) (θ ω, x)
        ∂(P.map (testedWienerPath W))) =
      (P.map (testedWienerPath W)) ((Prod.mk (θ ω)) ⁻¹' C) := by
    rw [← lintegral_indicator_one (hC.preimage measurable_prodMk_left)]
    apply lintegral_congr
    intro x
    by_cases hx : (θ ω, x) ∈ C <;> simp [hx]
  have h := hW.condLExp_ordinaryRestart hσ hfin hθ hK
  change condLExp hσ.measurableSpace P
    (fun ω => C.indicator (1 : H × TestedWienerPath Y → ℝ≥0∞) (θ ω, X ω)) =ᵐ[P] _ at h
  rw [hleft] at h
  exact h.trans (Filter.Eventually.of_forall hright)

/-- A lifetime sublevel with a history-measurable cutoff has its fixed-input
conditional probability. The cutoff may be the inverse of a history-measurable scale. -/
theorem IsCylindricalWiener.condLExp_lt_ordinaryRestart
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {duration : H × TestedWienerPath Y → ℝ≥0} (hduration : Measurable duration)
    {cutoff : Ω → ℝ≥0} (hcutoff : Measurable[hσ.measurableSpace] cutoff) :
    condLExp hσ.measurableSpace P
        ({ω | duration (θ ω, testedWienerPath (shiftNoise W σ) ω) < cutoff ω}.indicator 1) =ᵐ[P]
      fun ω => (P.map (testedWienerPath W)) {x | duration (θ ω, x) < cutoff ω} := by
  have hθc : Measurable[hσ.measurableSpace] (fun ω => (θ ω, cutoff ω)) := by
    let : MeasurableSpace Ω := hσ.measurableSpace
    exact hθ.prodMk hcutoff
  let C : Set ((H × ℝ≥0) × TestedWienerPath Y) :=
    {p | duration (p.1.1, p.2) < p.1.2}
  have hC : MeasurableSet C := measurableSet_lt
    (hduration.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (measurable_snd.comp measurable_fst)
  exact hW.condLExp_indicator_ordinaryRestart hσ hfin hθc hC

/-- A fixed-input lower-tail estimate transfers to the conditional probability
at the restart, with the same bound at the observed input and cutoff. -/
theorem IsCylindricalWiener.condLExp_lt_ordinaryRestart_le
    (hW : IsCylindricalWiener 𝓕 P W) [IsProbabilityMeasure P]
    (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {duration : H × TestedWienerPath Y → ℝ≥0} (hduration : Measurable duration)
    {cutoff : Ω → ℝ≥0} (hcutoff : Measurable[hσ.measurableSpace] cutoff)
    {bound : Ω → ℝ≥0∞}
    (hbound : ∀ᵐ ω ∂P,
      (P.map (testedWienerPath W)) {x | duration (θ ω, x) < cutoff ω} ≤ bound ω) :
    condLExp hσ.measurableSpace P
        ({ω | duration (θ ω, testedWienerPath (shiftNoise W σ) ω) < cutoff ω}.indicator 1) ≤ᵐ[P]
      bound :=
  (hW.condLExp_lt_ordinaryRestart hσ hfin hθ hduration hcutoff).trans_le hbound

/-- The increments of the restart observed by the absolute time `t`. For a
relative query time `r`, the two evaluations occur at `min (σ + r) t` and
`min σ t`, so the path is zero before the restart. -/
@[expose] noncomputable def clippedOrdinaryRestartPath
    (W : Ω → ℝ → TestDual Y) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    TestedWienerPath Y := fun i =>
  let U : ℝ≥0 → Ω → Y := fun u ω => W ω u i.2.1
  inner ℝ (stoppedValue U (fun ω => min (σ ω + (i.1 : WithTop ℝ≥0)) t) ω -
    stoppedValue U (fun ω => min (σ ω) t) ω) i.2.2

/-- The clipped restart path is observable in the original history at time `t`. -/
theorem IsCylindricalWiener.measurable_clippedOrdinaryRestartPath
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) :
    Measurable[𝓕 t] (clippedOrdinaryRestartPath W σ t) := by
  have hm (i : ℝ≥0 × testFunctions × Y) :
      Measurable[𝓕 t] (fun ω => clippedOrdinaryRestartPath W σ t ω i) := by
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    let U : ℝ≥0 → Ω → Y := fun u ω => W ω u i.2.1
    have hU : IsStronglyProgressive 𝓕 U := hW.tested_progressive i.2.1
    have hdelay := (stoppingTime_add_delay hσ i.1).min_const t
    have hstart := hσ.min_const t
    have hd : Measurable[𝓕 t] (stoppedValue U (fun ω => min (σ ω + (i.1 : WithTop ℝ≥0)) t)) :=
      (measurable_stoppedValue hU hdelay).mono
        (hdelay.measurableSpace_le_of_le_const (fun _ => min_le_right _ _)) le_rfl
    have hs : Measurable[𝓕 t] (stoppedValue U (fun ω => min (σ ω) t)) :=
      (measurable_stoppedValue hU hstart).mono
        (hstart.measurableSpace_le_of_le_const (fun _ => min_le_right _ _)) le_rfl
    let : MeasurableSpace Ω := 𝓕 t
    exact (continuous_id.inner
      (continuous_const : Continuous fun _ : Y => i.2.2)).measurable.comp (hd.sub hs)
  let : MeasurableSpace Ω := 𝓕 t
  exact Measurable.of_eval hm

omit mΩ [FiniteDimensional ℝ Y] in
/-- A query whose absolute time has already been observed agrees with the
corresponding evaluation of the unclipped restart. -/
theorem clippedOrdinaryRestartPath_eq_shiftNoise {t : ℝ≥0} {ω : Ω}
    (i : ℝ≥0 × testFunctions × Y) (hi : σ ω + (i.1 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) :
    clippedOrdinaryRestartPath W σ t ω i = testedWienerPath (shiftNoise W σ) ω i := by
  have hs : σ ω ≤ (t : WithTop ℝ≥0) := (stoppingTime_le_add_delay σ (fun _ => i.1) ω).trans hi
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hs)
  unfold clippedOrdinaryRestartPath testedWienerPath stoppedValue shiftNoise
  dsimp only
  rw [min_eq_left hi, min_eq_left hs, ← hu, ← WithTop.coe_add]
  change inner ℝ (W ω (↑(u + i.1) : ℝ) i.2.1 - W ω u i.2.1) i.2.2 =
    inner ℝ (W ω ((u : ℝ) + i.1) i.2.1 - W ω u i.2.1) i.2.2
  rw [NNReal.coe_add]

/-- On an ordinary slab, measurable output kernels can use the incoming state
and the noise observed up to the observation time. -/
theorem IsCylindricalWiener.measurable_clippedOrdinaryRestart_on_stoppedSlab
    (hW : IsCylindricalWiener 𝓕 P W) (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0)
    (hθ : Measurable[hσ.measurableSpace] θ)
    {K : H × TestedWienerPath Y → Z} (hK : Measurable K) :
    Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab σ τ t → Ω)] (fun ω =>
      K (θ ω.val, clippedOrdinaryRestartPath W σ t ω.val)) := by
  have hθ' : Measurable[(𝓕 t).comap (Subtype.val : stoppedSlab σ τ t → Ω)]
      (fun ω : stoppedSlab σ τ t => θ ω.val) :=
    measurable_stoppedHistory_on_stoppedSlab hσ hθ
  have hX := hW.measurable_clippedOrdinaryRestartPath hσ t
  let : MeasurableSpace Ω := 𝓕 t
  have hX' : Measurable (fun ω : stoppedSlab σ τ t =>
      clippedOrdinaryRestartPath W σ t ω.val) := hX.comp measurable_subtype_coe
  exact hK.comp (hθ'.prodMk hX')

/-- Internal (#100; TeX L14022–14028). On an agreement event, a signed forecast
is conditionally bounded by an integrable nonnegative majorant. -/
@[expose] def condExp_signed_forecast_internal : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} {G : Set Ω} {X Y Z : Ω → ℝ},
    m ≤ mΩ → MeasurableSet[mΩ] G → Integrable X P → Integrable Y P → Integrable Z P →
    (∀ sample ∈ G, X sample = Y sample) → (∀ sample, 0 ≤ Z sample) →
    (∀ sample, Y sample ≤ Z sample) →
    Filter.Eventually (fun sample =>
      (MeasureTheory.condExp m P (G.indicator X)) sample ≤
        (MeasureTheory.condExp m P Z) sample) (MeasureTheory.ae P)

/-- Internal (#100; TeX L14022–14028). Replace the forecast on the agreement event
and apply monotonicity of conditional expectation. -/
theorem condExp_signed_forecast_internal_thm : condExp_signed_forecast_internal := by
  classical
  intro Ω mΩ P hP m G X Y Z _hm hG _hX hY hZ hagree hnonneg hmajorant
  have hindicator : G.indicator X = G.indicator Y := by
    funext sample
    by_cases hs : sample ∈ G
    · simpa only [indicator_of_mem hs] using hagree sample hs
    · simp only [indicator_of_notMem hs]
  rw [hindicator]
  apply condExp_mono (hY.indicator hG) hZ
  refine Filter.Eventually.of_forall fun sample => ?_
  by_cases hs : sample ∈ G
  · simpa only [indicator_of_mem hs] using hmajorant sample
  · simpa only [indicator_of_notMem hs] using hnonneg sample

end YangMillsGlobal
