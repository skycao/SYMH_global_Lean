/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Global.ModifiedContracts

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import YangMillsGlobal.Global.AdmissibleRestartSmallness
import YangMillsGlobal.Global.ModifiedCompletedKernels
import YangMillsGlobal.Global.ModifiedCompletedMoments
import YangMillsGlobal.Global.OrdinaryForecastMajorant
import YangMillsGlobal.Global.OrdinaryForecastMajorantThree
import YangMillsGlobal.Global.OrdinaryForecastMajorantFive
import YangMillsGlobal.Global.OrdinaryRoughJumpThree
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Global.OrdinarySignedForecast
import YangMillsGlobal.Global.RestartEndpoints
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CovariantLpContraction
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.PositiveTimeKernelRepresentation
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Stochastic.CutoffLinearEquations
import YangMillsGlobal.Stochastic.CutoffLinearLimit
import YangMillsGlobal.Stochastic.CylindricalHiggsCutoffLimitIdentification
import YangMillsGlobal.Stochastic.CylindricalHiggsLollipopRows
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.CylindricalLollipopCurvatureUniform
import YangMillsGlobal.Stochastic.HiggsJumpKernel
import YangMillsGlobal.Stochastic.JumpFluctuationMoments
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.WindowFieldChaos
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # The first forecast on the agreement event of the modified iteration -/

public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace YangMillsGlobal.Modified
universe uLaw
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ} {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {D : ModifiedData S ϰ a ε δ γ₀} {k : Coefficients} {R : ModifiedRun S ϰ a ε δ γ₀ 𝓕}
  {χ ρ : ℝ → ℝ} {b₀ : RestartState S ϰ a ε δ γ₀}

private theorem plannedHalf_le_cap (b : RestartState S ϰ a ε δ γ₀) :
    plannedHalf D k b ≤ stateCap S ϰ a ε δ γ₀ b := by
  dsimp only [plannedHalf, halfDelay]
  split
  · exact div_le_self (by positivity) (by norm_num)
  · positivity

private theorem measurableSet_whole_at_next {W : Ω → ℝ → TestDual Noise}
    (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    MeasurableSet[R.G (m + 1)] (R.whole D W (m + 1)) :=
  measurableSet_eq_fun (hRun.2.2.2.1 m).2.2.2.1
    ((hRun.2.2.2.1 m).2.1.mono (R.G.mono (Nat.le_succ m)) le_rfl)

/-- Internal (#98; F and G). A parameter chosen at the partial history is measurable at
the next stopped history after restricting it to completion of the previous slab. -/
theorem measurable_on_whole_of_partialHistory_internal {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ)
    {X : Type*} [MeasurableSpace X] {f : Ω → X} (hf : Measurable[R.H D k W (m + 1)] f) :
    ∀ s : Set X, MeasurableSet s →
      MeasurableSet[R.G (m + 1)] (f ⁻¹' s ∩ R.whole D W (m + 1)) := by
  let d := plannedHalf D k ∘ R.state m
  have hd : Measurable[(R.stop m).measurableSpace] d := (hRun.2.2.2.1 m).2.2.1
  have hπ : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hd
  have hHistory : R.H D k W (m + 1) ≤ hπ.measurableSpace :=
    hW.connectionPartialHistory_le_delayed (R.stop m) hd
  have hle (x : Ω) (hx : x ∈ R.whole D W (m + 1)) :
      R.plannedMidpoint D k m x ≤ R.t (m + 1) x := by
    change R.τNN D W (m + 1) x = R.TNN (m + 1) x at hx
    rw [hRun.2.2.1 m x, hx, ModifiedRun.plannedMidpoint]
    exact add_le_add_right (WithTop.coe_le_coe.mpr (plannedHalf_le_cap (D := D) (k := k) _)) _
  intro s hs
  have hS := hπ.measurableSet_inter_le (R.stop (m + 1)) (f ⁻¹' s) (hHistory _ (hf hs))
  have hS' := (hπ.min (R.stop (m + 1))).measurableSpace_mono (R.stop (m + 1))
    (fun _ => min_le_right _ _) _ hS
  have heq : (f ⁻¹' s ∩ {x | R.plannedMidpoint D k m x ≤ R.t (m + 1) x}) ∩
      R.whole D W (m + 1) = f ⁻¹' s ∩ R.whole D W (m + 1) := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, hle x hx.2⟩, hx.2⟩
  rw [← heq]
  exact hS'.inter (measurableSet_whole_at_next hRun m)

private theorem measurable_state_level :
    Measurable (fun b : RestartState S ϰ a ε δ γ₀ => b.val.2) := by
  let : MeasurableSpace Conn := borel Conn
  let : MeasurableSpace V := borel V
  let coords (b : RestartState S ϰ a ε δ γ₀) :=
    (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ : testFunctions => b.val.1.Aminus φ), (fun φ : testFunctions => b.val.1.Hminus φ))
  exact measurable_fst.comp (show Measurable coords from Measurable.of_comap_le le_rfl)

/-- Internal (#98; F and G). All three tests defining agreement give a measurable event. -/
theorem measurableSet_agree_internal {W : Ω → ℝ → TestDual Noise}
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    MeasurableSet[mΩ] (R.agree D k W (m + 1)) := by
  have hAmbient := (hRun.2.1 m).2.1
  have hLevel : Measurable (fun x => (R.state (m + 1) x).val.2) :=
    measurable_state_level.comp ((hRun.1.2.2.2.1 (m + 1)).1.mono (R.G.le (m + 1)) le_rfl)
  have hForecast : Measurable (R.forecastLevel D k W (m + 1)) :=
    (hRun.2.1 m).2.2.2.2.1.mono hAmbient le_rfl
  have hT₂ : Measurable (R.T₂NN D k W (m + 1)) :=
    (hRun.2.1 m).2.2.2.2.2.1.mono hAmbient le_rfl
  have hτ : Measurable (R.τNN D W (m + 2)) :=
    (hRun.1.2.2.2.1 (m + 1)).2.2.2.1.mono (R.G.le (m + 2)) le_rfl
  exact (((R.G.le (m + 1)) _ (measurableSet_whole_at_next hRun.1 m)).inter
    (measurableSet_eq_fun hLevel hForecast)).inter (measurableSet_eq_fun hτ hT₂)

private theorem propagation_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ t : ℝ} {f : TestDual E} {v : ℝ → Torus2 → E}
    {L L' : ℝ → (Torus2 → E) → Torus2 → E}
    (he : EqOn L L' (Ioc 0 t)) (hv : IsPropagationFrom L κ t f v) :
    IsPropagationFrom L' κ t f v := by
  refine ⟨⟨hv.1.1, fun s hs x => ?_⟩, hv.2⟩
  rw [← he (interior_subset hs)]
  exact hv.1.2 s hs x

private theorem transfer_congr_flow {κ t : ℝ} {A B : ℝ → Torus2 → Conn}
    {U : TestDual Conn} {H Z : TestDual V} {v : TransferRows 𝔤 V}
    (he : EqOn A B (Ioc 0 t)) (hv : IsTransfer S κ t A H U Z v) :
    IsTransfer S κ t B H U Z v := by
  exact ⟨propagation_congr (fun s hs => by rw [he hs]) hv.1,
    propagation_congr (fun s hs => by rw [he hs]) hv.2.1,
    propagation_congr (fun s hs => by rw [he hs]) hv.2.2⟩

private theorem endpointLinear_eq_window_of_whole {W : Ω → ℝ → TestDual Noise} (m : ℕ) (x : Ω)
    (hStep : RunStepData D k χ ρ W R m x) (hWhole : x ∈ R.whole D W (m + 1)) :
    endpointLinear D k (R.runInput W m x) =
      windowConn D k (R.runInput W m x)
        (R.T (m + 1) x - plannedHalf D k (R.runInput W m x).1) ∧
    (D.base.path (R.runInput W m x)).Z (R.τ D W (m + 1) x) =
      D.fullH (R.runInput W m x) (R.T (m + 1) x) := by
  let i := R.runInput W m x
  let T := stateCap S ϰ a ε δ γ₀ i.1
  let τ := D.base.duration i
  have hτ : τ = T := hWhole
  have hm : (τ : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨τ.coe_nonneg, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, hU, hZ, _⟩ := hStep
  change endpointLinear D k i = windowConn D k i ((T : ℝ) - plannedHalf D k i.1) ∧
    (D.base.path i).Z τ = D.fullH i T
  refine ⟨?_, (hZ hm).trans (congrArg (fun t : ℝ≥0 => D.fullH i t) hτ)⟩
  change (if plannedHalf D k i.1 ≠ 0 ∧ τ = T then
    windowConn D k i ((T : ℝ) - plannedHalf D k i.1) else (D.base.path i).U τ) = _
  by_cases hz : plannedHalf D k i.1 = 0
  · rw [ite_eq_right (fun h => h.1 hz), windowConn, ite_eq_left hz, hz, NNReal.coe_zero, sub_zero]
    exact (hU hm).trans (congrArg (fun t : ℝ≥0 => D.fullA i t) hτ)
  · exact ite_eq_left ⟨hz, hτ⟩

/-- Internal (#98; G and H). On agreement, the planned endpoint gives the actual incoming
smooth data, the forecast cap is attained, and the smooth carriers coincide. -/
theorem firstForecast_carrier_on_agreement_internal {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∀ᵐ x ∂P, x ∈ R.agree D k W (m + 1) →
      let b := R.state (m + 1) x
      b.val.1.Aplus = R.plannedPlus D W (m + 1) x ∧
      b.val.1.Hplus = R.plannedHiggs D (m + 1) x ∧
      R.τNN D W (m + 2) x = R.TNN (m + 2) x ∧
      EqOn (R.forecastFlow (m + 1) x) (D.base.plan b).Bplus (Ici 0) := by
  obtain ⟨_, _, _, hPrep, _⟩ := hOrd
  obtain ⟨_, _, _, _, _, _, _, _, hSmooth, hComplete⟩ := hPartial m
  filter_upwards [hSmooth, hComplete, nextCap_eq_forecast hPartial m]
    with x hSm hComp hCap hx
  obtain ⟨⟨hWhole, hLevel⟩, hτ⟩ := hx
  obtain ⟨hA, hH⟩ := hComp hWhole
  have hd : IsSmoothYMFlowFrom S (R.state (m + 1) x).val.1.Aplus
      (D.base.plan (R.state (m + 1) x)).Bplus := by
    obtain ⟨_, _, _, _, hB, _⟩ := (hPrep (R.state (m + 1) x)).1.1
    exact hB
  refine ⟨hA, hH, hτ.trans (hCap hWhole hLevel).symm, ?_⟩
  exact isSmoothYMFlowFrom_unique_on_Ici S _ _ hSm.2.2.2 (hA ▸ hd)

/-- Internal (#98; G). The first-group observable is the forecast on agreement. -/
theorem first_eq_firstForecast_on_agreement_internal {W : Ω → ℝ → TestDual Noise} {C₀ Krough : ℝ}
    {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    (R.agree D k W (m + 1)).indicator (R.first (m + 2)) =ᵐ[P]
      (R.agree D k W (m + 1)).indicator (R.firstForecast D k W (m + 2)) := by
  have hCarrier := firstForecast_carrier_on_agreement_internal hOrd hRun.2.1 m
  obtain ⟨hActual, hForecast, _⟩ := hRun.2.2.2.2 m
  filter_upwards [hRun.1.2.2.2.2 m, hCarrier, hActual, hForecast]
    with x hStep hGeometry hAct hFore
  by_cases hx : x ∈ R.agree D k W (m + 1)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    obtain ⟨_, hH, _, hFlow⟩ := hGeometry hx
    obtain ⟨⟨hWhole, _⟩, hτ⟩ := hx
    obtain ⟨hU, hZ⟩ := endpointLinear_eq_window_of_whole m x hStep hWhole
    let b := R.state (m + 1) x
    let d := D.base.plan b
    have ht : R.τ D W (m + 2) x = R.T₂ D k W (m + 1) x :=
      congrArg (fun s : ℝ≥0 => (s : ℝ)) hτ
    obtain ⟨H₁, hH₁, hTransfer⟩ := hFore
    obtain ⟨⟨h, H₀, v, vlin, hRow⟩, hId⟩ := hAct
    have hRep : IsRepresentedBy H₁ b.val.1.Hplus := hH.symm ▸ hH₁
    have hRepEq : H₁ = H₀ := LinearMap.ext fun φ => (hRep φ).trans (hRow.2.1 φ).symm
    have hTransfer' := transfer_congr_flow (hFlow.mono fun _ hs => hs.1.le) hTransfer
    rw [hRepEq, ← ht, ← hU, ← hZ] at hTransfer'
    have hEq := hId h H₀ v (R.forecastRows (m + 2) x)
      ⟨hRow.1, hRow.2.1, hRow.2.2.1, hTransfer'⟩
    change R.first (m + 2) x = iterationTerms S k.γ₁ k.Kmid (R.τ D W (m + 2) x)
      d.Bplus (R.state (m + 1) x).val.1.Hplus (R.forecastRows (m + 2) x) at hEq
    rw [ht, hH] at hEq
    have hEnd : R.forecastFlow (m + 1) x (R.T₂ D k W (m + 1) x) =
        d.Bplus (R.T₂ D k W (m + 1) x) :=
      hFlow (show R.T₂ D k W (m + 1) x ∈ Ici 0 from
        (R.T₂NN D k W (m + 1) x).coe_nonneg)
    simpa only [ModifiedRun.firstForecast, iterationTerms, ← hEnd] using hEq
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- Internal (#98; G and H). Transfer the adjacent scale and the dissipation bound
from the actual outgoing slab to the forecast carrier on agreement. -/
theorem firstForecast_geometry_of_modifiedBasic_internal {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough C : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    (hBasic : ModifiedBasicAt D k R P W C₀ C) (m : ℕ) :
    ∀ᵐ x ∂P, x ∈ R.agree D k W (m + 1) →
      let A := R.plannedPlus D W (m + 1) x
      let H := R.plannedHiggs D (m + 1) x
      let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ A H) (timeScale2 S ε A)).toReal
      let t := R.T₂ D k W (m + 1) x
      let B := R.forecastFlow (m + 1) x
      R.T (m + 1) x ≤ C * u ^ (1 / 10 : ℝ) ∧
      Real.sqrt (∫ s in (0 : ℝ)..t, ∫ y, ‖covDivCurvature S (B s) y‖ ^ 2) ≤
        C * min (u ^ (-1 / 2 - deltaLossOf ϰ)) (curvatureL2 S A) := by
  filter_upwards [hBasic.2 m, firstForecast_carrier_on_agreement_internal hOrd hRun.2.1 m,
    nextCap_eq_forecast hRun.2.1 m] with x hAux hCarrier hCap hx
  obtain ⟨hA, hH, _, hFlow⟩ := hCarrier hx
  obtain ⟨⟨hWhole, hLevel⟩, _⟩ := hx
  have hτ : R.τ D W (m + 1) x = R.T (m + 1) x :=
    congrArg (fun v : ℝ≥0 => (v : ℝ)) hWhole
  have ht : R.T (m + 2) x = R.T₂ D k W (m + 1) x :=
    congrArg (fun v : ℝ≥0 => (v : ℝ)) (hCap hWhole hLevel)
  let b := R.state (m + 1) x
  let d := D.base.plan b
  let u := (min (timeScale1 S ε δ (rOf ϰ) γ₀ b.val.1.Aplus b.val.1.Hplus)
    (timeScale2 S ε b.val.1.Aplus)).toReal
  have hTime : R.τ D W (m + 1) x ≤ C * u ^ (1 / 10 : ℝ) := hAux.2.2.2.2.1
  have hDissipation : Real.sqrt (∫ s in (0 : ℝ)..R.T (m + 2) x,
      ∫ y, ‖covDivCurvature S (d.Bplus s) y‖ ^ 2) ≤
      C * min (u ^ (-1 / 2 - deltaLossOf ϰ)) (curvatureL2 S b.val.1.Aplus) := hAux.2.2.1
  have hEquiv : (∫ s in (0 : ℝ)..R.T₂ D k W (m + 1) x,
      ∫ y, ‖covDivCurvature S (R.forecastFlow (m + 1) x s) y‖ ^ 2) =
      ∫ s in (0 : ℝ)..R.T₂ D k W (m + 1) x, ∫ y, ‖covDivCurvature S (d.Bplus s) y‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show 0 ≤ R.T₂ D k W (m + 1) x from
      (R.T₂NN D k W (m + 1) x).coe_nonneg)]
    intro s hs
    exact congrArg (fun B => ∫ y, ‖covDivCurvature S B y‖ ^ 2) (hFlow hs.1)
  rw [hτ] at hTime
  rw [ht, ← hEquiv] at hDissipation
  dsimp only [u, b] at hTime hDissipation
  rw [hA, hH] at hTime hDissipation
  exact ⟨hTime, hDissipation⟩

private theorem measurable_fresh_component_paths {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) (hRun : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    Measurable (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m))) ∧
      Measurable (testedHiggsPath (shiftNoise W (R.t m))) := by
  have hd := (hRun.2.2.2.1 m).2.2.1
  have hπ : IsStoppingTime 𝓕 (R.plannedMidpoint D k m) :=
    stoppingTime_add_stoppedDelay (R.stop m) hd
  borelize Conn V Noise
  constructor
  · apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hπ j.1 j.2.1)
  · apply Measurable.of_eval
    intro j
    exact ((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise (R.stop m) j.1 j.2.1)

local notation "Paths" => TestedWienerPath Conn × TestedWienerPath V

private theorem measurableSet_forecastRowsBound {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {f M : X × Y → ℝ} {B : X → ℝ}
    (hf : Measurable f) (hM : Measurable M) (hB : Measurable B) :
    MeasurableSet {x | ForecastRowsBound ν (fun y => f (x, y)) (fun y => M (x, y)) (B x)} := by
  have hfI : MeasurableSet {x | Integrable (fun y => f (x, y)) ν} :=
    measurableSet_integrable hf.stronglyMeasurable
  have hMI : MeasurableSet {x | Integrable (fun y => M (x, y)) ν} :=
    measurableSet_integrable hM.stronglyMeasurable
  have hOrder : MeasurableSet {z : X × Y | f z ≤ M z ∧ 0 ≤ M z} :=
    (measurableSet_le hf hM).inter (measurableSet_le measurable_const hM)
  have hAE : MeasurableSet {x | ∀ᵐ y ∂ν, f (x, y) ≤ M (x, y) ∧ 0 ≤ M (x, y)} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := ν) hOrder.compl)
      measurable_const
  exact hfI.inter (hMI.inter (hAE.inter
    (measurableSet_le (hM.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable hB)))

/-- Internal (#98; G). Disintegrate the majorant before imposing agreement. The
fixed-history bounds are only needed at parameters reached on agreement. Their
measurable validity set is the partial-history cutoff. -/
theorem firstMeanAt_of_fixedForecastRows_internal {W : Ω → ℝ → TestDual Noise}
    [IsProbabilityMeasure P] {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hW : IsCylindricalWiener 𝓕 P W) (hOrd : OrdinaryMapData D k χ ρ C₀ Krough E)
    (hRun : IsModifiedRun D k χ ρ P 𝓕 W b₀ R)
    (hC : 0 ≤ k.Cchange)
    (hFixed : ∀ m : ℕ,
      ∃ (Y M : Ω × Paths → ℝ),
        Measurable[(R.H D k W (m + 1)).prod inferInstance, borel ℝ] Y ∧
        Measurable[(R.H D k W (m + 1)).prod inferInstance, borel ℝ] M ∧
        ∀ᵐ x ∂P, x ∈ R.agree D k W (m + 1) →
          R.firstForecast D k W (m + 2) x = Y (x,
            testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
            testedHiggsPath (shiftNoise W (R.t m)) x) ∧
          ForecastRowsBound ((P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)))
            (fun u => Y (x, u)) (fun u => M (x, u)) (k.Cchange / R.T₂ D k W (m + 1) x)) :
    FirstMeanAt D k R P W := by
  classical
  intro m
  let H : Set.Iic mΩ := ⟨R.H D k W (m + 1), (hRun.2.1 m).2.1⟩
  let G := R.agree D k W (m + 1)
  let F := R.first (m + 2)
  let N (x : Ω) : Paths :=
    (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  have hEq := first_eq_firstForecast_on_agreement_internal hOrd hRun m
  refine ⟨hEq, ?_⟩
  obtain ⟨Y, M, hY, hM, hId⟩ := hFixed m
  have hG : MeasurableSet[mΩ] G := measurableSet_agree_internal hRun m
  have hF : AEMeasurable F P :=
    (((hRun.2.2.1 (m + 2)).1).mono (R.G.le (m + 2)) le_rfl).aemeasurable
  have hN : Measurable[mΩ] N := by
    obtain ⟨hc, hh⟩ := measurable_fresh_component_paths hW hRun.1 m
    exact hc.prodMk hh
  have hlaw (B : Set Ω) (hB : MeasurableSet[H.1] B) : (P.restrict B).map N = P B • ν :=
    hW.map_restrict_testedComponentPaths_partialHistory
      (R.stop m) (clock_ne_top hRun.1 m)
      (hRun.1.2.2.2.1 m).2.2.1 hB
  have hLawUniv : P.map N = ν := by simpa using hlaw univ MeasurableSet.univ
  have : IsProbabilityMeasure ν := hLawUniv ▸
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  let bound (x : Ω) := k.Cchange / R.T₂ D k W (m + 1) x
  let A := {x | ForecastRowsBound ν (fun u => Y (x, u)) (fun u => M (x, u)) (bound x)}
  have hT₂ : Measurable[H.1, borel ℝ] (R.T₂ D k W (m + 1)) :=
    (hRun.2.1 m).2.2.2.2.2.1.coe_nnreal_real
  have hA : MeasurableSet[H.1] A := by
    let : MeasurableSpace Ω := H.1
    exact measurableSet_forecastRowsBound hY hM (measurable_const.div hT₂)
  let Y' := (Prod.fst ⁻¹' A).indicator Y
  let M' := (Prod.fst ⁻¹' A).indicator M
  have hPre : MeasurableSet[H.1.prod inferInstance] (Prod.fst ⁻¹' A : Set (Ω × Paths)) := by
    let : MeasurableSpace Ω := H.1
    exact measurable_fst hA
  have hBnd (x : Ω) : ForecastRowsBound ν (fun u => Y' (x, u)) (fun u => M' (x, u))
      (A.indicator bound x) := by
    by_cases hx : x ∈ A
    · simpa [Y', M', hx] using (show ForecastRowsBound ν _ _ _ from hx)
    · simp [Y', M', hx, ForecastRowsBound]
  have hAgree : ∀ᵐ x ∂P, x ∈ G → F x = Y' (x, N x) := by
    filter_upwards [hEq, hId] with x heq hid hx
    obtain ⟨hYx, hRow⟩ := hid hx
    have hAx : x ∈ A := hRow
    rw [indicator_of_mem hx, indicator_of_mem hx] at heq
    simpa [F, Y', hAx] using heq.trans hYx
  have hSigned := @signedRestartForecast_internal_thm Ω Ω Paths mΩ H.1 inferInstance
    P inferInstance ν inferInstance H id N G F Y' M' (A.indicator bound)
    measurable_id hN hG hF (hY.indicator hPre) (hM.indicator hPre) hlaw hBnd hAgree
  have hBound₀ (x : Ω) : A.indicator bound x ≤ bound x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact div_nonneg hC (R.T₂NN D k W (m + 1) x).coe_nonneg
  obtain ⟨hTrim, hParts, hBochner⟩ := hSigned
  exact ⟨hTrim, hParts.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (hBound₀ x)⟩,
    fun hI => (hBochner hI).mono fun x hx => hx.trans (hBound₀ x)⟩

/-- Internal (#98; G). The square terms on either connection window have an
inverse-cap bound from the two dissipation estimates and a bound on the actual jump.
The scalar forcing need not be delayed. -/
theorem firstForecast_connection_squares_of_budgets_internal
    (S : YMHSetting n 𝔤 V) {C₀ ϰ a γ₀ : ℝ}
    (hC₀ : 108 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hϰ : 0 < ϰ) (hκ : kappaOf ϰ < 1 / 8) (ha : 0 < a)
    (hGap : 4 * a + deltaLossOf ϰ / 4 < (1 - kappaOf ϰ) / 2)
    (hα : deltaLossOf ϰ ≤ 1 / 16)
    (hReg : 0 ≤ 2 - 4 * deltaLossOf ϰ - kappaOf ϰ - 4 / rOf ϰ - 4 / γ₀)
    (hRough : 0 ≤ 2 - 4 * deltaLossOf ϰ - 3 * kappaOf ϰ - 4 * a)
    (hLag₁ : 0 ≤ 1 / 4 - 3 * deltaLossOf ϰ - 2 * a)
    (hLag₂ : 0 ≤ 1 / 4 - 2 * deltaLossOf ϰ - 4 * a)
    (hLoss : 1 - 4 / rOf ϰ - 4 / γ₀ - 2 * deltaLossOf ϰ ≤ -1 / 2) :
    ∃ ε₀ > (0 : ℝ), ∀ Krough > (0 : ℝ), ∀ M ≥ (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ ε ∈ Ioc 0 ε₀, ∀ δ > (0 : ℝ),
      ∀ {Ω : Type uLaw} [mΩ : MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
        (W : Ω → ℝ → TestDual Noise), IsCylindricalWiener 𝓕 P W →
      ∀ χ ∈ dyadicCutoffClass, ∀ ρ ∈ mollifierClass,
      ∀ (T t s : ℝ) (L Lnext : ℕ) (z : Split 𝔤 V) (d : Prepared S)
        (A : Torus2 → Conn) (H : Torus2 → V) (Bext Bp : ℝ → Torus2 → Conn),
      T ∈ Ioc 0 (1 / 128) → t ∈ Ioc 0 (1 / 128) → s ∈ Icc 0 (T / 2) →
      T ≤ (capOf S ε δ (rOf ϰ) γ₀ z.Aplus z.Hplus L : ℝ) →
      t ≤ (capOf S ε δ (rOf ϰ) γ₀ A H Lnext : ℝ) →
      IsLAdmissible S ϰ a ε δ γ₀ L z →
      IsCapPreparation S C₀ ϰ T.toNNReal z d Bext →
      HasIterationWitness S C₀ ϰ a Krough T z d → IsSmoothYMFlowFrom S A Bp →
      (L : ℝ) ≤ T⁻¹ →
      (∫ r in (0 : ℝ)..T, ∫ y, ‖covDivCurvature S (d.Bplus r) y‖ ^ 2) ≤
        M * T ^ (-1 - 2 * deltaLossOf ϰ) →
      (∫ r in (0 : ℝ)..t, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤
        M * t ^ (-1 - 2 * deltaLossOf ϰ) →
      (⨆ y, ‖A y - d.B T y‖) ^ 2 ≤ M * T ^ (-1 / 2 : ℝ) →
      ∀ (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn),
      (∀ᵐ x ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
        IsLinearLimit ϰ (T - s) χ ρ
          (fun r y v x => d.q (s + r) y (s + v) x)
          (fun r y v x => d.p (s + r) y (s + v) x)
          (fun r => W x (s + r) - W x s) F Z ∧ U x = F (T - s) ∧
        IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bp (U x) (u x)) →
      let q x := ∫ y, ‖covariantCurl S (Bp t) (u x t) y‖ ^ 2
      let v x := ∫ y, ‖covCodiff S.bracket (Bp t) (u x t) y‖ ^ 2
      Integrable q P ∧ Integrable v P ∧ (∫ x, q x + v x ∂P) ≤ C * t⁻¹ := by
  obtain ⟨ε₀, hε₀, hSquare⟩ := roughJumpForecastSquare_at_internal_thm.{uLaw, _, _}
    S hC₀ hϰ hκ ha hGap
  refine ⟨ε₀, hε₀, fun Krough hKrough M hM => ?_⟩
  obtain ⟨Csq, hCsq, hSquare⟩ := hSquare Krough hKrough
  refine ⟨Csq * (3 + 4 * M), by positivity, ?_⟩
  intro ε hε δ hδ Ω mΩ P hProb 𝓕 W hW χ hχ ρ hρ T t s L Lnext z d A H Bext Bp hT ht hs
    hCap hCapNext hAd hPrep hWitness hBp hLT hDin hDout hJ U u hU
  obtain ⟨hq, hd, hEstimate⟩ := hSquare ε hε δ hδ P 𝓕 W hW χ hχ ρ hρ
    T t s z L Lnext d A H Bext Bp hT ht hs hCap hCapNext hAd hPrep hWitness hBp U u hU
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  have hJump : (⨆ y, ‖A y - d.B T y‖) ^ 2 ≤
      M * T ^ (-2 * deltaLossOf ϰ) *
        (T ^ (1 - 4 / rOf ϰ - 4 / γ₀) + T ^ (1 - 2 * kappaOf ϰ) * (L : ℝ) ^ (4 * a)) := by
    calc
      _ ≤ M * T ^ (-1 / 2 : ℝ) := hJ
      _ ≤ M * T ^ (-2 * deltaLossOf ϰ + (1 - 4 / rOf ϰ - 4 / γ₀)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hT.1 hT₁ (by linarith)) hM
      _ ≤ _ := by
        rw [Real.rpow_add hT.1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hT.1.le _) (Real.rpow_nonneg
            (Nat.cast_nonneg L) _))) (mul_nonneg hM (Real.rpow_nonneg hT.1.le _))
  refine ⟨hq, hd, hEstimate.trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (forecastJump_budget_le_internal ⟨hT.1, hT.2.trans (by norm_num)⟩
      ⟨ht.1, ht.2.trans (by norm_num)⟩ (Nat.cast_nonneg _) hLT ha.le
      (by unfold kappaOf; positivity) hκ.le hα hM
      hReg hRough hLag₁ hLag₂ hDin hDout hJump) hCsq.le

private theorem jointly_ae_eq_of_continuous_slices {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [IsProbabilityMeasure P]
    {F : Ω → Torus2 → E} {G : Torus2 × Ω → E}
    (hG : StronglyMeasurable G) (hF : ∀ᵐ x ∂P, Continuous (F x))
    (hEq : ∀ y, (fun x => G (y, x)) =ᵐ[P] fun x => F x y) :
    G =ᵐ[(volume : Measure Torus2).prod P] fun p => F p.2 p.1 := by
  borelize E
  let r (j : ℕ) := (stronglyMeasurable_id (α := Torus2)).approx j
  let U (j : ℕ) (p : Torus2 × Ω) := G (r j p.1, p.2)
  have hU (j : ℕ) : StronglyMeasurable (U j) :=
    (hG.measurable.comp (((r j).measurable.comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable
  have hCountable : ∀ᵐ x ∂P, ∀ j (y : (r j).range), G (y, x) = F x y :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun y => hEq y
  have hLim : ∀ᵐ x ∂P, ∀ y, Tendsto (fun j => U j (y, x)) atTop (𝓝 (F x y)) := by
    filter_upwards [hF, hCountable] with x hx htest y
    exact ((hx.tendsto y).comp
      ((stronglyMeasurable_id (α := Torus2)).tendsto_approx y)).congr fun j =>
        (htest j ⟨r j y, SimpleFunc.mem_range_self _ _⟩).symm
  let f (p : Torus2 × Ω) := F p.2 p.1
  have hf : AEStronglyMeasurable f ((volume : Measure Torus2).prod P) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hU j).aestronglyMeasurable)
      ((Measure.quasiMeasurePreserving_snd.ae hLim).mono fun p hp => hp p.1)
  refine EventuallyEq.trans ?_ hf.ae_eq_mk.symm
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hG.measurable hf.stronglyMeasurable_mk.measurable)).2
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with y hy
  exact (hEq y).trans hy

/-- Internal (#98; G). The delayed connection transfer is jointly square integrable.
Its spatial pairing bound uses the curvature growth and length of the retained window. -/
theorem firstForecast_connection_pairing_internal (S : YMHSetting n 𝔤 V)
    {W : Ω → ℝ → TestDual Noise} [IsProbabilityMeasure P] (hW : IsCylindricalWiener 𝓕 P W)
    {T t s : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : t ∈ Ioc 0 (1 / 128)) (hs : 0 ≤ s) (hsT : s < T)
    {z : Split 𝔤 V} {d : Prepared S} (hPrep : IsPrepared S ϰ T.toNNReal z d)
    {A : Torus2 → Conn} {Bp : ℝ → Torus2 → Conn} (hBp : IsSmoothYMFlowFrom S A Bp)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (U : Ω → TestDual Conn) (u : Ω → ℝ → Torus2 → Conn)
    (hu : ∀ᵐ x ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ
        (fun r y v x => d.q (s + r) y (s + v) x)
        (fun r y v x => d.p (s + r) y (s + v) x)
        (fun r => W x (s + r) - W x s) F Z ∧ U x = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bp (U x) (u x)) :
    MemLp (fun p : Torus2 × Ω => u p.2 t p.1) 2 ((volume : Measure Torus2).prod P) ∧
      ∀ ψ : Torus2 → Conn, MemLp ψ 2 →
        let X x := ∫ y, inner ℝ (ψ y) (u x t y)
        let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ y, ‖curvature S (B r) y 0 1‖
        let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
          ((∫ r in s..T, curvSup d.B r) + ∫ r in (0 : ℝ)..t, curvSup Bp r))
        MemLp X 2 P ∧ eLpNorm X 2 P ≤ ENNReal.ofReal
          (2 * growth * Real.sqrt (T - s) * Real.sqrt (∫ y, ‖ψ y‖ ^ 2)) := by
  let B r := Bp (-T + r)
  have hB : IsYMFlowOn S (Icc T (s + 2)) B :=
    (hBp.1.comp_const_add (-T)).mono fun r hr =>
      show -T + r ∈ Ici (0 : ℝ) from by
        simpa only [mem_Ici, sub_eq_add_neg, add_comm] using sub_nonneg.mpr hr.1
  have hShift : (fun r => B (T + r)) = Bp := by
    funext r
    simp only [B, ← add_assoc, neg_add_cancel, zero_add]
  have hEnd : T + t ∈ Ioc T (s + 2) :=
    ⟨lt_add_of_pos_right T ht.1, by linarith [hT.2, ht.2]⟩
  obtain ⟨qp, hqp, Kp, hKp⟩ := exists_jumpKernel_data S (hEnd.1.trans_le hEnd.2) hB
  let Q r y b x := ∫ w, (Kp b x w).comp (d.q r y T w)
  have hv := roughJump_glued_value_window_internal S hW hκ hκ₁ hT ht hs hsT hPrep
    hB hqp hKp hχ hρ U u (by rw [hShift]; exact hu)
  unfold IsPrepared at hPrep
  rw [Real.coe_toNNReal _ hT.1.le] at hPrep
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _⟩ := hPrep
  let q r y b x := d.q (s + r) y (s + b) x
  have hq' : IsCovHeatKernelCurv S S.bracket (T - s) (fun r => d.B (s + r)) q :=
    IsCovHeatKernelCurv.comp_const_add S S.bracket hs hq
  have hQ (r : ℝ) (_ : r ∈ Ioo s T) (y : Torus2) (b : ℝ) (_ : b ∈ Ioc T (s + 2))
      (x : Torus2) : Q r y b x = ∫ w, (Kp b x w).comp (q (r - s) y (T - s) w) := by
    simp only [Q, q, add_sub_cancel]
  have hBpre : IsYMFlowOn S (Ioc s T) d.B :=
    hInit.1.2.1.mono fun _ hr => ⟨hs.trans_lt hr.1, hr.2⟩
  obtain ⟨_, hInt, _⟩ := hInit.exists_integral_curvatureSup_le hκ₁
  have hInt' : IntervalIntegrable
      (fun r => ⨆ y : Torus2, ‖curvature S (d.B r) y 0 1‖) volume s T := by
    apply hInt.mono_set
    rw [uIcc_of_le hsT.le, uIcc_of_le hT.1.le]
    exact Icc_subset_Icc_left hs
  obtain ⟨G, hG, hLim⟩ := hW.noiseConn.exists_stronglyMeasurable_jumpField S
    hs hsT hBpre hInt' hB hq' hqp hKp hQ hEnd.1 hEnd.2
  have huG (y : Torus2) : (fun x => G (y, x)) =ᵐ[P] fun x => u x t y :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim y))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hv y))
  have huCont : ∀ᵐ x ∂P, Continuous (u x t) := by
    filter_upwards [hu] with x ⟨_, _, _, _, hProp⟩
    exact continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hProp.1.1 (show t ∈ Ioc 0 t from ⟨ht.1, le_rfl⟩)).continuous
  have hG₂ := hW.noiseConn.memLp_jumpField S hs hsT hBpre hInt' hB hq' hqp hKp hQ
    hEnd.1 hEnd.2 hG.aestronglyMeasurable hLim
  have hRow := MemLp.ae_eq (jointly_ae_eq_of_continuous_slices hG huCont huG) hG₂
  refine ⟨hRow, ?_⟩
  intro ψ hψ X curvSup growth
  let D := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in s..T, curvSup d.B r) + ∫ r in T..(T + t), curvSup B r))
  have hGrowth : D = growth := by
    dsimp only [D, growth]
    rw [← hShift]
    congr 3
    have hTranslate := intervalIntegral.integral_comp_add_left (curvSup B) T
      (a := (0 : ℝ)) (b := t)
    simpa only [add_zero] using hTranslate.symm
  obtain ⟨M, hM, hHeat⟩ := exists_torusHeatKernel_le_div_of_le_one
  have hQbd (x : Torus2) (r : ℝ) (hr : r ∈ Ioo s T) (y : Torus2) :
      ‖Q r y (T + t) x‖ ≤ D * (M / t) := by
    have hBase := norm_jumpKernel_le_of_Ioc S hBpre hB hq' hqp hKp hQ hr hEnd y x
    have hCurv : (∫ v in r..T, curvSup d.B v) ≤ ∫ v in s..T, curvSup d.B v :=
      intervalIntegral.integral_mono_interval hr.1.le hr.2.le le_rfl
        (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt'
    have hLag : 0 < T + t - r := by linarith [hr.2, ht.1]
    have hFlat : torusHeatKernel (T + t - r) (x - y) ≤ M / t :=
      (hHeat hLag (by linarith [hT.2, ht.2, hr.1]) (x - y)).trans
        (div_le_div_of_nonneg_left (by positivity) ht.1 (by linarith [hr.2]))
    refine hBase.trans (mul_le_mul ?_ hFlat (torusHeatKernel_pos hLag _).le (by positivity))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hCurv le_rfl) (by positivity))
  let e := stdOrthonormalBasis ℝ Conn
  have hMom := hW.noiseConn.eLpNorm_integral_inner_windowField_le hs hsT
    (contDiffOn_jumpKernel_source S hB hq' hqp hKp hQ hEnd) hQbd
    (fun _ hz _ => (continuous_jumpKernel_field S hB hq' hqp hKp hQ hz hEnd).1.comp
      (continuous_const.prodMk continuous_id)) hRow.aestronglyMeasurable hv hψ e
    (le_rfl : (2 : ℝ) ≤ 2)
  have hVar := (setIntegral_sum_sq_integral_inner_jumpKernel_le S hBpre hInt' hB
    hq' hqp hKp hQ hsT hEnd.1 hEnd.2 hψ e).2
  have hPow : Real.exp (4 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((∫ r in s..T, curvSup d.B r) + ∫ r in T..(T + t), curvSup B r)) = D ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hPow] at hVar
  have hSq := Real.sqrt_le_sqrt hVar
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq (show 0 ≤ D by positivity),
    Real.sqrt_mul (sub_nonneg.mpr hsT.le), hGrowth] at hSq
  have hFour : Real.sqrt ((2 : ℝ) + 2) = 2 := by
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ENNReal.ofReal_ofNat, hFour] at hMom
  exact ⟨hMom.1, hMom.2.trans (ENNReal.ofReal_le_ofReal (by linarith only [hSq]))⟩

/-- Internal (#98; G). The retained connection window and the adjacent scale give the
inverse-cap prefactor for the curvature–curl pairing. -/
theorem firstForecast_cross_prefactor_of_budgets_internal (S : YMHSetting n 𝔤 V)
    {C₀ T t s H M J : ℝ} {Bm Bp : ℝ → Torus2 → Conn}
    (hC₀ : 2 * ‖S.bracket.toContinuousBilinearMap‖ ≤ C₀)
    (hT : T ∈ Ioc 0 1) (ht : 0 < t) (hs : s ∈ Icc 0 T)
    (htH : t ≤ H) (hH : H ≤ 1) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hα : deltaLossOf ϰ ≤ 1 / 128) (hScale : T ≤ J * H ^ (1 / 10 : ℝ))
    (hFlow : IsYMFlowOn S (Icc 0 t) Bp)
    (hInt : IntervalIntegrable (fun r => ⨆ y, ‖curvature S (Bm r) y 0 1‖) volume 0 T)
    (hIn : lossFactor S C₀ ϰ T Bm ≤ ENNReal.ofReal (T ^ (-deltaLossOf ϰ)))
    (hOut : lossFactor S C₀ ϰ t Bp ≤ ENNReal.ofReal (t ^ (-deltaLossOf ϰ)))
    (hDiss : Real.sqrt (∫ r in (0 : ℝ)..t, ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2) ≤
      M * H ^ (-1 / 2 - deltaLossOf ϰ)) :
    let N := 2 * ‖S.bracket.toContinuousBilinearMap‖
    let F (B : ℝ → Torus2 → Conn) r := ⨆ y, ‖curvature S (B r) y 0 1‖
    let growth := Real.exp (N * ((∫ r in s..T, F Bm r) + ∫ r in (0 : ℝ)..t, F Bp r))
    4 * growth * Real.sqrt (T - s) * Real.sqrt (∫ y, ‖covDivCurvature S (Bp t) y‖ ^ 2) ≤
      4 * (1 + N) * M * J ^ (1 / 4 : ℝ) * t⁻¹ := by
  intro N F growth
  let α := deltaLossOf ϰ
  let E (r : ℝ) := ∫ y, ‖covDivCurvature S (Bp r) y‖ ^ 2
  let X := Real.exp (N * ∫ r in s..T, F Bm r)
  let Y := Real.exp (N * ∫ r in (0 : ℝ)..t, F Bp r)
  let Q := (curvNorm S Bp (fun r => curvature S (Bp r)) 0 t 0).toReal
  let U := (1 + N) * M
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hLoss (w : ℝ) (B : ℝ → Torus2 → Conn)
      (hB : lossFactor S C₀ ϰ w B ≤ ENNReal.ofReal (w ^ (-α))) {i : ℕ} (hi : i ≤ 10) :
      gronwallPertLoss S C₀ w B i ≤ ENNReal.ofReal (w ^ (-α)) :=
    (gronwallPertLoss_mono_k S C₀ w B hi).trans
      ((AdmissibleRestart.gronwallPertLoss_ten_le_lossFactor S C₀ ϰ w B).trans hB)
  have hExp (w : ℝ) (hw : 0 ≤ w) (B : ℝ → Torus2 → Conn) :
      ENNReal.ofReal (Real.exp (N * ∫ r in (0 : ℝ)..w, F B r)) ≤
        gronwallPertLoss S C₀ w B 2 :=
    (ofReal_exp_curvature01_le_gronwallFactor S B hN hw).trans
      ((gronwallFactor_mono_const hC₀ _ _ _).trans (gronwallFactor_le_gronwallPertLoss S C₀ w B 2))
  have hX : X ≤ T ^ (-α) := by
    have hWindow : (∫ r in s..T, F Bm r) ≤ ∫ r in (0 : ℝ)..T, F Bm r :=
      intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
        (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWindow hN)).trans ?_
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT.1.le _)).1
      ((hExp T hT.1.le Bm).trans (hLoss T Bm hIn (by decide)))
  have hY : Y ≤ (gronwallPertLoss S C₀ t Bp 2).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hLoss t Bp hOut (by decide)))).1 (hExp t ht.le Bp)
  have hGrad : Real.sqrt t * Real.sqrt (E t) ≤
      (1 + N * Q) * Real.sqrt (∫ r in (0 : ℝ)..t, E r) := by
    rw [← Real.sqrt_mul ht.le]
    simpa only [E, N, Q, ← Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
      using sqrt_time_mul_curvatureGradient_energy_le_curvNorm S ht hFlow
  have hGrow : Y * (1 + N * Q) ≤ (1 + N) * t ^ (-α) := calc
    _ ≤ (gronwallPertLoss S C₀ t Bp 2).toReal * (1 + N * Q) :=
      mul_le_mul_of_nonneg_right hY (by dsimp only [Q]; positivity)
    _ ≤ (1 + N) * (gronwallPertLoss S C₀ t Bp 3).toReal :=
      gronwallPertLoss_two_mul_curvatureGradient_loss_le S ht le_rfl hFlow
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLoss t Bp hOut (by decide))).trans_eq
        (ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _))) (by positivity)
  have hYR : Y * Real.sqrt (E t) ≤ U * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α) := calc
    _ = (Real.sqrt t)⁻¹ * (Y * (Real.sqrt t * Real.sqrt (E t))) := by
      rw [show (Real.sqrt t)⁻¹ * (Y * (Real.sqrt t * Real.sqrt (E t))) =
        ((Real.sqrt t)⁻¹ * Real.sqrt t) * (Y * Real.sqrt (E t)) by ring,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr ht), one_mul]
    _ ≤ (Real.sqrt t)⁻¹ * (((1 + N) * t ^ (-α)) * (M * H ^ (-1 / 2 - α))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_left hGrad (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hGrow hDiss (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le,
        show -1 / 2 - α = -(1 / 2) + (-α) by ring, Real.rpow_add ht]
      dsimp only [U]
      ring
  have hWindow : Real.sqrt (T - s) * X ≤ T ^ (1 / 2 - α) := by
    have hSize := Real.sqrt_le_sqrt (sub_le_self T hs.1)
    refine (mul_le_mul hSize hX (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT.1, sub_eq_add_neg]
  have hu : 0 ≤ U := by dsimp only [U]; positivity
  have hα₀ : 0 ≤ α := by unfold α deltaLossOf; positivity
  have ht₁ := htH.trans hH
  have htp : t ^ (-1 / 2 - α) ≤ t ^ (-1 / 2 - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
  have hBudget := forecastCross_budget_le_internal hT ht htH hH hJ hScale hα
  have hgrowth : growth = X * Y := by dsimp only [growth, X, Y]; rw [mul_add, Real.exp_add]
  calc
    _ = 4 * ((Real.sqrt (T - s) * X) * (Y * Real.sqrt (E t))) := by
      rw [hgrowth]
      change 4 * (X * Y) * Real.sqrt (T - s) * Real.sqrt (E t) = _
      ring
    _ ≤ 4 * (T ^ (1 / 2 - α) * (U * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hWindow hYR
        (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hT.1.le _))
        (by norm_num)
    _ ≤ 4 * U * (T ^ (1 / 2 - α) * t ^ (-1 / 2 - 2 * α) * H ^ (-1 / 2 - α)) := by
      rw [show 4 * (T ^ (1 / 2 - α) * (U * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α))) =
        4 * U * (T ^ (1 / 2 - α) * t ^ (-1 / 2 - α) * H ^ (-1 / 2 - α)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htp (Real.rpow_nonneg hT.1.le _))
          (Real.rpow_nonneg (ht.le.trans htH) _)) (by positivity)
    _ ≤ 4 * U * (J ^ (1 / 4 : ℝ) * t⁻¹) :=
      mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = _ := by dsimp only [U]; ring

/-- Internal (#98; G). The delayed connection tests, both connection squares and the
full-window Higgs moment give the ordinary nonnegative forecast majorant. -/
theorem firstForecast_rowsBound_of_moments_internal (S : YMHSetting n 𝔤 V)
    {W : Ω → ℝ → TestDual Noise} [IsProbabilityMeasure P] (hW : IsCylindricalWiener 𝓕 P W)
    {T t s : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : t ∈ Ioc 0 (1 / 128)) (hs : 0 ≤ s) (hsT : s < T)
    {z : Split 𝔤 V} {d : Prepared S} (hPrep : IsPrepared S ϰ T.toNNReal z d)
    {A : Torus2 → Conn} {Bp : ℝ → Torus2 → Conn} (hBp : IsSmoothYMFlowFrom S A Bp)
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {H : Torus2 → V} {γ₁ K Csq Ccross Chiggs : ℝ} (hK : 0 ≤ K)
    (U : Ω → TestDual Conn) (v : Ω → TransferRows 𝔤 V)
    (hu : ∀ᵐ x ∂P, ∃ (F : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
      IsLinearLimit ϰ (T - s) χ ρ
        (fun r y v x => d.q (s + r) y (s + v) x)
        (fun r y v x => d.p (s + r) y (s + v) x)
        (fun r => W x (s + r) - W x s) F Z ∧ U x = F (T - s) ∧
      IsCovHeatPropagationCurv S S.bracket (kappaOf ϰ) t Bp (U x) (v x).a)
    (hSquare :
      let q x := ∫ y, ‖covariantCurl S (Bp t) ((v x).a t) y‖ ^ 2
      let d x := ∫ y, ‖covCodiff S.bracket (Bp t) ((v x).a t) y‖ ^ 2
      Integrable q P ∧ Integrable d P ∧ (∫ x, q x + d x ∂P) ≤ Csq * t⁻¹)
    (hCross :
      let curvSup (B : ℝ → Torus2 → Conn) r := ⨆ y, ‖curvature S (B r) y 0 1‖
      let growth := Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ *
        ((∫ r in s..T, curvSup d.B r) + ∫ r in (0 : ℝ)..t, curvSup Bp r))
      4 * growth * Real.sqrt (T - s) * Real.sqrt (∫ y, ‖covDivCurvature S (Bp t) y‖ ^ 2) ≤
        Ccross * t⁻¹)
    (hHiggs :
      let h x := K * (eLpNorm H 4 volume).toReal ^ (γ₁ - 4) *
        |∫ y, ‖(v x).hplus t y‖ ^ 2 * inner ℝ ((v x).hplus t y) ((v x).hminus t y)|
      Integrable h P ∧ (∫ x, h x ∂P) ≤ Chiggs * t⁻¹) :
    ForecastRowsBound P (fun x => iterationTerms S γ₁ K t Bp H (v x))
      (fun x => forecastMajorant S γ₁ K t Bp H (v x))
      ((2 * Csq + Ccross + Chiggs) * t⁻¹) := by
  obtain ⟨hField, hTests⟩ := firstForecast_connection_pairing_internal S hW hκ hκ₁ hT ht hs hsT
    hPrep hBp hχ hρ U (fun x => (v x).a) hu
  let Aend := Bp t
  let F (x : Torus2) := curvature S Aend x 0 1
  have hSmooth := contDiff_torusLift_slice hBp.1.1 (show t ∈ Ici 0 from ht.1.le)
  have hFlow : IsYMFlowOn S (Icc 0 t) Bp := hBp.1.mono Icc_subset_Ici_self
  have hFtime := Proofs.contDiffOn_curvature_torusLift S ht.1 (m := 1)
    (hFlow.1.of_le (by simp)) 0 1
  have hF' : ContDiff ℝ 1 (F ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun s x => curvature S (Bp s) x 0 1) hFtime
      (show t ∈ Icc 0 t from ⟨ht.1.le, le_rfl⟩)
  have hF : Continuous F := continuous_of_continuous_comp_torusProj hF'.continuous
  have hb := forecastBracket_integrable_internal S P hF hField
  have hv : ∀ᵐ x ∂P, ContDiff ℝ 2 ((v x).a t ∘ torusProj) := by
    filter_upwards [hu] with x ⟨_, _, _, _, hProp⟩
    exact (contDiff_torusLift_slice hProp.1.1 (show t ∈ Ioc 0 t from ⟨ht.1, le_rfl⟩)).of_le
      (by simp)
  have hA : ContDiff ℝ 1 (Aend ∘ torusProj) := hSmooth.of_le (by simp)
  have hDiv : Continuous (covDivCurvature S Aend) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
    refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous (fun x => covDivCurvature S Aend x 0)
      simpa only [covDivCurvature_apply_zero] using continuous_covD_bracket S hA hF' 1
    · change Continuous (fun x => covDivCurvature S Aend x 1)
      simp only [covDivCurvature_apply_one]
      exact (continuous_covD_bracket S hA hF' 0).neg
  obtain ⟨hCrossLp, hCrossBd⟩ :=
    hTests (covDivCurvature S Aend) (hDiv.memLp_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨hc, hCrossMean⟩ := forecastCurl_cross_of_test_moment_internal S hA hF'
    (hv.mono fun _ h => h.of_le (by simp)) (by positivity) hCrossLp hCrossBd
  exact forecastRowsBound_of_moments_internal S P hK (hSmooth.of_le (by simp)) hv
    hSquare.1 hSquare.2.1 hc hb hHiggs.1 hSquare.2.2
    (hCrossMean.trans (le_trans (by ring_nf; exact le_rfl) hCross)) hHiggs.2

section HiggsWindow

open Proofs

local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

/-- Internal (#98; G). The endpoint of each represented Higgs cutoff limit has the
uncut tested response on the original noise window. -/
private theorem firstMean_higgs_cutoff_endpoint (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1) (hT : T ∈ Ioc 0 (1 / 128))
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S (kappaOf ϰ) T A₀ B)
    {q : Kernel Conn} {p : Kernel V}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (hp : IsCovHeatKernel (higgsAct S) T B p)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (Z : Ω → TestDual V)
    (hZ : ∀ᵐ sample ∂P, ∃ (F : ℝ → TestDual Conn) (H : ℝ → TestDual V),
      IsLinearLimit ϰ T χ ρ q p (W sample) F H ∧ Z sample = H T) :
    ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P]
        (hW.noiseHiggs.cylindricalIntegration J : Ω → ℝ) := by
  classical
  borelize V
  let I := Icc (0 : ℝ) T
  let Tn := Real.toNNReal T
  have hTn : (Tn : ℝ) = T := Real.coe_toNNReal _ hT.1.le
  let b : I := ⟨T, hT.1.le, le_rfl⟩
  have ht : T ∈ Ioc 0 T := ⟨hT.1, le_rfl⟩
  have hT₁ : T ≤ 1 := hT.2.trans (by norm_num)
  obtain ⟨X, _, u, hXc, _, _, hXPath, _, hULim, hTest⟩ :=
    hB.exists_continuousHiggsCutoffLimit_with_uncutTestedResponse hκ hκ₁ hT.1 hT₁ hp hρ hχ hW
  have hResp := Proofs.ae_cutoffLinearSum_eq_pathwiseResponse S hW hκ₁ hT.1 hT.2
    hB hq hp hχ hρ
  have hClassical := Proofs.ae_cutoffLinearSum_classical_internal S hW hκ hκ₁ hB hq hp hχ hρ
    hT.1 hT.2
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Torus2
  have hDense (m : ℕ) := (ae_ball_iff hDc).2 fun x (_ : x ∈ D) =>
    hXPath m (b, x) hT.1
  have hEq : ∀ᵐ sample ∂P, Z sample = u sample T := by
    filter_upwards [hZ, hULim, ae_all_iff.2 hDense, hResp, hClassical] with
      sample hZs hULims hDenses hResps hClasss
    obtain ⟨F, H, hLim, hZs⟩ := hZs
    obtain ⟨_, _, _, _, _, _, hRep, _, hH⟩ := hLim
    let cutoff (m : ℕ) (x : Torus2) := (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
    have hField (m : ℕ) : (fun x => X m ((b, x), sample)) = cutoff m := by
      have hX : Continuous (fun x => X m ((b, x), sample)) :=
        (hXc m sample).comp (continuous_const.prodMk continuous_id)
      obtain ⟨_, _, _, _, _, hHC, _, _⟩ := hClasss m
      have hS := contDiff_torusLift_slice
        (f := fun t x => (cutoffLinearSum T χ ρ q p (W sample) m t x).snd) hHC.1 ht
      have hF : Continuous (cutoff m) := continuous_of_continuous_comp_torusProj hS.continuous
      apply Continuous.ext_on hDd hX hF
      intro x hx
      have he : ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m := by rw [one_div, inv_pow]
      have hPath := (hResps m T ht x).2
      change X m ((b, x), sample) = (cutoffLinearSum T χ ρ q p (W sample) m T x).snd
      rw [hPath, he]
      simpa only [pathwiseResponse, ite_eq_left hT.1] using
        (hDenses m x hx).limUnder_eq.symm
    rw [hZs]
    apply LinearMap.ext
    intro φ
    have hTmem : T ∈ Icc (0 : ℝ) T := b.2
    have hf := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hH φ
    have hg := tendsto_apply_of_negHolderUniformLimit hκ (by linarith) hTmem hULims.2.2.2.2 φ
    exact tendsto_nhds_unique hf (hg.congr fun m => by
      have h := ((hRep m).2.2.2.2 T ht).2
      let Xc : C(Torus2, V) :=
        ⟨fun x => X m ((b, x), sample), (hXc m sample).comp (continuous_const.prodMk continuous_id)⟩
      have hXRep : IsRepresentedBy (torusContinuousTestDual Xc) (cutoff m) := by
        rw [← hField m]
        exact isRepresentedBy_torusContinuousTestDual Xc
      have he := congrArg (fun f : TestDual V => f φ) (hXRep.testDual_eq h)
      simpa only [Xc, dite_eq_left hTmem] using he)
  intro φ v
  obtain ⟨J, hJ, hPair⟩ := hTest Tn (NNReal.coe_pos.1 (hTn ▸ hT.1)) hTn.le φ v
  rw [hTn] at hJ hPair
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hEq, hPair] with sample hs h
  simpa only [hs] using h

/-- Internal (#98; G). The outgoing pairing identifies the window rows of the glued
scalar kernel. -/
private theorem firstMean_higgs_pair_window
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual V} (hW : IsCylindricalWiener 𝓕 P W)
    {T : ℝ} (hT : 0 < T)
    {L : ℝ → (Torus2 → V) → Torus2 → V} {p : Kernel V} (hp : IsFundamentalSolOn L T p)
    {Z : Ω → TestDual V}
    (hZ : ∀ (φ : testFunctions) (v : V), ∃ J : cylindricalIntervalClosure V,
      (J : Lp V 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
        covariantSpatialTestedRow p T ⇑(testComponentEmbedding v φ) ∧
      (fun sample => inner ℝ v (Z sample φ)) =ᵐ[P] (hW.cylindricalIntegration J : Ω → ℝ))
    {H : Torus2 → V →L[ℝ] V} (hH : ContDiff ℝ ∞ (H ∘ torusProj))
    {K : ℝ → Torus2 → V →L[ℝ] V}
    (hK : ∀ r ∈ Ioo 0 T, ∀ y, K r y = ∫ z, (H z).comp (p r y T z))
    (hSmooth : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo 0 T ×ˢ univ))
    {C : ℝ} (hBound : ∀ r ∈ Ioo 0 T, ∀ y, ‖K r y‖ ≤ C) :
    Tendsto (fun w : ℝ × ℝ => eLpNorm (fun sample =>
      noisePathIntegral (W sample) K w.1 w.2 - pairKernel (Z sample) H) 2 P)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[<] T)) (𝓝 0) := by
  obtain ⟨F, hF, hLim⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window
    (le_rfl (a := (0 : ℝ))) hT hSmooth hBound
  obtain ⟨J, hJ, hPair⟩ :=
    hW.exists_pairKernel_eq_cylindricalVectorIntegral_of_uncutTests le_rfl hp hH hZ
  have hEq : F = J := by
    funext j
    apply Subtype.ext
    apply Lp.ext
    refine (hF j).trans (Filter.EventuallyEq.trans ?_ (hJ j).symm)
    have hNull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ T := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume T)
    filter_upwards [hNull] with z hz
    have hSame : z.1 ∈ Ioc 0 T ↔ z.1 ∈ Ioo 0 T :=
      ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hz⟩, fun h => Ioo_subset_Ioc_self h⟩
    by_cases h : z.1 ∈ Ioo 0 T
    · have hIn : z ∈ Prod.fst ⁻¹' Ioc 0 T := hSame.mpr h
      rw [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_mem hIn,
        indicator_of_mem (show z ∈ Ioo 0 T ×ˢ (univ : Set Torus2) from ⟨h, mem_univ _⟩),
        cylindricalKernelRow_eq_adjoint, hK z.1 h z.2]
      let e := stdOrthonormalBasis ℝ V
      let A : (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.apply ℝ V (e j)).comp
        (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
      change A (∫ y, (H y).comp (p z.1 z.2 T y)) = _
      have hpc : Continuous (fun y : Torus2 => p z.1 z.2 T y) :=
        (continuous_fundamentalSol_spatial_pair_lp hp h.1 h.2 le_rfl).comp
          (continuous_const.prodMk continuous_id)
      have hHc : Continuous H := continuous_of_continuous_comp_torusProj hH.continuous
      rw [← A.integral_comp_comm (𝕜 := ℝ) (Fₗ := V)
        ((hHc.clm_comp hpc).integrable_of_hasCompactSupport (.of_compactSpace _))]
      apply integral_congr_ae
      filter_upwards with y
      change ((H y).comp (p z.1 z.2 T y)).adjoint (e j) = _
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    · have hIn : z ∉ Prod.fst ⁻¹' Ioc 0 T := fun hz => h (hSame.mp hz)
      have hOut : z ∉ Ioo 0 T ×ˢ (univ : Set Torus2) := fun hz => h hz.1
      simp only [covariantSpatialTestedRow, cylindricalKernelRowOn, indicator_of_notMem hIn,
        indicator_of_notMem hOut]
  rw [hEq] at hLim
  exact hLim.congr fun w => eLpNorm_congr_ae (EventuallyEq.rfl.sub hPair.symm)

/-- Internal (#98; G). A fixed-history Higgs pairing has its Wiener window moment and
the smooth regular transfer obeys the spatial norm bounds of the input. -/
theorem firstForecast_higgs_window_moments_internal (S : YMHSetting n 𝔤 V)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual Noise} (hW : IsCylindricalWiener 𝓕 P W)
    {ϰ T t : ℝ} (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hT : T ∈ Ioc 0 (1 / 128)) (ht : 0 < t)
    {z : Split 𝔤 V} {d : Prepared S} (hd : IsPrepared S ϰ (Real.toNNReal T) z d)
    {A : Torus2 → Conn} {Bstar : ℝ → Torus2 → Conn}
    (hBstar : IsSmoothYMFlowFrom S A Bstar)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    {f : Torus2 → V} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M) (hPoint : ∀ x, ‖f x‖ ≤ M)
    (v : Ω → TransferRows 𝔤 V)
    (hv : ∀ᵐ sample ∂P, ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) (Hplus : TestDual V),
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧ IsRepresentedBy Hplus f ∧
      IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar Hplus (v sample).hplus ∧
      IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar (Z T) (v sample).hminus) :
    let X sample := ∫ x, ‖(v sample).hplus t x‖ ^ 2 *
      inner ℝ ((v sample).hplus t x) ((v sample).hminus t x)
    MemLp X 2 P ∧ eLpNorm X 2 P ≤
      ENNReal.ofReal (2 * Real.sqrt T * M) * eLpNorm f 4 volume ^ (2 : ℕ) := by
  classical
  intro X
  unfold IsPrepared at hd
  rw [Real.coe_toNNReal _ hT.1.le] at hd
  obtain ⟨_, _, _, _, _, _, _, _, hInit, _, _, _, _, _, _, hq, _, hp⟩ := hd
  have hFlow : IsYMFlowOn S (Icc 0 t) Bstar := IsYMFlowOn.mono hBstar.1 Icc_subset_Ici_self
  have hFlow' : IsYMFlowOn S (Ioc 0 t) Bstar := hFlow.mono Ioc_subset_Icc_self
  obtain ⟨⟨pp, hpp⟩, _⟩ := existsUnique_isCovHeatKernel_of_liftedEvolution S ht hFlow'
  obtain ⟨K, hK, hKId, hKbound⟩ := exists_covHeatKernel_closed_source_joint
    (higgsAct S) S.inner_rhoStar_left (half_pos ht) (half_lt_self ht) le_rfl hFlow.1 hpp
  have hKzero : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => K 0 (torusProj p.1) (torusProj p.2)) :=
    hK.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl, (half_pos ht).le⟩, mem_univ _⟩)
  have hKcont : Continuous (Function.uncurry (K 0)) :=
    (torusProj_isOpenQuotientMap.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
      hKzero.continuous
  have hKbd : ∀ y x, ‖K 0 y x‖ ≤ torusHeatKernel t (x - y) := by
    simpa only [sub_zero] using hKbound 0 ⟨le_rfl, (half_pos ht).le⟩
  let Φ (x : Torus2) := ∫ y, K 0 y x (f y)
  have hΦ : Continuous Φ := by
    simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
      (μ := (volume : Measure Torus2)) (f := fun x y => K 0 y x (f y))
      ((hKcont.comp (continuous_snd.prodMk continuous_fst)).clm_apply (hf.comp continuous_snd))
      isCompact_univ
  have hΦ₄ : eLpNorm Φ 4 volume ≤ eLpNorm f 4 volume :=
    eLpNorm_integral_le_of_norm_le_torusHeatKernel ht hKcont hKbd
      (⟨f, hf⟩ : C(Torus2, V)) (by norm_num)
  have hΦbd (x : Torus2) : ‖Φ x‖ ≤ M := by
    have hk : Continuous (fun y => torusHeatKernel t (x - y)) :=
      (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)
    change ‖∫ y, K 0 y x (f y)‖ ≤ M
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, M * torusHeatKernel t (x - y) := by
        have hc := ((hKcont.comp (continuous_id.prodMk
          (continuous_const : Continuous fun _ : Torus2 => x))).clm_apply hf).norm
        apply integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
          ((continuous_const.mul hk).integrable_of_hasCompactSupport (.of_compactSpace _))
        intro y
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul (hKbd y x) (hPoint y) (norm_nonneg _) (torusHeatKernel_pos ht _).le).trans_eq
            (mul_comm _ _))
      _ = M := by
        have hEven : (fun y => torusHeatKernel t (x - y)) = fun y => torusHeatKernel t (y - x) := by
          funext y
          rw [← neg_sub y x, torusHeatKernel_neg ht]
        rw [integral_const_mul, hEven, integral_sub_right_eq_self (torusHeatKernel t) x,
          integral_torusHeatKernel ht, mul_one]
  have hPlus : ∀ᵐ sample ∂P, (v sample).hplus t = Φ := by
    filter_upwards [hv] with sample ⟨_, _, _, _, hRep, hProp, _⟩
    funext x
    exact hProp.apply_eq_integral_sourceSlice S.inner_rhoStar_left hFlow'.1 hκ
      (hκ₁.le.trans (by norm_num)) hRep hf hpp (half_pos ht) (half_lt_self ht) le_rfl x hK hKId
  let Pg : Kernel V := fun r y _ x => ∫ w, (K 0 w x).comp (d.p r y T w)
  have hpm : IsCovHeatKernel (higgsAct S) (T - 0) (fun r => d.B (0 + r)) d.p := by
    simpa only [sub_zero, zero_add] using hp
  have hGlue : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y x,
      Pg s y (T + t) x = ∫ w, (K 0 w x).comp (d.p (s - 0) y (T - 0) w) := by
    simp only [Pg, sub_zero, implies_true]
  have hTt : T < T + t := lt_add_of_pos_right _ ht
  have hSmooth := contDiffOn_higgsJumpKernel_source S hpm hKzero hGlue
  have hJoint := continuous_higgsJumpKernel_target S hpm hKcont hGlue
  have hCont (s : ℝ) (hs : s ∈ Ioo 0 T) (y : Torus2) : Continuous (fun x => Pg s y (T + t) x) :=
    (hJoint s hs).comp (continuous_const.prodMk continuous_id)
  have hBound := norm_higgsJumpKernel_le S hTt hInit.1.2.1 hpm
    (by simpa only [add_sub_cancel_left] using hKbd) hGlue
  obtain ⟨C, hC⟩ := exists_norm_higgsJumpKernel_le_uniform hTt hBound
  let R (sample : Ω) := ∃ (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
    IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U Z ∧
    IsCovHeatPropagation (higgsAct S) (kappaOf ϰ) t Bstar (Z T) (v sample).hminus
  let Z (sample : Ω) : TestDual V :=
    if h : R sample then h.choose_spec.choose T else 0
  have hR : ∀ᵐ sample ∂P, R sample :=
    hv.mono fun _ ⟨U, Z, _, hLim, _, _, hProp⟩ => ⟨U, Z, hLim, hProp⟩
  have hZ : ∀ᵐ sample ∂P, ∃ U F,
      IsLinearLimit ϰ T χ ρ d.q d.p (W sample) U F ∧ Z sample = F T := by
    filter_upwards [hR] with sample hs
    exact ⟨hs.choose, hs.choose_spec.choose, hs.choose_spec.choose_spec.1,
      by simp only [Z, dite_eq_left hs]⟩
  have hTests := firstMean_higgs_cutoff_endpoint S hW hκ hκ₁ hT hInit hq hp hχ hρ Z hZ
  obtain ⟨G, hG, hLim⟩ := hW.noiseHiggs.exists_stronglyMeasurable_windowField
    le_rfl hT.1 hSmooth hC hCont
  have hVal (x : Torus2) : (fun sample => G (x, sample)) =ᵐ[P]
      fun sample => (v sample).hminus t x := by
    have hKx : ContDiff ℝ (⊤ : ℕ∞) ((fun y => K 0 y x) ∘ torusProj) := by
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      exact hKzero.comp (contDiff_id.prodMk contDiff_const)
    have hWindow := firstMean_higgs_pair_window hW.noiseHiggs hT.1 hp hTests hKx
      (fun s hs y => by simpa only [sub_zero] using hGlue s hs y x) (hSmooth x) (hC x)
    refine (tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hLim x))
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWindow)).trans ?_
    filter_upwards [hR] with sample hs
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    let i (q : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (q.1, q.2, ξ)
    have hi : ContDiff ℝ (⊤ : ℕ∞) i :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hm : MapsTo i (Icc 0 (t / 2) ×ˢ univ) (Icc 0 (t / 2) ×ˢ univ) :=
      fun _ hq => ⟨hq.1, mem_univ _⟩
    have hKslice : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × (Fin 2 → ℝ) => K q.1 (torusProj q.2) (torusProj ξ))
        (Icc 0 (t / 2) ×ˢ univ) := hK.comp hi.contDiffOn hm
    have hvp := hs.choose_spec.choose_spec.2
    simpa only [Z, dite_eq_left hs] using (completed_scalar_pair_internal S hκ hκ₁
      (half_pos ht) (half_lt_self ht) le_rfl hFlow' hpp hvp (torusProj ξ) hKslice
      (fun s hs y => hKId s hs y (torusProj ξ))).symm
  have hMinus : ∀ᵐ sample ∂P, Continuous ((v sample).hminus t) := by
    filter_upwards [hR] with sample hs
    exact continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice
      hs.choose_spec.choose_spec.2.1.1 (show t ∈ Ioc 0 t from ⟨ht, le_rfl⟩)).continuous
  have hJointEq := jointly_ae_eq_of_continuous_slices hG hMinus hVal
  have hswap := Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure Torus2))
  let Ψ (x : Torus2) := ‖Φ x‖ ^ 2 • Φ x
  have hΨ : MemLp Ψ 2 :=
    ((hΦ.norm.pow 2).smul hΦ).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hIntEq : (fun sample => ∫ x, inner ℝ (Ψ x) (G (x, sample))) =ᵐ[P] X := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hJointEq), hPlus]
      with sample hs hP
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    change G (x, sample) = (v sample).hminus t x at hx
    simp only [Ψ, hP, hx, real_inner_smul_left]
  let e := stdOrthonormalBasis ℝ V
  have hChaos := hW.noiseHiggs.eLpNorm_integral_inner_windowField_le le_rfl hT.1 hSmooth
    hC hCont hG.aestronglyMeasurable hLim hΨ e (le_rfl : (2 : ℝ) ≤ 2)
  have hVar := (setIntegral_sum_sq_integral_inner_norm_sq_smul_higgsJumpKernel_le
    hT.1 hTt hSmooth hJoint hBound hΦ e).2
  have hFour : Real.sqrt ((2 : ℝ) + 2) = 2 := by
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ENNReal.ofReal_ofNat, hFour] at hChaos
  refine ⟨hChaos.1.ae_eq hIntEq, ?_⟩
  rw [← eLpNorm_congr_ae hIntEq]
  refine hChaos.2.trans ?_
  calc
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (T * ∫ x, ‖Φ x‖ ^ 6)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by simpa only [sub_zero] using hVar))
        (by norm_num)
    _ = ENNReal.ofReal (2 * Real.sqrt T) * eLpNorm Φ 6 volume ^ (3 : ℕ) := by
      rw [Real.sqrt_mul hT.1.le, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ofReal_sqrt_integral_norm_pow_six_eq_eLpNorm_cube hΦ]
    _ ≤ ENNReal.ofReal (2 * Real.sqrt T) *
        (ENNReal.ofReal M * eLpNorm f 4 volume ^ (2 : ℕ)) :=
      mul_le_mul_right ((forecastHiggs_six_norm_le_internal hΦ hΦbd).trans
        (mul_le_mul_right (pow_le_pow_left' hΦ₄ 2) _)) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end HiggsWindow

section EndpointTests

variable [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem firstMean_measurable_join : Measurable (completedJoinTests (𝔤 := 𝔤) (V := V)) :=
  Measurable.of_eval fun _ => ((measurable_pi_apply _).comp measurable_fst).add
    ((measurable_pi_apply _).comp measurable_snd)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem firstMean_join_eq {X : Type*} (w : X → ℝ → TestDual Noise) (x : X) :
    completedJoinTests (testedConnectionPath w x, testedHiggsPath w x) = testedWienerPath w x := by
  funext j
  exact (WithLp.prod_inner_apply _ _).symm

private theorem firstMean_map_components {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) :
    P.map (fun x => (testedConnectionPath W x, testedHiggsPath W x)) =
      (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W)) := by
  let σ (x : Ω) : WithTop ℝ≥0 := 0
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 _
  have ht (x : Ω) : shiftNoise W σ x = W x := by
    funext r
    rw [shiftNoise_apply_of_eq_coe (show σ x = (↑(0 : ℝ≥0) : WithTop ℝ≥0) from rfl),
      NNReal.coe_zero, zero_add, hW.zero x, sub_zero]
  have he : shiftNoise W σ = W := funext ht
  simpa only [Measure.restrict_univ, measure_univ, one_smul, WithTop.coe_zero, add_zero, he]
    using hW.map_restrict_testedComponentPaths_partialHistory hσ
      (Eventually.of_forall fun _ => WithTop.zero_ne_top)
      (d := fun _ => 0) measurable_const MeasurableSet.univ

private theorem firstMean_mixed_path {wA wH : ℝ → TestDual Noise}
    (hA : RegularNoisePath wA) (hH : RegularNoisePath wH)
    (c : TestedWienerPath Conn) (h : TestedWienerPath V)
    (hc : c = testedConnectionPath (fun _ : Unit => wA) ())
    (hh : h = testedHiggsPath (fun _ : Unit => wH) ()) :
    ∃ w : ℝ → TestDual Noise, RegularNoisePath w ∧
      (∀ s, noiseConn (w s) = noiseConn (wA s)) ∧
      (∀ s, noiseHiggs (w s) = noiseHiggs (wH s)) ∧
      testedWienerPath (fun _ : Unit => w) () = completedJoinTests (c, h) := by
  let πA : Noise →L[ℝ] Noise := yInl.comp (WithLp.fstₗ 2 ℝ Conn V).toContinuousLinearMap
  let πH : Noise →L[ℝ] Noise := yInr.comp (WithLp.sndₗ 2 ℝ Conn V).toContinuousLinearMap
  let w (s : ℝ) := πA.toLinearMap.comp (wA s) + πH.toLinearMap.comp (wH s)
  have hdist (π : Noise →L[ℝ] Noise) {v : TestDual Noise} (hv : IsDistribution v) :
      IsDistribution (π.toLinearMap.comp v) := by
    obtain ⟨k, C, hC⟩ := hv
    refine ⟨k, ‖π‖ * C, fun φ => (π.le_opNorm (v φ)).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC φ) (norm_nonneg _)
  refine ⟨w, ⟨fun s => (hdist πA (hA.1 s)).add (hdist πH (hH.1 s)), fun φ => ?_⟩,
    fun s => ?_, fun s => ?_, ?_⟩
  · exact (πA.continuous.comp (hA.2 φ)).add (πH.continuous.comp (hH.2 φ))
  · apply LinearMap.ext
    intro φ
    change (wA s φ).fst + 0 = _
    exact add_zero _
  · apply LinearMap.ext
    intro φ
    change 0 + (wH s φ).snd = _
    exact zero_add _
  · funext j
    rw [hc, hh]
    change inner ℝ (w j.1 j.2.1) j.2.2 = _
    rw [WithLp.prod_inner_apply]
    change inner ℝ ((wA j.1 j.2.1).fst + 0) j.2.2.fst +
      inner ℝ (0 + (wH j.1 j.2.1).snd) j.2.2.snd = _
    rw [add_zero, zero_add]
    rfl

omit [IsProbabilityMeasure P] in
private theorem firstMean_measurable_components {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W) :
    Measurable (fun x => (testedConnectionPath W x, testedHiggsPath W x)) := by
  let π (w : TestedWienerPath Noise) : Paths :=
    (fun i => w (i.1, i.2.1, WithLp.toLp 2 (i.2.2, 0)),
      fun i => w (i.1, i.2.1, WithLp.toLp 2 (0, i.2.2)))
  have hπ : Measurable π := (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  convert hπ.comp hW.measurable_testedWienerPath using 1
  funext x
  apply Prod.ext <;> funext i <;>
    simp [π, testedWienerPath, testedConnectionPath, testedHiggsPath,
      WithLp.prod_inner_apply]

private theorem firstMean_ae_join_event {W : Ω → ℝ → TestDual Noise}
    (hW : IsCylindricalWiener 𝓕 P W)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hfin : ∀ᵐ x ∂P, σ x ≠ ⊤)
    {d : Ω → ℝ≥0} (hd : Measurable[hσ.measurableSpace] d)
    {X : Type*} [MeasurableSpace X] {θ : Ω → X}
    (hθ : Measurable[connectionPartialHistory hσ W d] θ)
    {E : Set (X × TestedWienerPath Noise)} (hE : MeasurableSet E) (hFull : WienerFull.{uLaw} E) :
    ∀ᵐ x ∂P, (θ x, completedJoinTests
      (testedConnectionPath (shiftNoise W (fun y => σ y + (d y : WithTop ℝ≥0))) x,
        testedHiggsPath (shiftNoise W σ) x)) ∈ E := by
  let π (x : Ω) := σ x + (d x : WithTop ℝ≥0)
  have hπ : IsStoppingTime 𝓕 π := stoppingTime_add_stoppedDelay hσ hd
  let J (x : X × Paths) := (x.1, completedJoinTests x.2)
  have hJ : Measurable J :=
    measurable_fst.prodMk (firstMean_measurable_join.comp measurable_snd)
  have hν := firstMean_map_components hW
  let ν := (P.map (testedConnectionPath W)).prod (P.map (testedHiggsPath W))
  let f (x : Ω) := (θ x, completedJoinTests (testedConnectionPath (shiftNoise W π) x,
    testedHiggsPath (shiftNoise W σ) x))
  have hθm : Measurable θ := hθ.mono
    ((hW.connectionPartialHistory_le_delayed hσ hd).trans hπ.measurableSpace_le) le_rfl
  borelize Conn V Noise
  have hc : Measurable (testedConnectionPath (shiftNoise W π)) := by
    apply Measurable.of_eval
    intro i
    exact (((WithLp.continuous_fst 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hπ i.1 i.2.1))
  have hh : Measurable (testedHiggsPath (shiftNoise W σ)) := by
    apply Measurable.of_eval
    intro i
    exact (((WithLp.continuous_snd 2 Conn V).inner (𝕜 := ℝ) continuous_const).measurable.comp
      (hW.measurable_shiftNoise hσ i.1 i.2.1))
  have hf : Measurable f := hJ.comp (hθm.prodMk (hc.prodMk hh))
  have hMap : P.map f = ((P.map θ).prod ν).map J := by
    simpa only [Measure.restrict_univ] using
      hW.map_restrict_historyKernel_partialHistory hσ hfin hd hθ hJ MeasurableSet.univ
  refine (ae_map_iff hf.aemeasurable hE).mp ?_
  rw [ae_iff, hMap]
  change (((P.map θ).prod ν).map J) Eᶜ = 0
  rw [Measure.map_apply hJ hE.compl, Measure.prod_apply (hJ hE.compl)]
  rw [← lintegral_zero (μ := P.map θ)]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change ν {u | (x, completedJoinTests u) ∉ E} = 0
  have hPre : MeasurableSet {u : Paths | (x, completedJoinTests u) ∉ E} :=
    hE.compl.preimage (measurable_const.prodMk firstMean_measurable_join)
  dsimp only [ν]
  rw [← hν, Measure.map_apply (firstMean_measurable_components hW) hPre]
  exact ae_iff.1 ((hFull P 𝓕 W hW x).mono fun y hy => by
    simpa only [firstMean_join_eq] using hy)

private theorem firstMean_half_le (b : RestartState S ϰ a ε δ γ₀) :
    (plannedHalf D k b : ℝ) ≤ (stateCap S ϰ a ε δ γ₀ b : ℝ) / 2 := by
  classical
  unfold plannedHalf halfDelay
  dsimp only
  split
  · rw [NNReal.coe_div, NNReal.coe_ofNat]
  · exact div_nonneg (NNReal.coe_nonneg _) (by norm_num)

omit [IsProbabilityMeasure P] in
private theorem firstMean_ae_shifted_limit {W : Ω → ℝ → TestDual Noise}
    (hR : RunData D k χ ρ P 𝓕 W b₀ R) (m : ℕ) :
    ∀ᵐ x ∂P,
      let i := R.runInput W m x
      let s := plannedHalf D k i.1
      let d := D.base.plan i.1
      ∃ Z', IsLinearLimit ϰ (R.T (m + 1) x - s) χ ρ (modWindowQ d s) (modWindowP d s)
        (shiftNoise W (R.plannedMidpoint D k m) x) (windowConn D k i) Z' := by
  filter_upwards [hR.2.2.2.2 m] with x hx
  let i := R.runInput W m x
  let d := D.base.plan i.1
  let s (x : Ω) := plannedHalf D k (R.state m x)
  let T := R.T (m + 1) x
  let w := shiftNoise W (R.t m) x
  let π := R.plannedMidpoint D k m
  have hWin : ModWindowData S ϰ T (s x) χ ρ d w (D.fullA i) (D.fullH i)
      (windowConn D k i) (D.transfer i) := hx.2.2.2.2.2.1
  have hShift : shiftNoise W π x = modWindowNoise w (s x) := by
    let s' (x : Ω) : WithTop ℝ≥0 := s x
    rw [show π = (fun x => R.t m x + s' x) from rfl, ← shiftNoise_shiftNoise W (R.t m) s']
    exact funext fun r => shiftNoise_apply_of_eq_coe
      (show s' x = (s x : WithTop ℝ≥0) from rfl) r
  change ∃ Z', IsLinearLimit ϰ (T - s x) χ ρ (modWindowQ d (s x)) (modWindowP d (s x))
    (shiftNoise W π x) (windowConn D k i) Z'
  by_cases hs : s x = 0
  · have hA : windowConn D k i = D.fullA i := ite_eq_left hs
    have hπx : shiftNoise W π x = w := by
      rw [hShift, hs, NNReal.coe_zero]
      funext r
      change w (0 + r) - w 0 = w r
      rw [zero_add, show w 0 = 0 from shiftNoise_zero x, sub_zero]
    refine ⟨D.fullH i, ?_⟩
    rw [hπx, hA, hs, NNReal.coe_zero, sub_zero]
    have hq : modWindowQ d 0 = d.q := by
      funext r y a z
      simp only [modWindowQ, zero_add]
    have hp : modWindowP d 0 = d.p := by
      funext r y a z
      simp only [modWindowP, zero_add]
    rw [hq, hp]
    exact hWin.1
  · rw [hShift]
    exact (hWin.2.2 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))).1

/-- Internal (#98; G). Select fixed endpoint tests from mixed history and the two fresh paths.
The same kernels read both the stopped run and the fixed-history Wiener windows. -/
theorem firstForecast_endpointTests_internal {W : Ω → ℝ → TestDual Noise}
    {C₀ Krough : ℝ} {E : Set (Input S ϰ a ε δ γ₀)}
    (hOrd : OrdinaryMapData.{uLaw, _, _} D k χ ρ C₀ Krough E)
    (hκ : 0 < kappaOf ϰ) (hκ₁ : kappaOf ϰ < 1)
    (hε : ε ∈ Ioc (0 : ℝ) (10 ^ (-10 : ℤ)))
    (hχ : χ ∈ dyadicCutoffClass) (hρ : ρ ∈ mollifierClass)
    (hW : IsCylindricalWiener 𝓕 P W) (hR : RunData D k χ ρ P 𝓕 W b₀ R)
    (hPartial : PartialData D k P 𝓕 W R) (m : ℕ) :
    ∃ A : Ω × Paths → TestedWienerPath Conn, ∃ H : Ω × Paths → TestedWienerPath V,
      Measurable[(R.H D k W (m + 1)).prod inferInstance] A ∧
      Measurable[(R.H D k W (m + 1)).prod inferInstance] H ∧
      (∀ᵐ x ∂P,
        let i := R.runInput W m x
        let T := R.T (m + 1) x
        let s := plannedHalf D k i.1
        let f := windowConn D k i (T - s)
        let g := D.fullH i T
        let obs := (x, testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
          testedHiggsPath (shiftNoise W (R.t m)) x)
        f ∈ negHolderSpace (-kappaOf ϰ) ∧ g ∈ negHolderSpace (-kappaOf ϰ) ∧
          (∀ φ e, A obs (0, φ, e) = inner ℝ (f φ) e) ∧
          (∀ φ e, H obs (0, φ, e) = inner ℝ (g φ) e)) ∧
      (∀ x, ∀ᵐ y ∂P, ∀ U UH ZA Z,
        let T := R.T (m + 1) x
        let b := R.state m x
        let d := D.base.plan b
        let h : ℝ := plannedHalf D k b
        let w := shiftNoise W (fun _ => (plannedHalf D k b : WithTop ℝ≥0))
        let obs := (x, testedConnectionPath w y, testedHiggsPath W y)
        IsLinearLimit ϰ (T - h) χ ρ (modWindowQ d h) (modWindowP d h) (w y) U ZA →
        IsLinearLimit ϰ T χ ρ d.q d.p (W y) UH Z →
        (∀ φ e, A obs (0, φ, e) = inner ℝ (U (T - h) φ) e) ∧
        (∀ φ e, H obs (0, φ, e) = inner ℝ (Z T φ) e)) := by
  classical
  obtain ⟨hPrep, _, _, hData, _, _, _, _, _⟩ := hOrd
  obtain ⟨hb, hTm, hsm, _, _, _, _⟩ := hR.2.2.2.1 m
  let b := R.state m
  let d := D.base.plan ∘ b
  let T := R.TNN (m + 1)
  let s := plannedHalf D k ∘ b
  let c (x : Ω) := T x - s x
  have hGeometry (x : Ω) : 0 < T x ∧ (T x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (T x) (d x).A₀ (d x).B ∧
      IsCovHeatKernelCurv S S.bracket (T x) (d x).B (d x).q ∧
      IsCovHeatKernel (higgsAct S) (T x) (d x).B (d x).p := by
    obtain ⟨_, _, _, _, _, _, _, _, hI, _, _, _, _, _, _, hq, _, hp⟩ := (hData (b x)).1.1
    refine ⟨NNReal.coe_pos.mp hI.1.1, le_trans ?_ (hε.2.trans (by norm_num)), hI, hq, hp⟩
    change (stateCap S ϰ a ε δ γ₀ (b x) : ℝ) ≤ ε
    rw [stateCap, capOf, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    exact AdmissibleRestart.restartHorizon_le_eps S δ (rOf ϰ) γ₀ _ hε.1.le _ _
  have hShort (x : Ω) : (s x : ℝ) < (T x : ℝ) := by
    have ht := NNReal.coe_pos.mpr (hGeometry x).1
    exact (firstMean_half_le (D := D) (k := k) (b x)).trans_lt (half_lt_self ht)
  have hc (x : Ω) : (c x : ℝ) = (T x : ℝ) - s x :=
    NNReal.coe_sub (NNReal.coe_le_coe.mp (hShort x).le)
  have hcPos (x : Ω) : 0 < c x := NNReal.coe_pos.mp ((hc x).symm ▸ sub_pos.mpr (hShort x))
  have hcLe (x : Ω) : (c x : ℝ) ≤ 1 / 128 :=
    (NNReal.coe_le_coe.mpr tsub_le_self).trans (hGeometry x).2.1
  let B' (x : Ω) (r : ℝ) := (d x).B ((s x : ℝ) + r)
  let q' (x : Ω) := modWindowQ (d x) (s x)
  let p' (x : Ω) := modWindowP (d x) (s x)
  have hInit (x : Ω) : ∃ A₀, IsInitialClassFlow S (kappaOf ϰ) (c x) A₀ (B' x) := by
    obtain ⟨_, _, hI, _, _⟩ := hGeometry x
    by_cases hz : s x = 0
    · exact ⟨(d x).A₀, by simpa only [B', c, hz, tsub_zero, NNReal.coe_zero, zero_add] using hI⟩
    · have hPos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hB' : IsYMFlowOn S (Icc 0 (c x : ℝ)) (B' x) :=
        (hI.1.2.1.comp_const_add (s x)).mono fun r hr =>
          ⟨add_pos_of_pos_of_nonneg hPos hr.1, by linarith only [hr.2, hc x]⟩
      obtain ⟨A₀, _, hA₀⟩ := hB'.exists_isInitialClassFlow_of_Icc hκ
        (NNReal.coe_pos.mpr (hcPos x)) ((hcLe x).trans (by norm_num))
      exact ⟨A₀, hA₀⟩
  choose A₀' hA₀' using hInit
  have hShiftGeometry (x : Ω) : 0 < c x ∧ (c x : ℝ) ≤ 1 / 128 ∧
      IsInitialClassFlow S (kappaOf ϰ) (c x) (A₀' x) (B' x) ∧
      IsCovHeatKernelCurv S S.bracket (c x) (B' x) (q' x) ∧
      IsCovHeatKernel (higgsAct S) (c x) (B' x) (p' x) := by
    obtain ⟨_, _, _, hq, hp⟩ := hGeometry x
    refine ⟨hcPos x, hcLe x, hA₀' x, ?_, ?_⟩
    · rw [hc x]
      exact IsCovHeatKernelCurv.comp_const_add S S.bracket (s x).coe_nonneg hq
    · rw [hc x]
      exact IsFundamentalSolOn.comp_const_add (s x).coe_nonneg hp
  let M := R.H D k W (m + 1)
  have hGM := (hPartial m).1
  let : MeasurableSpace Ω := M
  have hMapB : Measurable (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (b y.1, y.2)) :=
    ((hb.mono hGM le_rfl).comp measurable_fst).prodMk measurable_snd
  have hqm := (hPrep.2.2.2.2.2.1 Prepared.q (Or.inl rfl)).comp hMapB
  have hpm := hPrep.2.2.2.2.2.2.comp hMapB
  let shift (y : Ω × ℝ × Torus2 × ℝ × Torus2) :=
    (y.1, (s y.1 : ℝ) + y.2.1, y.2.2.1, (s y.1 : ℝ) + y.2.2.2.1, y.2.2.2.2)
  have hsM : Measurable s := hsm.mono hGM le_rfl
  have hs' : Measurable (fun y : Ω × ℝ × Torus2 × ℝ × Torus2 => (s y.1 : ℝ)) :=
    hsM.coe_nnreal_real.comp measurable_fst
  have hShiftM : Measurable shift := measurable_fst.prodMk
    ((hs'.add measurable_snd.fst).prodMk (measurable_snd.snd.fst.prodMk
      ((hs'.add measurable_snd.snd.snd.fst).prodMk measurable_snd.snd.snd.snd)))
  have hTM : Measurable T := hTm.mono hGM le_rfl
  obtain ⟨_, H, C, _, hH, hC, hCFull, hHC⟩ := exists_measurable_completedEndpointTests_internal
    S T (fun x => (d x).B) (fun x => (d x).A₀) (fun x => (d x).q) (fun x => (d x).p)
      ϰ χ ρ hκ hκ₁ hχ hρ hTM hqm hpm hGeometry
  obtain ⟨A, _, F, hA, _, hF, hFFull, hAF⟩ := exists_measurable_completedEndpointTests_internal
    S c B' A₀' q' p' ϰ χ ρ hκ hκ₁ hχ hρ (hTM.sub hsM) (hqm.comp hShiftM)
      (hpm.comp hShiftM) hShiftGeometry
  let J (u : Ω × Paths) := (u.1, completedJoinTests u.2)
  have hJ : Measurable J :=
    measurable_fst.prodMk (firstMean_measurable_join.comp measurable_snd)
  have hFull : WienerFull.{uLaw} (C ∩ F) := by
    intro Ω' mΩ' P' hP' 𝓕' W' hW' x
    exact (@hCFull Ω' mΩ' P' hP' 𝓕' W' hW' x).and
      (@hFFull Ω' mΩ' P' hP' 𝓕' W' hW' x)
  let : MeasurableSpace Ω := mΩ
  refine ⟨A ∘ J, H ∘ J, hA.comp hJ, hH.comp hJ, ?_, ?_⟩
  · have hm : Measurable[connectionPartialHistory (R.stop m) W s, M] (id : Ω → Ω) :=
      measurable_id
    have hHit := @firstMean_ae_join_event 𝔤 V _ _ _ _ _ _ Ω mΩ 𝓕 P _ W hW
      (R.t m) (R.stop m) (clock_ne_top hR m) s hsm Ω M id hm (C ∩ F) (hC.inter hF) hFull
    filter_upwards [hHit, firstMean_ae_shifted_limit hR m, hR.2.2.2.2 m] with x hx hL' hsx
    let wA := shiftNoise W (R.plannedMidpoint D k m) x
    let wH := shiftNoise W (R.t m) x
    have hR' (σ : Ω → WithTop ℝ≥0) : RegularNoisePath (shiftNoise W σ x) :=
      ⟨hW.isDistribution_shiftNoise σ x, hW.continuous_shiftNoise σ x⟩
    obtain ⟨w, hw, hπA, hπH, he⟩ := firstMean_mixed_path
      (hR' (R.plannedMidpoint D k m)) (hR' (R.t m)) _ _ rfl rfl
    let obs : Paths := (testedConnectionPath (shiftNoise W (R.plannedMidpoint D k m)) x,
      testedHiggsPath (shiftNoise W (R.t m)) x)
    have hObs : testedWienerPath (fun _ : Unit => w) () = completedJoinTests obs := he
    obtain ⟨Z', hShift⟩ := hL'
    have hWhole : IsLinearLimit ϰ (T x) χ ρ (d x).q (d x).p wH
        (D.fullA (R.runInput W m x)) (D.fullH (R.runInput W m x)) := hsx.2.2.2.2.2.1.1
    let U := windowConn D k (R.runInput W m x)
    have hUL : IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x) wA U Z' := by
      rw [hc x]
      exact hShift
    have hxF : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ F := by
      rw [he]
      exact hx.2
    have hxC : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ C := by
      rw [he]
      exact hx.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · change U ((T x : ℝ) - s x) ∈ negHolderSpace (-kappaOf ϰ)
      rw [← hc x]
      exact hUL.1.1 _ ⟨(c x).coe_nonneg, le_rfl⟩
    · exact hWhole.2.2.1.1 _ ⟨(T x).coe_nonneg, le_rfl⟩
    · intro φ e
      change A (x, completedJoinTests obs) _ = inner ℝ (U ((T x : ℝ) - s x) φ) e
      rw [← hc x, ← hObs]
      exact (hAF x w hxF hw).1 wA U Z' hπA hUL φ e
    · exact fun φ e => by
        change H (x, completedJoinTests obs) _ = _
        rw [← hObs]
        exact (hHC x w hxC hw).2 wH _ _ hπH hWhole φ e
  · intro x
    let σ (y : Ω) : WithTop ℝ≥0 := 0
    let π (y : Ω) : WithTop ℝ≥0 := s x
    have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_const 𝓕 _
    have hbase : shiftNoise W σ = W := by
      funext y r
      rw [shiftNoise_apply_of_eq_coe (show σ y = (↑(0 : ℝ≥0) : WithTop ℝ≥0) from rfl),
        NNReal.coe_zero, zero_add, hW.zero y, sub_zero]
    have htime : (fun y : Ω => σ y + (s x : WithTop ℝ≥0)) = π := funext fun y => zero_add _
    have hm : Measurable[connectionPartialHistory hσ W (fun _ => s x), M] (fun _ => x) :=
      measurable_const
    have hHit := @firstMean_ae_join_event 𝔤 V _ _ _ _ _ _ Ω mΩ 𝓕 P _ W hW
      σ hσ (Eventually.of_forall fun _ => WithTop.zero_ne_top) (fun _ => s x)
      measurable_const Ω M (fun _ => x) hm (C ∩ F) (hC.inter hF) hFull
    rw [htime, hbase] at hHit
    filter_upwards [hHit] with y hy
    intro U UH ZA Z _ _ _ _ _ _ hShift hWhole
    let wA := shiftNoise W π y
    have hHA : RegularNoisePath wA :=
      ⟨hW.isDistribution_shiftNoise π y, hW.continuous_shiftNoise π y⟩
    have hHH : RegularNoisePath (W y) := ⟨fun t => by
      obtain ⟨j, C, hC⟩ := hW.isDistribution y t
      exact ⟨j, C, hC t le_rfl⟩, hW.continuous y⟩
    obtain ⟨w, hw, hπA, hπH, he⟩ := firstMean_mixed_path hHA hHH _ _ rfl rfl
    have hUL : IsLinearLimit ϰ (c x) χ ρ (q' x) (p' x) wA U ZA := by
      rw [hc x]
      exact hShift
    have hxF : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ F := by rw [he]; exact hy.2
    have hxC : (x, testedWienerPath (fun _ : Unit => w) ()) ∈ C := by rw [he]; exact hy.1
    let obs := (testedConnectionPath (fun _ : Unit => wA) (),
      testedHiggsPath (fun _ : Unit => W y) ())
    refine ⟨fun φ e => ?_, fun φ e => ?_⟩
    · change A (x, completedJoinTests obs) _ = inner ℝ (U ((T x : ℝ) - s x) φ) e
      rw [← hc x, ← he]
      exact (hAF x w hxF hw).1 wA U ZA hπA hUL φ e
    · change H (x, completedJoinTests obs) _ = _
      rw [← he]
      exact (hHC x w hxC hw).2 (W y) UH Z hπH hWhole φ e

end EndpointTests

end YangMillsGlobal.Modified
