/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionConn
public import YangMillsGlobal.Frozen.Gauge.IsGaugeActionHiggs
public import YangMillsGlobal.Frozen.Initial.InitialClass
public import YangMillsGlobal.Frozen.InvNorm.GaugeInvNorm
import YangMillsGlobal.Heat.MeasurableHiggsPropagation
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
import YangMillsGlobal.Frozen.Initial.CovDOneForm
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.YMFlow.FlatHeat.Duhamel
import YangMillsGlobal.SYMHEps.ZeroTimeHeatPairing
import YangMillsGlobal.YMFlow.Defs
import YangMillsGlobal.Gauge.NegHolderCompleteness

import YangMillsGlobal.Frozen.Initial.IsInitialClassFlow
import YangMillsGlobal.Gauge.HiggsActionLimit
import YangMillsGlobal.Global.AdmissibleInitialClassFlow
import YangMillsGlobal.Global.MeasurableTerminalGauge
import YangMillsGlobal.YMFlow.Bracket
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.YMFlow.RoughBackgroundRemainderRunningHessian
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.Gauge.ChartSmoothBootstrap
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.Gauge.ChartUniqueness
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.SmoothUniqueness

/-! # A measurable gauge representative in the unit initial class -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

section FlatHeatJets

private abbrev Direction := Fin 2 → ℝ

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def flatHeatEvolutionShifted {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (r : ℝ) (f : C(Torus2, E))
    (q : ℝ × Direction) : E :=
  flatHeatEvolution (Real.toNNReal (q.1 - r)) f (torusProj q.2)

private theorem contDiffOn_flatHeatEvolutionShifted {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : ℝ) (f : C(Torus2, E)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (flatHeatEvolutionShifted r f) (Ioi r ×ˢ Set.univ) := by
  let shift : ℝ × Direction → ℝ × Direction := fun q => (q.1 - r, q.2)
  have hshift : ContDiffOn ℝ (⊤ : ℕ∞) shift (Ioi r ×ˢ Set.univ) := by
    exact (contDiffOn_univ.mpr (by fun_prop)).mono (by intro q hq; trivial)
  have hMaps : MapsTo shift (Ioi r ×ˢ Set.univ) (Ioi 0 ×ˢ Set.univ) := by
    rintro ⟨s, y⟩ ⟨hs, _⟩
    exact ⟨sub_pos.mpr hs, Set.mem_univ _⟩
  have h := (contDiffOn_flatHeatEvolution_positive f).comp hshift hMaps
  exact h

private theorem heatFlow_eq_shiftedFlatHeatEvolution_point {κ : ℝ}
    (hκ : 0 < κ) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (g : ℝ → C(Torus2, OneFormVal 𝔤))
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, g s x = heatFlow s u₀ x)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs₁ : s ≤ 1) (x : Torus2) :
    heatFlow s u₀ x = flatHeatEvolution (Real.toNNReal (s - r)) (g r) x := by
  have hRestart := flatHeatEvolution_heatFlow_restart hκ hr hrs hs₁ hu₀ (g r) (g s)
    (hg r ⟨hr, hrs.trans hs₁⟩)
    (hg s ⟨lt_of_lt_of_le hr hrs, hs₁⟩)
  have hEval := congrArg (fun f : C(Torus2, OneFormVal 𝔤) => f x) hRestart
  rw [hg s ⟨lt_of_lt_of_le hr hrs, hs₁⟩ x] at hEval
  exact hEval.symm

private theorem contDiffOn_heatFlow_on_unit_of_representatives {κ : ℝ}
    (hκ : 0 < κ) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (g : ℝ → C(Torus2, OneFormVal 𝔤))
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, g s x = heatFlow s u₀ x) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Direction => heatFlow q.1 u₀ (torusProj q.2))
      (Ioc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro q hq
  rcases q with ⟨t, y⟩
  rcases hq with ⟨ht, hy⟩
  let r : ℝ := t / 2
  have hr : 0 < r := by dsimp [r]; linarith [ht.1]
  have hrt : r < t := by dsimp [r]; linarith [ht.1]
  let N : Set (ℝ × Direction) := Ioi r ×ˢ Set.univ
  have hqN : (t, y) ∈ N := ⟨hrt, Set.mem_univ _⟩
  have hNopen : IsOpen N := isOpen_Ioi.prod isOpen_univ
  have hNnhds : N ∈ 𝓝 (t, y) := hNopen.mem_nhds hqN
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (flatHeatEvolutionShifted r (g r)) N := by
    simpa only [N] using contDiffOn_flatHeatEvolutionShifted r (g r)
  have hKAt : ContDiffAt ℝ (⊤ : ℕ∞) (flatHeatEvolutionShifted r (g r)) (t, y) :=
    hK.contDiffAt hNnhds
  have hKWithin : ContDiffWithinAt ℝ (⊤ : ℕ∞)
      (flatHeatEvolutionShifted r (g r)) (Ioc (0 : ℝ) 1 ×ˢ Set.univ) (t, y) :=
    hKAt.contDiffWithinAt
  have hEq :
      (fun q : ℝ × Direction => heatFlow q.1 u₀ (torusProj q.2)) =ᶠ[
        𝓝[Ioc (0 : ℝ) 1 ×ˢ Set.univ] (t, y)]
      flatHeatEvolutionShifted r (g r) := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hNnhds] with q hqD hqN'
    rcases q with ⟨s, z⟩
    rcases hqD with ⟨hs, hz⟩
    rcases hqN' with ⟨hrs, hz'⟩
    change heatFlow s u₀ (torusProj z) =
      flatHeatEvolution (Real.toNNReal (s - r)) (g r) (torusProj z)
    exact heatFlow_eq_shiftedFlatHeatEvolution_point hκ hu₀ g hg hr
      (le_of_lt hrs) hs.2 (torusProj z)
  have hEqAt :
      (fun q : ℝ × Direction => heatFlow q.1 u₀ (torusProj q.2)) (t, y) =
        flatHeatEvolutionShifted r (g r) (t, y) := by
    change heatFlow t u₀ (torusProj y) =
      flatHeatEvolution (Real.toNNReal (t - r)) (g r) (torusProj y)
    exact heatFlow_eq_shiftedFlatHeatEvolution_point hκ hu₀ g hg hr
      (le_of_lt hrt) ht.2 (torusProj y)
  exact hKWithin.congr_of_eventuallyEq hEq hEqAt

private theorem contDiff_heatFlow_spatial_of_representatives {κ : ℝ}
    (hκ : 0 < κ) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (g : ℝ → C(Torus2, OneFormVal 𝔤))
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, g s x = heatFlow s u₀ x)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) ((heatFlow t u₀) ∘ torusProj) := by
  let slice : Direction → ℝ × Direction := fun y => (t, y)
  have hJoint := contDiffOn_heatFlow_on_unit_of_representatives hκ hu₀ g hg
  have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) slice Set.univ :=
    contDiffOn_univ.mpr (by fun_prop)
  have hMaps : MapsTo slice Set.univ (Ioc (0 : ℝ) 1 ×ˢ Set.univ) := by
    intro y hy
    exact ⟨ht, Set.mem_univ _⟩
  have hComp := hJoint.comp hSlice hMaps
  simpa only [slice, Function.comp_def] using contDiffOn_univ.mp hComp

private theorem hasDerivAt_heatFlow_eq_flatLap_of_representatives {κ : ℝ}
    (hκ : 0 < κ) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (g : ℝ → C(Torus2, OneFormVal 𝔤))
    (hg : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, g s x = heatFlow s u₀ x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Torus2) :
    HasDerivAt (fun s => heatFlow s u₀ x) (flatLap (heatFlow t u₀) x) t := by
  let r : ℝ := t / 2
  have hr : 0 < r := by dsimp [r]; linarith [ht.1]
  have hrt : r < t := by dsimp [r]; linarith [ht.1]
  have hr₁ : r ≤ 1 := (le_of_lt hrt).trans ht.2.le
  have hGr : ContDiff ℝ 2 ((g r) ∘ torusProj) := by
    have hsp := contDiff_heatFlow_spatial_of_representatives hκ hu₀ g hg
      (t := r) ⟨hr, hr₁⟩
    have hfun : (g r) ∘ torusProj = (heatFlow r u₀) ∘ torusProj := by
      funext y
      exact hg r ⟨hr, hr₁⟩ (torusProj y)
    rw [hfun]
    exact hsp.of_le (by simp)
  have hDpos : 0 < t - r := sub_pos.mpr hrt
  have hD :=
    (hasDerivAt_flatHeatEvolution_eq_flatLap hDpos (g r) hGr x).scomp t
      ((hasDerivAt_id' t).sub_const r)
  have hIoo : Ioo r 1 ∈ 𝓝 t := Ioo_mem_nhds hrt ht.2
  have hEq :
      (fun s => heatFlow s u₀ x) =ᶠ[𝓝 t]
        (fun s => flatHeatEvolution (Real.toNNReal (s - r)) (g r) x) := by
    filter_upwards [hIoo] with s hs
    exact heatFlow_eq_shiftedFlatHeatEvolution_point hκ hu₀ g hg hr
      (le_of_lt hs.1) (le_of_lt hs.2) x
  have hField :
      (flatHeatEvolution (Real.toNNReal (t - r)) (g r) : Torus2 → OneFormVal 𝔤) =
        fun y => heatFlow t u₀ y := by
    funext y
    exact (heatFlow_eq_shiftedFlatHeatEvolution_point hκ hu₀ g hg hr
      (le_of_lt hrt) ht.2.le y).symm
  have hLap := congrArg (fun f : Torus2 → OneFormVal 𝔤 => flatLap f x) hField
  exact (hD.congr_of_eventuallyEq hEq).congr_deriv (by simpa only [one_smul] using hLap)

private theorem covLapCurv_zero_eq_flatLap
    (S : YMHSetting n 𝔤 V) {f : Torus2 → OneFormVal 𝔤}
    (hf : ContDiff ℝ 2 (f ∘ torusProj)) (x : Torus2) :
    covLapCurv S S.bracket (0 : Torus2 → OneFormVal 𝔤) f x = flatLap f x := by
  let act : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := S.bracket.toContinuousBilinearMap
  have hAct : (ContinuousLinearMap.coeLM ℝ).comp act.toLinearMap = S.bracket := by
    ext X Y
    exact S.bracket.toContinuousBilinearMap_apply X Y
  rw [← hAct]
  have hA : ContDiff ℝ 1
      ((fun _ : Torus2 => (0 : OneFormVal 𝔤)) ∘ torusProj) := contDiff_const
  change covLapCurv S _ (fun _ : Torus2 => 0) f x = flatLap f x
  rw [covLapCurv_eq_sum_torusPartial_add S act hA hf x]
  ext i
  simp [flatLap, covLapCurvFirstOrder_apply, covLapCurvZerothOrder_apply,
    covLapFirstOrder, covLapZerothOrder, curvature, torusPartial]

private theorem isCovHeatPropagationCurv_zero_heatFlow_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) {u₀ : TestDual (OneFormVal 𝔤)}
    (hu₀ : u₀ ∈ negHolderSpace (-κ)) :
    IsCovHeatPropagationCurv S S.bracket κ 1
      (fun _ => 0) u₀ (fun t x => heatFlow t u₀ x) := by
  obtain ⟨U, hU, hU₀, g, hg, hRep⟩ :=
    exists_contNegHolderOn_flatHeatTrace hκ zero_le_one le_rfl hu₀
  have hgPoint (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (x : Torus2) :
      g s x = heatFlow s u₀ x := (hRep s hs).1 x
  have hClass : IsClassicalSolOn
      (fun s => covLapCurv S S.bracket (fun _ => 0)) (Ioc (0 : ℝ) 1)
      (fun s x => heatFlow s u₀ x) := by
    refine ⟨contDiffOn_heatFlow_on_unit_of_representatives hκ hu₀ g hgPoint, ?_⟩
    intro t ht x
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [interior_Ioc] using ht
    have hDeriv :=
      hasDerivAt_heatFlow_eq_flatLap_of_representatives hκ hu₀ g hgPoint ht' x
    have hsp := contDiff_heatFlow_spatial_of_representatives hκ hu₀ g hgPoint
      ⟨ht'.1, ht'.2.le⟩
    have hOp := covLapCurv_zero_eq_flatLap S (hsp.of_le (by simp)) x
    exact hDeriv.congr_deriv hOp.symm
  change IsPropagationFrom (fun s => covLapCurv S S.bracket (fun _ => 0)) κ 1 u₀
    (fun s x => heatFlow s u₀ x)
  refine ⟨hClass, ?_, ?_⟩
  · refine ⟨U, hU, hU₀, ?_⟩
    intro t ht
    have hfun : (g t : Torus2 → OneFormVal 𝔤) = fun x => heatFlow t u₀ x := by
      funext x
      exact hgPoint t ht x
    simpa only [hfun] using (hRep t ht).2
  · refine ⟨(negHolderNorm (-κ) u₀).toReal, ?_⟩
    intro t ht x
    have hN : negHolderNorm (-κ) u₀ ≠ ⊤ :=
      negHolderNorm_ne_top_of_mem_negHolderSpace (neg_lt_zero.mpr hκ) hu₀
    have hBound := le_negHolderNorm_of_isDistribution
      (neg_lt_zero.mpr hκ) hu₀.1 ht x
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      ENNReal.ofReal_le_iff_le_toReal hN] at hBound
    simpa only [neg_neg] using hBound

private theorem covDOneForm_zero_eq_torusPartial_flat (S : YMHSetting n 𝔤 V)
    {f : Torus2 → OneFormVal 𝔤} (hf : ContDiff ℝ 1 (f ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covDOneForm S.bracket (0 : Torus2 → OneFormVal 𝔤) i f x = torusPartial i f x := by
  apply PiLp.ext
  intro j
  change covD S.bracket 0 i (fun y => f y j) x = torusPartial i f x j
  have hzero : (0 : OneFormVal 𝔤) i = 0 := PiLp.zero_apply _ _
  have hAct : S.bracket ((0 : OneFormVal 𝔤) i) (f x j) = 0 := by simp
  rw [covD, Pi.zero_apply, hAct, add_zero]
  exact torusPartial_clm_comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j) hf i x

private theorem measurable_flatHeat_tested
    {X : Type*} [MeasurableSpace X] (u : X → TestDual (OneFormVal 𝔤))
    (hu : ∀ φ, Measurable[_, borel (OneFormVal 𝔤)] (fun x => u x φ)) (t : ℝ) (y : Torus2) :
    Measurable[_, borel (OneFormVal 𝔤)] (fun x => heatFlow t (u x) y) := by
  borelize (OneFormVal 𝔤)
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  have hsum : Measurable (fun x : X => ∑' k : Fin 2 → ℤ,
      Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) •
        ((freqAngle k y).cos • u x (trigCos k) + (freqAngle k y).sin • u x (trigSin k))) := by
    refine Measurable.tsum fun k => ?_
    have hcos := (hu (trigCos k)).const_smul (Real.Angle.cos (freqAngle k y))
    have hsin := (hu (trigSin k)).const_smul (Real.Angle.sin (freqAngle k y))
    exact (hcos.add hsin).const_smul (Real.exp (-t * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)))
  unfold heatFlow
  exact hsum.const_smul ((2 * Real.pi)⁻¹ ^ 2)

private theorem contDiffOn_flatHeat_value_first_second
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) {u : TestDual (OneFormVal 𝔤)}
    (hu : u ∈ negHolderSpace (-κ)) :
    let D := Ioc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 2 → ℝ))
    let v (t : ℝ) (y : Torus2) := heatFlow t u y
    ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2)) D ∧
    (∀ j : Fin 2,
      ContDiffOn ℝ 1
        (fun p : ℝ × (Fin 2 → ℝ) => covDOneForm S.bracket 0 j (v p.1) (torusProj p.2)) D) ∧
    ∀ i j : Fin 2, ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => covDOneForm S.bracket 0 i
        (covDOneForm S.bracket 0 j (v p.1)) (torusProj p.2)) D := by
  let v (t : ℝ) (y : Torus2) := heatFlow t u y
  let D := Ioc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 2 → ℝ))
  have hv : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 2 → ℝ) => v p.1 (torusProj p.2)) D :=
    (isCovHeatPropagationCurv_zero_heatFlow_internal S hκ hu).1.1.of_le (by simp)
  have hPartial (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => torusPartial j (v p.1) (torusProj p.2)) D :=
    contDiffOn_torusPartial_Ioc (f := v) (m := 1)
      (by simpa only [one_add_one_eq_two] using hv) j
  have hEq (j : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 1) :
      covDOneForm S.bracket 0 j (v t) = torusPartial j (v t) :=
    funext fun x => covDOneForm_zero_eq_torusPartial_flat S
      ((contDiff_torusLift_slice (f := v) hv ht).of_le (by decide)) j x
  have hD (j : Fin 2) : ContDiffOn ℝ 1
      (fun p : ℝ × (Fin 2 → ℝ) => covDOneForm S.bracket 0 j (v p.1) (torusProj p.2)) D :=
    (hPartial j).congr fun p hp => congrFun (hEq j hp.1) (torusProj p.2)
  refine ⟨hv, hD, ?_⟩
  intro i j
  let w (t : ℝ) := covDOneForm S.bracket 0 j (v t)
  have hJ : ContDiffOn ℝ 0
      (fun p : ℝ × (Fin 2 → ℝ) => torusPartial i (w p.1) (torusProj p.2)) D :=
    contDiffOn_torusPartial_Ioc (f := w) (m := 0) (by simpa only [zero_add] using hD j) i
  exact hJ.continuousOn.congr fun p hp =>
    covDOneForm_zero_eq_torusPartial_flat S (contDiff_torusLift_slice (f := w) (hD j) hp.1)
      i (torusProj p.2)

/-- Tested data determine measurable values of the free heat jets at each
positive time and torus point. -/
private theorem measurable_flatHeat_covD_components_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MeasurableSpace X]
    (u : X → TestDual (OneFormVal 𝔤)) (hu : ∀ x, u x ∈ negHolderSpace (-κ))
    (hum : ∀ φ, Measurable[_, borel (OneFormVal 𝔤)] (fun x => u x φ))
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∀ y, Measurable[_, borel (OneFormVal 𝔤)] (fun x => heatFlow s (u x) y)) ∧
    (∀ j y, Measurable[_, borel (OneFormVal 𝔤)]
      (fun x => covDOneForm S.bracket 0 j (heatFlow s (u x)) y)) ∧
    ∀ i j y, Measurable[_, borel (OneFormVal 𝔤)]
      (fun x => covDOneForm S.bracket 0 i (covDOneForm S.bracket 0 j (heatFlow s (u x))) y) := by
  borelize (OneFormVal 𝔤)
  let v (x : X) := heatFlow s (u x)
  have hm (y : Torus2) : Measurable (fun x => v x y) := measurable_flatHeat_tested u hum s y
  have hReg (x : X) := contDiffOn_flatHeat_value_first_second S hκ (hu x)
  have hV (x : X) : ContDiff ℝ 1 (v x ∘ torusProj) := by
    have hV2 : ContDiff ℝ 2 (v x ∘ torusProj) :=
      contDiff_torusLift_slice (f := fun t => heatFlow t (u x)) (hReg x).1 hs
    exact hV2.of_le (by decide)
  have hmD (j : Fin 2) (y : Torus2) :
      Measurable (fun x => covDOneForm S.bracket 0 j (v x) y) := by
    rw [show (fun x => covDOneForm S.bracket 0 j (v x) y) =
        fun x => torusPartial j (v x) y from
        funext fun x => covDOneForm_zero_eq_torusPartial_flat S (hV x) j y]
    exact measurable_torusPartial hm (fun x => (hV x).differentiable (by simp)) j y
  refine ⟨hm, hmD, ?_⟩
  intro i j y
  have hD (x : X) : ContDiff ℝ 1 (covDOneForm S.bracket 0 j (v x) ∘ torusProj) :=
    contDiff_torusLift_slice (f := fun t => covDOneForm S.bracket 0 j (heatFlow t (u x)))
      ((hReg x).2.1 j) hs
  rw [show (fun x => covDOneForm S.bracket 0 i (covDOneForm S.bracket 0 j (v x)) y) =
      fun x => torusPartial i (covDOneForm S.bracket 0 j (v x)) y from
      funext fun x => covDOneForm_zero_eq_torusPartial_flat S (hD x) i y]
  exact measurable_torusPartial (hmD j) (fun x => (hD x).differentiable (by simp)) i y

private abbrev FlatJetIndex := Option (Fin 2 ⊕ (Fin 2 × Fin 2))

private noncomputable def flatJetExponent (κ : ℝ) : FlatJetIndex → ℝ
  | none => κ / 2
  | some (.inl _) => (1 + κ) / 2
  | some (.inr _) => 1 + κ / 2

private noncomputable def flatJetComponent (S : YMHSetting n 𝔤 V)
    (v : Torus2 → OneFormVal 𝔤) : FlatJetIndex → Torus2 → OneFormVal 𝔤
  | none => v
  | some (.inl j) => covDOneForm S.bracket 0 j v
  | some (.inr (i, j)) => covDOneForm S.bracket 0 i (covDOneForm S.bracket 0 j v)

private theorem norm_flatJet_first_le (S : YMHSetting n 𝔤 V)
    (v : Torus2 → OneFormVal 𝔤) (y : Torus2) (i : Fin 2) :
    ‖covDOneForm S.bracket 0 i v y‖ ≤ ‖covariantGradientOneForm S.bracket 0 v y‖ := by
  let D := covariantGradientOneForm S.bracket 0 v y
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun j _ => ?_
  change ‖D j i‖ ^ 2 ≤ ‖D j‖ ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (D j) i) 2

/-- The free heat path gives a measurable finite common cap for the frozen
two-jet norm on every positive subinterval starting at zero. -/
private theorem exists_measurable_flatHeat_jet_cap_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MeasurableSpace X]
    (u : X → TestDual (OneFormVal 𝔤)) (hu : ∀ x, u x ∈ negHolderSpace (-κ))
    (hum : ∀ φ, Measurable[_, borel (OneFormVal 𝔤)] (fun x => u x φ)) :
    ∃ K : X → ℝ, Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      ∀ x t, t ∈ Ioc (0 : ℝ) 1 →
        covariantHeatJetOrderTwoNormCurv S κ (-κ) t 0 (u x) ≤ ENNReal.ofReal (K x) := by
  classical
  borelize (OneFormVal 𝔤)
  let P := Ioc (0 : ℝ) 1 × Torus2
  let v (x : X) (t : ℝ) := heatFlow t (u x)
  let J (x : X) (i : FlatJetIndex) (p : P) :=
    ENNReal.ofReal ((p.1 : ℝ) ^ flatJetExponent κ i * ‖flatJetComponent S (v x p.1) i p.2‖)
  let M (x : X) := ⨆ i, ⨆ p, J x i p
  have hJc (x : X) (i : FlatJetIndex) : Continuous (J x i) := by
    have h := contDiffOn_flatHeat_value_first_second S hκ (hu x)
    have hc : Continuous (fun p : P => flatJetComponent S (v x p.1) i p.2) := by
      rcases i with _ | (j | ⟨i, j⟩)
      · exact continuous_torusLift_slab (f := v x) h.1.continuousOn
      · exact continuous_torusLift_slab
          (f := fun t => covDOneForm S.bracket 0 j (v x t)) (h.2.1 j).continuousOn
      · exact continuous_torusLift_slab
          (f := fun t => covDOneForm S.bracket 0 i (covDOneForm S.bracket 0 j (v x t)))
          (h.2.2 i j)
    apply ENNReal.continuous_ofReal.comp
    exact (((continuous_subtype_val.comp continuous_fst).rpow_const
      (fun p : P => Or.inl (ne_of_gt p.1.property.1))).mul hc.norm)
  have hJm (i : FlatJetIndex) (p : P) : Measurable (fun x => J x i p) := by
    obtain ⟨h₀, h₁, h₂⟩ := measurable_flatHeat_covD_components_internal S hκ u hu hum p.1.property
    have hm : Measurable (fun x => flatJetComponent S (v x p.1) i p.2) := by
      rcases i with _ | (j | ⟨i, j⟩)
      · exact h₀ p.2
      · exact h₁ j p.2
      · exact h₂ i j p.2
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul hm.norm)
  have hM : Measurable M := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense P
    let : Countable D := hDc.to_subtype
    have heq : M = fun x => ⨆ i, ⨆ p : D, J x i p := by
      funext x
      exact congrArg iSup (funext fun i =>
        iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense (hJc x i).lowerSemicontinuous hDd)
    rw [heq]
    exact Measurable.iSup fun i => Measurable.iSup fun p : D => hJm i p
  have hv (x : X) : IsCovHeatPropagationCurv S S.bracket κ 1 0 (u x) (v x) :=
    isCovHeatPropagationCurv_zero_heatFlow_internal S hκ (hu x)
  have hMfin (x : X) : M x < ⊤ := by
    obtain ⟨CG, CH, _, _, hJets⟩ := exists_weighted_jetBounds_fullSlab_of_isCovHeatPropagationCurv
      (n := n) (𝔤 := 𝔤) (V := V)
    obtain ⟨A, _, hA⟩ := hJets S hκ.le (by norm_num) le_rfl (isYMFlowOn_zero S _) (hv x)
    let G := CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket 0 0 1 * A
    let H := CH * (2 : ℝ) ^ (κ / 2) * curvatureHeatHessianFactor S S.bracket 0 0 1 *
      (A * max 1 (2 * CG * (2 : ℝ) ^ (κ / 2) * curvatureHeatGradientFactor S S.bracket 0 0 1))
    refine lt_of_le_of_lt (b := ENNReal.ofReal (max A (max G H))) ?_ ENNReal.ofReal_lt_top
    refine iSup_le fun i => iSup_le fun p : P => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h₀, h₁, h₂⟩ := hA p.1 p.1.property p.2
    rcases i with _ | (j | ⟨i, j⟩)
    · exact h₀.trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_left (norm_flatJet_first_le S (v x p.1) p.2 j)
        (Real.rpow_nonneg p.1.property.1.le _)).trans
          (h₁.trans (le_max_of_le_right (le_max_left _ _)))
    · exact (mul_le_mul_of_nonneg_left
        (norm_covDOneForm_covDOneForm_le_norm_covariantHessianOneForm S 0 (v x p.1) p.2 i j)
        (Real.rpow_nonneg p.1.property.1.le _)).trans
          (h₂.trans (le_max_of_le_right (le_max_right _ _)))
  let R (x : X) := max 1 (M x).toReal
  have hR (x : X) : 1 ≤ R x := le_max_left _ _
  refine ⟨fun x => 4 * R x, measurable_const.mul (measurable_const.max
    (ENNReal.measurable_toReal.comp hM)), fun x => by linarith [hR x], ?_⟩
  intro x T hT
  have hR₀ : 0 ≤ R x := zero_le_one.trans (hR x)
  have hJR (i : FlatJetIndex) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (y : Torus2) :
      t ^ flatJetExponent κ i * ‖flatJetComponent S (v x t) i y‖ ≤ R x := by
    let p : P := (⟨t, ht.1, ht.2.trans hT.2⟩, y)
    have hJM : J x i p ≤ M x := (le_iSup (J x i) p).trans (le_iSup (fun j => ⨆ q, J x j q) i)
    calc
      _ = (J x i p).toReal := (ENNReal.toReal_ofReal (mul_nonneg
        (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))).symm
      _ ≤ (M x).toReal := ENNReal.toReal_mono (ne_of_lt (hMfin x)) hJM
      _ ≤ R x := le_max_right _ _
  have hshort : IsCovHeatPropagationCurv S S.bracket κ T 0 (u x) (v x) :=
    isPropagationFrom_of_horizon_le hT.2 (hv x)
  unfold covariantHeatJetOrderTwoNormCurv
  refine iInf_le_of_le (v x) (iInf_le_of_le hshort ?_)
  have hsum : ENNReal.ofReal (R x) + ENNReal.ofReal (R x) = ENNReal.ofReal (R x + R x) :=
    (ENNReal.ofReal_add hR₀ hR₀).symm
  have hfour : ENNReal.ofReal (R x + R x) + ENNReal.ofReal (R x + R x) =
      ENNReal.ofReal (4 * R x) := by
    rw [← ENNReal.ofReal_add (add_nonneg hR₀ hR₀) (add_nonneg hR₀ hR₀)]
    congr 1
    ring
  unfold covariantHeatJetOrderTwoNormOf covHolderNormOf
  refine max_le (max_le ?_ ?_) ?_
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg]
    exact (weighted_enorm_iSup_le ht.1 (hJR none t ht)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg, add_comm κ, Fin.sum_univ_two, mul_add]
    have hd (j : Fin 2) := weighted_enorm_iSup_le ht.1 (hJR (some (.inl j)) t ht)
    exact (add_le_add (hd 0) (hd 1)).trans
      (hsum.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  · refine iSup₂_le fun t ht => ?_
    rw [neg_neg, show (κ + 2) / 2 = 1 + κ / 2 by ring]
    simp only [Fin.sum_univ_two, mul_add]
    have hd (i j : Fin 2) := weighted_enorm_iSup_le ht.1 (hJR (some (.inr (i, j))) t ht)
    exact (add_le_add (add_le_add (hd 0 0) (hd 0 1)) (add_le_add (hd 1 0) (hd 1 1))).trans
      ((congrArg₂ (· + ·) hsum hsum).trans_le hfour.le)

end FlatHeatJets

section MeasureBackground

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Select a measurable short window using a measurable cap for the flat initial jets. -/
private theorem exists_measurable_zeroRoughBackground_of_cap_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {X : Type*} [MeasurableSpace X]
    (u₀ : X → TestDual Conn) (hu₀ : ∀ x, u₀ x ∈ negHolderSpace (-κ))
    (hu₀m : ∀ φ : testFunctions, Measurable[_, borel Conn] (fun x => u₀ x φ))
    (K : X → ℝ) (hKm : Measurable K) (hK : ∀ x, 1 ≤ K x)
    (hJet : ∀ x t, t ∈ Ioc (0 : ℝ) 1 →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) t 0 (u₀ x) ≤ ENNReal.ofReal (K x)) :
    ∃ (C₀ C : ℝ) (T : X → ℝ) (B U L : X → ℝ → Torus2 → Conn)
      (g : X → ℝ → Torus2 → S.G),
      0 < C ∧ Measurable T ∧ (∀ x, T x ∈ Ioc (0 : ℝ) 1) ∧
      (∀ x, RoughAdmissibleWitness S κ C₀ (T x) (K x) C 0 (u₀ x)
        (B x) (U x) (L x) (g x) (g x 0) ∧ ∀ y, g x (T x) y = 1) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) ∧
      Measurable[_, borel _] (fun p : X × ℝ × Torus2 => gaugeMatrix S (g p.1 p.2.1) p.2.2) := by
  obtain ⟨C₀, hC₀⟩ := (measurable_terminalRoughBackground_internal S).exists
  obtain ⟨c₀, hc₀, C, hC, hBuild⟩ := hC₀ κ hκ hκ'
  let δ := (1 - κ) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hκ']
  let T (x : X) := (c₀ / K x) ^ δ⁻¹
  have hRatio (x : X) : c₀ / K x ∈ Ioc (0 : ℝ) 1 := by
    have hKpos : 0 < K x := zero_lt_one.trans_le (hK x)
    exact ⟨div_pos hc₀.1 hKpos, (div_le_one hKpos).2 (hc₀.2.trans (hK x))⟩
  have hT (x : X) : T x ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos (hRatio x).1 _, Real.rpow_le_one (hRatio x).1.le (hRatio x).2
      (inv_nonneg.mpr hδ.le)⟩
  have hTm : Measurable T :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hδ.le)).measurable.comp (measurable_const.div hKm)
  have hSmall (x : X) :
      gronwallPertLoss S C₀ (T x) 0 2 * ENNReal.ofReal (T x ^ δ * K x) ≤
        ENNReal.ofReal c₀ := by
    have hKpos : 0 < K x := zero_lt_one.trans_le (hK x)
    have hPower : T x ^ δ = c₀ / K x := Real.rpow_inv_rpow (hRatio x).1.le hδ.ne'
    rw [gronwallPertLoss_zero, one_mul, hPower, div_mul_cancel₀ _ hKpos.ne']
  obtain ⟨B, U, L, g, hW, hFields, hgm⟩ := hBuild T K (fun _ => 0) u₀ hTm hKm
    (fun x => ⟨hT x, isYMFlowOn_zero S _, hu₀ x, hK x, hSmall x, hJet x (T x) (hT x)⟩)
    measurable_const hu₀m
  exact ⟨C₀, C, T, B, U, L, g, hC, hTm, hT, hW, hFields B (Or.inl rfl), hgm⟩

private theorem initialClassFlow_of_unit_extension (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hT₁ : T ≤ 1) {u₀ : TestDual Conn}
    {B Bext : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T u₀ B)
    (hFlow : IsYMFlowOn S (Ioc 0 1) Bext) (hAgree : EqOn Bext B (Ioc 0 T)) :
    IsInitialClassFlow S κ 1 u₀ Bext := by
  obtain ⟨V, hV, hVeq⟩ := hB.exists_extend S hκ hT₁
  have hsub : Icc T 1 ⊆ Ioc 0 1 := fun _ ht => ⟨hB.1.1.trans_le ht.1, ht.2⟩
  have hmem : T ∈ Ioc 0 T := ⟨hB.1.1, le_rfl⟩
  have hTail := isYMFlowOn_Icc_unique S
    (S.isYMFlowOn_mono_chart hFlow hsub) (S.isYMFlowOn_mono_chart hV.1.2.1 hsub)
    ((hAgree hmem).trans (hVeq hmem).symm)
  have hEq : EqOn Bext V (Ioc 0 1) := by
    intro t ht
    by_cases htT : t ≤ T
    · exact (hAgree ⟨ht.1, htT⟩).trans (hVeq ⟨ht.1, htT⟩).symm
    · exact hTail t ⟨(le_of_not_ge htT), ht.2⟩
  obtain ⟨⟨hT, _, W, hW, hW₀, hRep⟩, ⟨M, hM⟩, N, hN⟩ := hV
  exact ⟨⟨hT, hFlow, W, hW, hW₀, fun _ ht => hEq ht ▸ hRep _ ht⟩,
    ⟨M, fun _ ht => hEq ht ▸ hM _ ht⟩, N, fun _ ht => hEq ht ▸ hN _ ht⟩

/-- Extend the same samplewise initial-class flow to time one using measurable
smooth continuation from an interior slice of its original short window. -/
private theorem exists_measurable_initialClassFlow_unit_extension_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ)
    {X : Type*} [MeasurableSpace X]
    (T : X → ℝ) (hTm : Measurable T) (hT : ∀ x, T x ∈ Ioc (0 : ℝ) 1)
    (u₀ : X → TestDual Conn) (B : X → ℝ → Torus2 → Conn)
    (hB : ∀ x, IsInitialClassFlow S κ (T x) (u₀ x) (B x))
    (hBm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2)) :
    ∃ B' : X → ℝ → Torus2 → Conn,
      (∀ x, IsInitialClassFlow S κ 1 (u₀ x) (B' x)) ∧
      (∀ x, EqOn (B' x) (B x) (Ioc 0 (T x))) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B' p.1 p.2.1 p.2.2) := by
  let a (x : X) := T x / 2
  have ha (x : X) : a x ∈ Ioc 0 (T x) := ⟨half_pos (hT x).1, (half_lt_self (hT x).1).le⟩
  have ham : Measurable a := hTm.div_const 2
  have hFlow (x : X) := (hB x).1.2.1
  obtain ⟨U, hU, hUm⟩ := measurable_smoothYMFlow_internal S (fun x => B x (a x))
    (fun x => contDiff_torusLift_slice (hFlow x).1 (ha x))
    (fun y => hBm.comp (measurable_id.prodMk (ham.prodMk measurable_const)))
  let W (x : X) (t : ℝ) := U x (t - a x)
  let B' (x : X) (t : ℝ) := if t ≤ a x then B x t else W x t
  have hWm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => W p.1 p.2.1 p.2.2) :=
    hUm.comp (measurable_fst.prodMk
      ((measurable_snd.fst.sub (ham.comp measurable_fst)).prodMk measurable_snd.snd))
  have hB'm : Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B' p.1 p.2.1 p.2.2) := by
    have hCut : MeasurableSet {p : X × ℝ × Torus2 | p.2.1 ≤ a p.1} :=
      measurableSet_le measurable_snd.fst (ham.comp measurable_fst)
    simpa only [B', ite_apply] using hBm.ite hCut hWm
  have hAgree (x : X) :
      IsYMFlowOn S (Ioc 0 1) (B' x) ∧ EqOn (B' x) (B x) (Ioc 0 (T x)) := by
    let d := 1 - a x
    have hW : IsYMFlowOn S (Icc (a x) 1) (W x) := by
      have hU' : IsYMFlowOn S (Icc 0 d) (U x) :=
        S.isYMFlowOn_mono_chart (hU x).1 (fun _ ht => ht.1)
      have hadd : a x + d = 1 := by dsimp only [d]; ring
      exact hadd ▸ hU'.timeShift_Icc (a x)
    have hStart : B x (a x) = W x (a x) := by simpa only [W, sub_self] using (hU x).2.symm
    have hEq : EqOn (B x) (W x) (Icc (a x) (T x)) :=
      isYMFlowOn_Icc_unique S
        (S.isYMFlowOn_mono_chart (hFlow x) (fun _ ht => ⟨(ha x).1.trans_le ht.1, ht.2⟩))
        (S.isYMFlowOn_mono_chart hW (Icc_subset_Icc_right (hT x).2)) hStart
    have hOld : EqOn (B' x) (B x) (Ioc 0 (T x)) := by
      intro t ht
      by_cases h : t ≤ a x
      · exact ite_eq_left h
      · exact (ite_eq_right h).trans (hEq ⟨(lt_of_not_ge h).le, ht.2⟩).symm
    have hNew : EqOn (B' x) (W x) (Icc (a x) 1) := by
      intro t ht
      by_cases h : t ≤ a x
      · obtain rfl : t = a x := le_antisymm h ht.1
        exact (ite_eq_left le_rfl).trans hStart
      · exact ite_eq_right h
    refine ⟨IsYMFlowOn.of_locally_eqOn ?_, hOld⟩
    intro t ht
    by_cases h : t < T x
    · have hsub : Ioc (0 : ℝ) 1 ∩ Iio (T x) ⊆ Ioc 0 (T x) :=
        fun _ hs => ⟨hs.1.1, hs.2.le⟩
      exact ⟨Iio (T x), isOpen_Iio, h, B x,
        S.isYMFlowOn_mono_chart (hFlow x) hsub, hOld.mono hsub⟩
    · have hsub : Ioc (0 : ℝ) 1 ∩ Ioi (a x) ⊆ Icc (a x) 1 :=
        fun _ hs => ⟨hs.2.le, hs.1.2⟩
      refine ⟨Ioi (a x), isOpen_Ioi, ?_, W x, S.isYMFlowOn_mono_chart hW hsub, hNew.mono hsub⟩
      exact (half_lt_self (hT x).1).trans_le (le_of_not_gt h)
  exact ⟨B', fun x => initialClassFlow_of_unit_extension S hκ (hT x).2
    (hB x) (hAgree x).1 (hAgree x).2, fun x => (hAgree x).2, hB'm⟩

end MeasureBackground

section ReadWitness

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Continuous representatives read from the witness's p = ∞ bounds -/

private theorem norm_le_of_eLpNorm_top_le_zeroBackground_internal
    {E : Type*} [NormedAddCommGroup E] {f : Torus2 → E} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hNorm : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M)
    (x : Torus2) : ‖f x‖ ≤ M := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hNorm
  have hClosed : IsClosed {y : Torus2 | ‖f y‖ ≤ M} := isClosed_le hf.norm continuous_const
  have hAE : {y : Torus2 | ‖f y‖ ≤ M} =ᵐ[(volume : Measure Torus2)] univ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    have h := hy.trans hNorm
    rw [← ofReal_norm] at h
    exact propext (iff_true_intro ((ENNReal.ofReal_le_ofReal_iff hM).mp h))
  have hx : x ∈ ({y : Torus2 | ‖f y‖ ≤ M} : Set Torus2) := by
    rw [(hClosed.ae_eq_univ_iff_eq).mp hAE]
    exact mem_univ _
  exact hx

private theorem zeroWitness_curvature_weight_internal {κ t C K : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    t ^ ((1 + κ) / 2) *
        (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) ≤ 2 * C * K := by
  have hCancel₁ : t ^ ((1 + κ) / 2) * t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    have he : (1 + κ) / 2 + -(κ / 2) + -(1 / 2 : ℝ) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hCancel₂ : t ^ ((1 + κ) / 2) * t ^ (-(κ / 2)) = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hRoot : t ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one ht.le ht₁ (by norm_num)
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hTerm₁ : t ^ ((1 + κ) / 2) *
      (C * K * t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ))) = C * K := by
    calc
      _ = C * K * (t ^ ((1 + κ) / 2) * t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ))) := by ring
      _ = C * K := by rw [hCancel₁, mul_one]
  have hTerm₂ : t ^ ((1 + κ) / 2) * (C * K * t ^ (-(κ / 2))) =
      C * K * t ^ (1 / 2 : ℝ) := by
    calc
      _ = C * K * (t ^ ((1 + κ) / 2) * t ^ (-(κ / 2)) ) := by ring
      _ = C * K * t ^ (1 / 2 : ℝ) := by rw [hCancel₂]
  calc
    t ^ ((1 + κ) / 2) * (C * K * t ^ (-(κ / 2)) *
        (t ^ (-(1 / 2 : ℝ)) + 1)) = C * K * (1 + t ^ (1 / 2 : ℝ)) := by
      calc
        _ = t ^ ((1 + κ) / 2) *
              (C * K * t ^ (-(κ / 2)) * t ^ (-(1 / 2 : ℝ))) +
            t ^ ((1 + κ) / 2) * (C * K * t ^ (-(κ / 2)) ) := by ring
        _ = C * K + C * K * t ^ (1 / 2 : ℝ) := by rw [hTerm₁, hTerm₂]
        _ = C * K * (1 + t ^ (1 / 2 : ℝ)) := by ring
    _ ≤ C * K * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add_right hRoot 1) hCK
    _ = 2 * C * K := by ring

private theorem zeroWitness_gradient_weight_internal {κ t C K : ℝ}
    (ht : 0 < t) :
    t ^ ((2 + κ) / 2) *
        (2 * (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ))) = 2 * C * K := by
  have hCancel : t ^ ((2 + κ) / 2) * t ^ (-(κ / 2)) * t ^ (-1 : ℝ) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    have he : (2 + κ) / 2 + -(κ / 2) + (-1 : ℝ) = 0 := by ring
    rw [he, Real.rpow_zero]
  calc
    t ^ ((2 + κ) / 2) * (2 * (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ))) =
        2 * C * K * (t ^ ((2 + κ) / 2) * t ^ (-(κ / 2)) * t ^ (-1 : ℝ)) := by ring
    _ = 2 * C * K := by rw [hCancel, mul_one]

/-! ## Same-run witness conversion at the zero reference background -/

/-- Convert the same zero-reference rough witness into the initial-class flow and its initial
gauge action. Curvature and derivative caps come from the witness's `p = ⊤` clauses, read
pointwise using continuity of the actual positive-time flow and full support of torus volume. -/
private theorem zeroBackgroundRoughWitness_to_initialClass_and_gauge_internal
    (S : YMHSetting n 𝔤 V) {κ C₀ T K C : ℝ}
    (hT : T ∈ Ioc (0 : ℝ) 1) (hC : 0 < C) (hK : 1 ≤ K)
    {u₀ : TestDual (OneFormVal 𝔤)}
    {B U L : ℝ → Torus2 → OneFormVal 𝔤} {g : ℝ → Torus2 → S.G}
    (hW : RoughAdmissibleWitness S κ C₀ T K C
      (fun _ _ => (0 : OneFormVal 𝔤)) u₀ B U L g (g 0)) :
    ∃ A : TestDual (OneFormVal 𝔤),
      IsInitialClassFlow S κ T A B ∧ IsGaugeActionConn S κ (g 0) u₀ A := by
  rcases hW with ⟨hg₀, hHolder, hTime, hSmooth, hODE,
    ⟨A₀s, A, hA₀sRep, hGauge, hFlow⟩, hU, hSmoothGauge, hScalar, hRemainder,
    hCurv, hEnergy⟩
  have hA₀sZero : A₀s = 0 := by
    have hZeroRep : IsRepresentedBy
        (torusContinuousTestDual (0 : C(Torus2, OneFormVal 𝔤)))
        (fun _ => (0 : OneFormVal 𝔤)) :=
      isRepresentedBy_torusContinuousTestDual 0
    have hEq := hA₀sRep.testDual_eq hZeroRep
    simpa only [map_zero] using hEq
  have hGauge₀ : IsGaugeActionConn S κ (g 0) u₀ A := by
    simpa only [hA₀sZero, zero_add] using hGauge
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let Fflat (y : Torus2) := curvature S (fun _ => 0) y 0 1
  have hFlat : Fflat = (fun _ => 0) := by
    funext y
    simp [Fflat, curvature, torusPartial]
  have hFlatNorm : eLpNorm Fflat ⊤ volume = 0 := by
    rw [hFlat, eLpNorm_fun_zero]
  have hFlatD (i : Fin 2) : covD S.bracket (fun _ => 0) i Fflat = (fun _ => 0) := by
    rw [hFlat]
    funext y
    simp [covD, torusPartial]
  have hClass : IsInitialClassFlow S κ T A B := by
    refine ⟨hFlow, ⟨2 * C * K, ?_⟩, ⟨2 * C * K, ?_⟩⟩
    · intro t ht x
      have ht₀ : 0 < t := ht.1
      let F := fun y => curvature S (B t) y 0 1
      have hBt := contDiff_torus_slice (f := B) hFlow.2.1.1 ht
      have hFcont : Continuous F := continuous_of_continuous_comp_torusProj
        (contDiff_curvature S (m := 0) (hBt.of_le (by simp)) 0 1).continuous
      have hTop : eLpNorm F ⊤ volume ≤ ENNReal.ofReal
          (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) := by
        have hp := (hCurv t ht ⊤ (Or.inr rfl)).1
        change eLpNorm F ⊤ volume ≤ eLpNorm Fflat ⊤ volume + _ at hp
        rwa [hFlatNorm, zero_add] at hp
      have hM : 0 ≤ C * K * t ^ (-(κ / 2)) *
          (t ^ (-(1 / 2 : ℝ)) + 1) := by positivity
      have hPoint := norm_le_of_eLpNorm_top_le_zeroBackground_internal hFcont hM hTop x
      have hWeight := zeroWitness_curvature_weight_internal (κ := κ) ht.1 (ht.2.trans hT.2) hC.le
        (zero_le_one.trans hK)
      calc
        t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤
            t ^ ((1 + κ) / 2) * ‖F x‖ := by
              rw [twoFormNorm_curvature_eq_norm]
        _ ≤ t ^ ((1 + κ) / 2) *
            (C * K * t ^ (-(κ / 2)) * (t ^ (-(1 / 2 : ℝ)) + 1)) :=
              mul_le_mul_of_nonneg_left hPoint (Real.rpow_nonneg ht.1.le _)
        _ ≤ 2 * C * K := hWeight
    · intro t ht x
      have ht₀ : 0 < t := ht.1
      let F := fun y => curvature S (B t) y 0 1
      have hBt := contDiff_torus_slice (f := B) hFlow.2.1.1 ht
      have hB1 : ContDiff ℝ 1 (B t ∘ torusProj) := hBt.of_le (by simp)
      have hF1 : ContDiff ℝ 1 (F ∘ torusProj) :=
        contDiff_curvature S (m := 1) (hBt.of_le (by simp)) 0 1
      have hDcont (i : Fin 2) : Continuous (covD S.bracket (B t) i F) :=
        continuous_covD_bracket S hB1 hF1 i
      have hDsum : (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i F) ⊤ volume) ≤
          ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ)) := by
        have hp := (hCurv t ht ⊤ (Or.inr rfl)).2
        change (∑ i : Fin 2, eLpNorm (covD S.bracket (B t) i F) ⊤ volume) ≤
          (∑ i : Fin 2, eLpNorm (covD S.bracket (fun _ => 0) i Fflat) ⊤ volume) +
            ENNReal.ofReal (C * K * t ^ (-(κ / 2))) *
              (ENNReal.ofReal (t ^ (-1 : ℝ)) + eLpNorm Fflat ⊤ volume) at hp
        simpa only [hFlatNorm, hFlatD, eLpNorm_fun_zero, Finset.sum_const_zero,
          zero_add, add_zero, ENNReal.ofReal_mul (by positivity :
            0 ≤ C * K * t ^ (-(κ / 2)))] using hp
      have hComponent (i : Fin 2) :
          eLpNorm (covD S.bracket (B t) i F) ⊤ volume ≤
            ENNReal.ofReal (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ)) := by
        exact (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)).trans hDsum
      have hScalar (i : Fin 2) (y : Torus2) :
          ‖covD S.bracket (B t) i F y‖ ≤
            C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ) := by
        have hM : 0 ≤ C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ) := by positivity
        exact norm_le_of_eLpNorm_top_le_zeroBackground_internal (hDcont i) hM
          (hComponent i) y
      let M := C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ)
      have hGrad : ‖covariantGradient S.bracket (B t) F x‖ ≤
          2 * M := by
        have hSq : ‖covariantGradient S.bracket (B t) F x‖ ^ 2 ≤ (2 * M) ^ 2 := by
          rw [covariantGradient, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          have h₀ := hScalar 0 x
          have h₁ := hScalar 1 x
          have hN₀ : 0 ≤ ‖covD S.bracket (B t) 0 F x‖ := norm_nonneg _
          have hN₁ : 0 ≤ ‖covD S.bracket (B t) 1 F x‖ := norm_nonneg _
          have hM : 0 ≤ M := by dsimp [M]; positivity
          dsimp only [M] at h₀ h₁ hM ⊢
          nlinarith [sq_nonneg (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ) -
              ‖covD S.bracket (B t) 0 F x‖),
            sq_nonneg (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ) -
              ‖covD S.bracket (B t) 1 F x‖), hN₀, hN₁, hM]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
      have hDiv : ‖covDivCurvature S (B t) x‖ =
          ‖covariantGradient S.bracket (B t) F x‖ :=
        Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01 S (B t) x
      calc
        t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ =
            t ^ ((2 + κ) / 2) * ‖covariantGradient S.bracket (B t) F x‖ := by rw [hDiv]
        _ ≤ t ^ ((2 + κ) / 2) *
            (2 * (C * K * t ^ (-(κ / 2)) * t ^ (-1 : ℝ))) :=
              mul_le_mul_of_nonneg_left hGrad (Real.rpow_nonneg ht.1.le _)
        _ = 2 * C * K := zeroWitness_gradient_weight_internal ht.1
  exact ⟨A, hClass, hGauge₀⟩

end ReadWitness

section GaugeHiggs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem measuredGaugeHiggs_testLimit_internal (S : YMHSetting n 𝔤 V)
    {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) {g : Torus2 → S.G}
    {u w : TestDual V} (hAct : IsGaugeActionHiggs S κ g u w)
    {f : ℕ → C(Torus2, V)} {F : ℕ → TestDual V}
    (hF : ∀ k, IsRepresentedBy (F k) (f k))
    (hLim : Tendsto (fun k => negHolderNorm (-κ) (F k - u)) atTop (𝓝 0))
    (φ : testFunctions) :
    Tendsto (fun k => ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g y) (f k y))
      atTop (𝓝 (w φ)) := by
  have he : 0 < 1 - κ := by linarith [hAct.1.1]
  obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hAct.1
  have hc : Continuous (fun y => S.representationOperator (g y)) :=
    hM.continuous (Real.toNNReal_pos.mpr he)
  have hg : Tendsto (fun _ : ℕ =>
      holderNormLtOne (1 - κ) (gaugeMatrix S g - gaugeMatrix S g)) atTop (𝓝 0) := by
    simp [holderNormLtOne, he, hAct.1.2.1]
  have h := tendsto_negHolderNorm_gaugeActionHiggs_of_tendsto S hAct
    (fun _ => g) (fun _ => hc) hg f F hF hLim
  have hFin : ∀ᶠ k in atTop, negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun y => S.representationOperator (g y))
        hc (f k)) - w) ≠ ⊤ := by
    filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))]
      with k hk
    exact hk.ne
  have hR : Tendsto (fun k => (negHolderNorm (-κ)
      (continuousFieldDual (mulContinuousField (fun y => S.representationOperator (g y))
        hc (f k)) - w)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  have hEval : Tendsto (fun k =>
      (continuousFieldDual (mulContinuousField (fun y => S.representationOperator (g y))
        hc (f k)) - w) φ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun k =>
      negNormOrderConst * (negHolderNorm (-κ)
        (continuousFieldDual (mulContinuousField (fun y => S.representationOperator (g y))
          hc (f k)) - w)).toReal * cNorm 6 φ)
    · exact hFin.mono fun _ hk =>
        norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hk φ
    · simpa only [mul_zero, zero_mul] using
        ((hR.const_mul negNormOrderConst).mul_const (cNorm 6 φ))
  have hLimit := hEval.add (tendsto_const_nhds (x := w φ))
  have hPoint (k : ℕ) :
      (continuousFieldDual (mulContinuousField
        (fun y => S.representationOperator (g y)) hc (f k))) φ =
        ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g y) (f k y) := by
    simpa only [mulContinuousField, ContinuousMap.coe_mk, S.representationOperator_apply] using
      (isRepresentedBy_continuousFieldDual (mulContinuousField
        (fun y => S.representationOperator (g y)) hc (f k)) φ)
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add, hPoint] using hLimit

/-- Measurability of each tested value of the exact rough Higgs gauge action.
The action itself supplies the negative little-Hölder membership of `u` and
the Holder-gauge condition on `g`; `hum` supplies the tested measurability used
to measure the heat-regularized approximants. -/
private theorem measurable_exact_gaugedHiggs_test_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2)
    {X : Type*} [mX : MeasurableSpace X]
    (g : X → Torus2 → S.G)
    (hgm : Measurable[_, borel _]
      (fun p : X × Torus2 => gaugeMatrix S (g p.1) p.2))
    (u w : X → TestDual V)
    (hum : ∀ φ, Measurable[mX, borel V] (fun x => u x φ))
    (hAct : ∀ x, IsGaugeActionHiggs S κ (g x) (u x) (w x)) :
    ∀ φ, Measurable[mX, borel V] (fun x => w x φ) := by
  borelize V
  let : MeasurableSpace S.G := borel S.G
  let : BorelSpace S.G := ⟨rfl⟩
  let g' (p : X × Torus2) := g p.1 p.2
  have hgm' : Measurable[_, borel S.G] g' := by
    rw [S.isInducing_matrixOf.eq_induced, borel_comap, measurable_comap_iff]
    exact hgm
  have hactm (F : X × Torus2 → V) (hF : Measurable[_, borel V] F) :
      Measurable[_, borel V] (fun p => S.ρ (g' p) (F p)) := by
    exact (S.continuous_ρ.comp continuous_fst |>.clm_apply continuous_snd).measurable.comp
      (hgm'.prodMk hF)
  choose U hU hU₀ F _ hFR using fun x =>
    exists_contNegHolderOn_flatHeatTrace hκ zero_le_one le_rfl ((hAct x).2.1)
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : t k ∈ Ioc (0 : ℝ) 1 := by
    dsimp [t]
    exact ⟨by positivity,
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
  have hTime : Tendsto t atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => Ioc_subset_Icc_self (ht k)⟩
  have hLim (x : X) :
      Tendsto (fun k => negHolderNorm (-κ) (U x (t k) - u x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hU₀] using ((hU x).2 0 (by simp)).comp hTime
  have hW (x : X) (φ : testFunctions) := measuredGaugeHiggs_testLimit_internal S hκ hκ₂
    (hAct x) (fun k => (hFR x (t k) (ht k)).2) (hLim x) φ
  have hHeatm (k : ℕ) (y : Torus2) :
      Measurable[mX, borel V] (fun x => heatFlow (t k) (u x) y) := by
    unfold heatFlow
    apply Measurable.const_smul
    apply Measurable.tsum
    intro j
    exact (((hum (trigCos j)).const_smul _).add ((hum (trigSin j)).const_smul _)).const_smul _
  have hFm (k : ℕ) : Measurable[_, borel V] (fun p : X × Torus2 => F p.1 (t k) p.2) := by
    have h := measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => F x (t k) y)
      (fun x => (F x (t k)).continuous) (fun y => by
        convert hHeatm k y using 1
        funext x
        exact (hFR x (t k) (ht k)).1 y)
    exact h.comp (measurable_snd.prodMk measurable_fst)
  intro φ
  have hMeas (k : ℕ) : Measurable[mX, borel V] (fun x =>
      ∫ y, (φ : Torus2 → ℝ) y • S.ρ (g x y) (F x (t k) y)) :=
    (((continuous_testFunction φ).measurable.comp measurable_snd).smul
      (hactm _ (hFm k))).stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_of_tendsto_metrizable hMeas
    (tendsto_pi_nhds.mpr fun x => hW x φ)

end GaugeHiggs

section MeasuredInitialClass

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Construct the actual initial-class background and gauged Higgs datum
measurably from tested data and a measurable flat heat jet cap. -/
private theorem exists_measurable_gaugedInitialClass_at_unit_of_flat_cap_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {X : Type*} [MeasurableSpace X]
    (A₀ : X → TestDual Conn) (Φ₀ : X → TestDual V)
    (hA₀ : ∀ x, A₀ x ∈ negHolderSpace (-κ)) (hΦ₀ : ∀ x, Φ₀ x ∈ negHolderSpace (-κ))
    (hA₀m : ∀ φ : testFunctions, Measurable[_, borel Conn] (fun x => A₀ x φ))
    (hΦ₀m : ∀ φ : testFunctions, Measurable[_, borel V] (fun x => Φ₀ x φ))
    (K : X → ℝ) (hKm : Measurable K) (hK : ∀ x, 1 ≤ K x)
    (hJet : ∀ x t, t ∈ Ioc (0 : ℝ) 1 →
      covariantHeatJetOrderTwoNormCurv S κ (-κ) t 0 (A₀ x) ≤ ENNReal.ofReal (K x)) :
    ∃ (B : X → ℝ → Torus2 → Conn) (Φ : X → TestDual V),
      (∀ x, ∃ (g : Torus2 → S.G) (A : TestDual Conn), IsGaugeActionConn S κ g (A₀ x) A ∧
        IsGaugeActionHiggs S κ g (Φ₀ x) (Φ x) ∧ InitialClass S κ 1 A (Φ x) ∧
        IsInitialClassFlow S κ 1 A (B x)) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) ∧
      (∀ φ : testFunctions, Measurable[_, borel V] (fun x => Φ x φ)) := by
  obtain ⟨C₀, C, T, B, U, L, g, hC, hTm, hT, hW, hBm, hgm⟩ :=
    exists_measurable_zeroRoughBackground_of_cap_internal S hκ hκ' A₀ hA₀ hA₀m K hKm hK hJet
  choose A hClass hConn using fun x =>
    zeroBackgroundRoughWitness_to_initialClass_and_gauge_internal S
      (hT x) hC (hK x) (hW x).1
  obtain ⟨B', hClass', -, hBm'⟩ :=
    exists_measurable_initialClassFlow_unit_extension_internal S hκ T hTm hT A B hClass hBm
  let g₀ (x : X) := g x 0
  have hg₀ (x : X) : IsHolderGauge S (1 - κ) (g₀ x) :=
    (hW x).1.2.1 0 ⟨le_rfl, (hT x).1.le⟩
  have hgm₀ : Measurable[_, borel _] (fun p : X × Torus2 => gaugeMatrix S (g₀ p.1) p.2) :=
    hgm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  choose Φ hΦ hInit using fun x =>
    (hClass' x).exists_initialClass_after_higgsGauge S hκ hκ' le_rfl (hg₀ x) (hΦ₀ x)
  have hΦm := measurable_exact_gaugedHiggs_test_internal S hκ
    (hκ'.le.trans (by norm_num)) g₀ hgm₀ Φ₀ Φ hΦ₀m hΦ
  exact ⟨B', Φ, fun x => ⟨g₀ x, A x, hConn x, hΦ x, hInit x, hClass' x⟩, hBm', hΦm⟩

/-- Tested little Hölder data admit a measurable unit-horizon Yang–Mills
background and tested-measurable Higgs datum in the same gauge. -/
theorem exists_measurable_gaugedInitialClass_at_unit_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {X : Type*} [MeasurableSpace X]
    (A₀ : X → TestDual Conn) (Φ₀ : X → TestDual V)
    (hA₀ : ∀ x, A₀ x ∈ negHolderSpace (-κ)) (hΦ₀ : ∀ x, Φ₀ x ∈ negHolderSpace (-κ))
    (hA₀m : ∀ φ : testFunctions, Measurable[_, borel Conn] (fun x => A₀ x φ))
    (hΦ₀m : ∀ φ : testFunctions, Measurable[_, borel V] (fun x => Φ₀ x φ)) :
    ∃ (B : X → ℝ → Torus2 → Conn) (Φ : X → TestDual V),
      (∀ x, ∃ (g : Torus2 → S.G) (A : TestDual Conn), IsGaugeActionConn S κ g (A₀ x) A ∧
        IsGaugeActionHiggs S κ g (Φ₀ x) (Φ x) ∧ InitialClass S κ 1 A (Φ x) ∧
        IsInitialClassFlow S κ 1 A (B x)) ∧
      Measurable[_, borel Conn] (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2) ∧
      (∀ φ : testFunctions, Measurable[_, borel V] (fun x => Φ x φ)) := by
  obtain ⟨K, hKm, hK, hJet⟩ := exists_measurable_flatHeat_jet_cap_internal S hκ A₀ hA₀ hA₀m
  exact exists_measurable_gaugedInitialClass_at_unit_of_flat_cap_internal
    S hκ hκ' A₀ Φ₀ hA₀ hΦ₀ hA₀m hΦ₀m K hKm hK hJet

private theorem measurable_gaugeInvNorm_of_unit_bundle_and_scalar_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {X : Type*} [MeasurableSpace X]
    (A₀ : X → TestDual (OneFormVal 𝔤)) (Φ₀ : X → TestDual V)
    (hA₀ : ∀ x, A₀ x ∈ negHolderSpace (-κ))
    (hΦ₀ : ∀ x, Φ₀ x ∈ negHolderSpace (-κ))
    {B : X → ℝ → Torus2 → OneFormVal 𝔤} {Φ : X → TestDual V}
    (hUnit : ∀ x, ∃ (g : Torus2 → S.G) (A : TestDual (OneFormVal 𝔤)),
      IsGaugeActionConn S κ g (A₀ x) A ∧
      IsGaugeActionHiggs S κ g (Φ₀ x) (Φ x) ∧
      InitialClass S κ 1 A (Φ x) ∧
      IsInitialClassFlow S κ 1 A (B x))
    (hBm : Measurable[_, borel (OneFormVal 𝔤)]
      (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    {Ψ : X → ℝ → Torus2 → V}
    (hΨProp : ∀ x, IsCovHeatPropagation
      ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ 1 (B x) (Φ x) (Ψ x))
    (hΨm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, Measurable[_, borel V] (fun sample => Ψ sample s x)) :
    Measurable fun x => gaugeInvNorm S κ (A₀ x) (Φ₀ x) := by
  borelize 𝔤
  borelize V
  borelize (OneFormVal 𝔤)
  have hBcont : ∀ x, ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 2 → ℝ) => B x p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ) := by
    intro x
    obtain ⟨g, A, hConn, hHiggs, hInitial, hFlow⟩ := hUnit x
    exact hFlow.1.2.1.1.of_le (by simp)
  have hΨcont : ∀ x, ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => Ψ x p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ) := by
    intro x
    exact (hΨProp x).1.1.continuousOn
  have hBslice (s : ℝ) (x : Torus2) :
      Measurable (fun sample : X => B sample s x) := by
    exact hBm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hBcomponents : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x j,
      Measurable (fun sample => B sample s x j) := by
    intro s hs x j
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.measurable.comp
      (hBslice s x)
  have hRepMeas := measurable_gaugeInvNormOf_of_contDiffOn_torusLift S κ
    hBcont hΨcont hBcomponents hΨm
  have hEq : (fun x => gaugeInvNorm S κ (A₀ x) (Φ₀ x)) =
      fun x => gaugeInvNormOf S κ (B x) (Ψ x) := by
    funext x
    obtain ⟨g, A, hConn, hHiggs, hInitial, hFlow⟩ := hUnit x
    have hWitness : IsGaugeInvNormWitness S κ (A₀ x) (Φ₀ x) g A (Φ x)
        (B x) (Ψ x) :=
      ⟨hConn, hHiggs, hInitial, hFlow, hΨProp x⟩
    exact gaugeInvNorm_eq_gaugeInvNormOf_of_witness S hκ hκ' (hA₀ x) (hΦ₀ x) hWitness
  rw [hEq]
  exact hRepMeas

/-- The frozen gauge-invariant norm is measurable on tested families of
little Hölder data. -/
theorem measurable_gaugeInvNorm_of_tested_little_internal
    (S : YMHSetting n 𝔤 V) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    {X : Type*} [MeasurableSpace X]
    (A₀ : X → TestDual Conn) (Φ₀ : X → TestDual V)
    (hA₀ : ∀ x, A₀ x ∈ negHolderSpace (-κ)) (hΦ₀ : ∀ x, Φ₀ x ∈ negHolderSpace (-κ))
    (hA₀m : ∀ φ : testFunctions, Measurable[_, borel Conn] (fun x => A₀ x φ))
    (hΦ₀m : ∀ φ : testFunctions, Measurable[_, borel V] (fun x => Φ₀ x φ)) :
    Measurable (fun x => gaugeInvNorm S κ (A₀ x) (Φ₀ x)) := by
  obtain ⟨B, Φ, hUnit, hBm, hΦTest⟩ :=
    exists_measurable_gaugedInitialClass_at_unit_internal S hκ hκ' A₀ Φ₀ hA₀ hΦ₀ hA₀m hΦ₀m
  have hData (sample : X) :
      IsYMFlowOn S (Ioc 0 1) (B sample) ∧
        (∃ C : ℝ, ∀ s ∈ Ioc 0 1, ∀ y,
          s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B sample s) y‖ ≤ C) ∧
        Φ sample ∈ negHolderSpace (-κ) := by
    obtain ⟨g, A, hConn, hHiggs, hInitial, hFlow⟩ := hUnit sample
    exact ⟨hFlow.1.2.1, hFlow.2.2, hInitial.2.1⟩
  obtain ⟨Ψ, hΨProp, hΨm⟩ :=
    exists_measurable_higgsPropagation_at_unit_internal S hκ hκ' B hBm
      (fun sample => (hData sample).1) (fun sample => (hData sample).2.1)
      Φ (fun sample => (hData sample).2.2) hΦTest
  exact measurable_gaugeInvNorm_of_unit_bundle_and_scalar_internal
    S hκ hκ' A₀ Φ₀ hA₀ hΦ₀ hUnit hBm hΨProp hΨm

end MeasuredInitialClass

end YangMillsGlobal

end
