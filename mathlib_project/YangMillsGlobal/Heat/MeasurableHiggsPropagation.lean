/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Heat.MeasurableRoughEvolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.PositiveTimeEvolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurability of the rough Higgs heat path -/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

section Coefficients

private abbrev CoeffDirection := Fin 2 → ℝ
private abbrev CoeffTimeSpace := ℝ × CoeffDirection
private abbrev CoeffProfileDomain := Ioc (0 : ℝ) 1 × Torus2

private noncomputable def measuredCovariantDriftInternal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} (S : YMHSetting n 𝔤 V)
    (B : Ω → ℝ → Torus2 → OneFormVal 𝔤) (sample : Ω) (j : Fin 2)
    (s : ℝ) (x : Torus2) : V →L[ℝ] V :=
  covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j x

private noncomputable def measuredCovariantPotentialInternal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} (S : YMHSetting n 𝔤 V)
    (B : Ω → ℝ → Torus2 → OneFormVal 𝔤) (sample : Ω) (s : ℝ)
    (x : Torus2) : V →L[ℝ] V :=
  covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s) x

private theorem positiveSlab_subset_internal {a b T : ℝ} (ha : 0 < a) (hb : b ≤ T) :
    Icc a b ×ˢ (univ : Set CoeffDirection) ⊆ Ioc 0 T ×ˢ univ :=
  Set.prod_mono (fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩) Subset.rfl

private theorem contDiffOn_positive_of_closedSlabs_internal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : CoeffTimeSpace → F}
    (h : ∀ a, 0 < a → a < T →
      ContDiffOn ℝ ∞ f (Icc a T ×ˢ (univ : Set CoeffDirection))) :
    ContDiffOn ℝ ∞ f (Ioc 0 T ×ˢ (univ : Set CoeffDirection)) := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := exists_between hp.1.1
  let U : Set CoeffTimeSpace := {q | a < q.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hSub : (Ioc 0 T ×ˢ (univ : Set CoeffDirection)) ∩ U ⊆
      Icc a T ×ˢ (univ : Set CoeffDirection) :=
    fun _ hq => ⟨⟨hq.2.le, hq.1.1.2⟩, hq.1.2⟩
  have hp' : p ∈ Icc a T ×ˢ (univ : Set CoeffDirection) :=
    ⟨⟨hap.le, hp.1.2⟩, hp.2⟩
  exact (contDiffWithinAt_inter (hU.mem_nhds hap)).mp
    ((h a ha (hap.trans_le hp.1.2) p hp').mono hSub)

private theorem contDiffOn_correctedPotential_positive_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    (D : Fin 2 → ℝ → Torus2 → E →L[ℝ] E) (d : ℝ → Torus2 → E →L[ℝ] E)
    (hD : ∀ j, ContDiffOn ℝ ∞
      (fun p : CoeffTimeSpace => D j p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hd : ∀ a, 0 < a → a < T → ContDiffOn ℝ ∞
      (fun p : CoeffTimeSpace => d p.1 (torusProj p.2)) (Icc a T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : CoeffTimeSpace =>
      d p.1 (torusProj p.2) - ∑ j, torusPartial j (D j p.1) (torusProj p.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_positive_of_closedSlabs_internal
  intro a ha hab
  rw [contDiffOn_infty]
  intro k
  have hTerm (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hab
    (m := (k : ℕ∞ω)) (by
      simpa only [Nat.cast_succ] using
        ((contDiffOn_infty.mp (hD j)) k.succ).mono
          (positiveSlab_subset_internal ha le_rfl)) j
  simpa only [Fin.sum_univ_two] using
    ((contDiffOn_infty.mp (hd a ha hab)) k).sub ((hTerm 0).add (hTerm 1))

private theorem continuous_profile_of_lift_internal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Torus2 → F}
    (hf : ContDiffOn ℝ ∞ (fun p : CoeffTimeSpace => f p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ (univ : Set CoeffDirection))) :
    Continuous (fun q : CoeffProfileDomain => f q.1 q.2) := by
  exact continuous_torusLift_slab (f := f) hf.continuousOn

private theorem covariantCoefficientProfilesContinuous_internal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} (S : YMHSetting n 𝔤 V)
    (B : Ω → ℝ → Torus2 → OneFormVal 𝔤)
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample)) :
    (∀ sample j, Continuous (fun q : CoeffProfileDomain =>
      measuredCovariantDriftInternal S B sample j q.1 q.2)) ∧
    (∀ sample, Continuous (fun q : CoeffProfileDomain =>
      measuredCovariantPotentialInternal S B sample q.1 q.2)) := by
  constructor
  · intro sample j
    apply continuous_profile_of_lift_internal
    exact contDiffOn_covLapFirstOrder_lift S.ρStar.toContinuousLinearMap
      (hFlow sample).1 j
  · intro sample
    let D (j : Fin 2) (s : ℝ) :=
      covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j
    let d (s : ℝ) :=
      covLapZerothOrder S.ρStar.toContinuousLinearMap (B sample s)
    have hD (j : Fin 2) : ContDiffOn ℝ ∞
        (fun p : CoeffTimeSpace => D j p.1 (torusProj p.2))
        (Ioc 0 1 ×ˢ (univ : Set CoeffDirection)) :=
      contDiffOn_covLapFirstOrder_lift S.ρStar.toContinuousLinearMap (hFlow sample).1 j
    have hd (a : ℝ) (ha : 0 < a) (hab : a < 1) : ContDiffOn ℝ ∞
        (fun p : CoeffTimeSpace => d p.1 (torusProj p.2)) (Icc a 1 ×ˢ univ) := by
      rw [contDiffOn_infty]
      intro k
      exact contDiffOn_covLapZerothOrder_lift S.ρStar.toContinuousLinearMap hab
        (m := (k : ℕ∞ω)) (by
          simpa only [Nat.cast_succ] using
            ((contDiffOn_infty.mp (hFlow sample).1) k.succ).mono
              (positiveSlab_subset_internal ha le_rfl))
    have hc : ContDiffOn ℝ ∞
        (fun p : CoeffTimeSpace =>
          measuredCovariantPotentialInternal S B sample p.1 (torusProj p.2))
        (Ioc 0 1 ×ˢ (univ : Set CoeffDirection)) := by
      change ContDiffOn ℝ ∞
        (fun p : CoeffTimeSpace =>
          d p.1 (torusProj p.2) - ∑ j, torusPartial j (D j p.1) (torusProj p.2))
        (Ioc 0 1 ×ˢ (univ : Set CoeffDirection))
      exact contDiffOn_correctedPotential_positive_internal D d hD hd
    apply continuous_profile_of_lift_internal
    exact hc

private theorem measurable_covariantCoefficients_at_internal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (S : YMHSetting n 𝔤 V) (B : Ω → ℝ → Torus2 → OneFormVal 𝔤)
    (hBm : Measurable[_, borel (OneFormVal 𝔤)] (fun p : Ω × (Ioc (0 : ℝ) 1 × Torus2) =>
      B p.1 p.2.1 p.2.2))
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample))
    (s : Ioc (0 : ℝ) 1) (x : Torus2) :
    (∀ j, Measurable[_, borel (V →L[ℝ] V)]
      (fun sample => measuredCovariantDriftInternal S B sample j s x)) ∧
      Measurable[_, borel (V →L[ℝ] V)]
        (fun sample => measuredCovariantPotentialInternal S B sample s x) := by
  borelize (OneFormVal 𝔤)
  borelize 𝔤
  borelize (V →L[ℝ] V)
  let act : 𝔤 →L[ℝ] V →L[ℝ] V := S.ρStar.toContinuousLinearMap
  have hAt (y : Torus2) : Measurable (fun sample => B sample s y) :=
    hBm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
  have hVal (j : Fin 2) (y : Torus2) : Measurable (fun sample => B sample s y j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.measurable.comp
      (hAt y)
  have hEntry (j : Fin 2) (y : Torus2) :
      Measurable (fun sample => act (B sample s y j)) :=
    act.continuous.measurable.comp (hVal j y)
  have hSmooth (sample : Ω) : ContDiff ℝ ∞ ((B sample s) ∘ torusProj) :=
    contDiff_torusLift_slice (f := B sample) (hFlow sample).1 s.2
  have hDiff (sample : Ω) : Differentiable ℝ ((B sample s) ∘ torusProj) :=
    (hSmooth sample).differentiable (by simp)
  have hA (sample : Ω) : ContDiff ℝ 1 ((B sample s) ∘ torusProj) :=
    (hSmooth sample).of_le (by simp)
  refine ⟨fun j => ?_, ?_⟩
  · change Measurable (fun sample => (2 : ℝ) • act (B sample s x j))
    exact (hEntry j x).const_smul (2 : ℝ)
  · have hPartial (j : Fin 2) :
        Measurable (fun sample => torusPartial j (fun y => B sample s y j) x) :=
      measurable_torusPartial (f := fun sample y => B sample s y j) (fun y => hVal j y)
        (fun sample =>
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp (hDiff sample)) j x
    have hDiv : Measurable (fun sample => divFlat (B sample s) x) := by
      unfold divFlat
      exact Finset.measurable_sum _ fun j _ => hPartial j
    have hActDiv : Measurable (fun sample => act (divFlat (B sample s) x)) :=
      act.continuous.measurable.comp hDiv
    have hComp : Continuous
        (fun q : (V →L[ℝ] V) × (V →L[ℝ] V) => q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    have hSquare (j : Fin 2) : Measurable
        (fun sample => (act (B sample s x j)).comp (act (B sample s x j))) :=
      hComp.measurable.comp ((hEntry j x).prodMk (hEntry j x))
    have hSum : Measurable
        (fun sample => ∑ j : Fin 2, (act (B sample s x j)).comp (act (B sample s x j))) :=
      Finset.measurable_sum _ fun j _ => hSquare j
    have hFormula : (fun sample => measuredCovariantPotentialInternal S B sample s x) =
        (fun sample =>
          (∑ j : Fin 2, (act (B sample s x j)).comp (act (B sample s x j))) -
            act (divFlat (B sample s) x)) := by
      funext sample
      exact covLapDivergencePotential_eq act (hA sample) x
    rw [hFormula]
    exact hSum.sub hActDiv

private theorem measurable_uncurry_coefficientProfile {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → CoeffProfileDomain → E} (hc : ∀ sample, Continuous (f sample))
    (hm : ∀ p, Measurable (fun sample => f sample p)) :
    Measurable (Function.uncurry f) := by
  have h : Measurable (Function.uncurry (fun p sample => f sample p)) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have hSwap : Measurable (fun p : Ω × CoeffProfileDomain => (p.2, p.1)) :=
    measurable_snd.prodMk measurable_fst
  exact h.comp hSwap

/-- The actual scalar drift and corrected potential are jointly measurable on
the positive unit slab. -/
private theorem measurable_covariantRoughCoefficients_internal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} [MeasurableSpace Ω]
    (S : YMHSetting n 𝔤 V) (B : Ω → ℝ → Torus2 → OneFormVal 𝔤)
    (hBm : Measurable[_, borel (OneFormVal 𝔤)] (fun p : Ω × (Ioc (0 : ℝ) 1 × Torus2) =>
      B p.1 p.2.1 p.2.2))
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample)) :
    (∀ j, Measurable[_, borel (V →L[ℝ] V)]
        (fun p : Ω × (Ioc (0 : ℝ) 1 × Torus2) =>
          covLapFirstOrder S.ρStar.toContinuousLinearMap (B p.1 p.2.1) j p.2.2)) ∧
      Measurable[_, borel (V →L[ℝ] V)]
        (fun p : Ω × (Ioc (0 : ℝ) 1 × Torus2) =>
          covLapDivergencePotential S.ρStar.toContinuousLinearMap (B p.1 p.2.1) p.2.2) := by
  borelize (V →L[ℝ] V)
  obtain ⟨hcD, hcC⟩ := covariantCoefficientProfilesContinuous_internal S B hFlow
  have hm (p : CoeffProfileDomain) :=
    measurable_covariantCoefficients_at_internal S B hBm hFlow p.1 p.2
  refine ⟨fun j => ?_, ?_⟩
  · let D (sample : Ω) (p : CoeffProfileDomain) :=
      measuredCovariantDriftInternal S B sample j p.1 p.2
    change Measurable (Function.uncurry D)
    exact measurable_uncurry_coefficientProfile (f := D) (fun sample => hcD sample j)
      (fun p => (hm p).1 j)
  · let C (sample : Ω) (p : CoeffProfileDomain) :=
      measuredCovariantPotentialInternal S B sample p.1 p.2
    change Measurable (Function.uncurry C)
    exact measurable_uncurry_coefficientProfile (f := C) hcC (fun p => (hm p).2)

private theorem norm_le_of_rpow_mul_norm_le_internal {t a C : ℝ} (ht : 0 < t)
    {u : ℝ} (h : t ^ a * u ≤ C) : u ≤ C * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
  rwa [mul_comm]

/-- The countable dense supremum of the actual weighted drift and divergence-potential
coefficients is measurable and finite. Its sublevel classes give the pointwise bounds required
by the measured weighted rough solver. -/
private theorem exists_measurable_covariantRoughCoefficientEnvelope_internal
    {n : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (S : YMHSetting n 𝔤 V) (κ : ℝ) (hκ : 0 < κ)
    (B : Ω → ℝ → Torus2 → OneFormVal 𝔤)
    (hBm : Measurable[_, borel (OneFormVal 𝔤)] (fun p : Ω × (Ioc (0 : ℝ) 1 × Torus2) =>
      B p.1 p.2.1 p.2.2))
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample))
    (hDF : ∀ sample, ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : Torus2,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B sample s) x‖ ≤ C) :
    ∃ E : Ω → ℝ≥0∞, Measurable E ∧ (∀ sample, E sample < ⊤) ∧
      ∀ sample (N : ℕ), E sample ≤ ENNReal.ofReal (N : ℝ) →
        (∀ j s, s ∈ Ioc (0 : ℝ) 1 → ∀ x,
          ‖covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j x‖ ≤
            (N : ℝ) * s ^ (-(κ / 2))) ∧
        (∀ s, s ∈ Ioc (0 : ℝ) 1 → ∀ x,
          ‖covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s) x‖ ≤
            (N : ℝ) * s ^ (-κ)) := by
  classical
  borelize (V →L[ℝ] V)
  obtain ⟨Ds, hDsCount, hDsDense⟩ :=
    TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) 1)
  obtain ⟨Dx, hDxCount, hDxDense⟩ := TopologicalSpace.exists_countable_dense Torus2
  let Q := CoeffProfileDomain
  let DQ : Set Q := Ds ×ˢ Dx
  have hDQCount : DQ.Countable := hDsCount.prod hDxCount
  have hDQDense : Dense DQ := hDsDense.prod hDxDense
  let : Countable {q : Q // q ∈ DQ} := hDQCount.to_subtype
  let EDrift (sample : Ω) : ℝ≥0∞ :=
    ⨆ j : Fin 2, ⨆ q : {q : Q // q ∈ DQ},
      ENNReal.ofReal ((q.1.1 : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j q.1.1 q.1.2‖)
  let EPotential (sample : Ω) : ℝ≥0∞ :=
    ⨆ q : {q : Q // q ∈ DQ},
      ENNReal.ofReal ((q.1.1 : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample q.1.1 q.1.2‖)
  let E (sample : Ω) : ℝ≥0∞ := max (EDrift sample) (EPotential sample)
  have hCoeffAt (s : Ioc (0 : ℝ) 1) (x : Torus2) :=
      measurable_covariantCoefficients_at_internal S B hBm hFlow s x
  have hEDriftMeas : Measurable EDrift := by
    unfold EDrift
    refine Measurable.iSup fun j => Measurable.iSup fun q => ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((hCoeffAt q.1.1 q.1.2).1 j).norm)
  have hEPotentialMeas : Measurable EPotential := by
    unfold EPotential
    refine Measurable.iSup fun q => ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hCoeffAt q.1.1 q.1.2).2.norm)
  have hEMeas : Measurable E := by
    unfold E
    exact hEDriftMeas.max hEPotentialMeas
  have hProfiles := covariantCoefficientProfilesContinuous_internal S B hFlow
  have hTimeWeight : Continuous (fun q : Q => (q.1 : ℝ) ^ (κ / 2)) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const fun q => Or.inl q.1.2.1.ne'
  have hTimeWeightC : Continuous (fun q : Q => (q.1 : ℝ) ^ κ) :=
    (continuous_subtype_val.comp continuous_fst).rpow_const fun q => Or.inl q.1.2.1.ne'
  have hDriftLower (sample : Ω) (j : Fin 2) : LowerSemicontinuous
      (fun q : Q => ENNReal.ofReal ((q.1 : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j q.1 q.2‖)) := by
    exact (ENNReal.continuous_ofReal.comp
      (hTimeWeight.mul ((hProfiles.1 sample j).norm))).lowerSemicontinuous
  have hPotentialLower (sample : Ω) : LowerSemicontinuous
      (fun q : Q => ENNReal.ofReal ((q.1 : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample q.1 q.2‖)) := by
    exact (ENNReal.continuous_ofReal.comp
      (hTimeWeightC.mul ((hProfiles.2 sample).norm))).lowerSemicontinuous
  have hDriftDenseEq (sample : Ω) (j : Fin 2) :
      (⨆ q : Q, ENNReal.ofReal ((q.1 : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j q.1 q.2‖)) =
      (⨆ q : {q : Q // q ∈ DQ}, ENNReal.ofReal ((q.1.1 : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j q.1.1 q.1.2‖)) :=
    iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense (hDriftLower sample j) hDQDense
  have hPotentialDenseEq (sample : Ω) :
      (⨆ q : Q, ENNReal.ofReal ((q.1 : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample q.1 q.2‖)) =
      (⨆ q : {q : Q // q ∈ DQ}, ENNReal.ofReal ((q.1.1 : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample q.1.1 q.1.2‖)) :=
    iSup_eq_iSup_subtype_of_lowerSemicontinuous_of_dense (hPotentialLower sample) hDQDense
  have hFinite (sample : Ω) : E sample < ⊤ := by
    obtain ⟨Csample, _hCsample, hBound⟩ := exists_weighted_covLapDivergenceCoefficients
      S.ρStar.toContinuousLinearMap hκ zero_lt_one (hFlow sample) (hDF sample)
    have hDle : EDrift sample ≤ ENNReal.ofReal Csample := by
      unfold EDrift
      refine iSup_le fun j => iSup_le fun q => ?_
      exact ENNReal.ofReal_le_ofReal ((hBound (q.1.1 : ℝ) q.1.1.2 q.1.2).1 j)
    have hCle : EPotential sample ≤ ENNReal.ofReal Csample := by
      unfold EPotential
      refine iSup_le fun q => ?_
      exact ENNReal.ofReal_le_ofReal (hBound (q.1.1 : ℝ) q.1.1.2 q.1.2).2
    unfold E
    exact lt_of_le_of_lt (max_le hDle hCle) (by simp)
  refine ⟨E, hEMeas, hFinite, ?_⟩
  intro sample N hEN
  constructor
  · intro j s hs x
    have hTerm : ENNReal.ofReal ((s : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j s x‖) ≤ E sample := by
      calc
        _ ≤ ⨆ q : Q, ENNReal.ofReal ((q.1 : ℝ) ^ (κ / 2) *
            ‖measuredCovariantDriftInternal S B sample j q.1 q.2‖) :=
          le_iSup (fun q : Q => ENNReal.ofReal ((q.1 : ℝ) ^ (κ / 2) *
            ‖measuredCovariantDriftInternal S B sample j q.1 q.2‖)) ⟨⟨s, hs⟩, x⟩
        _ = ⨆ q : {q : Q // q ∈ DQ}, ENNReal.ofReal ((q.1.1 : ℝ) ^ (κ / 2) *
            ‖measuredCovariantDriftInternal S B sample j q.1.1 q.1.2‖) := hDriftDenseEq sample j
        _ ≤ EDrift sample := le_iSup_of_le j le_rfl
        _ ≤ E sample := le_max_left _ _
    have hTermN : ENNReal.ofReal ((s : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j s x‖) ≤ ENNReal.ofReal (N : ℝ) :=
      hTerm.trans hEN
    have hReal : (s : ℝ) ^ (κ / 2) *
        ‖measuredCovariantDriftInternal S B sample j s x‖ ≤ (N : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg N)).mp hTermN
    exact norm_le_of_rpow_mul_norm_le_internal hs.1 hReal
  · intro s hs x
    have hTerm : ENNReal.ofReal ((s : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample s x‖) ≤ E sample := by
      calc
        _ ≤ ⨆ q : Q, ENNReal.ofReal ((q.1 : ℝ) ^ κ *
            ‖measuredCovariantPotentialInternal S B sample q.1 q.2‖) :=
          le_iSup (fun q : Q => ENNReal.ofReal ((q.1 : ℝ) ^ κ *
            ‖measuredCovariantPotentialInternal S B sample q.1 q.2‖)) ⟨⟨s, hs⟩, x⟩
        _ = ⨆ q : {q : Q // q ∈ DQ}, ENNReal.ofReal ((q.1.1 : ℝ) ^ κ *
            ‖measuredCovariantPotentialInternal S B sample q.1.1 q.1.2‖) := hPotentialDenseEq sample
        _ ≤ EPotential sample := le_rfl
        _ ≤ E sample := le_max_right _ _
    have hTermN : ENNReal.ofReal ((s : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample s x‖) ≤ ENNReal.ofReal (N : ℝ) :=
      hTerm.trans hEN
    have hReal : (s : ℝ) ^ κ *
        ‖measuredCovariantPotentialInternal S B sample s x‖ ≤ (N : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg N)).mp hTermN
    exact norm_le_of_rpow_mul_norm_le_internal hs.1 hReal

end Coefficients

section ClassSolutions

/-- Two paths with the same source and coefficients agree at positive times
in their overlap if one horizon was chosen for the contraction. -/
private theorem roughHeatUnweight_agrees_on_common_interval_internal
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T H₁ H₂ γ : ℝ} (h₁ : H₁ ∈ Ioc 0 T) (h₂ : H₂ ∈ Ioc 0 T) (hγ : 0 ≤ γ)
    (K P : ι → ℝ → E →L[ℝ] E) (a b C M : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + (b i + γ) < 1)
    (hC : ∀ i, 0 ≤ C i) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ i, Continuous (fun p : Ioi (0 : ℝ) × E => K i p.1 p.2))
    (hP : ∀ i, ContinuousOn (P i) (Ioc 0 T))
    (hNormK : ∀ i r, 0 < r → ‖K i r‖ ≤ C i * r ^ (-a i))
    (hNormP : ∀ i s, s ∈ Ioc 0 T → ‖P i s‖ ≤ M i * s ^ (-b i))
    (hShort : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) *
      H₁ ^ (1 - a i - b i)) ≤ 1 / 2)
    (F : C(Icc (0 : ℝ) T, E))
    (u : C(Icc (0 : ℝ) H₁, E)) (w : C(Icc (0 : ℝ) H₂, E))
    (hu : ∀ t : Icc (0 : ℝ) H₁,
      u t = F ⟨t, t.2.1, t.2.2.trans h₁.2⟩ + ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
        (fun s => P i s (roughHeatUnweight h₁.1.le γ u s)) t)
    (hw : ∀ t : Icc (0 : ℝ) H₂,
      w t = F ⟨t, t.2.1, t.2.2.trans h₂.2⟩ + ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
        (fun s => P i s (roughHeatUnweight h₂.1.le γ w s)) t) :
    ∀ t ∈ Ioc 0 (min H₁ H₂),
      roughHeatUnweight h₁.1.le γ u t = roughHeatUnweight h₂.1.le γ w t := by
  have hCompose {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioc 0 T) (hs₂ : s₂ ∈ Ioc 0 T) (h₁₂ : s₁ ≤ s₂)
      (hsmall : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) *
        s₁ ^ (1 - a i - b i)) ≤ 1 / 2)
      (v₁ : C(Icc (0 : ℝ) s₁, E)) (v₂ : C(Icc (0 : ℝ) s₂, E))
      (hv₁ : ∀ t : Icc (0 : ℝ) s₁, v₁ t = F ⟨t, t.2.1, t.2.2.trans hs₁.2⟩ +
        ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
          (fun r => P i r (roughHeatUnweight hs₁.1.le γ v₁ r)) t)
      (hv₂ : ∀ t : Icc (0 : ℝ) s₂, v₂ t = F ⟨t, t.2.1, t.2.2.trans hs₂.2⟩ +
        ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
          (fun r => P i r (roughHeatUnweight hs₂.1.le γ v₂ r)) t)
      (t : ℝ) (ht : t ∈ Ioc 0 s₁) :
      roughHeatUnweight hs₁.1.le γ v₁ t = roughHeatUnweight hs₂.1.le γ v₂ t := by
    let F₂ : C(Icc (0 : ℝ) s₂, E) :=
      F.comp ⟨fun t => ⟨t, t.2.1, t.2.2.trans hs₂.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hL := roughWeightedMild_agrees_on_overlap_internal hs₁.1 hs₂.1 h₁₂ hγ K P a b C M
      ha hb hab hC hM hK (fun i => (hP i).mono (Ioc_subset_Ioc_right hs₂.2)) hNormK
      (fun i r hr => hNormP i r ⟨hr.1, hr.2.trans hs₂.2⟩) hsmall F₂ v₁ v₂ hv₁ hv₂
    rw [roughHeatUnweight, roughHeatUnweight, IccExtend_of_mem hs₁.1.le _ (Ioc_subset_Icc_self ht),
      IccExtend_of_mem hs₂.1.le _ ⟨ht.1.le, ht.2.trans h₁₂⟩]
    exact congrArg (fun q : E => t ^ (-γ) • q) (hL ⟨t, Ioc_subset_Icc_self ht⟩)
  intro t ht
  have ht₁ : t ∈ Ioc 0 H₁ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht₂ : t ∈ Ioc 0 H₂ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  rcases le_total H₁ H₂ with h₁₂ | h₂₁
  · exact hCompose h₁ h₂ h₁₂ hShort u w hu hw t ht₁
  · have hShort₂ : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) *
        H₂ ^ (1 - a i - b i)) ≤ 1 / 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hShort
      have hexp : 0 ≤ 1 - a i - b i := by linarith only [hab i, hγ]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₂.1.le h₂₁ hexp)
        (mul_nonneg (mul_nonneg (hC i) (hM i)) (roughVolterraConstant_nonneg _ _))
    exact (hCompose h₂ h₁ h₂₁ hShort₂ w u hw hu t ht₂).symm

private noncomputable def classwiseCovariantCoefficientInternal
    {d : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} (S : YMHSetting d 𝔤 V)
    (B : X → ℝ → Torus2 → OneFormVal 𝔤) (i : Option (Fin 2))
    (sample : X) (s : ℝ) (y : Torus2) : V →L[ℝ] V :=
  i.elim
    (covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s) y)
    (fun j => covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j y)

/-- Extend each actual coefficient by zero outside the positive unit slab.  The extension is
only used to call the measured-action API, whose joint-measurability input is on all real times;
on `(0,1]` it is exactly the covariant potential or drift. -/
private noncomputable def classwiseCovariantCoefficientExtInternal
    {d : ℕ} {𝔤 V : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} (S : YMHSetting d 𝔤 V)
    (B : X → ℝ → Torus2 → OneFormVal 𝔤) (i : Option (Fin 2))
    (sample : X) (s : ℝ) (y : Torus2) : V →L[ℝ] V :=
  if _hs : s ∈ Ioc (0 : ℝ) 1 then classwiseCovariantCoefficientInternal S B i sample s y else 0

private theorem measurable_zeroExtend_positiveUnit_internal {X E : Type*}
    [MeasurableSpace X] [MeasurableSpace E] [Zero E] (K : X → ℝ → Torus2 → E)
    (hK : Measurable (fun p : X × (Ioc (0 : ℝ) 1 × Torus2) =>
      K p.1 p.2.1 p.2.2)) :
    Measurable (fun p : X × ℝ × Torus2 =>
      if _hs : p.2.1 ∈ Ioc (0 : ℝ) 1 then K p.1 p.2.1 p.2.2 else 0) := by
  let slab : Set (X × ℝ × Torus2) := {p | p.2.1 ∈ Ioc (0 : ℝ) 1}
  have hs : MeasurableSet slab := measurableSet_Ioc.preimage measurable_snd.fst
  let read (p : slab) : X × (Ioc (0 : ℝ) 1 × Torus2) := (p.1.1, ⟨p.1.2.1, p.2⟩, p.1.2.2)
  have hm : Measurable read := by
    have hsTime : Measurable (fun p : slab => (⟨p.1.2.1, p.2⟩ : Ioc (0 : ℝ) 1)) :=
      (measurable_snd.fst.comp measurable_subtype_coe).subtype_mk
    exact (measurable_fst.comp measurable_subtype_coe).prodMk
      (hsTime.prodMk (measurable_snd.snd.comp measurable_subtype_coe))
  exact Measurable.dite (s := slab) (hK.comp hm) measurable_const hs

private theorem measurable_classwiseCovariantCoefficientExt_internal
    {n : ℕ} {𝔤 V X : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting n 𝔤 V) (B : X → ℝ → Torus2 → OneFormVal 𝔤)
    (hBm : Measurable[_, borel (OneFormVal 𝔤)] (fun p : X × (Ioc (0 : ℝ) 1 × Torus2) =>
      B p.1 p.2.1 p.2.2))
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample)) :
    ∀ i, Measurable[_, borel (V →L[ℝ] V)] (fun p : X × ℝ × Torus2 =>
      classwiseCovariantCoefficientExtInternal S B i p.1 p.2.1 p.2.2) := by
  borelize (V →L[ℝ] V)
  obtain ⟨hDm, hCm⟩ := measurable_covariantRoughCoefficients_internal S B hBm hFlow
  intro i
  apply measurable_zeroExtend_positiveUnit_internal (classwiseCovariantCoefficientInternal S B i)
  cases i with
  | none => simpa only [classwiseCovariantCoefficientInternal, Option.elim_none] using hCm
  | some j => simpa only [classwiseCovariantCoefficientInternal, Option.elim_some] using hDm j

private theorem roughHeatVolterraIntegral_eq_of_coeff_eqOn_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {P Q : ℝ → Torus2 → E →L[ℝ] E}
    (hP : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => P p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hQ : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => Q p.1 (torusProj p.2)) (Ioc 0 T ×ˢ univ))
    (hPQ : ∀ s ∈ Ioc 0 T, ∀ y, P s y = Q s y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (K : ℝ → C(Torus2, E) →L[ℝ] C(Torus2, E))
    (F : ℝ → C(Torus2, E)) :
    roughHeatVolterraIntegral K (fun s => roughCoefficientAction hP s (F s)) t =
      roughHeatVolterraIntegral K (fun s => roughCoefficientAction hQ s (F s)) t := by
  simp only [roughHeatVolterraIntegral, intervalIntegral.integral_of_le ht.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  apply congrArg (K (t - s))
  apply ContinuousMap.ext
  intro y
  rw [roughCoefficientAction_apply hP hsT, roughCoefficientAction_apply hQ hsT, hPQ s hsT y]

private noncomputable def classwiseRoughKernelInternal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (i : Option (Fin 2)) (r : ℝ) : C(Torus2, V) →L[ℝ] C(Torus2, V) :=
  i.elim (flatHeatEvolution (Real.toNNReal r)) (fun j => flatHeatEvolutionPartial j r)

private theorem classwiseWeightedRead_of_covariantWeightedRead_internal
    {d : ℕ} {𝔤 V X : Type*}
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (S : YMHSetting d 𝔤 V) (B : X → ℝ → Torus2 → OneFormVal 𝔤) (sample : X)
    (u₀ : TestDual V) {κ τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (hD : ∀ j, ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample p.1) j (torusProj p.2))
      (Ioc 0 1 ×ˢ univ))
    (hc : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample p.1) (torusProj p.2))
      (Ioc 0 1 ×ˢ univ))
    (hExt : ∀ i : Option (Fin 2), ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) =>
      classwiseCovariantCoefficientExtInternal S B i sample p.1 (torusProj p.2))
      (Ioc 0 1 ×ˢ univ))
    (F : C(Icc (0 : ℝ) 1, C(Torus2, V)))
    (hF : ∀ (t : Icc (0 : ℝ) 1) y, F t y = (t : ℝ) ^ (κ / 2) • heatFlow t u₀ y)
    (w : C(Icc (0 : ℝ) τ, C(Torus2, V)))
    (hw : ∀ (t : Icc (0 : ℝ) τ) y,
      w t y = (t : ℝ) ^ (κ / 2) • heatFlow t u₀ y +
        (((t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
          (fun r => flatHeatEvolution (Real.toNNReal r))
          (fun r => roughCoefficientAction (T := 1)
            (P := fun s => covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s))
            hc r (roughHeatUnweight hτ.1.le (κ / 2) w r)) t) +
          ∑ j : Fin 2, (t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
            (flatHeatEvolutionPartial j)
            (fun r => roughCoefficientAction (T := 1)
              (P := fun s => covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j)
              (hD j) r
              (roughHeatUnweight hτ.1.le (κ / 2) w r)) t) y) :
    ∀ (t : Icc (0 : ℝ) τ), w t = F ⟨t, t.2.1, t.2.2.trans hτ.2⟩ +
      ∑ i : Option (Fin 2), (t : ℝ) ^ (κ / 2) • roughHeatVolterraIntegral
        (classwiseRoughKernelInternal i)
        (fun r => roughCoefficientAction (T := 1)
          (P := classwiseCovariantCoefficientExtInternal S B i sample) (hExt i) r
          (roughHeatUnweight hτ.1.le (κ / 2) w r)) t := by
  intro t
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.2.1, t.2.2.trans hτ.2⟩
  let W := roughHeatUnweight hτ.1.le (κ / 2) w
  let P (i : Option (Fin 2)) := roughCoefficientAction (T := 1)
    (P := classwiseCovariantCoefficientExtInternal S B i sample) (hExt i)
  let p := roughCoefficientAction (T := 1)
    (P := fun s => covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s)) hc
  let D (j : Fin 2) := roughCoefficientAction (T := 1)
    (P := fun s => covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j) (hD j)
  have hcEq :
      roughHeatVolterraIntegral (classwiseRoughKernelInternal none)
          (fun r => P none r (W r)) t =
        roughHeatVolterraIntegral (fun r => flatHeatEvolution (Real.toNNReal r))
          (fun r => p r (W r)) t :=
    roughHeatVolterraIntegral_eq_of_coeff_eqOn_internal
      (P := classwiseCovariantCoefficientExtInternal S B none sample)
      (Q := fun s => covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s))
      (hExt none) hc
      (fun s hs y => by
        simp only [classwiseCovariantCoefficientExtInternal, dite_eq_left hs,
          classwiseCovariantCoefficientInternal, Option.elim_none])
      ht (fun r => flatHeatEvolution (Real.toNNReal r)) W
  have hDEq (j : Fin 2) :
      roughHeatVolterraIntegral (classwiseRoughKernelInternal (some j))
          (fun r => P (some j) r (W r)) t =
        roughHeatVolterraIntegral (flatHeatEvolutionPartial j)
          (fun r => D j r (W r)) t :=
    roughHeatVolterraIntegral_eq_of_coeff_eqOn_internal
      (P := classwiseCovariantCoefficientExtInternal S B (some j) sample)
      (Q := fun s => covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j)
      (hExt (some j)) (hD j)
      (fun s hs y => by
        simp only [classwiseCovariantCoefficientExtInternal, dite_eq_left hs,
          classwiseCovariantCoefficientInternal, Option.elim_some])
      ht (flatHeatEvolutionPartial j) W
  rw [Fintype.sum_option]
  change w t = _ + ((t : ℝ) ^ (κ / 2) •
    roughHeatVolterraIntegral (classwiseRoughKernelInternal none) (fun r => P none r (W r)) t +
    ∑ j : Fin 2, (t : ℝ) ^ (κ / 2) •
      roughHeatVolterraIntegral (classwiseRoughKernelInternal (some j))
        (fun r => P (some j) r (W r)) t)
  simp only [hcEq, hDEq]
  apply ContinuousMap.ext
  intro y
  simpa only [ContinuousMap.add_apply, hF, p, D, W] using hw t y

private noncomputable def classwiseRoughKernelLagExponentInternal (i : Option (Fin 2)) : ℝ :=
  i.elim 0 (fun _ => 1 / 2)

private noncomputable def classwiseRoughCoefficientExponentInternal (κ : ℝ)
    (i : Option (Fin 2)) : ℝ :=
  i.elim κ (fun _ => κ / 2)

private noncomputable def classwiseRoughKernelConstantInternal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (i : Option (Fin 2)) : ℝ :=
  i.elim 1 (fun j => Classical.choose (exists_norm_flatHeatEvolutionPartial_le (E := V) j))

private theorem classwiseRoughKernelConstant_nonneg_internal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (i : Option (Fin 2)) :
    0 ≤ classwiseRoughKernelConstantInternal (V := V) i := by
  cases i with
  | none => exact (zero_le_one : (0 : ℝ) ≤ 1)
  | some j => exact (Classical.choose_spec
      (exists_norm_flatHeatEvolutionPartial_le (E := V) j)).1

private theorem classwiseRoughKernel_bound_internal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (i : Option (Fin 2)) :
    ∀ r, 0 < r →
      ‖classwiseRoughKernelInternal (V := V) i r‖ ≤
        classwiseRoughKernelConstantInternal (V := V) i *
          r ^ (-classwiseRoughKernelLagExponentInternal i) := by
  intro r hr
  cases i with
  | none =>
      simpa [classwiseRoughKernelInternal, classwiseRoughKernelConstantInternal,
        classwiseRoughKernelLagExponentInternal, Option.elim_none, neg_zero,
        Real.rpow_zero] using
          (norm_flatHeatEvolution_le_one (E := V) (Real.toNNReal r))
  | some j =>
      change ‖flatHeatEvolutionPartial (E := V) j r‖ ≤
        Classical.choose (exists_norm_flatHeatEvolutionPartial_le (E := V) j) * r ^ (-(1 / 2 : ℝ))
      exact (Classical.choose_spec (exists_norm_flatHeatEvolutionPartial_le (E := V) j)).2 r hr

private theorem continuous_classwiseRoughKernel_apply_internal
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (i : Option (Fin 2)) :
    Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, V) =>
      classwiseRoughKernelInternal (V := V) i p.1 p.2) := by
  cases i with
  | none =>
      change Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, V) =>
        flatHeatEvolution (Real.toNNReal p.1) p.2)
      exact (continuous_flatHeatEvolution_apply (E := V)).comp
        ((continuous_real_toNNReal.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  | some j =>
      change Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, V) =>
        flatHeatEvolutionPartial j p.1 p.2)
      exact continuous_flatHeatEvolutionPartial_apply j

/-- A single deterministic short horizon supports a measurable weighted solution whenever the
actual potential and drift have the indicated deterministic bounds.  Taking `X = A n` and
`N = n` gives the `H_n`, `F`, and `U_n` required by the classwise restart wrapper. -/
private theorem exists_measured_covariantWeightedClassSolution_internal
    {d : ℕ} {𝔤 V X : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (S : YMHSetting d 𝔤 V) (κ : ℝ) (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (N : ℝ) (hN : 0 ≤ N)
    (B : X → ℝ → Torus2 → OneFormVal 𝔤)
    (u₀ : X → TestDual V)
    (hLittle : ∀ sample, u₀ sample ∈ negHolderSpace (-κ))
    (hTest : ∀ φ : testFunctions, Measurable[_, borel V] (fun sample => u₀ sample φ))
    (hCoeffMeas : ∀ i : Option (Fin 2),
      Measurable[_, borel (V →L[ℝ] V)]
        (fun p : X × ℝ × Torus2 =>
          classwiseCovariantCoefficientExtInternal S B i p.1 p.2.1 p.2.2))
    (hCoeffContinuous : ∀ i sample, ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) =>
        classwiseCovariantCoefficientExtInternal S B i sample p.1 (torusProj p.2))
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set (Fin 2 → ℝ))))
    (hDriftBound : ∀ sample j s, s ∈ Ioc (0 : ℝ) 1 → ∀ y,
      ‖covLapFirstOrder S.ρStar.toContinuousLinearMap (B sample s) j y‖ ≤
        N * s ^ (-(κ / 2)))
    (hPotentialBound : ∀ sample s, s ∈ Ioc (0 : ℝ) 1 → ∀ y,
      ‖covLapDivergencePotential S.ρStar.toContinuousLinearMap (B sample s) y‖ ≤
        N * s ^ (-κ)) :
    ∃ H : ℝ, ∃ hH : H ∈ Ioc (0 : ℝ) 1,
      ∃ F : X → C(Icc (0 : ℝ) 1, C(Torus2, V)), Measurable F ∧
        (∀ sample t y, F sample t y = (t : ℝ) ^ (κ / 2) • heatFlow t (u₀ sample) y) ∧
          ∃ U : X → C(Icc (0 : ℝ) H, C(Torus2, V)), Measurable U ∧
            (∀ sample t, U sample t =
              F sample ⟨(t : ℝ), t.2.1, t.2.2.trans hH.2⟩ +
                ∑ i : Option (Fin 2), (t : ℝ) ^ (κ / 2) •
                  roughHeatVolterraIntegral (classwiseRoughKernelInternal (V := V) i)
                    (fun s =>
                      roughCoefficientAction (hCoeffContinuous i sample) s
                        (roughHeatUnweight hH.1.le (κ / 2) (U sample) s)) (t : ℝ)) ∧
              (∑ i : Option (Fin 2),
                classwiseRoughKernelConstantInternal (V := V) i * N *
                  roughVolterraConstant (classwiseRoughKernelLagExponentInternal i)
                    (classwiseRoughCoefficientExponentInternal κ i + κ / 2) *
                  H ^ (1 - classwiseRoughKernelLagExponentInternal i -
                    classwiseRoughCoefficientExponentInternal κ i)) ≤ 1 / 2 := by
  classical
  let γ : ℝ := κ / 2
  let a (i : Option (Fin 2)) := classwiseRoughKernelLagExponentInternal i
  let b (i : Option (Fin 2)) := classwiseRoughCoefficientExponentInternal κ i
  let C (i : Option (Fin 2)) := classwiseRoughKernelConstantInternal (V := V) i
  let M (_i : Option (Fin 2)) := N
  have hγ : 0 ≤ γ := (half_pos hκ).le
  have ha (i : Option (Fin 2)) : 0 ≤ a i := by
    cases i <;> simp [a, classwiseRoughKernelLagExponentInternal]
  have hb (i : Option (Fin 2)) : 0 ≤ b i := by
    cases i with
    | none => simpa [b, classwiseRoughCoefficientExponentInternal] using hκ.le
    | some j => exact (half_pos hκ).le
  have hab (i : Option (Fin 2)) : a i + (b i + γ) < 1 := by
    cases i with
    | none => dsimp [a, b, γ, classwiseRoughKernelLagExponentInternal,
        classwiseRoughCoefficientExponentInternal]; linarith
    | some j => dsimp [a, b, γ, classwiseRoughKernelLagExponentInternal,
        classwiseRoughCoefficientExponentInternal]; linarith
  have hC (i : Option (Fin 2)) : 0 ≤ C i := by
    exact classwiseRoughKernelConstant_nonneg_internal i
  have hM (i : Option (Fin 2)) : 0 ≤ M i := by
    exact hN
  have hK (i : Option (Fin 2)) := continuous_classwiseRoughKernel_apply_internal (V := V) i
  have hNormK (i : Option (Fin 2)) := classwiseRoughKernel_bound_internal (V := V) i
  obtain ⟨F, hF, hFval⟩ := exists_measurable_weightedRoughHeatDatum_internal
    (X := X) (E := V) hκ (show (1 : ℝ) ∈ Ioc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
    u₀ hLittle hTest
  obtain ⟨H, hH, hShort⟩ := exists_short_roughHeatSlab
    (show (0 : ℝ) < 1 by norm_num) hγ a b C M hab
  have hCoeffPoint (i : Option (Fin 2)) (sample : X) (s : ℝ)
      (hs : s ∈ Ioc (0 : ℝ) 1) (y : Torus2) :
      ‖classwiseCovariantCoefficientExtInternal S B i sample s y‖ ≤ N * s ^ (-b i) := by
    cases i with
    | none =>
        simpa [classwiseCovariantCoefficientExtInternal, classwiseCovariantCoefficientInternal,
          hs, b, classwiseRoughCoefficientExponentInternal, Option.elim_none] using
            hPotentialBound sample s hs y
    | some j =>
        simpa [classwiseCovariantCoefficientExtInternal, classwiseCovariantCoefficientInternal,
          hs, b, classwiseRoughCoefficientExponentInternal, Option.elim_some] using
            hDriftBound sample j s hs y
  let hActionMeas (i : Option (Fin 2)) :=
    measurable_roughCoefficientAction_internal (T := 1)
      (classwiseCovariantCoefficientExtInternal S B i) (hCoeffContinuous i) (hCoeffMeas i)
  let P (i : Option (Fin 2)) (sample : X) (s : ℝ) :
      C(Torus2, V) →L[ℝ] C(Torus2, V) := roughCoefficientAction (hCoeffContinuous i sample) s
  have hPm (i : Option (Fin 2)) : Measurable
      (fun q : X × Ioc (0 : ℝ) H × C(Torus2, V) =>
        P i q.1 (q.2.1 : ℝ) q.2.2) := by
    let incl (s : Ioc (0 : ℝ) H) : Ioc (0 : ℝ) 1 :=
      ⟨(s : ℝ), s.2.1, s.2.2.trans hH.2⟩
    have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hMap : Measurable (fun q : X × Ioc (0 : ℝ) H × C(Torus2, V) =>
        (q.1, (incl q.2.1, q.2.2))) :=
      measurable_fst.prodMk ((hIncl.measurable.comp measurable_snd.fst).prodMk measurable_snd.snd)
    exact (hActionMeas i).comp hMap
  have hPcont (i : Option (Fin 2)) (sample : X) :
      ContinuousOn (P i sample) (Ioc (0 : ℝ) H) := by
    exact (continuousOn_roughCoefficientAction (hCoeffContinuous i sample)).mono
      (Ioc_subset_Ioc_right hH.2)
  have hNormP (i : Option (Fin 2)) (sample : X) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) H) :
      ‖P i sample s‖ ≤ N * s ^ (-b i) := by
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hH.2⟩
    have hNonneg : 0 ≤ N * s ^ (-b i) :=
      mul_nonneg hN (Real.rpow_nonneg hs.1.le _)
    exact norm_roughCoefficientAction_le (hCoeffContinuous i sample) hs1 hNonneg
      (hCoeffPoint i sample s hs1)
  let hFsmall (sample : X) : C(Icc (0 : ℝ) H, C(Torus2, V)) :=
    (F sample).comp ⟨fun t : Icc (0 : ℝ) H =>
      ⟨(t : ℝ), t.2.1, t.2.2.trans hH.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hFsmallMeas : Measurable hFsmall := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun x => F x (⟨(t : ℝ), t.2.1, t.2.2.trans hH.2⟩ : Icc (0 : ℝ) 1))
    exact (ContinuousMap.measurable_eval
      (⟨(t : ℝ), t.2.1, t.2.2.trans hH.2⟩ : Icc (0 : ℝ) 1)).comp hF
  obtain ⟨U, hU, hUeq⟩ := exists_measurable_roughHeatWeightedMild_internal
    (X := X) (E := C(Torus2, V)) (ι := Option (Fin 2)) hH.1.le hγ
    (classwiseRoughKernelInternal (V := V)) P a b C M ha hb hab hC hM hK hPcont hPm
    hNormK (fun i sample s hs => hNormP i sample s hs) hShort hFsmall hFsmallMeas
  refine ⟨H, hH, F, hF, hFval, U, hU, ?_, ?_⟩
  · intro sample t
    exact hUeq sample t
  · simpa only [a, b, C, M, γ, classwiseRoughKernelLagExponentInternal,
      classwiseRoughCoefficientExponentInternal] using hShort

/-- The common-interval uniqueness theorem turns the classwise measured path into the
canonical propagation's weighted path on the overlap.  `hCanonicalWeighted` is the positive-time
unweight identity supplied by the already selected classical local path. -/
private theorem classwiseWeightedPath_agrees_with_canonical_internal
    {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T H τ γ : ℝ} (hH : H ∈ Ioc (0 : ℝ) T)
    (hτ : τ ∈ Ioc (0 : ℝ) T) (hγ : 0 ≤ γ)
    (K : ι → ℝ → C(Torus2, V) →L[ℝ] C(Torus2, V)) (P : ι → ℝ → C(Torus2, V) →L[ℝ] C(Torus2, V))
    (a b C M : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + (b i + γ) < 1)
    (hC : ∀ i, 0 ≤ C i) (hM : ∀ i, 0 ≤ M i)
    (hK : ∀ i, Continuous (fun p : Ioi (0 : ℝ) × C(Torus2, V) => K i p.1 p.2))
    (hPcont : ∀ i, ContinuousOn (P i) (Ioc (0 : ℝ) T))
    (hNormK : ∀ i r, 0 < r → ‖K i r‖ ≤ C i * r ^ (-a i))
    (hNormP : ∀ i s, s ∈ Ioc (0 : ℝ) T → ‖P i s‖ ≤ M i * s ^ (-b i))
    (hShort : (∑ i, C i * M i * roughVolterraConstant (a i) (b i + γ) *
      H ^ (1 - a i - b i)) ≤ 1 / 2)
    (F : C(Icc (0 : ℝ) T, C(Torus2, V)))
    (u : C(Icc (0 : ℝ) H, C(Torus2, V)))
    (hu : ∀ t : Icc (0 : ℝ) H,
      u t = F ⟨(t : ℝ), t.2.1, t.2.2.trans hH.2⟩ +
        ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
          (fun s => P i s (roughHeatUnweight hH.1.le γ u s)) (t : ℝ))
    (w : C(Icc (0 : ℝ) τ, C(Torus2, V)))
    (hw : ∀ t : Icc (0 : ℝ) τ,
      w t = F ⟨(t : ℝ), t.2.1, t.2.2.trans hτ.2⟩ +
        ∑ i, (t : ℝ) ^ γ • roughHeatVolterraIntegral (K i)
          (fun s => P i s (roughHeatUnweight hτ.1.le γ w s)) (t : ℝ))
    (v : ℝ → Torus2 → V)
    (hCanonicalWeighted : ∀ s, s ∈ Ioc (0 : ℝ) τ → ∀ y,
      v s y = roughHeatUnweight hτ.1.le γ w s y)
    (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) (min τ H)) :
    ∀ y, v s y = s ^ (-γ) • u ⟨s, hs.1.le, hs.2.trans (min_le_right _ _)⟩ y := by
  have hShort' := hShort
  have hsCommon : s ∈ Ioc (0 : ℝ) (min H τ) := by
    simpa only [min_comm] using hs
  have hAgree := roughHeatUnweight_agrees_on_common_interval_internal hH hτ hγ K P a b C M
    ha hb hab hC hM hK hPcont hNormK hNormP hShort' F u w hu hw s hsCommon
  have hsTau : s ∈ Ioc (0 : ℝ) τ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hsH : s ∈ Ioc (0 : ℝ) H := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  intro y
  have hAgree' := hAgree
  rw [roughHeatUnweight, IccExtend_of_mem hH.1.le _ (Ioc_subset_Icc_self hsH)] at hAgree'
  have hCan := hCanonicalWeighted s hsTau y
  exact hCan.trans (congrArg (fun f : C(Torus2, V) => f y) hAgree'.symm)

end ClassSolutions

section KernelRestart

private theorem exists_positive_restartTimes_internal {H t : ℝ} (hH : 0 < H) (ht : 0 < t) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k ∧ a k < H ∧ a k < t) ∧
      Tendsto a atTop (𝓝 0) := by
  let a (k : ℕ) := min (H / ((k + 2 : ℕ) : ℝ)) (t / 2)
  have hden (k : ℕ) : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < k + 2)
  refine ⟨a, fun k => ⟨lt_min (div_pos hH (zero_lt_one.trans (hden k))) (half_pos ht),
    (min_le_left _ _).trans_lt (div_lt_self hH (hden k)),
    (min_le_right _ _).trans_lt (half_lt_self ht)⟩, ?_⟩
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat H).comp (tendsto_add_atTop_nat 2)
  simpa only [a, Function.comp_def, min_eq_left (half_pos ht).le] using
    (hlim.min (tendsto_const_nhds (x := t / 2)))

/-- A measurable function on a countable measurable cover, whose local measurable
approximants eventually equal one target at every point, has a measurable target. -/
private theorem measurable_classwise_eventual_eq_internal
    {X V : Type*} [MeasurableSpace X]
    [TopologicalSpace V] [PseudoMetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V] [Zero V]
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hCover : ∀ x, ∃ n, x ∈ A n)
    (v : X → V)
    (g : ∀ n, ℕ → A n → V)
    (hg : ∀ n k, Measurable (g n k))
    (hEventually : ∀ n (z : A n), ∀ᶠ k : ℕ in atTop, g n k z = v z.1) :
    Measurable v := by
  classical
  let ext (n k : ℕ) (x : X) : V :=
    if hx : x ∈ A n then g n k ⟨x, hx⟩ else 0
  have hext (n k : ℕ) : Measurable (ext n k) := by
    simpa [ext] using
      (Measurable.dite (s := A n) (f := g n k)
        (hg n k) measurable_const (hA n))
  let f (k : ℕ) (x : X) := ext (Nat.find (hCover x)) k x
  have hf (k : ℕ) : Measurable (f k) :=
    Measurable.find (fun n => hext n k) (fun n => by simpa using hA n) hCover
  have hlim : Tendsto f atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro x
    let n := Nat.find (hCover x)
    have hn : x ∈ A n := Nat.find_spec (hCover x)
    let z : A n := ⟨x, hn⟩
    have hEv := hEventually n z
    have hEq : ∀ᶠ k : ℕ in atTop, f k x = v x := by
      filter_upwards [hEv] with k hk
      simpa [f, ext, n, z, hn] using hk
    exact (tendsto_congr' hEq).2 tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hf hlim

/-- Fixed-time evaluation of an already selected full-horizon covariant heat propagation is
measurable once each bounded coefficient class has measurable kernel-restart reads converging
pointwise to that propagation.  In the #104 application `g n k` is the restart integral from
the measured weighted path on the deterministic horizon `H n`, at the deterministic time
`a n k`; `hEventually` follows from overlap with the propagation's own weighted path on
`Icc 0 (min (τ x) (H n))` and the positive-time restart identity. -/
private theorem measurable_covHeatPropagation_eval_from_classwise_reads_internal
    {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace V] [PseudoMetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hCover : ∀ sample, ∃ n, sample ∈ A n)
    (v : X → ℝ → Torus2 → V) (t : ℝ) (x : Torus2)
    (read : ∀ n, ℕ → A n → V)
    (hReadMeas : ∀ n k, Measurable (read n k))
    (hReadEqEventually : ∀ n (sample : A n),
      ∀ᶠ k : ℕ in atTop, read n k sample = v sample.1 t x) :
    Measurable (fun sample => v sample t x) := by
  apply measurable_classwise_eventual_eq_internal A hA hCover
    (fun sample => v sample t x) (fun n k sample => read n k sample)
  · exact hReadMeas
  · intro n sample
    exact hReadEqEventually n sample

/-- The restart read formed from a classwise measured weighted path, evaluated at a
deterministic positive source time. -/
private noncomputable def classwiseKernelRestartRead_internal
    {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : X → ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (A : ℕ → Set X) (H : ℕ → ℝ) (γ : ℝ)
    (U : ∀ n, A n → C(Icc (0 : ℝ) (H n), C(Torus2, V)))
    (a : ℕ → ℕ → ℝ)
    (r : ∀ n, ℕ → Icc (0 : ℝ) (H n))
    (t : ℝ) (x : Torus2) (n k : ℕ) (sample : A n) : V :=
  ∫ y, p sample.1 (a n k) y t x ((a n k) ^ (-γ) • U n sample (r n k) y)

/-- Exact measured-read application for the fixed-time target.  The classwise path `U n` is
measurable on a deterministic horizon `H n`; a fixed positive source sequence `a n k` is
contained in that horizon and tends to zero.  `hOverlap` is the pointwise conclusion of
restricting the selected classical weighted path and measured path to their common interval
and applying overlap uniqueness. Each sample has an existential local horizon in `hOverlap`. -/
private theorem measurable_covHeatPropagation_eval_from_weightedReads_internal
    {d : ℕ} {κ : ℝ} {𝔤 X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting d 𝔤 V)
    (T : ℝ)
    (B : X → ℝ → Torus2 → OneFormVal 𝔤)
    (hB : ∀ sample, IsYMFlowOn S (Ioc 0 T) (B sample))
    (u₀ : X → TestDual V)
    (v : X → ℝ → Torus2 → V)
    (hProp : ∀ sample, IsCovHeatPropagation (higgsAct S) κ T (B sample) (u₀ sample) (v sample))
    (p : X → ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V)
    (hp : Measurable[_, borel (V →L[ℝ] V)]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 =>
        p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (hpCov : ∀ sample, IsCovHeatKernel (higgsAct S) T (B sample) (p sample))
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hCover : ∀ sample, ∃ n, sample ∈ A n)
    (H : ℕ → ℝ) (γ : ℝ)
    (U : ∀ n, A n → C(Icc (0 : ℝ) (H n), C(Torus2, V)))
    (hU : ∀ n, Measurable (U n))
    (a : ℕ → ℕ → ℝ) (r : ∀ n, ℕ → Icc (0 : ℝ) (H n))
    (hTime : ∀ n k, (r n k : ℝ) = a n k)
    (ha : ∀ n k, 0 < a n k) (haLtH : ∀ n k, a n k < H n)
    (t : ℝ) (htT : t ≤ T)
    (x : Torus2)
    (hOverlap : ∀ n (sample : A n), ∃ τ : ℝ, 0 < τ ∧
      ∀ (s : Icc (0 : ℝ) (H n)),
        (s : ℝ) ∈ Ioc (0 : ℝ) (min τ (H n)) → ∀ y,
          v sample.1 s y = (s : ℝ) ^ (-γ) • U n sample s y)
    (haLtTarget : ∀ n k, a n k < t)
    (haLim : ∀ n, Tendsto (a n) atTop (𝓝 0)) :
    Measurable[_, borel V] (fun sample => v sample t x) := by
  classical
  borelize V
  let read (n k : ℕ) (sample : A n) :=
    classwiseKernelRestartRead_internal p A H γ U a r t x n k sample
  have hSliceMeas (n k : ℕ) : Measurable (fun sample : A n =>
      (a n k) ^ (-γ) • U n sample (r n k)) := by
    exact ((ContinuousMap.measurable_eval (r n k)).comp (hU n)).const_smul ((a n k) ^ (-γ))
  let sliceExt (n k : ℕ) (sample : X) : C(Torus2, V) :=
    if hω : sample ∈ A n then (a n k) ^ (-γ) • U n ⟨sample, hω⟩ (r n k) else 0
  have hSliceExtMeas (n k : ℕ) : Measurable (sliceExt n k) := by
    simpa [sliceExt] using
      (Measurable.dite (s := A n) (f := fun sample : A n => (a n k) ^ (-γ) • U n sample (r n k))
        (hSliceMeas n k) measurable_const (hA n))
  have hSliceJoint (n k : ℕ) :
      Measurable[_, borel V] (fun z : X × Torus2 => sliceExt n k z.1 z.2) := by
    have hPair : Measurable (fun z : X × Torus2 => (sliceExt n k z.1, z.2)) :=
      ((hSliceExtMeas n k).comp measurable_fst).prodMk measurable_snd
    exact continuous_eval.measurable.comp hPair
  have hReadJoint (n k : ℕ) :
      Measurable[_, borel V] (fun z : X × Torus2 =>
        ∫ y, p z.1 (a n k) y t z.2 (sliceExt n k z.1 y)) :=
    measurable_covHeatKernel_integral_param_internal p hp (a n k) t
      (fun sample y => sliceExt n k sample y) (hSliceJoint n k)
  have hReadMeas (n k : ℕ) : Measurable (read n k) := by
    have hTarget : Measurable (fun sample : A n =>
        ∫ y, p sample.1 (a n k) y t x (sliceExt n k sample.1 y)) := by
      have hMap : Measurable (fun sample : A n => (sample.1, x)) :=
        measurable_subtype_coe.prodMk measurable_const
      exact (hReadJoint n k).comp hMap
    convert hTarget using 1
    funext sample
    simp [read, classwiseKernelRestartRead_internal, sliceExt, sample.2]
  have hReadEq (n : ℕ) (sample : A n) :
      ∀ᶠ k : ℕ in atTop, read n k sample = v sample.1 t x := by
    obtain ⟨τ, hτ, hEq⟩ := hOverlap n sample
    have hEventually : ∀ᶠ k : ℕ in atTop, a n k < τ :=
      (haLim n).eventually (isOpen_Iio.mem_nhds hτ)
    filter_upwards [hEventually] with k hk
    have hmin : a n k < min τ (H n) := lt_min hk (haLtH n k)
    have hs : (r n k : ℝ) ∈ Ioc (0 : ℝ) (min τ (H n)) := by
      rw [hTime n k]
      exact ⟨ha n k, hmin.le⟩
    have hSource (y : Torus2) :
        v sample.1 (a n k) y = (a n k) ^ (-γ) • U n sample (r n k) y := by
      have hEq' := hEq (r n k) hs y
      rw [hTime n k] at hEq'
      simpa only using hEq'
    have hRestart := integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S
      (hB sample.1) (hProp sample.1) (hpCov sample.1) (ha n k) (haLtTarget n k) htT x
    calc
      read n k sample = ∫ y, p sample.1 (a n k) y t x ((a n k) ^ (-γ) • U n sample (r n k) y) := rfl
      _ = ∫ y, p sample.1 (a n k) y t x (v sample.1 (a n k) y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          congrArg (p sample.1 (a n k) y t x) (hSource y).symm
      _ = v sample.1 t x := hRestart
  apply measurable_covHeatPropagation_eval_from_classwise_reads_internal
    A hA hCover v t x read hReadMeas hReadEq

end KernelRestart

/-- Tested little Hölder data on a jointly measurable Yang–Mills background have
a scalar covariant propagation whose fixed-time spatial evaluations are measurable. -/
theorem exists_measurable_higgsPropagation_at_unit_internal
    {d : ℕ} {κ : ℝ} {𝔤 X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : YMHSetting d 𝔤 V) (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (B : X → ℝ → Torus2 → OneFormVal 𝔤)
    (hBm : Measurable[_, borel (OneFormVal 𝔤)]
      (fun p : X × ℝ × Torus2 => B p.1 p.2.1 p.2.2))
    (hFlow : ∀ sample, IsYMFlowOn S (Ioc 0 1) (B sample))
    (hDF : ∀ sample, ∃ C : ℝ, ∀ s ∈ Ioc 0 1, ∀ y,
      s ^ ((2 + κ) / 2) * ‖covDivCurvature S (B sample s) y‖ ≤ C)
    (u₀ : X → TestDual V)
    (hLittle : ∀ sample, u₀ sample ∈ negHolderSpace (-κ))
    (hTest : ∀ φ : testFunctions, Measurable[_, borel V] (fun sample => u₀ sample φ)) :
    ∃ v : X → ℝ → Torus2 → V,
      (∀ sample, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)
        κ 1 (B sample) (u₀ sample) (v sample)) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : Torus2, Measurable[_, borel V] (fun sample => v sample t x) := by
  classical
  borelize V
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let : SecondCountableTopology V := secondCountable_of_proper
  have hOne : (0 : ℝ) < 1 := zero_lt_one
  have hSelected (sample : X) :=
    exists_isCovHeatPropagation_with_weightedRead_internal S hκ hκ'
      hOne (hFlow sample) (hDF sample) (hLittle sample)
  choose hD hc hCan using hSelected
  choose v hV using fun sample => (hCan sample).2
  have hCoeffContinuous (i : Option (Fin 2)) (sample : X) : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) => classwiseCovariantCoefficientExtInternal S B i sample
        p.1 (torusProj p.2)) (Ioc 0 1 ×ˢ univ) := by
    cases i with
    | none =>
        apply (hc sample).continuousOn.congr
        intro p hp
        simp only [classwiseCovariantCoefficientExtInternal, dite_eq_left hp.1,
          classwiseCovariantCoefficientInternal, Option.elim_none]
    | some j =>
        apply (hD sample j).continuousOn.congr
        intro p hp
        simp only [classwiseCovariantCoefficientExtInternal, dite_eq_left hp.1,
          classwiseCovariantCoefficientInternal, Option.elim_some]
  obtain ⟨_, _, p, hKernels, _, hp⟩ :=
    measurable_preparationKernels_internal S (fun _ : X => (1 : ℝ)) B measurable_const
      (fun sample => ⟨hOne, hFlow sample⟩) hBm
  have hBm₁ : Measurable[_, borel (OneFormVal 𝔤)]
      (fun p : X × (Ioc (0 : ℝ) 1 × Torus2) => B p.1 p.2.1 p.2.2) :=
    hBm.comp (measurable_fst.prodMk
      ((measurable_subtype_coe.comp measurable_snd.fst).prodMk measurable_snd.snd))
  have hCoeffMeas := measurable_classwiseCovariantCoefficientExt_internal S B hBm₁ hFlow
  obtain ⟨E, hEm, hEfin, hEnvelope⟩ :=
    exists_measurable_covariantRoughCoefficientEnvelope_internal S κ hκ B hBm₁ hFlow hDF
  let A (n : ℕ) : Set X := {sample | E sample ≤ ENNReal.ofReal (n : ℝ)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hEm measurable_const
  have hCover (sample : X) : ∃ n, sample ∈ A n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (E sample).toReal
    refine ⟨n, ?_⟩
    change E sample ≤ ENNReal.ofReal (n : ℝ)
    exact (ENNReal.ofReal_toReal (ne_of_lt (hEfin sample))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn.le)
  have hClassBuild (n : ℕ) :=
    exists_measured_covariantWeightedClassSolution_internal S κ hκ hκ' (n : ℝ) (Nat.cast_nonneg n)
      (fun sample : A n => B sample.1) (fun sample => u₀ sample.1)
      (fun sample => hLittle sample.1) (fun φ => (hTest φ).comp measurable_subtype_coe)
      (fun i => (hCoeffMeas i).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
      (fun i sample => hCoeffContinuous i sample.1)
      (fun sample j s hs y => (hEnvelope sample.1 n sample.2).1 j s hs y)
      (fun sample s hs y => (hEnvelope sample.1 n sample.2).2 s hs y)
  choose H hH F hF hFval U hU hUeq hShort using hClassBuild
  let γ : ℝ := κ / 2
  let a (i : Option (Fin 2)) := classwiseRoughKernelLagExponentInternal i
  let b (i : Option (Fin 2)) := classwiseRoughCoefficientExponentInternal κ i
  have hγ : 0 ≤ γ := (half_pos hκ).le
  have ha (i : Option (Fin 2)) : 0 ≤ a i := by
    cases i <;> simp [a, classwiseRoughKernelLagExponentInternal]
  have hb (i : Option (Fin 2)) : 0 ≤ b i := by
    cases i with
    | none => exact hκ.le
    | some j => exact hγ
  have hab (i : Option (Fin 2)) : a i + (b i + γ) < 1 := by
    cases i <;> dsimp [a, b, γ, classwiseRoughKernelLagExponentInternal,
      classwiseRoughCoefficientExponentInternal] <;> linarith
  have hOverlap (n : ℕ) (sample : A n) : ∃ τ : ℝ, 0 < τ ∧
      ∀ (s : Icc (0 : ℝ) (H n)),
        (s : ℝ) ∈ Ioc (0 : ℝ) (min τ (H n)) → ∀ y,
          v sample.1 s y = (s : ℝ) ^ (-γ) • U n sample s y := by
    obtain ⟨τ, hτ₀, w, hUnweight, hw⟩ := (hV sample.1).2
    have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨hτ₀.1, hτ₀.2.trans (min_le_left _ _)⟩
    let P (i : Option (Fin 2)) := roughCoefficientAction (T := 1)
      (P := classwiseCovariantCoefficientExtInternal S B i sample.1) (hCoeffContinuous i sample.1)
    have hPnorm (i : Option (Fin 2)) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
        ‖P i s‖ ≤ (n : ℝ) * s ^ (-b i) := by
      apply norm_roughCoefficientAction_le (hCoeffContinuous i sample.1) hs
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hs.1.le _))
      intro y
      cases i with
      | none =>
          simpa only [b, classwiseRoughCoefficientExponentInternal,
            classwiseCovariantCoefficientExtInternal, dite_eq_left hs,
            classwiseCovariantCoefficientInternal, Option.elim_none] using
            (hEnvelope sample.1 n sample.2).2 s hs y
      | some j =>
          simpa only [b, classwiseRoughCoefficientExponentInternal,
            classwiseCovariantCoefficientExtInternal, dite_eq_left hs,
            classwiseCovariantCoefficientInternal, Option.elim_some] using
            (hEnvelope sample.1 n sample.2).1 j s hs y
    have hW := classwiseWeightedRead_of_covariantWeightedRead_internal S B sample.1 (u₀ sample.1)
      hτ (fun j => (hD sample.1 j).continuousOn) (hc sample.1).continuousOn
      (fun i => hCoeffContinuous i sample.1) (F n sample) (hFval n sample) w hw
    refine ⟨τ, hτ.1, fun s hs => ?_⟩
    have h := classwiseWeightedPath_agrees_with_canonical_internal (hH n) hτ hγ
      (classwiseRoughKernelInternal (V := V)) P a b (classwiseRoughKernelConstantInternal (V := V))
      (fun _ => (n : ℝ)) ha hb hab
      (classwiseRoughKernelConstant_nonneg_internal (V := V)) (fun _ => Nat.cast_nonneg n)
      (continuous_classwiseRoughKernel_apply_internal (V := V))
      (fun i => continuousOn_roughCoefficientAction (hCoeffContinuous i sample.1))
      (classwiseRoughKernel_bound_internal (V := V)) hPnorm (hShort n)
      (F n sample) (U n sample) (hUeq n sample) w hW (v sample.1) hUnweight s hs
    exact h
  refine ⟨v, fun sample => (hV sample).1, ?_⟩
  intro t ht x
  choose r hr hrLim using fun n => exists_positive_restartTimes_internal (hH n).1 ht.1
  let r' (n k : ℕ) : Icc (0 : ℝ) (H n) := ⟨r n k, (hr n k).1.le, (hr n k).2.1.le⟩
  have hActual (sample : X) : IsCovHeatPropagation (higgsAct S) κ 1 (B sample)
      (u₀ sample) (v sample) := (hV sample).1
  exact measurable_covHeatPropagation_eval_from_weightedReads_internal S 1 B hFlow u₀ v hActual
    p hp (fun sample => (hKernels sample).2.2) A hA hCover H γ U hU r r' (fun _ _ => rfl)
    (fun n k => (hr n k).1) (fun n k => (hr n k).2.1) t ht.2 x hOverlap
    (fun n k => (hr n k).2.2) hrLim

end YangMillsGlobal

end
