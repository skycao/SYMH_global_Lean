/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.ModifiedIteration

import YangMillsGlobal.Global.ModifiedIterationWindowMaps
import YangMillsGlobal.Global.OrdinaryCloseAndSelectThree
import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.OrdinaryCertificate
import YangMillsGlobal.Global.OrdinaryLifetimeAt
import YangMillsGlobal.Global.AdmissibleRestartHiggs
import YangMillsGlobal.Global.MeasurableRestartState
import YangMillsGlobal.Global.OrdinaryCertificateSize
import YangMillsGlobal.Global.MeasurableDeterministicPairGraph
import YangMillsGlobal.Deterministic.LargeHiggsStartup
import YangMillsGlobal.Deterministic.SystemInitialTrace
import YangMillsGlobal.Frozen.Section5.LargeHiggsUniqueness
import YangMillsGlobal.Frozen.Initial.ExistsUniqueSmoothYMFlowFrom
import YangMillsGlobal.Frozen.Heat.ExistsUniqueCovHeatPropagation
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Gauge.HolderMultiplierExtension
import YangMillsGlobal.Gauge.MatrixRepresentation
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Heat.CovHeatPropagationLinear
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.ParametrixResidualRegularity
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.InvNorm.GaugeInvNormWitnessExistence
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Gauge.BackgroundTemporalODE
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Deterministic inputs and causal endpoint map of the modified iteration -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal.Modified

universe uLaw

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "HField" => (Torus2 → V)
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Cover" => (Fin 2 → ℝ)
local notation "Lift" => (ℝ × Cover)
local notation "UnitTimes" => Ioc (0 : ℝ) 1
local notation "Slab(" E ")" => C(UnitTimes × Torus2, E)

private local instance : LocallyCompactSpace UnitTimes := isLocallyClosed_Ioc.locallyCompactSpace

section Deterministic

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#98; L14134–14258). The incoming state is measurable in its four tested fields. -/
private theorem modifiedState_observations (X : Type*) [MeasurableSpace X]
    (b : X → State) (hb : Measurable b) :
    (∀ y, Measurable[_, borel Conn] (fun x => (b x).val.1.Aplus y)) ∧
    (∀ y, Measurable[_, borel V] (fun x => (b x).val.1.Hplus y)) ∧
    (∀ φ, Measurable[_, borel Conn] (fun x => (b x).val.1.Aminus φ)) ∧
    (∀ φ, Measurable[_, borel V] (fun x => (b x).val.1.Hminus φ)) := by
  borelize Conn V
  have h : Measurable (fun b : State =>
      (b.val.2, b.val.1.Aplus, b.val.1.Hplus, (fun φ => b.val.1.Aminus φ),
        (fun φ => b.val.1.Hminus φ))) := Measurable.of_comap_le le_rfl
  have hm := h.comp hb
  exact ⟨fun y => (measurable_pi_apply y).comp hm.snd.fst,
    fun y => (measurable_pi_apply y).comp hm.snd.snd.fst,
    fun φ => (measurable_pi_apply φ).comp hm.snd.snd.snd.fst,
    fun φ => (measurable_pi_apply φ).comp hm.snd.snd.snd.snd⟩

/-- Internal (#98; L14141). A finite-exponent seminorm is a measurable integral of point tests. -/
private theorem modified_measurable_eLpNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {p : ℝ≥0∞} (hp : p ≠ ⊤) (F : X → Torus2 → E)
    (hF : Measurable[_, borel E] (Function.uncurry F)) :
    Measurable (fun x => eLpNorm (F x) p volume) := by
  borelize E
  have hs (x : X) : AEStronglyMeasurable (F x) volume :=
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  by_cases hp₀ : p = 0
  · subst p
    have hz : (fun x => eLpNorm (F x) 0 volume) = fun _ => 0 :=
      funext fun x => eLpNorm_exponent_zero (hs x)
    rw [hz]
    exact measurable_const
  · simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp (hs _)]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((ENNReal.continuous_rpow_const.measurable.comp hF.enorm).lintegral_prod_right' (ν := volume))

/-- Internal (#98; L14141). Integrate a measurable observation across a variable positive slab. -/
private theorem modified_measurable_slabIntegral {X : Type*} [MeasurableSpace X]
    (f : X → ℝ → Torus2 → ℝ) (hF : Measurable (fun q : X × ℝ × Torus2 => f q.1 q.2.1 q.2.2))
    (s : X → ℝ) (hs : Measurable s) :
    Measurable (fun x => ∫ t in Ioc 0 (s x), ∫ y : Torus2, f x t y) := by
  let J (q : X × ℝ) := ∫ y : Torus2, f q.1 q.2 y
  have hJ : Measurable J := (hF.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  let A : Set (X × ℝ) := {q | q.2 ∈ Ioc 0 (s q.1)}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hs.comp measurable_fst))
  have h := ((hJ.indicator hA).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable
  convert h using 1
  funext x
  rw [← integral_indicator measurableSet_Ioc]
  rfl

/-- Internal (#98; L14141). Spatial differentiability implies differentiability
along a torus line. -/
private theorem modified_torusLineDifferentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Torus2 → E} (hf : Differentiable ℝ (f ∘ torusProj))
    (j : Fin 2) (x : Torus2) : DifferentiableAt ℝ
      (fun s : ℝ => f (x + Pi.single j (s : AddCircle (2 * Real.pi)))) 0 := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hl : ContDiff ℝ 1 (fun s : ℝ => y + s • Pi.single j 1) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h : Differentiable ℝ (fun s : ℝ => (f ∘ torusProj) (y + s • Pi.single j 1)) :=
    hf.comp (hl.differentiable (by simp))
  convert h 0 using 1
  funext s
  congr 1
  ext i
  by_cases hi : i = j
  · subst i
    simp [torusProj]
  · simp [torusProj, Pi.single_eq_of_ne hi]

/-- Internal (#98; L14141). Compute the decrease jointly measurably up to the planned cap. -/
private theorem modifiedDecrease_measurable (D : ModifiedData S ϰ a ε δ γ₀) (k : Coefficients)
    (hm : Measurable Cap) (hd : MeasurablePreparation S D.base.plan D.base.continuation)
    (hLm : Measurable[_, borel V] (fun p : State × ℝ × Torus2 => D.large p.1 p.2.1 p.2.2))
    (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (D.base.plan b))
    (hL : ∀ b, IsLargeHiggs S (rOf ϰ) (Cap b) (D.base.plan b).B (D.base.plan b).C
      (fun y => S.ρ ((D.base.plan b).g 0 y) (b.val.1.Hplus y)) (D.large b)) :
    Measurable[_, borel ℝ] (fun p : State × ℝ≥0 =>
      decrease D k p.1 (min p.2 (Cap p.1) : ℝ≥0)) := by
  classical
  borelize Conn V
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let b := D.base.plan
  let P := State × ℝ≥0
  let time (p : P) : ℝ := (min p.2 (Cap p.1) : ℝ≥0)
  have ht : Measurable time :=
    measurable_coe_nnreal_real.comp (measurable_snd.min (hm.comp measurable_fst))
  have htCap (p : P) : time p ≤ (Cap p.1 : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
  let BS := CertificateSize.Field.deterministic (Y := Unit) (fun i => (b i).Bplus)
    (hd.2.1 _ (Or.inl rfl))
  let A := CertificateSize.Field.deterministic (Y := Unit) (fun i => (b i).B + (b i).C)
    ((hd.2.1 _ (Or.inr (Or.inl rfl))).add (hd.2.1 _ (Or.inr (Or.inr rfl))))
  let H := CertificateSize.Field.deterministic (Y := Unit) D.large hLm
  let slot (p : State) : State × TestedWienerPath Unit := (p, fun _ => 0)
  have hslot : Measurable slot := measurable_id.prodMk measurable_const
  let f (p : P) (t : ℝ) (y : Torus2) := ‖BS.timeDerivative.value (slot p.1) t y‖ ^ 2
  let g (p : P) (t : ℝ) (y : Torus2) := ‖D.large p.1 t y‖ ^ 2 *
    ∑ j : Fin 2, ‖(CertificateSize.Field.covariant (higgsAct S) A j H).value (slot p.1) t y‖ ^ 2
  have harg : Measurable (fun q : P × ℝ × Torus2 => (slot q.1.1, q.2.1, q.2.2)) :=
    (hslot.comp measurable_fst.fst).prodMk measurable_snd
  have hf : Measurable (fun q : P × ℝ × Torus2 => f q.1 q.2.1 q.2.2) :=
    (BS.timeDerivative.measured.comp harg).norm.pow_const 2
  have hg : Measurable (fun q : P × ℝ × Torus2 => g q.1 q.2.1 q.2.2) := by
    refine ((hLm.comp (measurable_fst.fst.prodMk measurable_snd)).norm.pow_const 2).mul ?_
    exact Finset.measurable_sum _ fun j _ =>
      (((CertificateSize.Field.covariant (higgsAct S) A j H).measured.comp harg).norm.pow_const 2)
  have hfEq (p : P) (t : ℝ) (hs : t ∈ Ioc 0 (time p)) :
      f p t = fun y => ‖covDivCurvature S ((b p.1).Bplus t) y‖ ^ 2 := by
    obtain ⟨_, _, _, _, hflow, _⟩ := hp p.1
    funext y
    have hAt := hflow.1.2 t (by simpa only [interior_Ici, mem_Ioi] using hs.1) y
    dsimp only [f]
    rw [show BS.timeDerivative.value (slot p.1) t y
      = -covDivCurvature S ((b p.1).Bplus t) y from ?_]
    · exact congrArg (fun z : ℝ => z ^ 2) (norm_neg _)
    · exact (BS.timeDerivative_eq (p := slot p.1) (f := (b p.1).Bplus) (T := time p)
        (fun _ _ => rfl) hs y
        hAt.differentiableAt.differentiableWithinAt).trans
        (hAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ioc 0 (time p)) t hs))
  have hgEq (p : P) (t : ℝ) (hs : t ∈ Ioc 0 (time p)) :
      g p t = fun y => ‖D.large p.1 t y‖ ^ 2 *
        ∑ j : Fin 2, ‖covD (higgsAct S) (((b p.1).B + (b p.1).C) t) j (D.large p.1 t) y‖ ^ 2 := by
    funext y
    dsimp only [g]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := modified_torusLineDifferentiable
      ((contDiff_torusLift_slice (hL p.1).1.1
        ⟨hs.1, hs.2.trans (htCap p)⟩).differentiable (by simp)) j y
    rw [CertificateSize.Field.covariant_eq (higgsAct S) A H (p := slot p.1) (t := t)
      (b := ((b p.1).B + (b p.1).C) t) (u := D.large p.1 t) rfl rfl j y hj]
  have hfI : Measurable (fun p : P =>
      ∫ t in Ioc 0 (time p), ∫ y : Torus2, ‖covDivCurvature S ((b p.1).Bplus t) y‖ ^ 2) := by
    convert modified_measurable_slabIntegral f hf time ht using 1
    funext p
    exact setIntegral_congr_fun measurableSet_Ioc fun t hs => by rw [hfEq p t hs]
  have hgI : Measurable (fun p : P =>
      higgsFourDissipation S (time p) ((b p.1).B + (b p.1).C) (D.large p.1)) := by
    convert modified_measurable_slabIntegral g hg time ht using 1
    funext p
    exact setIntegral_congr_fun measurableSet_Ioc fun t hs => by rw [hgEq p t hs]
  have hInit : Measurable (Function.uncurry (fun p : P => p.1.val.1.Hplus)) := by
    exact (measurable_uncurry_of_continuous_of_measurable
      (u := fun y (p : P) => p.1.val.1.Hplus y)
      (fun p => continuous_of_continuous_comp_torusProj p.1.property.2.2.1.continuous)
      (modifiedState_observations P Prod.fst measurable_fst).2.1).comp measurable_swap
  let R (p : P) := (eLpNorm p.1.val.1.Hplus (ENNReal.ofReal (rOf ϰ)) volume).toReal
  let Q (p : P) := (eLpNorm p.1.val.1.Hplus 4 volume).toReal
  have hR : Measurable R := ENNReal.measurable_toReal.comp
    (modified_measurable_eLpNorm ENNReal.ofReal_ne_top _ hInit)
  have hQ : Measurable Q := ENNReal.measurable_toReal.comp
    (modified_measurable_eLpNorm ENNReal.ofNat_ne_top _ hInit)
  have hHL : Measurable (fun p : P => (eLpNorm (D.large p.1 (time p)) 4 volume).toReal) :=
    ENNReal.measurable_toReal.comp (modified_measurable_eLpNorm ENNReal.ofNat_ne_top _
      (hLm.comp (measurable_fst.fst.prodMk ((ht.comp measurable_fst).prodMk measurable_snd))))
  change Measurable (fun p : P => 2 * _ +
    (if 1 ≤ R p then k.cᵣ * R p ^ (3 + 2 : ℝ) * time p else 0) +
    (if 1 ≤ Q p then max _ (k.c₄ * Q p ^ (k.γ₁ + 2) * time p) else 0))
  exact (hfI.const_mul 2).add (Measurable.ite (measurableSet_le measurable_const hR)
    ((hR.pow_const (3 + 2 : ℝ)).const_mul k.cᵣ |>.mul ht) measurable_const) |>.add
      (Measurable.ite (measurableSet_le measurable_const hQ)
        (((hHL.pow_const (k.γ₁ - 4)).const_mul k.γ₁ |>.mul hgI).max
          ((hQ.pow_const (k.γ₁ + 2)).const_mul k.c₄ |>.mul ht)) measurable_const)

end Deterministic

section Endpoint

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Cap" => stateCap S ϰ a ε δ γ₀
local notation "Inp" => Input S ϰ a ε δ γ₀

/-- Internal (#98; L14148–14157). Smooth continuous torus fields form a Borel set. -/
private theorem modified_smoothField_measurableSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MeasurableSet[borel C(Torus2, E)] {f | ContDiff ℝ (⊤ : ℕ∞) (⇑f ∘ torusProj)} := by
  borelize E C(Torus2, E) Slab(E)
  let one : UnitTimes := ⟨1, zero_lt_one, le_rfl⟩
  let F (f : C(Torus2, E)) : Slab(E) := f.comp ⟨Prod.snd, continuous_snd⟩
  have hF : Measurable F :=
    ContinuousMap.measurable_iff_eval.2 fun p => continuous_eval_const p.2 |>.measurable
  convert measurableSet_deterministicPairSmooth_internal.preimage hF using 1
  ext f
  change ContDiff ℝ (⊤ : ℕ∞) (⇑f ∘ torusProj) ↔ ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : Lift => deterministicPairPhysicalPath_internal one (F f) p.1 (torusProj p.2))
    (UnitTimes ×ˢ univ)
  have hEq (p : Lift) (hp : p ∈ (UnitTimes ×ˢ (univ : Set Cover))) :
      deterministicPairPhysicalPath_internal one (F f) p.1 (torusProj p.2) = f (torusProj p.2) := by
    have ht : p.1 ∈ UnitTimes := hp.1
    simp only [deterministicPairPhysicalPath_internal, one, div_one, dite_eq_left ht, F,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  constructor
  · intro h
    exact (h.comp contDiff_snd).contDiffOn.congr hEq
  · intro h
    exact contDiff_torusLift_slice (f := fun _ => ⇑f) (h.congr fun p hp => (hEq p hp).symm) one.2

/-- Internal (#98; L14148–14157). Subtracting a smooth represented field
preserves the little trace. -/
private theorem modified_subtract_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
    {u v : TestDual E} {g : Torus2 → E} (hu : u ∈ negHolderSpace α)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (g ∘ torusProj)) (hv : IsRepresentedBy v g) :
    u - v ∈ negHolderSpace α := by
  obtain ⟨hDu, f, w, hf, hw⟩ := hu
  have hi (j : Torus2 → E) (hj : ContDiff ℝ (⊤ : ℕ∞) (j ∘ torusProj)) : Integrable j :=
    integrable_of_continuous_torus (continuous_of_continuous_comp_torusProj hj.continuous)
  have hgi := hi g hg
  exact ⟨hDu.sub (hv.isDistribution hgi), fun m => f m - g, fun m => w m - v,
    fun m => ⟨(hf m).1.sub hg, (hf m).2.sub hv (hi _ (hf m).1) hgi⟩,
    by simpa only [sub_sub_sub_cancel_right] using hw⟩

/-- Internal (#98; L14251–14255). Smooth endpoint carriers transport little traces
with finite norms. -/
private theorem modified_endpointNorms_finite (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (z : Split 𝔤 V)
    (hAs : ContDiff ℝ (⊤ : ℕ∞) (z.Aplus ∘ torusProj))
    (hAr : z.Aminus ∈ negHolderSpace (-kappaOf ϰ)) (hHr : z.Hminus ∈ negHolderSpace (-kappaOf ϰ)) :
    ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ z < ⊤ ∧
      ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ z < ⊤ := by
  obtain ⟨B, hB⟩ := (existsUnique_isSmoothYMFlowFrom S hAs).1
  let R := (min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus)).toReal
  have hR : R ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_pos ((timeScale_pos S (rOf ϰ) γ₀ hε hδ hAs).ne')
      (AdmissibleRestart.min_timeScale_ne_top S ε δ (rOf ϰ) γ₀ z.Aplus 0), ?_⟩
    have h : min (timeScale1 S ε δ (rOf ϰ) γ₀ z.Aplus 0) (timeScale2 S ε z.Aplus) ≤
        ENNReal.ofReal ε :=
      (min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ
        (rOf ϰ) γ₀ z.Aplus 0)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hBI : IsYMFlowOn S (Icc 0 R) B :=
    ⟨hB.1.1.mono (prod_mono_left Icc_subset_Ici_self),
      fun t ht => hB.1.2 t (interior_mono Icc_subset_Ici_self ht)⟩
  obtain ⟨K, _, hK⟩ := exists_uniform_covariantHeatJetOrderTwoNormCurv_le_of_isYMFlowOn_Icc
    S hκ hκ' hR.1 hR.2 hBI hAr
  have hCurv : covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ) R B z.Aminus ≤
      covariantHeatJetOrderTwoNormCurv S (kappaOf ϰ) (-kappaOf ϰ) R B z.Aminus := by
    unfold covHolderNormCurv covariantHeatJetOrderTwoNormCurv
    refine le_iInf fun f => le_iInf fun hf => iInf_le_of_le f (iInf_le_of_le hf (le_max_left _ _))
  obtain ⟨W, _, hW⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift (neg_lt_zero.mpr hκ) hBI.1
  have hInit := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ hR hBI
    (hW 0 ⟨le_rfl, hR.1.le⟩)
  obtain ⟨_, _, hNorm⟩ := hInit.exists_scalarPropagation_covHolderNorm_lt_top S hκ hκ' hR.2 hHr
  constructor
  · unfold ordinaryEndpointConnectionNorm_internal globalCovHolderNormCurv
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := K))
    exact iInf_le_of_le B (iInf_le_of_le hB (hCurv.trans (hK R ⟨hR.1, le_rfl⟩)))
  · unfold ordinaryEndpointHiggsNorm_internal globalCovHolderNorm
    exact lt_of_le_of_lt (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) hNorm

end Endpoint

section Selection

variable {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ γ₁ : ℝ}

local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Cap" => stateCap S ϰ a ε δ γ₀
local notation "Inp" => Input S ϰ a ε δ γ₀

/-- Internal (#98; L14148–14255). The transferred split has a measurable least admissible
index. The map uses the ordinary next state unless an active step completes. -/
private theorem modified_selectEndpoint (base : RestartMaps S ϰ a ε δ γ₀)
    (hbase : base.IsCausal) (hcap : Measurable Cap)
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hγ₁ : 4 < γ₁) (ha : 0 < a)
    (mid : State → ℝ≥0) (hm : Measurable mid) (hhT : ∀ b, mid b < Cap b)
    (v : Inp → C(Torus2, Conn)) (hv : Measurable[_, borel C(Torus2, Conn)] v)
    (hvs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (⇑(v i) ∘ torusProj))
    (hvc : ∀ b x x', (∀ j : ℝ≥0 × testFunctions × Noise, j.1 ≤ mid b → x j = x' j) →
      v (b, x) = v (b, x')) :
    ∃ N : Inp → State, ({ base with next := N }).IsCausal ∧
      (∀ i, ¬ (mid i.1 ≠ 0 ∧ base.duration i = Cap i.1) → N i = base.next i) ∧
      ∀ i, mid i.1 ≠ 0 → base.duration i = Cap i.1 →
        let s := (base.next i).val.1
        (N i).val.1 = { s with
          Aplus := s.Aplus + ⇑(v i)
          Aminus := s.Aminus - torusContinuousTestDual (v i) } ∧
        IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (N i).val.1) (N i).val.2 := by
  classical
  borelize Conn V C(Torus2, Conn)
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let z (i : Inp) : Split 𝔤 V :=
    let s := (base.next i).val.1
    { s with Aplus := s.Aplus + ⇑(v i), Aminus := s.Aminus - torusContinuousTestDual (v i) }
  obtain ⟨hAp, hHp, hAm, hHm⟩ := modifiedState_observations Inp base.next hbase.2.1
  have hvsM (y : Torus2) : Measurable (fun i => v i y) :=
    (continuous_eval_const y).measurable.comp hv
  have hvt (φ : testFunctions) : Measurable (fun i => torusContinuousTestDual (v i) φ) := by
    have hV : Measurable (fun p : Inp × Torus2 => v p.1 p.2) :=
      (measurable_uncurry_of_continuous_of_measurable
        (u := fun y (i : Inp) => v i y) (fun i => (v i).continuous) hvsM).comp measurable_swap
    have hF (i : Inp) : restartResponseTestDual (v i) = torusContinuousTestDual (v i) :=
      IsRepresentedBy.testDual_eq
        (isRepresentedBy_restartResponseTestDual (integrable_of_continuous_torus (v i).continuous))
        (isRepresentedBy_torusContinuousTestDual (v i))
    simpa only [hF] using measurable_restartResponseTestDual (F := fun i => ⇑(v i)) hV φ
  have hzAm (y : Torus2) : Measurable (fun i => (z i).Aplus y) := (hAp y).add (hvsM y)
  have hzArm (φ : testFunctions) : Measurable (fun i => (z i).Aminus φ) := (hAm φ).sub (hvt φ)
  have hSmooth (i : Inp) : ContDiff ℝ (⊤ : ℕ∞) ((z i).Aplus ∘ torusProj) ∧
      ContDiff ℝ (⊤ : ℕ∞) ((z i).Hplus ∘ torusProj) :=
    ⟨(base.next i).property.2.1.add (hvs i), (base.next i).property.2.2.1⟩
  have hLittle (i : Inp) : (z i).Aminus ∈ negHolderSpace (-kappaOf ϰ) ∧
      (z i).Hminus ∈ negHolderSpace (-kappaOf ϰ) := by
    have hN : ((base.next i).val.2 : ℝ≥0∞) ^ a ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg ha.le (ENNReal.natCast_ne_top _)).ne
    have hA := mem_negHolderSpace_of_globalCovHolderNormCurv_ne_top S
      (ne_top_of_le_ne_top hN (base.next i).property.2.2.2.1)
    exact ⟨modified_subtract_smooth hA (hvs i) (isRepresentedBy_torusContinuousTestDual (v i)),
      mem_negHolderSpace_of_globalCovHolderNorm_ne_top S
        (ne_top_of_le_ne_top hN (base.next i).property.2.2.2.2)⟩
  have hNorm (i : Inp) := modified_endpointNorms_finite (S := S) (γ₀ := γ₀) hκ hκ' hε hε₁ hδ
    (z i) (hSmooth i).1 (hLittle i).1 (hLittle i).2
  have hEnergy := measurable_ordinaryEndpointEnergy_internal S (rOf ϰ) γ₁ z (fun i => (hSmooth i).1)
    (fun i => continuous_of_continuous_comp_torusProj (hSmooth i).2.continuous)
    (fun y => ⟨hzAm y, hHp y⟩)
  obtain ⟨hZA, hZH⟩ := measurable_ordinaryEndpointRoughNorms_of_little_internal S (γ₀ := γ₀)
    hκ hκ' hε hε₁ hδ z
    (fun i => (hSmooth i).1) hzAm (fun i => (hLittle i).1) (fun i => (hLittle i).2) hzArm hHm
  have nonempty (i : Inp) : (endpointIndices S ϰ a ε δ γ₀ γ₁ (z i)).Nonempty :=
    ordinaryEndpointIndices_nonempty_internal (S := S) hγ₁ ha (z i) (hSmooth i).1 (hSmooth i).2
      (hNorm i).1 (hNorm i).2
  let index (i : Inp) := Nat.find (nonempty i)
  have hIndex (i : Inp) : IsLeast (endpointIndices S ϰ a ε δ γ₀ γ₁ (z i)) (index i) :=
    ⟨Nat.find_spec (nonempty i), fun _ hk => Nat.find_min' (nonempty i) hk⟩
  let test (j : ℕ) : Set Inp := {i | j ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z i)}
  have hTest (j : ℕ) : MeasurableSet (test j) :=
    measurable_ordinaryEndpointIndices_internal (S := S) (a := a) z hSmooth hEnergy hZA hZH j
  have hIm : Measurable index := by
    apply measurable_to_countable'
    intro j
    have he : index ⁻¹' {j} = test j \ ⋃ k ∈ Iio j, test k := by
      ext i
      simp only [mem_preimage, mem_singleton_iff, index,
        Set.mem_sdiff, mem_iUnion, not_exists, test, mem_ofPred_eq]
      exact Nat.find_eq_iff (p := fun m => m ∈ endpointIndices S ϰ a ε δ γ₀ γ₁ (z i)) (nonempty i)
    rw [he]
    exact (hTest j).diff ((finite_Iio j).measurableSet_biUnion fun k _ => hTest k)
  let advanced (i : Inp) : State := ⟨(z i, index i), (hIndex i).1.1⟩
  have hAdvanced : Measurable advanced := by
    let coords (b : State) := (b.val.2, b.val.1.Aplus, b.val.1.Hplus,
      (fun φ => b.val.1.Aminus φ), (fun φ => b.val.1.Hminus φ))
    change @Measurable Inp State _ (MeasurableSpace.comap coords inferInstance) _
    rw [measurable_comap_iff]
    exact hIm.prodMk ((measurable_pi_iff.2 hzAm).prodMk ((measurable_pi_iff.2 hHp).prodMk
      ((measurable_pi_iff.2 hzArm).prodMk (measurable_pi_iff.2 hHm))))
  let active : Set Inp := {i | mid i.1 ≠ 0 ∧ base.duration i = Cap i.1}
  have hActive : MeasurableSet active :=
    (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).compl.inter
      (measurableSet_eq_fun hbase.1 (hcap.comp measurable_fst))
  let N := active.piecewise advanced base.next
  refine ⟨N, ⟨hbase.1, hAdvanced.piecewise hActive hbase.2.1, ?_⟩,
    fun i hi => piecewise_eq_of_notMem _ _ _ hi, ?_⟩
  · intro b x x' r agree hlt
    have hs := hbase.2.2 b x x' r agree hlt
    have hτ := eq_of_lt_of_strictCausal (fun b x x' r he hr => (hbase.2.2 b x x' r he hr).1)
      agree hlt
    refine ⟨hs.1, ?_⟩
    change N (b, x') = N (b, x)
    have hSame : (b, x') ∈ active ↔ (b, x) ∈ active := by simp only [active, mem_ofPred_eq, hτ]
    by_cases he : (b, x) ∈ active
    · rw [show N (b, x') = advanced (b, x') from piecewise_eq_of_mem _ _ _ (hSame.mpr he),
        show N (b, x) = advanced (b, x) from piecewise_eq_of_mem _ _ _ he]
      have hEnd : base.duration (b, x) = Cap b := he.2
      have hV := hvc b x x' fun j hj => agree j (hj.trans (hhT b).le |>.trans (hEnd ▸ hlt.le))
      have hZ : z (b, x') = z (b, x) := by simp only [z, hs.2, hV]
      have hL : index (b, x') = index (b, x) := (hIndex _).unique (hZ.symm ▸ hIndex (b, x))
      exact Subtype.ext (Prod.ext hZ hL)
    · rw [show N (b, x') = base.next (b, x') from piecewise_eq_of_notMem _ _ _
      (fun h => he (hSame.mp h)),
        show N (b, x) = base.next (b, x) from piecewise_eq_of_notMem _ _ _ he]
      exact hs.2
  · intro i hi hj
    rw [show N i = advanced i from piecewise_eq_of_mem _ _ _ ⟨hi, hj⟩]
    exact ⟨rfl, hIndex i⟩

end Selection

section LargeHiggs

local notation "Physical" => deterministicPairPhysicalPath_internal
/-- Internal (#98; L6745–6749). The unit cap for normalized classical solution paths. -/
@[expose] def modifiedUnitTime : UnitTimes := ⟨1, zero_lt_one, le_rfl⟩

local notation "OneTime" => modifiedUnitTime
local notation "Modes" => (Fin 2 → ℤ)
local notation "PairDatum" => UnitTimes × Slab(Conn) × (Modes → V) × (Modes → V)
local notation "PairFields" => Slab(Conn) × Slab(V)
local notation "PairGraph" => PairDatum × PairFields

/-- Internal (#98; L6745–6749). Carry a jointly measurable positive slab to the unit interval. -/
private theorem modified_normalizeSlab {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : X → UnitTimes) (hm : Measurable T) (f : X → ℝ → Torus2 → E)
    (hf : Measurable[_, borel E] (fun p : X × ℝ × Torus2 => f p.1 p.2.1 p.2.2))
    (hc : ∀ x, ContinuousOn (fun p : Lift => f x p.1 (torusProj p.2))
      (Ioc 0 (T x : ℝ) ×ˢ univ)) :
    ∃ F : X → Slab(E), Measurable[_, borel Slab(E)] F ∧
      ∀ x, EqOn (Physical (T x) (F x)) (f x) (Ioc 0 (T x : ℝ)) := by
  borelize E Slab(E)
  let F (x : X) : Slab(E) := by
    let scale (s : UnitTimes) : Ioc 0 (T x : ℝ) := ⟨(T x : ℝ) * (s : ℝ),
      mul_pos (T x).2.1 s.2.1, mul_le_of_le_one_right (T x).2.1.le s.2.2⟩
    have hs : Continuous scale := (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact ⟨fun p => f x ((T x : ℝ) * p.1) p.2, (continuous_torusLift_slab (hc x)).comp
      (hs.prodMap continuous_id)⟩
  refine ⟨F, ContinuousMap.measurable_iff_eval.2 fun p =>
    hf.comp (measurable_id.prodMk
      (((measurable_subtype_coe.comp hm).mul_const (p.1 : ℝ)).prodMk measurable_const)), ?_⟩
  intro x t ht
  have hs : t / (T x : ℝ) ∈ UnitTimes := ⟨div_pos ht.1 (T x).2.1, (div_le_one (T x).2.1).2 ht.2⟩
  funext y
  simp only [deterministicPairPhysicalPath_internal, dite_eq_left hs]
  change f x ((T x : ℝ) * (t / (T x : ℝ))) y = f x t y
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (T x).2.1.ne']

/-- Internal (#98; L6745–6749). Reconstitute a physical slab as a jointly measurable field. -/
private theorem modified_physicalSlab_measurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : X → UnitTimes) (hT : Measurable T) (u : X → Slab(E))
      (hu : Measurable[_, borel Slab(E)] u) :
    Measurable[_, borel E] (fun p : X × ℝ × Torus2 => Physical (T p.1) (u p.1) p.2.1 p.2.2) := by
  borelize E Slab(E)
  let r (p : X × ℝ × Torus2) := p.2.1 / (T p.1 : ℝ)
  have hr : Measurable r := measurable_snd.fst.div
    (measurable_subtype_coe.comp (hT.comp measurable_fst))
  have hs : MeasurableSet {p | r p ∈ UnitTimes} := hr measurableSet_Ioc
  let f : {p | r p ∈ UnitTimes} → E := fun p => u p.val.1 (⟨r p.val, p.property⟩, p.val.2.2)
  have hf : Measurable f := continuous_eval.measurable.comp
    (((hu.comp measurable_fst).comp measurable_subtype_coe).prodMk
      (((hr.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.snd.comp measurable_subtype_coe)))
  exact hf.dite (g := fun _ => 0) measurable_const hs

/-- Internal (#98; L6748–6749). Positive-time agreement transports the large-Higgs solution law. -/
private theorem modified_large_congr (S : YMHSetting n 𝔤 V) {r T : ℝ}
    {B B' C C' : ℝ → Torus2 → Conn} {h h' : ℝ → HField} {h₀ : HField}
    (hB : EqOn B' B (Ioc 0 T)) (hC : EqOn C' C (Ioc 0 T)) (hh : EqOn h' h (Ioc 0 T))
    (h : IsLargeHiggs S r T B C h₀ h) : IsLargeHiggs S r T B' C' h₀ h' := by
  refine ⟨⟨h.1.1.congr (fun p hp => congrFun (hh hp.1) _), ?_⟩, h.2.1, ?_⟩
  · intro t ht y
    simp only [hB (interior_subset ht), hC (interior_subset ht), hh (interior_subset ht)]
    exact (h.1.2 t ht y).congr_of_eventuallyEq
      (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun s hs => congrFun (hh hs) y)
  · exact h.2.2.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => by dsimp; rw [hh ht])

/-- Internal (#98; L6748–6749). A time-continuous scalar trace is Borel from its rational tests. -/
private theorem modified_trace_measurableSet {X : Type*} [MeasurableSpace X]
    (F : X → ℝ → ℝ≥0∞) (hF : ∀ t, Measurable (fun x => F x t))
    (hc : ∀ x, ContinuousOn (F x) UnitTimes) :
    MeasurableSet {x | Tendsto (F x) (𝓝[>] (0 : ℝ)) (𝓝 0)} := by
  classical
  let e (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have he (k : ℕ) : 0 < e k := ENNReal.ofReal_pos.mpr (by positivity)
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  let C (k : ℕ) (d : ℚ) : Set X := {x | ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 (d : ℝ) → F x q ≤ e k}
  have hC (k : ℕ) (d : ℚ) : MeasurableSet (C k d) := by
    simp only [C, ofPred_forall]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le (hF q) measurable_const
  have hEq : {x | Tendsto (F x) (𝓝[>] (0 : ℝ)) (𝓝 0)} =
      ⋂ k : ℕ, ⋃ (d : ℚ) (_ : (d : ℝ) ∈ UnitTimes), C k d := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hx k
      obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (ENNReal.tendsto_nhds_zero.1 hx (e k) (he k))
      obtain ⟨d, hd, hd'⟩ := exists_rat_btwn (lt_min hb (by norm_num : (0 : ℝ) < 1))
      exact ⟨d, ⟨hd, hd'.le.trans (min_le_right _ _)⟩, fun q hq =>
        hsub ⟨hq.1, hq.2.trans (hd'.trans_le (min_le_left _ _))⟩⟩
    · intro hx
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := (helim.eventually (Iio_mem_nhds hε)).exists
      obtain ⟨d, hd, hxd⟩ := hx k
      let I := Ioo (0 : ℝ) (d : ℝ)
      let Q := Set.range (Rat.cast : ℚ → ℝ) ∩ I
      have hsub : I ⊆ UnitTimes := fun _ m => ⟨m.1, m.2.le.trans hd.2⟩
      have hdr : Dense (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
      have hdense : I ⊆ closure Q := by
        simpa only [Q, inter_comm] using
          hdr.open_subset_closure_inter (isOpen_Ioo (a := 0) (b := (d : ℝ)))
      have hq : EqOn (fun t => max (F x t) (e k)) (fun _ => e k) Q := by
        rintro t ⟨⟨q, rfl⟩, hq⟩
        exact max_eq_right (hxd q hq)
      have hle (t : ℝ) (ht : t ∈ I) : F x t ≤ e k :=
        max_eq_right_iff.mp (hq.of_subset_closure (((hc x).mono hsub).sup continuousOn_const)
          continuousOn_const inter_subset_right hdense ht)
      exact (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d, hd.1,
        fun t ht => ((hle t ht).trans_lt hk).le⟩)
  rw [hEq]
  exact MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => hC k d

/-- Internal (#98; L6748–6749). The strong initial trace of a normalized continuous path
is Borel. -/
private theorem modified_LpTrace_measurableSet {P : Type*} [MeasurableSpace P]
    (r : ℝ) (hr : 1 ≤ r) (u : P → Slab(V)) (u₀ : P → C(Torus2, V))
    (hu : Measurable[_, borel Slab(V)] u) (hu₀ : Measurable[_, borel C(Torus2, V)] u₀) :
    MeasurableSet {p | HasLpInitialTrace r 1 (Physical OneTime (u p)) (u₀ p)} := by
  classical
  borelize V Slab(V) C(Torus2, V)
  let q := ENNReal.ofReal r
  let : Fact (1 ≤ q) := ⟨by simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr⟩
  let F (p : P) (t : ℝ) := eLpNorm (Physical OneTime (u p) t - ⇑(u₀ p)) q volume
  have hm (t : ℝ) : Measurable (fun p => F p t) := by
    have h := modified_physicalSlab_measurable (fun _ => OneTime) measurable_const u hu
    apply modified_measurable_eLpNorm ENNReal.ofReal_ne_top
    exact (h.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).sub
      (continuous_eval.measurable.comp ((hu₀.comp measurable_fst).prodMk measurable_snd))
  have hc (p : P) : ContinuousOn (F p) UnitTimes := by
    rw [continuousOn_iff_continuous_domRestrict]
    let L := ContinuousMap.toLp (E := V) q (volume : Measure Torus2) ℝ
    have h := (L.continuous.comp ((u p).curry.continuous.sub (continuous_const (y := u₀ p)))).enorm
    refine h.congr fun t => ?_
    rw [MeasureTheory.Lp.enorm_def]
    apply eLpNorm_congr_ae
    have he := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := q) (volume : Measure Torus2)
      ((u p).curry t - u₀ p)
    refine he.trans (ae_of_all _ fun y => ?_)
    change ((u p).curry t - u₀ p) y = (Physical OneTime (u p) t - ⇑(u₀ p)) y
    have hp : Physical OneTime (u p) (t : ℝ) y = u p (t, y) := by
      simp only [deterministicPairPhysicalPath_internal, modifiedUnitTime, div_one,
        dite_eq_left t.property, Subtype.eta]
    exact congrArg (fun v => v - u₀ p y) hp.symm
  have h := modified_trace_measurableSet F hm hc
  convert h using 1
  ext p
  have hp := (u₀ p).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (p := q) (μ := volume)
  simp only [mem_ofPred_eq, HasLpInitialTrace, hp, true_and, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one,
    F, q]

/-- Internal (#98; L6745–6749). The lifted spatial derivative preserves smoothness on a slab. -/
private theorem modified_partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → Torus2 → E}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => u z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => torusPartial j (u z.1) (torusProj z.2))
      (UnitTimes ×ˢ univ) := by
  let D := UnitTimes ×ˢ (univ : Set Cover)
  let w : Lift := (0, Pi.single j 1)
  let L (z : Lift) := u z.1 (torusProj z.2)
  have hd := hu.fderivWithin (m := (⊤ : ℕ∞))
    ((uniqueDiffOn_Ioc (0 : ℝ) 1).prod (uniqueDiffOn_univ (𝕜 := ℝ))) (by simp)
  refine ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hd).congr ?_
  rintro ⟨t, y⟩ hz
  have hs := (contDiff_torusLift_slice hu hz.1).differentiable (by simp) y
  have hv := (hu.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hsp := hv.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
    (Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨hz.1, mem_univ _⟩))
  change HasFDerivAt (u t ∘ torusProj) _ y at hsp
  rw [torusPartial_torusProj hs j, hsp.fderiv]
  rfl

/-- Internal (#98; L6745–6749). Covariant differentiation preserves lifted slab smoothness. -/
private theorem modified_covariant_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {b : ℝ → Torus2 → Conn}
    {u : ℝ → Torus2 → E} (hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => b z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => u z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => covD act (b z.1) j (u z.1) (torusProj z.2))
      (UnitTimes ×ˢ univ) := by
  exact (modified_partial_smooth hu j).add
    (((act.toContinuousBilinearMap.contDiff.comp_contDiffOn
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn hb))).clm_apply hu)

/-- Internal (#98; L6745–6749). The classical large-Higgs equation is Borel on smooth
normalized paths, with the physical time factor kept in the equation. -/
private theorem modified_higgsEquation_measurableSet (S : YMHSetting n 𝔤 V)
    {P : Type*} [MeasurableSpace P] (T : P → UnitTimes) (hTm : Measurable T)
    (B C : P → ℝ → Torus2 → Conn) (H : P → ℝ → HField)
    (hB : Measurable[_, borel Conn] (fun z : P × ℝ × Torus2 => B z.1 z.2.1 z.2.2))
    (hC : Measurable[_, borel Conn] (fun z : P × ℝ × Torus2 => C z.1 z.2.1 z.2.2))
    (hH : Measurable[_, borel V] (fun z : P × ℝ × Torus2 => H z.1 z.2.1 z.2.2))
    (hBs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => B p z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ))
    (hCs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => C p z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ))
    (hHs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => H p z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) :
    MeasurableSet {p | ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun t => H p t x)
      ((T p : ℝ) • (deterministicHiggsOperator S (B p s) (C p s) (H p s) x
        - higgsCube (H p s x))) s} := by
  borelize 𝔤 Conn V
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let b := CertificateSize.Field.deterministic (Y := Unit) B hB
  let c := CertificateSize.Field.deterministic (Y := Unit) C hC
  let a := CertificateSize.Field.deterministic (Y := Unit) (B + C) (hB.add hC)
  let h := CertificateSize.Field.deterministic (Y := Unit) H hH
  let slot (p : P) : P × TestedWienerPath Unit := (p, fun _ => 0)
  have hSlot : Measurable slot := measurable_id.prodMk measurable_const
  let D := Ioo (0 : ℝ) 1 ×ˢ (univ : Set Cover)
  let vel (p : P) (q : Lift) := deriv (fun t => H p t (torusProj q.2)) q.1
  let rhs (p : P) (q : Lift) := (T p : ℝ) •
    (deterministicHiggsOperator S (B p q.1) (C p q.1) (H p q.1) (torusProj q.2) -
      higgsCube (H p q.1 (torusProj q.2)))
  have hvel (p : P) (q : Lift) (hq : q ∈ D) : HasDerivAt (fun t => H p t (torusProj q.2))
      (fderivWithin ℝ (fun z : Lift => H p z.1 (torusProj z.2)) (UnitTimes ×ˢ univ)
        q (1, 0)) q.1 := by
    have hq' : q ∈ (UnitTimes ×ˢ (univ : Set Cover)) := ⟨Ioo_subset_Ioc_self hq.1, hq.2⟩
    have hn : (UnitTimes ×ˢ (univ : Set Cover)) ∈ 𝓝 q :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
        (prod_mono Ioo_subset_Ioc_self Subset.rfl)
    have hd := ((hHs p).differentiableOn (by simp) q hq').hasFDerivWithinAt.hasFDerivAt hn
    have hl : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _)
    exact hd.comp_hasDerivAt q.1 hl
  have hvc (p : P) : ContinuousOn (vel p) D := by
    have hd := ((hHs p).fderivWithin (m := 0)
      ((uniqueDiffOn_Ioc (0 : ℝ) 1).prod (uniqueDiffOn_univ (𝕜 := ℝ))) (by simp)).continuousOn
    exact (((ContinuousLinearMap.apply ℝ V ((1, 0) : Lift)).continuous.comp_continuousOn hd).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)).congr fun q hq => (hvel p q hq).deriv
  have hvm (q : Lift) (hq : q ∈ D) : Measurable (fun p => vel p q) := by
    have hm := h.timeDerivative.measured.comp (hSlot.prodMk
      (measurable_const (a := (q.1, torusProj q.2))))
    convert hm using 1
    funext p
    have hDv := hvel p q hq
    change _ = h.timeDerivative.value (slot p) q.1 (torusProj q.2)
    rw [h.timeDerivative_eq (p := slot p) (T := 1) (f := H p) (fun _ _ => rfl)
      (Ioo_subset_Ioc_self hq.1) (torusProj q.2) hDv.differentiableAt.differentiableWithinAt,
      hDv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 _ (Ioo_subset_Ioc_self hq.1))]
    exact hDv.deriv
  have hLapS (p : P) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift =>
      covLap (higgsAct S) ((B + C) p z.1) (H p z.1) (torusProj z.2)) (UnitTimes ×ˢ univ) := by
    have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => (B + C) p z.1 (torusProj z.2))
        (UnitTimes ×ˢ univ) := (hBs p).add (hCs p)
    exact ContDiffOn.sum fun j _ => modified_covariant_smooth (higgsAct S)
      (b := (B + C) p) (u := fun t => covD (higgsAct S) ((B + C) p t) j (H p t))
      hA (modified_covariant_smooth (higgsAct S) (b := (B + C) p) (u := H p) hA (hHs p) j) j
  have hRc (p : P) : ContinuousOn (rhs p) D := by
    have hdiv := S.contDiffOn_backgroundCovDivergence_Ioc (hBs p) (hCs p)
    have hp := (S.ρStar.toContinuousLinearMap.contDiff.comp_contDiffOn hdiv).clm_apply (hHs p)
    have hc := ((hHs p).norm_sq ℝ).smul (hHs p)
    exact ((contDiffOn_const.smul (((hLapS p).sub hp).sub hc)).continuousOn).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hRm (z : Lift) (hz : z ∈ D) : Measurable (fun p => rhs p z) := by
    let t := z.1
    let y := torusProj z.2
    have ht : t ∈ UnitTimes := Ioo_subset_Ioc_self hz.1
    have hEval : Measurable (fun p : P => (slot p, t, y)) := hSlot.prodMk measurable_const
    let dh (j : Fin 2) := CertificateSize.Field.covariant (higgsAct S) a j h
    have hh (p : P) (j : Fin 2) : (dh j).value (slot p) t
      = covD (higgsAct S) ((B+C) p t) j (H p t) := by
      funext x
      exact CertificateSize.Field.covariant_eq (higgsAct S) a h rfl rfl j x
        (modified_torusLineDifferentiable ((contDiff_torusLift_slice (hHs p) ht).differentiable
          (by simp)) j x)
    have hLap : Measurable (fun p : P => covLap (higgsAct S) ((B+C) p t) (H p t) y) := by
      apply Finset.measurable_sum
      intro j _
      convert (CertificateSize.Field.covariant (higgsAct S) a j (dh j)).measured.comp hEval using 1
      funext p
      symm
      have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => (B + C) p z.1 (torusProj z.2))
          (UnitTimes ×ˢ univ) := (hBs p).add (hCs p)
      have hsc := contDiff_torusLift_slice
        (f := fun t => covD (higgsAct S) ((B + C) p t) j (H p t))
        (modified_covariant_smooth (higgsAct S) (b := (B + C) p) (u := H p) hA (hHs p) j) ht
      exact CertificateSize.Field.covariant_eq (higgsAct S) a (dh j) rfl (hh p j) j y
        (modified_torusLineDifferentiable (hsc.differentiable (by simp)) j y)
    let cj (j : Fin 2) := c.mapContinuous (fun q => q j)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous
    have hDiv : Measurable (fun p : P => backgroundCovDivergence S (B p t) (C p t) y) := by
      apply Finset.measurable_sum
      intro j _
      convert (CertificateSize.Field.covariant S.bracket b j (cj j)).measured.comp hEval using 1
      funext p
      symm
      have hsc := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
        (contDiff_torusLift_slice (hCs p) ht)
      exact CertificateSize.Field.covariant_eq S.bracket b (cj j) rfl rfl j y
        (modified_torusLineDifferentiable (hsc.differentiable (by simp)) j y)
    have hVal : Measurable (fun p => H p t y) := h.measured.comp hEval
    have hcp : Continuous (fun p : 𝔤 × V => S.ρStar p.1 p.2) :=
      (S.ρStar.toContinuousLinearMap.continuous.comp continuous_fst).clm_apply continuous_snd
    have hPot := hcp.measurable.comp (hDiv.prodMk hVal)
    exact (measurable_subtype_coe.comp hTm).smul
      ((hLap.sub hPot).sub ((hVal.norm.pow_const 2).smul hVal))
  obtain ⟨Q, hQc, hQD, hQ⟩ := TopologicalSpace.exists_countable_dense_subset D
  have hEq : {p | ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun t => H p t x)
      ((T p : ℝ) • (deterministicHiggsOperator S (B p s) (C p s) (H p s) x
        - higgsCube (H p s x))) s} =
      {p | EqOn (vel p) (rhs p) Q} := by
    ext p
    constructor
    · intro hp q hq
      exact (hp q.1 (hQD hq).1 (torusProj q.2)).deriv
    · intro hp s hs x
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have hm := hp.of_subset_closure (hvc p) (hRc p) hQD hQ (show (s, y) ∈ D from ⟨hs, mem_univ _⟩)
      change HasDerivAt (fun t => H p t (torusProj y)) (rhs p (s, y)) s
      rw [← hm]
      exact (hvel p (s, y) ⟨hs, mem_univ _⟩).differentiableAt.hasDerivAt
  rw [hEq]
  simp only [EqOn, ofPred_forall]
  exact MeasurableSet.biInter hQc fun q hq => measurableSet_eq_fun (hvm q (hQD hq)) (hRm q (hQD hq))

/-- Internal (#98; L6745–6749). Scaling by the cap gives the unit-slab path. -/
private theorem modified_physicalScale {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (f : Slab(E)) (s : ℝ) :
    Physical T f ((T : ℝ) * s) = Physical OneTime f s := by
  funext x
  simp only [deterministicPairPhysicalPath_internal, modifiedUnitTime, div_one,
    mul_div_cancel_left₀ _ T.2.1.ne']

/-- Internal (#98; L6745–6749). Dividing by the cap recovers physical time. -/
private theorem modified_physicalUnscale {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (f : Slab(E)) (s : ℝ) :
    Physical OneTime f (s / (T : ℝ)) = Physical T f s := by
  rw [← modified_physicalScale T f, ← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne']

/-- Internal (#98; L6745–6749). Time scaling transfers the equation and the strong right trace. -/
private theorem modified_large_normalized_iff (S : YMHSetting n 𝔤 V) (r : ℝ) (T : UnitTimes)
    (b c : Slab(Conn)) (g : C(Torus2, V)) (u : Slab(V)) :
    IsLargeHiggs S r T (Physical T b) (Physical T c) g (Physical T u) ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => Physical OneTime u z.1 (torusProj z.2))
        (UnitTimes ×ˢ univ) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun t => Physical OneTime u t x)
        ((T : ℝ) • (deterministicHiggsOperator S (Physical OneTime b s) (Physical OneTime c s)
          (Physical OneTime u s) x - higgsCube (Physical OneTime u s x))) s) ∧
      HasLpInitialTrace r 1 (Physical OneTime u) g := by
  have hmul {a : ℝ} (ha : 0 < a) :
      Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => mul_pos ha ht⟩
    have h : Continuous (fun t : ℝ => a * t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using
      (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  unfold IsLargeHiggs IsClassicalSolOn
  rw [interior_Ioc, deterministicPairSmooth_iff_internal]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h s hs x
      have hm : (T : ℝ) * s ∈ Ioo 0 (T : ℝ) :=
        ⟨mul_pos T.2.1 hs.1, mul_lt_of_lt_one_right T.2.1 hs.2⟩
      simpa only [Function.comp_def, modified_physicalScale] using
        (h _ hm x).scomp s (hasDerivAt_const_mul (x := s) (T : ℝ))
    · intro h t ht x
      have hm : t / (T : ℝ) ∈ Ioo 0 1 :=
        ⟨div_pos ht.1 T.2.1, (div_lt_one T.2.1).mpr ht.2⟩
      have hf : HasDerivAt (fun t : ℝ => t / (T : ℝ)) (T : ℝ)⁻¹ t := by
        simpa only [div_eq_mul_inv] using hasDerivAt_mul_const (x := t) (T : ℝ)⁻¹
      simpa only [Function.comp_def, modified_physicalUnscale T, smul_smul,
        inv_mul_cancel₀ T.2.1.ne', one_smul]
        using (h _ hm x).scomp t hf
  · unfold HasLpInitialTrace
    rw [nhdsWithin_Ioc_eq_nhdsGT T.2.1, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [Function.comp_def, modified_physicalScale] using h.comp (hmul T.2.1)
    · simpa only [Function.comp_def, ← div_eq_inv_mul, modified_physicalUnscale T]
        using h.comp (hmul (inv_pos.mpr T.2.1))

/-- Internal (#98; L6745–6749). The normalized large-Higgs solution graph is Borel over
the deterministic pair graph. -/
private theorem modified_largeGraph_measurable (S : YMHSetting n 𝔤 V) {κ r : ℝ} (hr : 1 ≤ r)
    (hGraph : MeasurableSet[borel PairGraph] (deterministicPairGraph_internal S κ)) :
    MeasurableSet[borel ((PairGraph × C(Torus2, V)) × Slab(V))] {p |
      p.1.1 ∈ deterministicPairGraph_internal S κ ∧
      IsLargeHiggs S r p.1.1.1.1 (Physical p.1.1.1.1 p.1.1.1.2.1)
        (Physical p.1.1.1.1 p.1.1.2.1) p.1.2 (Physical p.1.1.1.1 p.2)} := by
  classical
  let P := (PairGraph × C(Torus2, V)) × Slab(V)
  borelize Conn V Slab(Conn) Slab(V) C(Torus2, V)
  let : MeasurableSpace P := borel P
  let time (p : P) := p.1.1.1.1
  let bg (p : P) := p.1.1.1.2.1
  let c (p : P) := p.1.1.2.1
  let h (p : P) := p.2
  let G : Set P := {p | p.1.1 ∈ deterministicPairGraph_internal S κ ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => Physical OneTime (h p) z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)}
  have hG : MeasurableSet G := (continuous_fst.fst.borel_measurable hGraph).inter
    (continuous_snd.borel_measurable measurableSet_deterministicPairSmooth_internal)
  let e : G → P := Subtype.val
  have he : Measurable e := measurable_subtype_coe
  have hTm : Measurable (time ∘ e) :=
    ((continuous_subtype_val.comp continuous_fst.fst.fst.fst).borel_measurable.comp he).subtype_mk
  have hBm : Measurable (bg ∘ e) := continuous_fst.fst.fst.snd.fst.borel_measurable.comp he
  have hCm : Measurable (c ∘ e) := continuous_fst.fst.snd.fst.borel_measurable.comp he
  have hHm : Measurable (h ∘ e) := continuous_snd.borel_measurable.comp he
  have hgm : Measurable (fun p : G => p.val.1.2) := continuous_fst.snd.borel_measurable.comp he
  have hBs (p : G) := (deterministicPairSmooth_iff_internal (time p.val) (bg p.val)).mp
    p.property.1.1.choose_spec.1.2.1.1
  have hCs (p : G) := (deterministicPairSmooth_iff_internal (time p.val) (c p.val)).mp
    p.property.1.2.choose_spec.2.1.2.1.1
  have hEq := modified_higgsEquation_measurableSet S (time ∘ e) hTm
      (fun p : G => Physical OneTime (bg p.val)) (fun p : G => Physical OneTime (c p.val))
      (fun p : G => Physical OneTime (h p.val))
      (modified_physicalSlab_measurable (fun _ => OneTime) measurable_const _ hBm)
      (modified_physicalSlab_measurable (fun _ => OneTime) measurable_const _ hCm)
      (modified_physicalSlab_measurable (fun _ => OneTime) measurable_const _ hHm)
      hBs hCs (fun p => p.property.2)
  have hTrace := modified_LpTrace_measurableSet r hr (h ∘ e) (fun p : G => p.val.1.2) hHm hgm
  let A : Set P := {p | p.1.1 ∈ deterministicPairGraph_internal S κ ∧
      IsLargeHiggs S r (time p) (Physical (time p) (bg p))
        (Physical (time p) (c p)) p.1.2 (Physical (time p) (h p))}
  have hPre : MeasurableSet (e ⁻¹' A) := by
    convert hEq.inter hTrace using 1
    ext p
    simp only [mem_preimage, A, mem_ofPred_eq, mem_inter_iff, e,
      modified_large_normalized_iff, p.property.1, p.property.2, true_and, Function.comp_apply]
  have hImage : e '' (e ⁻¹' A) = A := by
    ext p
    refine ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hp => ?_⟩
    exact ⟨⟨p, hp.1, (modified_large_normalized_iff S r _ _ _ _ _).mp hp.2 |>.1⟩, hp, rfl⟩
  change MeasurableSet A
  rw [← hImage]
  exact (MeasurableEmbedding.subtype_coe hG).measurableSet_image.2 hPre

/-- Internal (#98; L6745–6749). The prepared initial-class bounds give the §5 background. -/
private theorem modified_deterministicBackground (S : YMHSetting n 𝔤 V) {κ T : ℝ}
    {A₀ : TestDual Conn} {B : ℝ → Torus2 → Conn} (hB : IsInitialClassFlow S κ T A₀ B) :
    IsDeterministicBackground S κ T A₀ B := by
  obtain ⟨hFlow, ⟨M, hM⟩, N, hN⟩ := hB
  refine ⟨hFlow, ?_, ?_⟩
  · refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [twoFormNorm_curvature_eq_norm] using hM t ht x
  · apply ENNReal.sum_lt_top.mpr
    intro i _
    refine (iSup₂_le fun t ht => iSup_le fun x => ?_).trans_lt (ENNReal.ofReal_lt_top (r := N))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show 1 + κ / 2 = (2 + κ) / 2 by ring]
    apply ENNReal.ofReal_le_ofReal
    have h := hN t ht x
    rw [Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01] at h
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le
      (covariantGradient S.bracket (B t) (fun y => curvature S (B t) y 0 1) x) i)
      (Real.rpow_nonneg ht.1.le _)).trans h

/-- Internal (#98; L6745–6749). Carry the prepared solution and its strong trace into the
normalized deterministic pair graph. -/
private theorem modified_pairGraph_mem (S : YMHSetting n 𝔤 V) {κ : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (T : UnitTimes) (d : Prepared S)
    (hI : IsInitialClassFlow S κ T d.A₀ d.B) (hH₀ : d.H₀ ∈ negHolderSpace (-κ))
    (hSol : IsDeterministicSystemSol S T d.B d.C d.H d.H₀)
    (hC : deterministicContinuityNorm (oneFormAct S.bracket) d.B T 0 d.C < ⊤)
    (hH : deterministicContinuityNorm (higgsAct S) d.B T κ d.H < ⊤)
    (b c : Slab(Conn)) (h : Slab(V))
    (hb : EqOn (Physical T b) d.B (Ioc 0 (T : ℝ)))
    (hc : EqOn (Physical T c) d.C (Ioc 0 (T : ℝ)))
    (hh : EqOn (Physical T h) d.H (Ioc 0 (T : ℝ))) :
    ((T, b, (fun k => d.H₀ (trigCos k)), (fun k => d.H₀ (trigSin k))), (c, h)) ∈
      deterministicPairGraph_internal S κ := by
  have hbg := modified_deterministicBackground S hI
  obtain ⟨W, hW, hW₀, hWrep⟩ := hI.1.2.2
  obtain ⟨L, hL⟩ := (existsUnique_isCovHeatPropagation S hκ hκ' T.2.1 hI.1.2.1
    ⟨W, hW, hWrep⟩ hI.2.1 hI.2.2 hH₀).1
  have hz := Proofs.isCovHeatPropagation_zero (higgsAct S) (T := (T : ℝ)) hκ d.B
  have hRem := Proofs.deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S hκ hκ'
    T.2.1 T.2.2 hbg hSol hL (by simpa only [sub_self] using hz) hC hH
  have hRep : IsRepresentedBy (0 : TestDual V) (0 : HField) := by intro φ; simp
  have hSplit : IsHiggsDataSplit 2 d.H₀ (0 : HField) d.H₀ := ⟨by simp,
    by simpa only [sub_self] using hRep, hH₀.1⟩
  obtain ⟨Q, hQ, hQ₀, hQrep⟩ := Proofs.exists_deterministicHiggs_contNegHolderOn_of_linearTraces S
    hκ hSol hSplit hRep hL hz hRem
  refine ⟨⟨d.A₀, ?_⟩, d.H₀, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, Q, hQ, hQ₀, ?_⟩
  · refine ⟨⟨T.2.1, ⟨hI.1.2.1.1.congr (fun p hp => congrFun (hb hp.1) _), ?_⟩,
      W, hW, hW₀, fun t ht => by rw [hb ht]; exact hWrep t ht⟩, ?_, ?_⟩
    · intro t ht x
      dsimp only
      rw [hb (interior_subset ht)]
      exact (hI.1.2.1.2 t ht x).congr_of_eventuallyEq
        (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun s hs => congrFun (hb hs) x)
    · convert hbg.2.1 using 1
      exact iSup_congr fun t => iSup_congr fun ht => by rw [hb ht]
    · convert hbg.2.2 using 1
      exact Finset.sum_congr rfl fun i _ => iSup_congr fun t => iSup_congr fun ht => by rw [hb ht]
  · refine ⟨T.2.1, ⟨hSol.2.1.1.congr (fun p hp => congrFun (hc hp.1) _), ?_⟩,
      ⟨hSol.2.2.1.1.congr (fun p hp => congrFun (hh hp.1) _), ?_⟩, ?_, ?_⟩
    · intro t ht x
      simp only [hb (interior_subset ht), hc (interior_subset ht), hh (interior_subset ht)]
      exact (hSol.2.1.2 t ht x).congr_of_eventuallyEq
        (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun s hs => congrFun (hc hs) x)
    · intro t ht x
      simp only [hb (interior_subset ht), hc (interior_subset ht), hh (interior_subset ht)]
      exact (hSol.2.2.1.2 t ht x).congr_of_eventuallyEq
        (Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun s hs => congrFun (hh hs) x)
    · exact hSol.2.2.2.1.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => by dsimp; rw [hc ht])
    · intro φ
      exact (hSol.2.2.2.2 φ).congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht => by dsimp; rw [hh ht])
  · convert hC using 1
    unfold deterministicContinuityNorm weightedDerivativeMixedNorm weightedWordMixedNorm
    refine iSup_congr fun j => congrArg List.sum (List.map_congr_left fun w _ => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hb hs, hc hs]
  · convert hH using 1
    unfold deterministicContinuityNorm weightedDerivativeMixedNorm weightedWordMixedNorm
    refine iSup_congr fun j => congrArg List.sum (List.map_congr_left fun w _ => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hb hs, hh hs]
  · intro t ht
    rw [hh ht]
    exact hQrep t ht

/-- Internal (#98; L14134–14145). Select the large-Higgs solution on the given ordinary slab. -/
theorem modifiedLargeHiggsFrom_internal_thm (S : YMHSetting n 𝔤 V) :
    ModifiedLargeHiggsFrom S := by
  classical
  filter_upwards [] with C₀
  filter_upwards [] with γ₀
  filter_upwards [] with a
  filter_upwards [Proofs.exists_largeHiggs_internal S, largeHiggs_eqOn S,
    eventually_measurableSet_deterministicPairGraph_internal S,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hExists hUnique hGraph hϰ
  have hεMax : (0 : ℝ) < 10 ^ (-10 : ℤ) := by positivity
  refine ⟨10 ^ (-10 : ℤ), ⟨hεMax, le_rfl⟩, ?_⟩
  intro ε hε δ hδ base hd _ hData
  let State := RestartState S ϰ a ε δ γ₀
  let cap := stateCap S ϰ a ε δ γ₀
  let d := base.plan
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  have hr : 1 ≤ rOf ϰ := by
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change 1 ≤ (ϰ ^ (128 : ℕ))⁻¹
    exact (one_le_inv₀ (pow_pos hϰ.1 _)).mpr (pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num)))
  have hp (b : State) : IsPrepared S ϰ (cap b) b.val.1 (d b) := (hData b).1.1
  have hCap := ordinaryRestart_measurableCap_internal hd hp
  have hI (b : State) : IsInitialClassFlow S (kappaOf ϰ) (cap b) (d b).A₀ (d b).B := by
    obtain ⟨_, _, _, _, _, _, _, _, hi, _⟩ := hp b
    exact hi
  have hSol (b : State) : IsDeterministicSystemSol S (cap b) (d b).B (d b).C (d b).H (d b).H₀ ∧
      deterministicContinuityNorm (oneFormAct S.bracket) (d b).B (cap b) 0 (d b).C < ⊤ ∧
      deterministicContinuityNorm (higgsAct S) (d b).B (cap b) (kappaOf ϰ) (d b).H < ⊤ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs, hC, hH, _⟩ := hp b
    exact ⟨hs, hC, hH⟩
  let T (b : State) : UnitTimes := ⟨cap b, ordinaryRestart_preparedCap_range_internal
    ⟨hε.1, hε.2.trans (by norm_num)⟩ b (hp b)⟩
  have hT : Measurable T := (measurable_coe_nnreal_real.comp hCap).subtype_mk
  obtain ⟨B, hB, hBe⟩ := modified_normalizeSlab T hT (fun b => (d b).B)
    (hd.2.1 _ (Or.inr (Or.inl rfl))) (fun b => (hI b).1.2.1.1.continuousOn)
  obtain ⟨C, hC, hCe⟩ := modified_normalizeSlab T hT (fun b => (d b).C)
    (hd.2.1 _ (Or.inr (Or.inr rfl))) (fun b => (hSol b).1.2.1.1.continuousOn)
  obtain ⟨H, hH, hHe⟩ := modified_normalizeSlab T hT (fun b => (d b).H)
    hd.2.2.1 (fun b => (hSol b).1.2.2.1.1.continuousOn)
  let init (b : State) (y : Torus2) := S.ρ ((d b).g 0 y) (b.val.1.Hplus y)
  borelize Conn V Slab(Conn) Slab(V) C(Torus2, V)
  let : MeasurableSpace S.G := borel S.G
  let : BorelSpace S.G := ⟨rfl⟩
  have hInit (b : State) : Continuous (init b) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hg, _⟩ := hp b
    have hg₀ := hg 0 (show (0 : ℝ) ∈ Icc 0 (cap b : ℝ) from ⟨le_rfl, (cap b).coe_nonneg⟩)
    obtain ⟨M, hM⟩ := S.exists_holderWith_representationOperator hg₀
    exact (hM.continuous (Real.toNNReal_pos.mpr (by linarith [hg₀.1]))).clm_apply
      (continuous_of_continuous_comp_torusProj b.property.2.2.1.continuous)
  let initC (b : State) : C(Torus2, V) := ⟨init b, hInit b⟩
  have hIC : Measurable initC := by
    apply ContinuousMap.measurable_iff_eval.2
    intro y
    have hG : Measurable[_, borel S.G] (fun b : State => (d b).g 0 y) := by
      rw [S.isInducing_matrixOf.eq_induced, borel_comap, measurable_comap_iff]
      exact hd.2.2.2.2.1.comp (measurable_id.prodMk (measurable_const (a := ((0 : ℝ), y))))
    exact ((S.continuous_ρ.comp continuous_fst).clm_apply continuous_snd).measurable.comp
      (hG.prodMk ((modifiedState_observations State id measurable_id).2.1 y))
  have hEx (b : State) : ∃ u : Slab(V), IsLargeHiggs S (rOf ϰ) (T b)
      (Physical (T b) (B b)) (Physical (T b) (C b)) (initC b) (Physical (T b) u) := by
    obtain ⟨u, hu, _⟩ := hExists (T b).2.1 (T b).2.2 (modified_deterministicBackground S (hI b))
      (hSol b).1 (hData b).2.2.2.1
    let U : Slab(V) := by
      let sc (s : UnitTimes) : Ioc 0 (T b : ℝ) := ⟨(T b : ℝ) * (s : ℝ),
        mul_pos (T b).2.1 s.2.1, mul_le_of_le_one_right (T b).2.1.le s.2.2⟩
      have hm : Continuous sc := (continuous_const.mul continuous_subtype_val).subtype_mk _
      exact ⟨fun p => u ((T b : ℝ) * p.1) p.2,
        (continuous_torusLift_slab hu.1.1.continuousOn).comp (hm.prodMap continuous_id)⟩
    refine ⟨U, modified_large_congr S (hBe b) (hCe b) ?_ hu⟩
    intro t ht
    have hs : t / (T b : ℝ) ∈ UnitTimes :=
      ⟨div_pos ht.1 (T b).2.1, (div_le_one (T b).2.1).2 ht.2⟩
    funext y
    simp only [deterministicPairPhysicalPath_internal, dite_eq_left hs]
    change u ((T b : ℝ) * (t / (T b : ℝ))) y = u t y
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (T b).2.1.ne']
  choose U hU using hEx
  let pair (b : State) : PairGraph := ((T b, B b, (fun k => (d b).H₀ (trigCos k)),
    (fun k => (d b).H₀ (trigSin k))), (C b, H b))
  have hPair (b : State) : pair b ∈ deterministicPairGraph_internal S (kappaOf ϰ) :=
    modified_pairGraph_mem S hκ hκ' (T b) (d b) (hI b) (hData b).2.1.2.1
      (hSol b).1 (hSol b).2.1 (hSol b).2.2 (B b) (C b) (H b) (hBe b) (hCe b) (hHe b)
  have : PolishSpace UnitTimes :=
    (isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ : IsGδ UnitTimes).polishSpace
  have : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : PolishSpace Slab(Conn) := inferInstance
  have : PolishSpace Slab(V) := inferInstance
  have : PolishSpace C(Torus2, V) := inferInstance
  have : SecondCountableTopology (Modes → V) := inferInstance
  have : BorelSpace (Modes → V) := @Pi.borelSpace Modes (fun _ => V) _ _ _ _ _
  have : PolishSpace (Modes → V) := inferInstance
  have : PolishSpace PairDatum := inferInstance
  have : PolishSpace PairFields := inferInstance
  have : BorelSpace PairDatum := inferInstance
  have : BorelSpace PairFields := inferInstance
  have : BorelSpace PairGraph := inferInstance
  have : BorelSpace (PairGraph × C(Torus2, V)) := inferInstance
  have : BorelSpace ((PairGraph × C(Torus2, V)) × Slab(V)) := inferInstance
  have : SecondCountableTopology PairDatum := PolishSpace.toSecondCountableTopology
  have : SecondCountableTopology PairFields := PolishSpace.toSecondCountableTopology
  have : SecondCountableTopology C(Torus2, V) := PolishSpace.toSecondCountableTopology
  have : SecondCountableTopology PairGraph := inferInstance
  have : SecondCountableTopology (PairGraph × C(Torus2, V)) := inferInstance
  have : MeasurableSpace.CountablySeparated (PairGraph × C(Torus2, V)) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have : StandardBorelSpace ((PairGraph × C(Torus2, V)) × Slab(V)) := inferInstance
  let datum (b : State) := (pair b, initC b)
  have hDatum : Measurable datum := ((hT.prodMk (hB.prodMk
    ((measurable_pi_iff.2 fun k => (hd.1 (trigCos k)).2).prodMk
      (measurable_pi_iff.2 fun k => (hd.1 (trigSin k)).2)))).prodMk (hC.prodMk hH)).prodMk hIC
  let G : Set ((PairGraph × C(Torus2, V)) × Slab(V)) := {p |
    p.1.1 ∈ deterministicPairGraph_internal S (kappaOf ϰ) ∧
    IsLargeHiggs S (rOf ϰ) p.1.1.1.1 (Physical p.1.1.1.1 p.1.1.1.2.1)
      (Physical p.1.1.1.1 p.1.1.2.1) p.1.2 (Physical p.1.1.1.1 p.2)}
  have hG : MeasurableSet G :=
    (BorelSpace.measurable_eq (α := (PairGraph × C(Torus2, V)) × Slab(V))) ▸
      modified_largeGraph_measurable S hr hGraph
  have hInj : InjOn Prod.fst G := by
    rintro ⟨x, u⟩ hx ⟨_, v⟩ hy (rfl : x = _)
    obtain ⟨⟨A₀, hBg⟩, H₀, _, hSys, _⟩ := hx.1
    have he := hUnique x.1.1.1.2.1 x.1.1.1.2.2 hBg hSys hx.2 hy.2
    apply Prod.ext (by rfl)
    apply ContinuousMap.ext
    intro p
    let t := (x.1.1.1 : ℝ) * (p.1 : ℝ)
    have ht : t ∈ Ioc 0 (x.1.1.1 : ℝ) := ⟨mul_pos x.1.1.1.2.1 p.1.2.1,
      mul_le_of_le_one_right x.1.1.1.2.1.le p.1.2.2⟩
    have hts : t / (x.1.1.1 : ℝ) = (p.1 : ℝ) := mul_div_cancel_left₀ _ x.1.1.1.2.1.ne'
    have heq := congrFun (he t ht) p.2
    change Physical x.1.1.1 u t p.2 = Physical x.1.1.1 v t p.2 at heq
    simpa only [deterministicPairPhysicalPath_internal, hts, dite_eq_left p.1.2, Subtype.eta]
      using heq
  have hGraphMem (b : State) : (datum b, U b) ∈ G := ⟨hPair b, hU b⟩
  have hUM : Measurable U := by
    intro A hA
    let Q := G ∩ Prod.snd ⁻¹' A
    have hm := (hG.inter (measurable_snd hA)).image_of_measurable_injOn measurable_fst
      (hInj.mono inter_subset_left)
    have hEq : U ⁻¹' A = datum ⁻¹' (Prod.fst '' Q) := by
      ext b
      constructor
      · intro h
        exact ⟨(datum b, U b), ⟨hGraphMem b, h⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hA⟩, he⟩
        rw [hInj hp (hGraphMem b) he] at hA
        exact hA
    rw [hEq]
    exact hDatum hm
  exact ⟨fun b => Physical (T b) (U b), modified_physicalSlab_measurable T hT U hUM,
    fun b => modified_large_congr S (hBe b).symm (hCe b).symm (fun _ _ => rfl) (hU b)⟩

end LargeHiggs

section Construct

/-- Internal (#98; L14209–14218). Two uniform negative Hölder limits of the same tests agree. -/
private theorem modified_pointLimit_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {κ : ℝ} (hκ : 0 < κ) {u v : TestDual E} {A : ℕ → TestDual E}
    (hu : IsDistribution u) (hv : IsDistribution v) (hA : ∀ j, IsDistribution (A j))
    (hU : Tendsto (fun j => negHolderNorm (-κ) (A j - u)) atTop (𝓝 0))
    (hV : Tendsto (fun j => negHolderNorm (-κ) (A j - v)) atTop (𝓝 0)) : u = v := by
  have h : Tendsto (fun _ : ℕ => negHolderNorm (-κ) (u - v)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hU.add hV) (fun _ => zero_le)
    intro j
    have hj := negHolderNorm_sub_triangle (neg_lt_zero.mpr hκ) hu hv (hA j)
    rwa [← neg_sub (A j) u, negHolderNorm_neg] at hj
  exact sub_eq_zero.mp ((negHolderNorm_eq_zero_iff (neg_lt_zero.mpr hκ)).mp
    (tendsto_nhds_unique tendsto_const_nhds h))

/-- Internal (#98; L14209–14218). The whole-window and ordinary linear limits agree through the
ordinary closed lifetime. -/
private theorem modifiedLinearLimit_agrees {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ)
    {χ ρ : ℝ → ℝ} {q : ℝ → Torus2 → ℝ → Torus2 → Conn →L[ℝ] Conn}
    {p : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V} {w : ℝ → TestDual Noise}
    {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ q p w U Z) (h' : IsLinearLimit ϰ T χ ρ q p w U' Z') :
    EqOn U U' (Icc 0 T) ∧ EqOn Z Z' (Icc 0 T) := by
  let : CompleteSpace Conn := FiniteDimensional.complete ℝ Conn
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hu, hu₀, hz, hz₀, A, H, hRep, hAl, hHl⟩ := h
  obtain ⟨hu', hu'₀, hz', hz'₀, A', H', hRep', hAl', hHl'⟩ := h'
  have heA (j : ℕ) : EqOn (A' j) (A j) (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · rw [← he, (hRep j).1, (hRep' j).1]
    · exact ((hRep' j).2.2.2.2 t ⟨he, ht.2⟩).1.testDual_eq ((hRep j).2.2.2.2 t ⟨he, ht.2⟩).1
  have heH (j : ℕ) : EqOn (H' j) (H j) (Icc 0 T) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · rw [← he, (hRep j).2.1, (hRep' j).2.1]
    · exact ((hRep' j).2.2.2.2 t ⟨he, ht.2⟩).2.testDual_eq ((hRep j).2.2.2.2 t ⟨he, ht.2⟩).2
  have ha := CertificateSize.ordinaryUniformNegHolder_limit_congr_internal heA hAl'
  have hh := CertificateSize.ordinaryUniformNegHolder_limit_congr_internal heH hHl'
  constructor
  · intro t ht
    exact modified_pointLimit_unique hκ ((hu.1 t ht).1) ((hu'.1 t ht).1)
      (fun j => ((hRep j).2.2.1.1 t ht).1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAl
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))
  · intro t ht
    exact modified_pointLimit_unique hκ ((hz.1 t ht).1) ((hz'.1 t ht).1)
      (fun j => ((hRep j).2.2.2.1.1 t ht).1)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHl
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun _ => zero_le) (fun _ => le_iSup₂_of_le t ht le_rfl))

/-- Internal (#98; L14134–14255). The modified maps preserve the ordinary preparation, lifetime,
and closed path for every allowed trigger coefficient. -/
theorem modifiedMapsFrom_internal_thm (S : YMHSetting n 𝔤 V) :
    ModifiedMapsFrom.{uLaw, _, _} S := by
  classical
  intro χ hχ
  filter_upwards [] with C₀
  filter_upwards [] with γ₀
  filter_upwards [Ioo_mem_nhdsGT (show (4 : ℝ) < 5 by norm_num)] with γ₁ hγ₁
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
  filter_upwards [exists_modifiedWindowMaps_internal.{uLaw} S χ hχ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ϰ hObs hϰ
  intro Krough _
  obtain ⟨T₀, hT₀, hObs⟩ := hObs
  have hεMax : (0 : ℝ) < 10 ^ (-10 : ℤ) := by positivity
  refine ⟨min T₀ (10 ^ (-10 : ℤ)), ⟨lt_min hT₀.1 hεMax, min_le_right _ _⟩, ?_⟩
  intro ε hε δ hδ ρ hρ base large E hBase k hk _
  let State := RestartState S ϰ a ε δ γ₀
  let cap := stateCap S ϰ a ε δ γ₀
  let D₀ : ModifiedData S ϰ a ε δ γ₀ := ⟨base, large, fun _ _ => 0, fun _ _ => 0,
    fun _ _ => 0, fun _ => 0, base.next⟩
  let mid := plannedHalf D₀ k
  have hκ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ' : kappaOf ϰ < 1 / 2 := (pow_le_of_le_one hϰ.1.le
    (hϰ.2.le.trans (by norm_num)) (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2
  obtain ⟨hd, _, hLm, hData, hCausal, _, hE, hEF, hPath⟩ := hBase
  have hp (b : State) : IsPrepared S ϰ (cap b) b.val.1 (base.plan b) := (hData b).1.1
  have hCap := ordinaryRestart_measurableCap_internal hd hp
  have hCapPos (b : State) : (cap b : ℝ) ∈ Ioc 0 T₀ :=
    ordinaryRestart_preparedCap_range_internal ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ b (hp b)
  have hε₁ : ε ≤ 1 := (hε.2.trans (min_le_left _ _)).trans (hT₀.2.trans (by norm_num))
  have hDec := modifiedDecrease_measurable D₀ k hCap hd hLm hp (fun b => (hData b).2.2.2.1)
  have hDecT : Measurable[_, borel ℝ] (fun b : State => decrease D₀ k b (cap b)) := by
    simpa only [Function.comp_def, id_eq, min_self] using hDec.comp (measurable_id.prodMk hCap)
  have hMid : Measurable mid := by
    dsimp only [mid, plannedHalf, halfDelay]
    have hm : Measurable (fun b : State => (cap b : ℝ)) := measurable_coe_nnreal_real.comp hCap
    exact Measurable.ite ((measurableSet_le hDecT (hm.inv.const_mul _)).inter
      (measurableSet_lt hm measurable_const)) (hCap.div_const _) measurable_const
  have hhT (b : State) : mid b < cap b := by
    have hb : 0 < cap b := NNReal.coe_pos.mp (hCapPos b).1
    dsimp only [mid, plannedHalf, halfDelay]
    split_ifs
    · exact half_lt_self hb
    · exact hb
  have hGeometry (b : State) : (cap b : ℝ) ∈ Ioc 0 T₀ ∧ mid b < cap b ∧
      IsInitialClassFlow S (kappaOf ϰ) (cap b) (base.plan b).A₀ (base.plan b).B ∧
      IsCovHeatKernelCurv S S.bracket (cap b) (base.plan b).B (base.plan b).q ∧
      IsCovHeatKernel (higgsAct S) (cap b) (base.plan b).B (base.plan b).p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq, _, hp⟩ := hp b
    exact ⟨hCapPos b, hhT b, (hData b).2.2.2.2, hq, hp⟩
  obtain ⟨A, H, U, v, K, G, hG, hGF, hv, hKm, hClip, hGPath⟩ :=
    hObs ρ hρ cap mid base.plan base.continuation hCap hMid hd hGeometry
  borelize C(Torus2, Conn)
  let clean (f : C(Torus2, Conn)) := if ContDiff ℝ (⊤ : ℕ∞) (⇑f ∘ torusProj) then f else 0
  have hClean : Measurable clean :=
    Measurable.ite modified_smoothField_measurableSet measurable_id measurable_const
  let v' := clean ∘ v
  have hv' (i : Input S ϰ a ε δ γ₀) : ContDiff ℝ (⊤ : ℕ∞) (⇑(v' i) ∘ torusProj) := by
    change ContDiff ℝ (⊤ : ℕ∞) (⇑(clean (v i)) ∘ torusProj)
    unfold clean
    split_ifs with hf
    · exact hf
    · exact contDiff_const
  have hvc b x x' (he : ∀ j : ℝ≥0 × testFunctions × Noise, j.1 ≤ mid b → x j = x' j) :
      v' (b, x) = v' (b, x') := by
    apply congrArg clean
    rw [hClip, hClip]
    refine congrArg K (Prod.ext rfl ?_)
    funext j
    exact he _ (min_le_right _ _)
  obtain ⟨N, hN, hNOff, hNOn⟩ := modified_selectEndpoint (γ₁ := k.γ₁) base hCausal hCap hκ hκ'
    hε.1 hε₁ hδ (hk.symm ▸ hγ₁.1) ha.1 mid hMid hhT v' (hClean.comp hv) hv' hvc
  let D : ModifiedData S ϰ a ε δ γ₀ := ⟨base, large, A, H, U, v', N⟩
  refine ⟨D, E ∩ G, rfl, rfl, ⟨hE.inter hG, ?_, ?_⟩, ⟨hMid, hDec, ?_⟩, hN⟩
  · intro Ω mΩ P hProb 𝓕 W hW b
    exact (hEF P 𝓕 W hW b).and (hGF P 𝓕 W hW b)
  · intro b w hw i τ u hi
    obtain ⟨hτ, hτT, _, _, _, hClosed, hNext, hLeast⟩ := hPath b w hw hi.1
    obtain ⟨hWin, hTransfer⟩ := hGPath b w hw hi.2
    have he : v' i = v i := by
      have hs : ContDiff ℝ (⊤ : ℕ∞) (⇑(v i) ∘ torusProj) := by
        by_cases hh : mid b = 0
        · have hv0 := hWin.2.1 (NNReal.coe_eq_zero.mpr hh)
          rw [hv0]
          exact contDiff_const
        · have hh₀ : 0 < (mid b : ℝ) := NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr hh)
          obtain ⟨f, hf, hfEq⟩ := (hWin.2.2 hh₀).2
          rw [← hfEq]
          exact contDiff_torusLift_slice hf.1.1
            ⟨sub_pos.mpr (NNReal.coe_lt_coe.mpr (hhT b)), le_rfl⟩
      unfold v' clean
      exact ite_eq_left hs
    have hShort := (hCapPos b).2.trans hT₀.2
    have hLin := isLinearLimit_restrict_internal S (NNReal.coe_pos.mpr hτ)
      (NNReal.coe_le_coe.mpr hτT) hShort hχ (base.plan b).q (base.plan b).p hWin.1
    have hAgree := modifiedLinearLimit_agrees hκ hClosed.2.2.2.2.2.2.1 hLin
    have hWinD : WindowData D k χ ρ i w := by
      change ModWindowData S ϰ (cap b) (mid b) χ ρ (base.plan b) w
        (A i) (H i) (if mid b = 0 then A i else U i) (v' i)
      refine ⟨hWin.1, fun hh => he.trans (hWin.2.1 hh), fun hh => ?_⟩
      simpa only [ite_eq_right (NNReal.coe_pos.mp hh).ne', he] using hWin.2.2 hh
    refine ⟨hWinD, hAgree.1, hAgree.2, ?_, ?_, ?_⟩
    · change (N i).val.1 =
        if mid b ≠ 0 ∧ base.duration i = cap b ∧ base.duration i = cap b then
          { (base.path i).state (base.duration i) with
            Aplus := ((base.path i).state (base.duration i)).Aplus + ⇑(v' i)
            Aminus := ((base.path i).state (base.duration i)).Aminus
              - torusContinuousTestDual (v' i) }
        else (base.path i).state (base.duration i)
      rw [← show (base.next i).val.1 = (base.path i).state (base.duration i) from hNext]
      by_cases hActive : mid b ≠ 0 ∧ base.duration i = cap b
      · have h := (hNOn i hActive.1 hActive.2).1
        rw [ite_eq_left ⟨hActive.1, hActive.2, hActive.2⟩]
        exact h
      · have h := congrArg (fun b : State => b.val.1) (hNOff i hActive)
        have hn : ¬ (mid b ≠ 0 ∧ base.duration i = cap b ∧ base.duration i = cap b) :=
          fun hp => hActive ⟨hp.1, hp.2.1⟩
        rwa [ite_eq_right hn]
    · by_cases hActive : mid b ≠ 0 ∧ base.duration i = cap b
      · exact (hNOn i hActive.1 hActive.2).2
      · change IsLeast (endpointIndices S ϰ a ε δ γ₀ k.γ₁ (N i).val.1) (N i).val.2
        rw [hNOff i hActive, hNext, hk]
        exact hLeast
    · intro hh _
      change A i (cap b) = torusContinuousTestDual (v' i) +
        (if mid b = 0 then A i else U i) ((cap b : ℝ) - mid b)
      have hm : mid b ≠ 0 := ne_of_gt hh
      rw [he, ite_eq_right hm]
      exact hTransfer (show 0 < mid b from hh)
  · refine ⟨clean ∘ K, hClean.comp hKm, ?_⟩
    intro i
    exact congrArg clean (hClip i)

end Construct

end YangMillsGlobal.Modified
