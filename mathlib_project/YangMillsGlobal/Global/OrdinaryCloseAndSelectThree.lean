/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Global.OrdinaryCloseAndSelectTwo
import YangMillsGlobal.Global.MeasurableDeterministicPair
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.CurvaturePropagationKernelPairing
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.ScalarClosedSourceKernel
import YangMillsGlobal.Global.MeasurableKernels
import YangMillsGlobal.Global.MeasurableSmoothFlow
import YangMillsGlobal.Global.OrdinaryCertificateMeasurability
import YangMillsGlobal.Global.OrdinaryLifetimeAtTwo
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.OrdinaryRestartMeasurability
import YangMillsGlobal.Frozen.SmoothData.TimeScalePos
import YangMillsGlobal.Gauge.NegHolderCompleteness
import YangMillsGlobal.Stochastic.CylindricalLollipopPairingContinuity
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.GlobalSmooth
import YangMillsGlobal.YMFlow.RoughBackgroundRestartIdentification
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import YangMillsGlobal.InvNorm.GaugeInvNormMeasurability
import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsConn
import YangMillsGlobal.Frozen.SYMHEps.SymhEpsRhsHiggs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.IsLocallyClosed

/-! # Borel equations and bounds for the classical cutoffs -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace YangMillsGlobal

local notation "UnitTimes" => Ioc (0 : ℝ) 1
local notation "Lift" => ℝ × (Fin 2 → ℝ)
local notation "SlabPath(" E ")" => C(UnitTimes × Torus2, E)
local notation "Physical" => deterministicPairPhysicalPath_internal

/-- Internal (#100; C5 interface). The horizon of the normalized slab. -/
private def ordinaryCutoffGraphOneTime : UnitTimes := ⟨1, zero_lt_one, le_rfl⟩

local notation "OneTime" => ordinaryCutoffGraphOneTime

/-- Internal (#100; C5 interface). The fixed positive normalized interval
is locally compact. -/
private local instance ordinaryCutoffGraphUnitTimesLocallyCompact : LocallyCompactSpace UnitTimes :=
  isLocallyClosed_Ioc.locallyCompactSpace

/-- Internal (#100; C5 interface). One-form values over a finite-dimensional
space are finite-dimensional. -/
private local instance ordinaryCutoffGraphFiniteOneForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : FiniteDimensional ℝ (OneFormVal E) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Fin 2 → E)).symm

/-- Internal (#100; C5 interface). An observable has Borel sample
evaluations and is smooth throughout the normalized positive slab. -/
private structure CutoffObservable (P E : Type*) [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  field : P → ℝ → Torus2 → E
  measurableAt : ∀ s ∈ UnitTimes, ∀ x, Measurable[_, borel E] fun p => field p s x
  smooth : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => field p z.1 (torusProj z.2))
    (UnitTimes ×ˢ univ)

namespace CutoffObservable

variable {P E F G : Type*} [mP : MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Internal (#100; C5 interface). Each measurable smooth path gives a
sample observable. -/
private noncomputable def ofPath [SecondCountableTopology E] [mE : MeasurableSpace E]
    [BorelSpace E] (u : P → SlabPath(E)) (hu : Measurable u)
    (hs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Lift => Physical OneTime (u p) z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ)) : CutoffObservable P E where
  field p := Physical OneTime (u p)
  measurableAt s h x := by
    rw [← BorelSpace.measurable_eq (α := E)]
    simpa only [deterministicPairPhysicalPath_internal, ordinaryCutoffGraphOneTime, Subtype.coe_mk,
      div_one, dite_eq_left h, Function.comp_def]
      using (ContinuousMap.measurable_eval (⟨s, h⟩, x)).comp hu
  smooth := hs

/-- Internal (#100; C5 interface). Smooth postcomposition preserves
measurable evaluations and positive-slab regularity. -/
private def map (u : CutoffObservable P E) (f : E → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    CutoffObservable P F where
  field p t x := f (u.field p t x)
  measurableAt t ht x := hf.continuous.borel_measurable.comp (u.measurableAt t ht x)
  smooth p := hf.comp_contDiffOn (u.smooth p)

/-- Internal (#100; C5 interface). A smooth binary operation preserves
the two observable properties. -/
private def map₂ [SecondCountableTopology E] [SecondCountableTopology F]
    (u : CutoffObservable P E) (v : CutoffObservable P F) (f : E → F → G)
    (hf : ContDiff ℝ (⊤ : ℕ∞) fun z : E × F => f z.1 z.2) : CutoffObservable P G where
  field p t x := f (u.field p t x) (v.field p t x)
  measurableAt t ht x := by
    have hB : borel (E × F) = (borel E).prod (borel F) := by
      borelize E F
      exact (BorelSpace.measurable_eq (α := E × F)).symm
    exact (hB ▸ hf.continuous.borel_measurable).comp
      ((u.measurableAt t ht x).prodMk (v.measurableAt t ht x))
  smooth p := hf.comp_contDiffOn ((u.smooth p).prodMk (v.smooth p))

/-- Internal (#100; C5 interface). The finite sum of observables is an
observable. -/
private def sum [SecondCountableTopology E] (u : Fin 2 → CutoffObservable P E) :
    CutoffObservable P E where
  field p t x := ∑ j, (u j).field p t x
  measurableAt t ht x := by
    borelize E
    exact Finset.measurable_sum _ fun j _ => (u j).measurableAt t ht x
  smooth p := ContDiffOn.sum fun j _ => (u j).smooth p

/-- Internal (#100; C5 interface). A pair of scalar components gives a
one-form observable in the prescribed ℓ² norm. -/
private def oneForm [SecondCountableTopology E] (u : Fin 2 → CutoffObservable P E) :
    CutoffObservable P (OneFormVal E) where
  field p t x := WithLp.toLp 2 fun j => (u j).field p t x
  measurableAt t ht x := by
    borelize E (OneFormVal E)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => E)).measurable.comp
      (Measurable.of_eval fun j => (u j).measurableAt t ht x)
  smooth p := contDiffOn_piLp' 2 fun j => (u j).smooth p

/-- Internal (#100; C5 interface). Spatial differentiation preserves
observable properties by within-slab calculus and measurable spatial slopes. -/
private noncomputable def spatialPartial [SecondCountableTopology E]
    (u : CutoffObservable P E) (j : Fin 2) : CutoffObservable P E where
  field p t := torusPartial j (u.field p t)
  measurableAt t ht x := by
    borelize E
    exact measurable_torusPartial (fun y => u.measurableAt t ht y)
      (fun p => (contDiff_torusLift_slice (u.smooth p) ht).differentiable (by simp)) j x
  smooth p := by
    let D := UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ))
    let w : Lift := (0, Pi.single j 1)
    let L (z : Lift) := u.field p z.1 (torusProj z.2)
    have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Ioc 0 1).prod uniqueDiffOn_univ
    have h : ContDiffOn ℝ (⊤ : ℕ∞) L D := u.smooth p
    have hd := h.fderivWithin (m := (⊤ : ℕ∞)) hu (by simp)
    refine ((ContinuousLinearMap.apply ℝ E w).contDiff.comp_contDiffOn hd).congr ?_
    rintro ⟨t, y⟩ hty
    have hs := (contDiff_torusLift_slice (u.smooth p) hty.1).differentiable (by simp) y
    have hv := (h.differentiableOn (by simp) (t, y) hty).hasFDerivWithinAt
    have hsp := hv.comp_hasFDerivAt y (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      (Filter.Eventually.of_forall (fun z => show (t, z) ∈ D from ⟨hty.1, mem_univ z⟩))
    change HasFDerivAt (u.field p t ∘ torusProj) _ y at hsp
    rw [torusPartial_torusProj hs, hsp.fderiv]
    rfl

/-- Internal (#100; C5 interface). Addition of smooth observable fields. -/
private def add [SecondCountableTopology E] (u v : CutoffObservable P E) : CutoffObservable P E :=
  u.map₂ v (· + ·) (contDiff_fst.add contDiff_snd)

/-- Internal (#100; C5 interface). Subtraction of smooth observable fields. -/
private def sub [SecondCountableTopology E] (u v : CutoffObservable P E) : CutoffObservable P E :=
  u.map₂ v (· - ·) (contDiff_fst.sub contDiff_snd)

/-- Internal (#100; C5 interface). One component of a one-form observable. -/
private noncomputable def component (u : CutoffObservable P (OneFormVal E)) (j : Fin 2) :
    CutoffObservable P E :=
  u.map (· j) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => E) j).contDiff

/-- Internal (#100; C5 interface). A bilinear map applied to two finite-dimensional
observable fields gives another observable. -/
private noncomputable def bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : CutoffObservable P E) (v : CutoffObservable P F) (a : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    CutoffObservable P G := by
  have : SecondCountableTopology E := inferInstance
  have : SecondCountableTopology F := inferInstance
  exact u.map₂ v (fun e f => a e f)
    ((a.toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd)

/-- Internal (#100; C5 interface). Covariant differentiation on observables
uses the actual connection and action. -/
private noncomputable def covariant {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ E] (a : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : CutoffObservable P (OneFormVal 𝔤)) (j : Fin 2) (u : CutoffObservable P E) :
    CutoffObservable P E := by
  have : SecondCountableTopology E := inferInstance
  exact (u.spatialPartial j).add ((B.component j).bilinear u a)

end CutoffObservable

section Equations

variable {P : Type*} [MeasurableSpace P] {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; C5 interface). Observable for the component of background
curvature in two chosen directions. -/
private noncomputable def ordinaryCutoffGraphCurvature (S : YMHSetting n 𝔤 V)
    (B : CutoffObservable P Conn) (i j : Fin 2) : CutoffObservable P 𝔤 := by
  have : SecondCountableTopology 𝔤 := inferInstance
  exact (((B.component j).spatialPartial i).sub ((B.component i).spatialPartial j)).add
    ((B.component i).bilinear (B.component j) S.bracket)

/-- Internal (#100; C5 interface). Observable for the negative curvature
divergence in the Yang–Mills equation. -/
private noncomputable def ordinaryCutoffGraphYMRhs (S : YMHSetting n 𝔤 V)
    (B : CutoffObservable P Conn) : CutoffObservable P Conn := by
  have : SecondCountableTopology 𝔤 := inferInstance
  exact (CutoffObservable.oneForm fun i => (CutoffObservable.sum fun j =>
    CutoffObservable.covariant S.bracket B j (ordinaryCutoffGraphCurvature S B j i)).map Neg.neg
      contDiff_neg).map Neg.neg contDiff_neg

/-- Internal (#100; C5 interface). The codifferential of the difference field. -/
private noncomputable def ordinaryCutoffGraphCodiff_internal (S : YMHSetting n 𝔤 V)
    (A B : CutoffObservable P Conn) : CutoffObservable P 𝔤 := by
  have : SecondCountableTopology 𝔤 := inferInstance
  have : SecondCountableTopology Conn := inferInstance
  exact (CutoffObservable.sum fun j =>
    CutoffObservable.covariant S.bracket A j ((A.sub B).component j)).map Neg.neg contDiff_neg

/-- Internal (#100; C5 interface). The connection velocity before adding the cutoff forcing. -/
private noncomputable def ordinaryCutoffGraphConnDrift_internal (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (A B : CutoffObservable P Conn) (H : CutoffObservable P V) :
    CutoffObservable P Conn := by
  have : SecondCountableTopology 𝔤 := inferInstance
  have : SecondCountableTopology Conn := inferInstance
  let D := CutoffObservable.oneForm fun k =>
    CutoffObservable.covariant S.bracket A k (ordinaryCutoffGraphCodiff_internal S A B)
  let J := CutoffObservable.oneForm fun k => H.bilinear
    (CutoffObservable.covariant (higgsAct S) A k H) ((TensorProduct.mk ℝ V V).compr₂ (bil S))
  let C := CutoffObservable.oneForm fun k => ((A.sub B).component k).map CA
    CA.toContinuousLinearMap.contDiff
  exact (((ordinaryCutoffGraphYMRhs S A).sub D).add J).add C

/-- Internal (#100; C5 interface). The Higgs velocity before adding the cutoff forcing. -/
private noncomputable def ordinaryCutoffGraphHiggsDrift_internal (S : YMHSetting n 𝔤 V)
    (CH : V →ₗ[ℝ] V) (A B : CutoffObservable P Conn) (H : CutoffObservable P V) :
    CutoffObservable P V := by
  have : SecondCountableTopology V := inferInstance
  let D := CutoffObservable.covariant (higgsAct S) A
  let L := CutoffObservable.sum fun j => D j (D j H)
  let C := (ordinaryCutoffGraphCodiff_internal S A B).bilinear H (higgsAct S)
  let Q := H.map (fun u => ‖u‖ ^ 2 • u) ((contDiff_norm_sq ℝ).smul contDiff_id)
  exact ((L.add C).sub Q).add (H.map CH CH.toContinuousLinearMap.contDiff)

end Equations

/-- Internal (#100; C5 interface). Rescaling a reconstructed physical
slice gives the normalized slice, including the zero extension. -/
private theorem ordinaryCutoffGraph_physicalScale {E : Type*} [NormedAddCommGroup E]
    (T : UnitTimes) (u : SlabPath(E)) (s : ℝ) :
    Physical T u ((T : ℝ) * s) = Physical OneTime u s := by
  funext x
  simp only [deterministicPairPhysicalPath_internal, ordinaryCutoffGraphOneTime, div_one,
    mul_div_cancel_left₀ _ T.2.1.ne']

section TimeEquation

variable {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "InteriorTimes" => Ioo (0 : ℝ) 1

/-- Internal (#100; C5 interface). The first lifted derivative in the time
direction agrees with the actual time derivative at interior points. -/
private theorem ordinaryCutoffGraph_hasTimeDeriv (u : CutoffObservable P E) (p : P) (z : Lift)
    (hz : z.1 ∈ InteriorTimes) :
    HasDerivAt (fun s => u.field p s (torusProj z.2))
      (fderivWithin ℝ (fun q : Lift => u.field p q.1 (torusProj q.2)) (UnitTimes ×ˢ univ) z
        (1, 0)) z.1 := by
  have hzD : z ∈ UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ)) := ⟨Ioo_subset_Ioc_self hz, mem_univ _⟩
  have hnear : UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ)) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hd := ((u.smooth p).differentiableOn (by simp) z hzD).hasFDerivWithinAt
  have hl : HasDerivAt (fun s : ℝ => (s, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  exact (hd.hasFDerivAt hnear).comp_hasDerivAt z.1 hl

/-- Internal (#100; C5 interface). The time derivative of an observable
has measurable evaluations at each interior point. -/
private theorem ordinaryCutoffGraph_measurable_timeDeriv [SecondCountableTopology E]
    (u : CutoffObservable P E) (z : Lift) (hz : z.1 ∈ InteriorTimes) :
    Measurable[_, borel E] fun p => deriv (fun s => u.field p s (torusProj z.2)) z.1 := by
  borelize E
  let v (p : P) (r : ℝ) := if z.1 + r ∈ UnitTimes then u.field p (z.1 + r) (torusProj z.2) else 0
  have hvm (r : ℝ) : Measurable fun p => v p r := by
    by_cases hr : z.1 + r ∈ UnitTimes
    · simpa only [v, ite_eq_left hr] using u.measurableAt _ hr _
    · simpa only [v, ite_eq_right hr] using (measurable_const (a := (0 : E)))
  have hvd (p : P) : HasDerivAt (v p) (deriv (fun s => u.field p s (torusProj z.2)) z.1) 0 := by
    have hd := ordinaryCutoffGraph_hasTimeDeriv u p z hz
    rw [← hd.deriv] at hd
    have hi : Continuous (fun r : ℝ => z.1 + r) := continuous_const.add continuous_id
    have hi' : ∀ᶠ r in 𝓝 (0 : ℝ), z.1 + r ∈ InteriorTimes := by
      apply hi.continuousAt.tendsto
      simpa only [add_zero] using isOpen_Ioo.mem_nhds hz
    have hc := (show HasDerivAt (fun s => u.field p s (torusProj z.2)) _ (z.1 + 0) by
      rwa [add_zero]).comp_const_add z.1 0
    exact hc.congr_of_eventuallyEq (hi'.mono fun r hr => ite_eq_left (Ioo_subset_Ioc_self hr))
  have hm := measurable_deriv_zero_of_differentiableAt hvm fun p => (hvd p).differentiableAt
  simpa only [(hvd _).deriv] using hm

/-- Internal (#100; C5 interface). A time equation on the normalized slab
can be checked on a fixed countable dense subset of its lifted interior. -/
private theorem ordinaryCutoffGraph_measurableSetEquation [SecondCountableTopology E]
    (T : P → ℝ) (hT : Measurable T) (u : CutoffObservable P E) (R : P → ℝ → Torus2 → E)
    (hRm : ∀ s ∈ UnitTimes, ∀ x, Measurable[_, borel E] (fun p => R p s x))
    (hRc : ∀ p, ContinuousOn (fun z : Lift => R p z.1 (torusProj z.2)) (UnitTimes ×ˢ univ)) :
    MeasurableSet {p | ∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun r => u.field p r x) (T p • R p s x) s} := by
  borelize E
  let D := InteriorTimes ×ˢ (univ : Set (Fin 2 → ℝ))
  choose Q hQc hQU hQd using TopologicalSpace.exists_countable_dense_subset D
  let A (p : P) (z : Lift) := deriv (fun r => u.field p r (torusProj z.2)) z.1
  let F (p : P) (z : Lift) := T p • R p z.1 (torusProj z.2)
  have hA (p : P) : ContinuousOn (A p) D := by
    have hu : UniqueDiffOn ℝ (UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ))) :=
      (uniqueDiffOn_Ioc 0 1).prod uniqueDiffOn_univ
    have hd := ((u.smooth p).fderivWithin (m := 0) hu (by simp)).continuousOn
    have h := (ContinuousLinearMap.apply ℝ E ((1, 0) : Lift)).continuous.comp_continuousOn hd
    exact (h.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)).congr fun z hz =>
      (ordinaryCutoffGraph_hasTimeDeriv u p z hz.1).deriv
  have hF (p : P) : ContinuousOn (F p) D :=
    (continuousOn_const.smul (hRc p)).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  rw [show {p | ∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun r => u.field p r x) (T p • R p s x) s} =
      {p | EqOn (A p) (F p) Q} from ?_]
  · simp only [EqOn, Set.ofPred_forall]
    exact MeasurableSet.biInter hQc fun z hz => measurableSet_eq_fun
      (ordinaryCutoffGraph_measurable_timeDeriv u z (hQU hz).1)
      (hT.smul (hRm z.1 (Ioo_subset_Ioc_self (hQU hz).1) _))
  · ext p
    constructor
    · intro hp z hz
      exact (hp z.1 (hQU hz).1 (torusProj z.2)).deriv
    · intro hp s hs x
      obtain ⟨y, rfl⟩ := torusProj_surjective x
      have he := hp.of_subset_closure (hA p) (hF p) hQU hQd
        (show (s, y) ∈ D from ⟨hs, mem_univ _⟩)
      change deriv (fun r => u.field p r (torusProj y)) s = T p • R p s (torusProj y) at he
      rw [← he]
      exact (ordinaryCutoffGraph_hasTimeDeriv u p (s, y) hs).differentiableAt.hasDerivAt

/-- Internal (#100; C5 interface). Time rescaling transfers precisely the
interior classical equation with the factor given by the physical cap. -/
private theorem ordinaryCutoffGraph_physicalEquation_iff (T : UnitTimes) (u : SlabPath(E))
    (R r : ℝ → Torus2 → E) (hR : ∀ s ∈ InteriorTimes, R ((T : ℝ) * s) = r s) :
    (∀ t ∈ interior (Ioc 0 (T : ℝ)), ∀ x : Torus2,
      HasDerivAt (fun t => Physical T u t x) (R t x) t) ↔
    (∀ s ∈ InteriorTimes, ∀ x : Torus2,
      HasDerivAt (fun s => Physical OneTime u s x) ((T : ℝ) • r s x) s) := by
  have hscale := ordinaryCutoffGraph_physicalScale T u
  have hback (t : ℝ) : (T : ℝ) * (t / (T : ℝ)) = t := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ T.2.1.ne']
  rw [interior_Ioc]
  constructor
  · intro h s hs x
    have hm : (T : ℝ) * s ∈ Ioo 0 (T : ℝ) :=
      ⟨mul_pos T.2.1 hs.1, mul_lt_of_lt_one_right T.2.1 hs.2⟩
    simpa only [Function.comp_def, hscale, hR s hs] using
      (h _ hm x).scomp s (hasDerivAt_const_mul (x := s) (T : ℝ))
  · intro h t ht x
    have hm : t / (T : ℝ) ∈ InteriorTimes :=
      ⟨div_pos ht.1 T.2.1, (div_lt_one T.2.1).mpr ht.2⟩
    have hf : HasDerivAt (fun t : ℝ => t / (T : ℝ)) (T : ℝ)⁻¹ t := by
      simpa only [div_eq_mul_inv] using hasDerivAt_mul_const (x := t) (T : ℝ)⁻¹
    have hd := (h _ hm x).scomp t hf
    have he (s : ℝ) : Physical OneTime u (s / (T : ℝ)) x = Physical T u s x := by
      rw [← hscale, hback]
    have hr := hR _ hm
    rw [hback] at hr
    simpa only [Function.comp_def, he, smul_smul, inv_mul_cancel₀ T.2.1.ne', one_smul, ← hr]
      using hd

end TimeEquation

section Pointwise

variable {P E : Type*} [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Internal (#100; C5 interface). Normalized continuous paths have measurable
point reads, and their zero extensions are continuous on the lifted positive slab. -/
private theorem ordinaryCutoffGraph_continuousForcing_internal [SecondCountableTopology E]
    (f : P → SlabPath(E)) (hf : Measurable[_, borel SlabPath(E)] f) :
    (∀ s ∈ UnitTimes, ∀ x, Measurable[_, borel E] (fun p => Physical OneTime (f p) s x)) ∧
    ∀ p, ContinuousOn (fun z : Lift => Physical OneTime (f p) z.1 (torusProj z.2))
      (UnitTimes ×ˢ univ) := by
  constructor
  · intro s hs x
    simpa only [deterministicPairPhysicalPath_internal, ordinaryCutoffGraphOneTime,
      Subtype.coe_mk, div_one, dite_eq_left hs, Function.comp_def] using
      (continuous_eval_const (⟨s, hs⟩, x)).borel_measurable.comp hf
  · intro p
    rw [continuousOn_iff_continuous_domRestrict]
    let e (z : (UnitTimes ×ˢ (univ : Set (Fin 2 → ℝ)))) : UnitTimes × Torus2 :=
      (⟨z.val.1, z.property.1⟩, torusProj z.val.2)
    have he : Continuous e := (continuous_subtype_val.fst.subtype_mk _).prodMk
      (torusProj_isOpenQuotientMap.continuous.comp continuous_subtype_val.snd)
    refine ((f p).continuous.comp he).congr fun z => ?_
    simp [e, deterministicPairPhysicalPath_internal, ordinaryCutoffGraphOneTime, z.property.1,
      Set.domRestrict]

/-- Internal (#100; C5 interface). A bounded continuous real profile is tested for
boundedness on a countable dense set. -/
private theorem ordinaryCutoffGraph_measurableSet_bounded_internal
    (f : P → UnitTimes × Torus2 → ℝ)
    (hm : ∀ z, Measurable (fun p => f p z)) (hc : ∀ p, Continuous (f p)) :
    MeasurableSet {p | ∃ C : ℝ, ∀ z, f p z ≤ C} := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (UnitTimes × Torus2)
  let : Countable Q := hQc.to_subtype
  have he : {p | ∃ C : ℝ, ∀ z, f p z ≤ C} =
      ⋃ n : ℕ, ⋂ z : Q, {p | f p z ≤ n} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact ⟨n, fun z => (h z).trans hn⟩
    · rintro ⟨n, hn⟩
      have hs : IsClosed {z | f p z ≤ (n : ℝ)} := isClosed_le (hc p) continuous_const
      exact ⟨n, fun z => hs.closure_subset_iff.mpr (fun q hq => hn ⟨q, hq⟩) (hQd z)⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun z =>
    measurableSet_le (hm z) measurable_const

/-- Internal (#100; C5 interface). Pull a weighted bound back to the normalized slab. -/
private theorem ordinaryCutoffGraph_measurableSet_weightedBound_internal
    (T : P → UnitTimes) (hT : Measurable T) (a : ℝ) (f g : P → ℝ → Torus2 → ℝ)
    (hfg : ∀ p s, f p ((T p : ℝ) * s) = g p s)
    (hgm : ∀ s ∈ UnitTimes, ∀ x, Measurable (fun p => g p s x))
    (hgc : ∀ p, ContinuousOn (fun z : Lift => g p z.1 (torusProj z.2)) (UnitTimes ×ˢ univ)) :
    MeasurableSet {p | ∃ C : ℝ, ∀ s ∈ Ioc 0 (T p : ℝ), ∀ x, s ^ a * f p s x ≤ C} := by
  let G (p : P) (z : UnitTimes × Torus2) := ((T p : ℝ) * (z.1 : ℝ)) ^ a * g p z.1 z.2
  have hGm (z : UnitTimes × Torus2) : Measurable (fun p => G p z) :=
    (((measurable_subtype_coe.comp hT).mul_const (z.1 : ℝ)).pow_const a).mul (hgm _ z.1.2 z.2)
  have hGc (p : P) : Continuous (G p) := by
    have hc : Continuous (fun z : UnitTimes × Torus2 => (T p : ℝ) * (z.1 : ℝ)) :=
      continuous_const.mul (continuous_subtype_val.comp continuous_fst)
    exact (hc.rpow_const fun z => Or.inl (mul_pos (T p).2.1 z.1.2.1).ne').mul
      (continuous_torusLift_slab (hgc p))
  convert ordinaryCutoffGraph_measurableSet_bounded_internal G hGm hGc using 1
  ext p
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun z => ?_⟩
    obtain ⟨z, x⟩ := z
    have hz : (T p : ℝ) * (z : ℝ) ∈ Ioc 0 (T p : ℝ) :=
      ⟨mul_pos (T p).2.1 z.2.1, mul_le_of_le_one_right (T p).2.1.le z.2.2⟩
    simpa only [G, hfg] using hC _ hz x
  · rintro ⟨C, hC⟩
    refine ⟨C, fun s hs x => ?_⟩
    let z : UnitTimes := ⟨s / (T p : ℝ), div_pos hs.1 (T p).2.1,
      (div_le_one (T p).2.1).mpr hs.2⟩
    have hz : (T p : ℝ) * (z : ℝ) = s := mul_div_cancel₀ s (T p).2.1.ne'
    have h := hC (z, x)
    simpa only [G, ← hfg, hz] using h

end Pointwise

section CutoffGraph

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Modes" => Fin 2 → ℤ
local notation "Trace(" E ")" => (Modes → E) × (Modes → E)
local notation "Data" => UnitTimes × SlabPath(Conn) × (SlabPath(Conn) × SlabPath(V)) ×
  Trace(Conn) × Trace(V)
local notation "Solutions" => SlabPath(Conn) × SlabPath(V)

/-- Internal (#100; C5 interface). The smoothness, equations and pointwise bounds of the
classical cutoff problem are Borel on the normalized path coordinates. -/
theorem cutoffInterior_remaining_internal (S : YMHSetting n 𝔤 V) (κ : ℝ)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CH : V →ₗ[ℝ] V) :
    MeasurableSet[borel (Data × Solutions)] {q | OrdinaryCutoffInterior_internal S κ CA CH q} := by
  let Z := Data × Solutions
  let : MeasurableSpace Z := borel Z
  borelize 𝔤 Conn V
  have : SecondCountableTopology 𝔤 := inferInstance
  have : SecondCountableTopology Conn := inferInstance
  have : SecondCountableTopology V := inferInstance
  let G : Set Z := {q |
    Proofs.CutoffEnhancement.LiftSmooth 1 (Physical OneTime q.1.2.1) ∧
    Proofs.CutoffEnhancement.LiftSmooth 1 (Physical OneTime q.2.1) ∧
    Proofs.CutoffEnhancement.LiftSmooth 1 (Physical OneTime q.2.2)}
  have hG : MeasurableSet G :=
    (continuous_fst.snd.fst.borel_measurable measurableSet_deterministicPairSmooth_internal).inter
      ((continuous_snd.fst.borel_measurable measurableSet_deterministicPairSmooth_internal).inter
        (continuous_snd.snd.borel_measurable measurableSet_deterministicPairSmooth_internal))
  let π : G → Z := Subtype.val
  have hπ : Measurable π := measurable_subtype_coe
  let T (p : G) : UnitTimes := p.val.1.1
  let b (p : G) := p.val.1.2.1
  let a (p : G) := p.val.2.1
  let h (p : G) := p.val.2.2
  let x (p : G) := p.val.1.2.2.1.1
  let y (p : G) := p.val.1.2.2.1.2
  have hT : Measurable T := by
    rw [BorelSpace.measurable_eq (α := UnitTimes)]
    exact continuous_fst.fst.borel_measurable.comp hπ
  have hb : Measurable b := by
    rw [BorelSpace.measurable_eq (α := SlabPath(Conn))]
    exact continuous_fst.snd.fst.borel_measurable.comp hπ
  have ha : Measurable a := by
    rw [BorelSpace.measurable_eq (α := SlabPath(Conn))]
    exact continuous_snd.fst.borel_measurable.comp hπ
  have hh : Measurable h := by
    rw [BorelSpace.measurable_eq (α := SlabPath(V))]
    exact continuous_snd.snd.borel_measurable.comp hπ
  let B := CutoffObservable.ofPath b hb fun p => p.2.1
  let A := CutoffObservable.ofPath a ha fun p => p.2.2.1
  let H := CutoffObservable.ofPath h hh fun p => p.2.2.2
  let X (p : G) := Physical OneTime (x p)
  let Y (p : G) := Physical OneTime (y p)
  obtain ⟨hXm, hXc⟩ := ordinaryCutoffGraph_continuousForcing_internal x
    (continuous_fst.snd.snd.fst.fst.borel_measurable.comp hπ)
  obtain ⟨hYm, hYc⟩ := ordinaryCutoffGraph_continuousForcing_internal y
    (continuous_fst.snd.snd.fst.snd.borel_measurable.comp hπ)
  let R := ordinaryCutoffGraphYMRhs S B
  let RA := ordinaryCutoffGraphConnDrift_internal S CA A B H
  let RH := ordinaryCutoffGraphHiggsDrift_internal S CH A B H
  have hTm := measurable_subtype_coe.comp hT
  have hBE := ordinaryCutoffGraph_measurableSetEquation _ hTm B R.field R.measurableAt
    (fun p => (R.smooth p).continuousOn)
  have hAE := ordinaryCutoffGraph_measurableSetEquation _ hTm A
    (fun p s z => RA.field p s z + X p s z)
    (fun s hs z => (RA.measurableAt s hs z).add (hXm s hs z))
    (fun p => (RA.smooth p).continuousOn.add (hXc p))
  have hHE := ordinaryCutoffGraph_measurableSetEquation _ hTm H
    (fun p s z => RH.field p s z + Y p s z)
    (fun s hs z => (RH.measurableAt s hs z).add (hYm s hs z))
    (fun p => (RH.smooth p).continuousOn.add (hYc p))
  let Bp (p : G) := Physical (T p) (b p)
  let Ap (p : G) := Physical (T p) (a p)
  let Hp (p : G) := Physical (T p) (h p)
  let Xp (p : G) := Physical (T p) (x p)
  let Yp (p : G) := Physical (T p) (y p)
  have hBs (p : G) (s : ℝ) : Bp p ((T p : ℝ) * s) = B.field p s :=
    ordinaryCutoffGraph_physicalScale _ _ _
  have hAs (p : G) (s : ℝ) : Ap p ((T p : ℝ) * s) = A.field p s :=
    ordinaryCutoffGraph_physicalScale _ _ _
  have hHs (p : G) (s : ℝ) : Hp p ((T p : ℝ) * s) = H.field p s :=
    ordinaryCutoffGraph_physicalScale _ _ _
  have hXs (p : G) (s : ℝ) : Xp p ((T p : ℝ) * s) = X p s :=
    ordinaryCutoffGraph_physicalScale _ _ _
  have hYs (p : G) (s : ℝ) : Yp p ((T p : ℝ) * s) = Y p s :=
    ordinaryCutoffGraph_physicalScale _ _ _
  have hEb (p : G) := ordinaryCutoffGraph_physicalEquation_iff (T p) (b p)
    (fun s z => -covDivCurvature S (Bp p s) z) (R.field p) (fun s _ => by rw [hBs]; rfl)
  have hEa (p : G) := ordinaryCutoffGraph_physicalEquation_iff (T p) (a p)
    (fun s => symhEpsRhsConn S CA (Ap p s) (Bp p s) (Hp p s) (Xp p s))
    (fun s z => RA.field p s z + X p s z) (fun s _ => by rw [hAs, hBs, hHs, hXs]; rfl)
  have hEh (p : G) := ordinaryCutoffGraph_physicalEquation_iff (T p) (h p)
    (fun s => symhEpsRhsHiggs S CH (Ap p s) (Bp p s) (Hp p s) (Yp p s))
    (fun s z => RH.field p s z + Y p s z) (fun s _ => by rw [hAs, hBs, hHs, hYs]; rfl)
  let F (i j : Fin 2) := ordinaryCutoffGraphCurvature S B i j
  have hF := ordinaryCutoffGraph_measurableSet_weightedBound_internal T hT ((1 + κ) / 2)
    (fun p s z => twoFormNorm (curvature S (Bp p s) z))
    (fun p s z => twoFormNorm (fun i j => (F i j).field p s z))
    (fun p s => by rw [hBs]; rfl)
    (fun s hs z => continuous_twoFormNorm.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => (F i j).measurableAt s hs z))
    (fun p => continuous_twoFormNorm.comp_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ((F i j).smooth p).continuousOn))
  have hDF := ordinaryCutoffGraph_measurableSet_weightedBound_internal T hT ((2 + κ) / 2)
    (fun p s z => ‖covDivCurvature S (Bp p s) z‖)
    (fun p s z => ‖R.field p s z‖)
    (fun p s => by rw [hBs]; funext z; exact (norm_neg _).symm)
    (fun s hs z => (R.measurableAt s hs z).norm) (fun p => (R.smooth p).continuousOn.norm)
  have hHB := ordinaryCutoffGraph_measurableSet_weightedBound_internal T hT (κ / 2)
    (fun p s z => ‖Hp p s z‖) (fun p s z => ‖H.field p s z‖)
    (fun p s => by rw [hHs]) (fun s hs z => (H.measurableAt s hs z).norm)
    (fun p => (H.smooth p).continuousOn.norm)
  have hAB := ordinaryCutoffGraph_measurableSet_weightedBound_internal T hT 0
    (fun p s z => ‖Ap p s z - Bp p s z‖) (fun p s z => ‖A.field p s z - B.field p s z‖)
    (fun p s => by rw [hAs, hBs])
    (fun s hs z => ((A.measurableAt s hs z).sub (B.measurableAt s hs z)).norm)
    (fun p => ((A.smooth p).continuousOn.sub (B.smooth p).continuousOn).norm)
  let I : Set Z := {q | OrdinaryCutoffInterior_internal S κ CA CH q}
  have hI : MeasurableSet (π ⁻¹' I) := by
    convert hBE.inter (hAE.inter (hHE.inter (hF.inter (hDF.inter (hHB.inter hAB))))) using 1
    ext p
    constructor
    · rintro ⟨⟨_, hb⟩, _, _, he, hf, hd, hh, ha⟩
      have heA : ∀ s ∈ interior (Ioc 0 (T p : ℝ)), ∀ z,
          HasDerivAt (fun r => Ap p r z)
            (symhEpsRhsConn S CA (Ap p s) (Bp p s) (Hp p s) (Xp p s) z) s := by
        rw [interior_Ioc]
        exact fun s hs z => (he s hs z).1
      have heH : ∀ s ∈ interior (Ioc 0 (T p : ℝ)), ∀ z,
          HasDerivAt (fun r => Hp p r z)
            (symhEpsRhsHiggs S CH (Ap p s) (Bp p s) (Hp p s) (Yp p s) z) s := by
        rw [interior_Ioc]
        exact fun s hs z => (he s hs z).2
      exact ⟨(hEb p).mp hb, (hEa p).mp heA, (hEh p).mp heH, hf, hd, hh,
        by simpa only [mem_ofPred_eq, Real.rpow_zero, one_mul] using ha⟩
    · rintro ⟨hb, ha, hh, hf, hd, hhb, hab⟩
      have heA := (hEa p).mpr ha
      have heH := (hEh p).mpr hh
      rw [interior_Ioc] at heA heH
      exact ⟨⟨(deterministicPairSmooth_iff_internal _ _).mpr p.2.1, (hEb p).mpr hb⟩,
        (deterministicPairSmooth_iff_internal _ _).mpr p.2.2.1,
        (deterministicPairSmooth_iff_internal _ _).mpr p.2.2.2,
        fun s hs z => ⟨heA s hs z, heH s hs z⟩, hf, hd, hhb,
        by simpa only [mem_ofPred_eq, Real.rpow_zero, one_mul] using hab⟩
  have hSub : I ⊆ G := fun p hp =>
    ⟨(deterministicPairSmooth_iff_internal _ _).mp hp.1.1,
      (deterministicPairSmooth_iff_internal _ _).mp hp.2.1,
      (deterministicPairSmooth_iff_internal _ _).mp hp.2.2.1⟩
  have hImage : π '' (π ⁻¹' I) = I := by
    ext z
    exact ⟨fun ⟨p, hp, he⟩ => he ▸ hp, fun hz => ⟨⟨z, hSub hz⟩, hz, rfl⟩⟩
  change MeasurableSet I
  rw [← hImage]
  exact hG.subtype_image hI

end CutoffGraph

section EndpointPairing

variable {M E : Type*} [mM : MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; C5 interface). A moving kernel is paired by finite Fourier observations. -/
private noncomputable def ordinaryEndpointKernelPair_internal
    (K : Torus2 → E →L[ℝ] E) (u : TestDual E) : E :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, ∑ j, (limsup (fun m => ∑ k ∈ fourierBox m, (2 * Real.pi)⁻¹ ^ 2 *
    ((∫ y, (trigCos k : Torus2 → ℝ) y * inner ℝ (e j) (K y (e i))) *
        inner ℝ (u (trigCos k)) (e i) +
      (∫ y, (trigSin k : Torus2 → ℝ) y * inner ℝ (e j) (K y (e i))) *
        inner ℝ (u (trigSin k)) (e i))) atTop) • e j

/-- Internal (#100; C5 interface). The moving kernel formula agrees with the tested pairing. -/
private theorem ordinaryEndpointKernelPair_eq_internal {K : Torus2 → E →L[ℝ] E}
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj)) {u : TestDual E} (hu : IsDistribution u) :
    ordinaryEndpointKernelPair_internal K u = pairKernel u K := by
  rw [pairKernel_eq_sum_pairKernelEntry u (fun _ : Unit => K) ()]
  unfold ordinaryEndpointKernelPair_internal
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let φ := pairKernelMatrixTest K hK i j
  let x : TestedWienerPath E := fun z => inner ℝ (u z.2.1) z.2.2
  have he : fourierTestedEval (fun _ : Unit => φ) 0 (stdOrthonormalBasis ℝ E i) ((), x) =
      inner ℝ (u φ) (stdOrthonormalBasis ℝ E i) := fourierTestedEval_eq hu (fun _ => rfl)
  have hφ : pairKernelEntry (fun _ : Unit => K) i j () = φ := by
    unfold pairKernelEntry
    exact dite_eq_left φ.property
  rw [hφ]
  exact congrArg (fun a : ℝ => a • stdOrthonormalBasis ℝ E j) he

/-- Internal (#100; C5 interface). The Fourier kernel formula is measurable on all inputs. -/
private theorem measurable_ordinaryEndpointKernelPair_internal
    {K : M → Torus2 → E →L[ℝ] E} {u : M → TestDual E}
    (hK : Measurable[_, borel (E →L[ℝ] E)] (fun z : M × Torus2 => K z.1 z.2))
    (hu : ∀ φ, Measurable[mM, borel E] (fun z => u z φ)) :
    Measurable[mM, borel E] (fun z => ordinaryEndpointKernelPair_internal (K z) (u z)) := by
  borelize E
  borelize (E →L[ℝ] E)
  unfold ordinaryEndpointKernelPair_internal
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  let e := stdOrthonormalBasis ℝ E
  have hEntry : Measurable[mM.prod (inferInstance : MeasurableSpace Torus2), borel ℝ]
      (fun z : M × Torus2 => inner ℝ (e j) (K z.1 z.2 (e i))) :=
    (continuous_const.inner (ContinuousLinearMap.apply ℝ E (e i)).continuous).measurable.comp hK
  have hCoeff {f : Torus2 → ℝ} (hf : Continuous f) :
      Measurable[mM, borel ℝ] (fun z => ∫ y, f y * inner ℝ (e j) (K z y (e i))) :=
    (((hf.measurable.comp measurable_snd).mul hEntry).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Torus2))).measurable
  have hInner (φ : testFunctions) :
      Measurable[mM, borel ℝ] (fun z => inner ℝ (u z φ) (e i)) :=
    (continuous_id.inner continuous_const).measurable.comp (hu φ)
  apply Measurable.smul_const
  apply Measurable.limsup
  intro m
  refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
  exact ((hCoeff (continuous_testFunction (trigCos k))).mul (hInner (trigCos k))).add
    ((hCoeff (continuous_testFunction (trigSin k))).mul (hInner (trigSin k)))

end EndpointPairing

section EndpointPropagation

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Conn" => OneFormVal 𝔤
local notation "Kernel" E => (ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E)

omit [FiniteDimensional ℝ E] in
/-- Internal (#100; C5 interface). A smooth closed-source extension gives the limit
of the corresponding positive source rows. -/
private theorem ordinaryEndpoint_source_limit_internal {r : ℝ} {K : Kernel E} {τ : ℝ} {x : Torus2}
    (hr : 0 < r) {J : ℝ → Torus2 → E →L[ℝ] E}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ b ∈ Ioc 0 r, ∀ y, J b y = K b y τ x) (y : Torus2) :
    Tendsto (fun b => K b y τ x) (𝓝[>] (0 : ℝ)) (𝓝 (J 0 y)) := by
  obtain ⟨η, rfl⟩ := torusProj_surjective y
  have hL : ContinuousOn (fun b => J b (torusProj η)) (Icc 0 r) :=
    hJ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hb => ⟨hb, mem_univ _⟩)
  have hn : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ((hL 0 ⟨le_rfl, hr.le⟩).mono_left hn).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with b hb
  exact hEq b hb _

/-- Internal (#100; C5 interface). Recover the scalar closed-source pairing from the
positive-time integrals and the negative Hölder trace. -/
private theorem ordinaryEndpoint_scalar_pair_internal (S : YMHSetting n 𝔤 V)
    {κ T τ r : ℝ} (hκ : 0 < κ) (hκ' : κ < 1) (hr : 0 < r) (hrτ : r < τ)
    (hτ : τ ≤ T) {B : ℝ → Torus2 → Conn} (hB : IsYMFlowOn S (Ioc 0 T) B)
    {p : Kernel V} (hp : IsCovHeatKernel (higgsAct S) T B p)
    {u : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B u v) (x : Torus2)
    {J : ℝ → Torus2 → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => J p.1 (torusProj p.2))
      (Icc 0 r ×ˢ univ)) (hEq : ∀ a ∈ Ioc 0 r, ∀ y, J a y = p a y τ x) :
    v τ x = pairKernel u (J 0) := by
  obtain ⟨W, hW, hW₀, hRep⟩ := hv.2.1
  let e (a : ℝ) := (r / 2) * (1 - a)
  have hec : Continuous e := continuous_const.mul (continuous_const.sub continuous_id)
  have he : MapsTo e (Icc 0 1) (Icc 0 T) := by
    intro a ha
    refine ⟨mul_nonneg (half_pos hr).le (sub_nonneg.mpr ha.2), ?_⟩
    exact (mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1])).trans
      ((half_lt_self hr).le.trans (hrτ.le.trans hτ))
  have hW' : IsContNegHolderOn (-κ) (Icc 0 1) (W ∘ e) :=
    ⟨fun a ha => hW.1 _ (he ha), fun a ha =>
      (hW.2 _ (he ha)).comp (hec.continuousWithinAt.tendsto_nhdsWithin he)⟩
  let J' : Kernel V := fun _ y b _ => J ((r / 2) * (2 - b)) y
  have hJ' : Proofs.IsPositiveGapSmooth J' (1 + 1) := by
    let L (z : ℝ × (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) := ((r / 2) * (2 - z.2.2.1), z.2.1)
    have hL : ContDiff ℝ (⊤ : ℕ∞) L := by fun_prop
    refine hJ.comp hL.contDiffOn ?_
    intro z hz
    change (r / 2 * (2 - z.2.2.1), z.2.1) ∈ Icc 0 r ×ˢ univ
    refine ⟨⟨mul_nonneg (half_pos hr).le (by linarith [hz.2.2]), ?_⟩, mem_univ _⟩
    have hb : 0 ≤ z.2.2.1 := (hz.1.trans hz.2.1).le
    nlinarith [mul_nonneg hr.le hb]
  let F (a : ℝ) := pairKernel (W (e a)) (J (e a))
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hBox := continuous_pairKernel_lollipopOutgoing_of_smooth (T := 1) (H := 1)
    hκ hκ' hhalf (by norm_num) hhalf (by norm_num) hJ' hW'
  have hc : ContinuousOn F (Icc (1 / 2) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f (a : Icc (1 / 2 : ℝ) 1) :
        (Icc (1 / 2 : ℝ) 1 × Icc (1 / 2 : ℝ) (2 * (1 / 2))) × Torus2 :=
      ((a, ⟨1, by norm_num, by norm_num⟩), x)
    have hf : Continuous f := (continuous_id.prodMk continuous_const).prodMk continuous_const
    refine (hBox.comp hf).congr ?_
    intro a
    change pairKernel (W (e a)) (J ((r / 2) * (2 - ((a : ℝ) + 1)))) = F a
    rw [show (2 : ℝ) - ((a : ℝ) + 1) = 1 - a by ring]
  have hI : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (1 / 2) 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (pairKernel u (J 0))) := by
    have h := (hc 1 (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1)).mono_left hI
    simpa only [F, e, sub_self, mul_zero, hW₀] using h
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with a ha
  have hae : e a ∈ Ioc 0 r :=
    ⟨mul_pos (half_pos hr) (sub_pos.mpr ha.2),
      ((mul_le_of_le_one_right (half_pos hr).le (by linarith [ha.1]))).trans (half_lt_self hr).le⟩
  have hat : e a ∈ Ioc 0 T := Ioc_subset_Ioc_right (hrτ.le.trans hτ) hae
  have hvc : Continuous (v (e a)) :=
    continuous_of_continuous_comp_torusProj (contDiff_torusLift_slice hv.1.1 hat).continuous
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (J (e a) ∘ torusProj) :=
    contDiff_torusLift_slice hJ (Ioc_subset_Icc_self hae)
  change v τ x = pairKernel (W (e a)) (J (e a))
  rw [pairKernel_eq_integral_of_isRepresentedBy (hRep _ hat) hvc hSmooth]
  simpa only [hEq (e a) hae] using
    (integral_isCovHeatKernel_apply_isCovHeatPropagation_eq S hB hv hp hae.1
      (hae.2.trans_lt hrτ) hτ x).symm

/-- Internal (#100; C5 interface). A measured positive-time kernel and closed-source
pairing give a jointly measurable version of the transported endpoint datum. -/
private theorem ordinaryEndpoint_propagation_read_internal {X : Type*} [mX : MeasurableSpace X]
    (t : X → ℝ) (K : X → Kernel E)
    (hK : Measurable[_, borel (E →L[ℝ] E)]
      (fun z : X × ℝ × Torus2 × ℝ × Torus2 => K z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2))
    (u : X → TestDual E) (hu : ∀ b, IsDistribution (u b))
    (hum : ∀ φ, Measurable[mX, borel E] (fun b => u b φ))
    (v : X → ℝ → Torus2 → E)
    (hEval : ∀ b τ, τ ∈ Ioc 0 (t b) → ∀ x,
      ∃ (r : ℝ) (J : ℝ → Torus2 → E →L[ℝ] E), 0 < r ∧
        ContDiffOn ℝ ∞ (fun p : Lift => J p.1 (torusProj p.2)) (Icc 0 r ×ˢ univ) ∧
        (∀ a ∈ Ioc 0 r, ∀ y, J a y = K b a y τ x) ∧ v b τ x = pairKernel (u b) (J 0)) :
    ∃ v' : X → ℝ → Torus2 → E,
      Measurable[_, borel E] (fun p : X × ℝ × Torus2 => v' p.1 p.2.1 p.2.2) ∧
      ∀ b, EqOn (v' b) (v b) (Ioc 0 (t b)) := by
  borelize E (E →L[ℝ] E)
  let P := X × ℝ × Torus2
  let L (p : P) (y : Torus2) : E →L[ℝ] E :=
    limUnder atTop fun m : ℕ => K p.1 (p.2.1 / (m + 1)) y p.2.1 p.2.2
  have hL : Measurable (fun p : P × Torus2 => L p.1 p.2) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder (l := atTop)
    intro m
    exact (hK.comp (measurable_fst.fst.prodMk ((measurable_fst.snd.fst.div_const _).prodMk
      (measurable_snd.prodMk (measurable_fst.snd.fst.prodMk
        measurable_fst.snd.snd))))).stronglyMeasurable
  let f (p : P) := ordinaryEndpointKernelPair_internal (L p) (u p.1)
  have hf : Measurable f :=
    measurable_ordinaryEndpointKernelPair_internal hL (fun φ => (hum φ).comp measurable_fst)
  refine ⟨fun b τ x => f (b, τ, x), hf, ?_⟩
  intro b τ hτ
  funext x
  obtain ⟨r, J, hr, hJ, hEq, hv⟩ := hEval b τ hτ x
  have he : L (b, τ, x) = J 0 := by
    funext y
    apply Tendsto.limUnder_eq
    refine (ordinaryEndpoint_source_limit_internal hr hJ hEq y).comp
      (tendsto_nhdsWithin_iff.mpr ?_)
    refine ⟨?_, Eventually.of_forall fun m =>
      show 0 < τ / ((m : ℝ) + 1) by positivity [hτ.1]⟩
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ
  change ordinaryEndpointKernelPair_internal (L (b, τ, x)) (u b) = v b τ x
  rw [he, hv]
  exact ordinaryEndpointKernelPair_eq_internal (contDiff_torusLift_slice hJ ⟨le_rfl, hr.le⟩) (hu b)

end EndpointPropagation

section EndpointProfiles

variable {P E : Type*} [mP : MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Internal (#100; C5 interface). Read a measurable smooth field after normalizing
its positive time horizon. -/
private def ordinaryEndpoint_observable_internal
    (T : P → UnitTimes) (hT : Measurable T) (v : P → ℝ → Torus2 → E)
    (hm : Measurable[_, borel E] (fun p : P × ℝ × Torus2 => v p.1 p.2.1 p.2.2))
    (hs : ∀ p, Proofs.CutoffEnhancement.LiftSmooth (T p) (v p)) : CutoffObservable P E where
  field p s x := v p ((T p : ℝ) * s) x
  measurableAt s _ x := hm.comp (measurable_id.prodMk
    (((measurable_subtype_coe.comp hT).mul_const s).prodMk (measurable_const (a := x))))
  smooth p := (hs p).comp
    ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨⟨mul_pos (T p).2.1 hz.1.1,
      mul_le_of_le_one_right (T p).2.1.le hz.1.2⟩, hz.2⟩)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Internal (#100; C5 interface). A continuous normalized profile has a measurable
supremum, obtained from fixed countably many points. -/
private theorem ordinaryEndpoint_measurable_profile_sup_internal {Z : Type*}
    [TopologicalSpace Z] [SecondCountableTopology Z] (f : P → UnitTimes × Z → ℝ≥0∞)
    (hm : ∀ z, Measurable[mP] (fun p => f p z)) (hc : ∀ p, Continuous (f p)) :
    Measurable[mP] (fun p => ⨆ z, f p z) := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (UnitTimes × Z)
  let : Countable Q := hQc.to_subtype
  have he (p : P) : (⨆ z, f p z) = ⨆ z : Q, f p z := by
    refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun z => le_iSup (f p) z.val)
    have hs : IsClosed {z | f p z ≤ ⨆ q : Q, f p q} := isClosed_le (hc p) continuous_const
    exact hs.closure_subset_iff.mpr (fun q hq => le_iSup (fun q : Q => f p q) ⟨q, hq⟩) (hQd z)
  simp_rw [he]
  exact Measurable.iSup fun z => hm z

/-- Internal (#100; C5 interface). Measure the frozen norm from continuous normalized
value and directional derivative profiles. -/
private theorem ordinaryEndpoint_measurable_covHolderNormOf_internal [SecondCountableTopology E]
    (T : P → UnitTimes) (hT : Measurable T) (κ : ℝ)
    (v : P → ℝ → Torus2 → E) (D : P → ℝ → Fin 2 → (Torus2 → E) → Torus2 → E)
    (U : CutoffObservable P E) (J : Fin 2 → CutoffObservable P E)
    (hv : ∀ p (s : UnitTimes), v p ((T p : ℝ) * s) = U.field p s)
    (hJ : ∀ p (s : UnitTimes) i,
      D p ((T p : ℝ) * s) i (v p ((T p : ℝ) * s)) = (J i).field p s) :
    Measurable[mP] (fun p => covHolderNormOf (D p) (-κ) (T p) (v p)) := by
  borelize E
  let w (j : ℝ) (p : P) (s : UnitTimes) :=
    ENNReal.ofReal (min (((T p : ℝ) * (s : ℝ)) ^ ((κ + j) / 2)) 1)
  have hw (j : ℝ) (s : UnitTimes) : Measurable[mP] (fun p => w j p s) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((measurable_subtype_coe.comp hT).mul_const (s : ℝ)).pow_const _).min measurable_const)
  have hwc (j : ℝ) (p : P) : Continuous (w j p) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_const.mul continuous_subtype_val).rpow_const
        (fun s : UnitTimes => Or.inl (mul_pos (T p).2.1 s.2.1).ne')).min continuous_const)
  let f (p : P) (z : UnitTimes × Torus2) := w 0 p z.1 * ‖U.field p z.1 z.2‖ₑ
  let g (p : P) (z : UnitTimes × (Torus2 × Torus2)) := w 1 p z.1 *
    (‖(J 0).field p z.1 z.2.1‖ₑ + ‖(J 1).field p z.1 z.2.2‖ₑ)
  have hfc (p : P) : Continuous (f p) :=
    ((hwc 0 p).comp continuous_fst).ennreal_mul
      (continuous_torusLift_slab (U.smooth p).continuousOn).enorm
      (fun _ => Or.inr enorm_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top)
  have hgc (p : P) : Continuous (g p) := by
    have hj (i : Fin 2) := (continuous_torusLift_slab ((J i).smooth p).continuousOn).enorm
    exact ((hwc 1 p).comp continuous_fst).ennreal_mul
      (((hj 0).comp (continuous_fst.prodMk continuous_snd.fst)).add
        ((hj 1).comp (continuous_fst.prodMk continuous_snd.snd)))
      (fun _ => Or.inr (ENNReal.add_ne_top.mpr ⟨enorm_ne_top, enorm_ne_top⟩))
      (fun _ => Or.inr ENNReal.ofReal_ne_top)
  have hf := ordinaryEndpoint_measurable_profile_sup_internal f
    (fun z => (hw 0 z.1).mul (U.measurableAt _ z.1.2 z.2).enorm) hfc
  have hg := ordinaryEndpoint_measurable_profile_sup_internal g
    (fun z => (hw 1 z.1).mul (((J 0).measurableAt _ z.1.2 z.2.1).enorm.add
      ((J 1).measurableAt _ z.1.2 z.2.2).enorm)) hgc
  convert hf.max hg using 1
  funext p
  have hscale (s : UnitTimes) : (T p : ℝ) * (s : ℝ) ∈ Ioc 0 (T p : ℝ) :=
    ⟨mul_pos (T p).2.1 s.2.1, mul_le_of_le_one_right (T p).2.1.le s.2.2⟩
  have hback (t : ℝ) (ht : t ∈ Ioc 0 (T p : ℝ)) :
      ∃ s : UnitTimes, (T p : ℝ) * (s : ℝ) = t :=
    ⟨⟨t / (T p : ℝ), div_pos ht.1 (T p).2.1, (div_le_one (T p).2.1).mpr ht.2⟩,
      mul_div_cancel₀ t (T p).2.1.ne'⟩
  unfold covHolderNormOf
  simp only [neg_neg]
  congr 1
  · simp only [f, w, add_zero, ENNReal.mul_iSup, iSup_prod]
    refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup_le fun s => ?_)
    · obtain ⟨s, rfl⟩ := hback t ht
      rw [hv p s]
      simpa only [w, add_zero] using
        le_iSup (fun r : UnitTimes => ⨆ x : Torus2, w 0 p r * ‖U.field p r x‖ₑ) s
    · rw [← hv p s]
      exact le_iSup₂_of_le _ (hscale s) le_rfl
  · have hCombine (t : ℝ) :
        (∑ i : Fin 2, ⨆ x, ‖D p t i (v p t) x‖ₑ) =
          ⨆ z : Torus2 × Torus2, ‖D p t 0 (v p t) z.1‖ₑ + ‖D p t 1 (v p t) z.2‖ₑ := by
      simp only [Fin.sum_univ_two, ENNReal.iSup_add, ENNReal.add_iSup, iSup_prod]
      exact iSup_comm
    simp only [g, w, hCombine, ENNReal.mul_iSup, iSup_prod]
    refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup_le fun s => ?_)
    · obtain ⟨s, rfl⟩ := hback t ht
      rw [hJ p s 0, hJ p s 1]
      exact le_iSup (fun r : UnitTimes => ⨆ x : Torus2, ⨆ y : Torus2, w 1 p r *
        (‖(J 0).field p r x‖ₑ + ‖(J 1).field p r y‖ₑ)) s
    · rw [← hJ p s 0, ← hJ p s 1]
      exact le_iSup₂_of_le _ (hscale s) le_rfl

end EndpointProfiles

section EndpointNorms

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤

/-- Internal (#100; C5 interface). The Higgs global norm is evaluated on any
smooth flow from the specified connection. -/
private theorem ordinaryEndpoint_globalHiggs_eq_internal (S : YMHSetting n 𝔤 V)
    {κ α ε δ r γ₀ : ℝ} {A : Torus2 → Conn} {B : ℝ → Torus2 → Conn}
    (hB : IsSmoothYMFlowFrom S A B) (u : TestDual V) :
    globalCovHolderNorm S (higgsAct S) κ α ε δ r γ₀ A u =
      covHolderNorm (higgsAct S) κ α
        (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal B u := by
  let T := (min (timeScale1 S ε δ r γ₀ A 0) (timeScale2 S ε A)).toReal
  unfold globalCovHolderNorm
  refine le_antisymm (iInf_le_of_le B (iInf_le_of_le hB le_rfl)) ?_
  refine le_iInf fun B' => le_iInf fun hB' => ?_
  have hEq (s : ℝ) (hs : s ∈ Ioc 0 T) : B s = B' s :=
    isSmoothYMFlowFrom_unique_on_Ici S B B' hB hB' s hs.1.le
  unfold covHolderNorm
  refine le_iInf fun v => le_iInf fun hv => ?_
  have hv' : IsCovHeatPropagation (higgsAct S) κ T B u v := by
    refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
    change HasDerivAt _ (covLap (higgsAct S) (B t) (v t) x) t
    rw [hEq t (interior_subset ht)]
    exact hv.1.2 t ht x
  refine iInf_le_of_le v (iInf_le_of_le hv' ?_)
  unfold covHolderNormOf
  apply le_of_eq
  congr 1
  exact iSup_congr fun s => iSup_congr fun hs => by simp only [hEq s hs]

/-- Internal (#100; C5 interface). The two transported endpoint norms are measurable
for a smooth split whose rough data belong to the little negative Hölder space. -/
theorem measurable_ordinaryEndpointRoughNorms_of_little_internal
    (S : YMHSetting n 𝔤 V) {X : Type*} [mX : MeasurableSpace X]
    {ϰ ε δ γ₀ : ℝ} (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (z : X → Split 𝔤 V)
    (hAs : ∀ x, ContDiff ℝ ∞ ((z x).Aplus ∘ torusProj))
    (hAm : ∀ y, Measurable[mX, borel Conn] (fun x => (z x).Aplus y))
    (hAr : ∀ x, (z x).Aminus ∈ negHolderSpace (-kappaOf ϰ))
    (hHr : ∀ x, (z x).Hminus ∈ negHolderSpace (-kappaOf ϰ))
    (hArm : ∀ φ, Measurable[mX, borel Conn] (fun x => (z x).Aminus φ))
    (hHrm : ∀ φ, Measurable[mX, borel V] (fun x => (z x).Hminus φ)) :
    Measurable[mX] (fun x => ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ (z x)) ∧
      Measurable[mX] (fun x => ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ (z x)) := by
  borelize Conn V
  have : SecondCountableTopology Conn := inferInstance
  have : SecondCountableTopology V := inferInstance
  let κ := kappaOf ϰ
  let r := rOf ϰ
  let A₀ (x : X) := (z x).Aplus
  obtain ⟨B, hB, hBm⟩ := measurable_smoothYMFlow_internal S A₀ hAs hAm
  let R (x : X) := (min (timeScale1 S ε δ r γ₀ (A₀ x) 0) (timeScale2 S ε (A₀ x))).toReal
  have hR (x : X) : R x ∈ UnitTimes := by
    refine ⟨ENNReal.toReal_pos ((timeScale_pos S r γ₀ hε hδ (hAs x)).ne')
      (AdmissibleRestart.min_timeScale_ne_top S ε δ r γ₀ (A₀ x) 0), ?_⟩
    have h : min (timeScale1 S ε δ r γ₀ (A₀ x) 0) (timeScale2 S ε (A₀ x)) ≤ ENNReal.ofReal ε :=
      (min_le_left _ _).trans (AdmissibleRestart.timeScale1_le_ofReal_eps S ε δ r γ₀ _ _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal hε.le).le.trans hε₁)
  have hRm : Measurable R :=
    ENNReal.measurable_toReal.comp
      ((measurable_timeScale1_internal S ε δ r γ₀ A₀ (fun _ => 0) hAs
        (fun _ => contDiff_const : ∀ x : X, ContDiff ℝ ∞ ((0 : Torus2 → V) ∘ torusProj))
        hAm (fun _ => measurable_const)).min
        (measurable_timeScale2_of_smooth_family_internal S ε hε.le A₀ B hB hBm))
  let T (x : X) : UnitTimes := ⟨R x, hR x⟩
  have hTm : Measurable T := hRm.subtype_mk
  have hClosed (x : X) : IsYMFlowOn S (Icc 0 (R x)) (B x) :=
    (hB x).1.mono Icc_subset_Ici_self
  have hPos (x : X) : IsYMFlowOn S (Ioc 0 (R x)) (B x) :=
    (hClosed x).mono Ioc_subset_Icc_self
  obtain ⟨q, _, p, hK, hqm, hpm⟩ := measurable_preparationKernels_internal S R B hRm
    (fun x => ⟨(hR x).1, hPos x⟩) hBm
  have hUniqA (x : X) := existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc S hκ hκ'
    (hR x).1 (hR x).2 (hClosed x) (hAr x)
  have hUniqH (x : X) :
      (∃ v, IsCovHeatPropagation (higgsAct S) κ (R x) (B x) (z x).Hminus v) ∧
      ∀ v w, IsCovHeatPropagation (higgsAct S) κ (R x) (B x) (z x).Hminus v →
        IsCovHeatPropagation (higgsAct S) κ (R x) (B x) (z x).Hminus w →
        EqOn v w (Ioc 0 (R x)) := by
    obtain ⟨W, hW, hRep⟩ := exists_contNegHolderOn_of_contDiffOn_torusLift
      (neg_lt_zero.mpr hκ) (hClosed x).1
    have hi := Proofs.restart_isInitialClassFlow_of_smooth_slab S hκ (hR x) (hClosed x)
      (hRep 0 ⟨le_rfl, (hR x).1.le⟩)
    exact existsUnique_isCovHeatPropagation_of_roughEvolution S hκ hκ' (hR x).1 (hPos x)
      ⟨W, hW, fun t ht => hRep t (Ioc_subset_Icc_self ht)⟩ hi.2.1 hi.2.2 (hHr x)
  choose v hv using fun x => (hUniqA x).1
  choose w hw using fun x => (hUniqH x).1
  obtain ⟨v', hvm, hve⟩ := ordinaryEndpoint_propagation_read_internal R q (hqm q (Or.inl rfl))
    (fun x => (z x).Aminus) (fun x => (hAr x).1) hArm v (by
      intro i τ hτ x
      obtain ⟨J, hJ, he, _, _⟩ := exists_curvatureKernel_closed_source_slice_bracket S
        (half_pos hτ.1) (half_lt_self hτ.1) hτ.2 (hClosed i) (hK i).1 x
      refine ⟨τ / 2, J, half_pos hτ.1, hJ, he, ?_⟩
      exact IsCovHeatPropagationCurv.apply_eq_pairKernel_sourceSlice (hClosed i) (hK i).1
        hκ (hκ'.le.trans (by norm_num)) (hv i) hτ.1 hτ.2
        (fun y => ordinaryEndpoint_source_limit_internal (half_pos hτ.1) hJ he y))
  obtain ⟨w', hwm, hwe⟩ := ordinaryEndpoint_propagation_read_internal R p hpm
    (fun x => (z x).Hminus) (fun x => (hHr x).1) hHrm w (by
      intro i τ hτ x
      obtain ⟨J, hJ, he, _⟩ := exists_covHeatKernel_closed_source_joint (higgsAct S)
        S.inner_rhoStar_left (half_pos hτ.1) (half_lt_self hτ.1) hτ.2
        ((hClosed i).1.mono (prod_mono_left (Icc_subset_Icc_right hτ.2))) (hK i).2.2
      obtain ⟨ξ, rfl⟩ := torusProj_surjective x
      let Jx (b : ℝ) (y : Torus2) := J b y (torusProj ξ)
      have hJx : ContDiffOn ℝ ∞ (fun z : Lift => Jx z.1 (torusProj z.2)) (Icc 0 (τ / 2) ×ˢ univ) :=
        hJ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
          (fun _ hz => ⟨hz.1, mem_univ _⟩)
      exact ⟨τ / 2, Jx, half_pos hτ.1, hJx, fun b hb y => he b hb y _,
        ordinaryEndpoint_scalar_pair_internal S hκ (hκ'.trans (by norm_num))
          (half_pos hτ.1) (half_lt_self hτ.1) hτ.2 (hPos i) (hK i).2.2 (hw i) _ hJx
          (fun b hb y => he b hb y _)⟩)
  let D := ordinaryEndpoint_observable_internal T hTm B hBm (fun x => (hPos x).1)
  have hSlice (x : X) (s : UnitTimes) : (R x) * (s : ℝ) ∈ Ioc 0 (R x) :=
    ⟨mul_pos (hR x).1 s.2.1, mul_le_of_le_one_right (hR x).1.le s.2.2⟩
  let U := ordinaryEndpoint_observable_internal T hTm v' hvm (fun x =>
    (hv x).1.1.congr fun _ hs => congrFun (hve x hs.1) _)
  let W := ordinaryEndpoint_observable_internal T hTm w' hwm (fun x =>
    (hw x).1.1.congr fun _ hs => congrFun (hwe x hs.1) _)
  let DA (j : Fin 2) := CutoffObservable.oneForm fun k =>
    CutoffObservable.covariant S.bracket D j (U.component k)
  let DH (j : Fin 2) := CutoffObservable.covariant (higgsAct S) D j W
  have hNv := ordinaryEndpoint_measurable_covHolderNormOf_internal T hTm κ v
    (fun x t i => covDOneForm S.bracket (B x t) i) U DA
    (fun x s => (hve x (hSlice x s)).symm) (fun x s i => by
      change covDOneForm S.bracket (B x (R x * s)) i (v x (R x * s)) =
        covDOneForm S.bracket (B x (R x * s)) i (v' x (R x * s))
      rw [hve x (hSlice x s)])
  have hNw := ordinaryEndpoint_measurable_covHolderNormOf_internal T hTm κ w
    (fun x t i => covD (higgsAct S) (B x t) i) W DH
    (fun x s => (hwe x (hSlice x s)).symm) (fun x s i => by
      change covD (higgsAct S) (B x (R x * s)) i (w x (R x * s)) =
        covD (higgsAct S) (B x (R x * s)) i (w' x (R x * s))
      rw [hwe x (hSlice x s)])
  have heA (x : X) : ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ (z x) =
      covHolderNormOf (fun t i => covDOneForm S.bracket (B x t) i) (-κ) (R x) (v x) := by
    rw [ordinaryEndpointConnectionNorm_internal,
      globalCovHolderNormCurv_eq_covHolderNormCurv_of_isSmoothYMFlowFrom S _ (hB x)]
    unfold covHolderNormCurv
    refine le_antisymm (iInf_le_of_le (v x) (iInf_le_of_le (hv x) le_rfl)) ?_
    exact le_iInf fun f => le_iInf fun hf =>
      (covHolderNormOf_congr_Ioc _ _ _ ((hUniqA x).2 _ _ (hv x) hf)).le
  have heH (x : X) : ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ (z x) =
      covHolderNormOf (fun t i => covD (higgsAct S) (B x t) i) (-κ) (R x) (w x) := by
    rw [ordinaryEndpointHiggsNorm_internal, ordinaryEndpoint_globalHiggs_eq_internal S (hB x)]
    unfold covHolderNorm
    refine le_antisymm (iInf_le_of_le (w x) (iInf_le_of_le (hw x) le_rfl)) ?_
    exact le_iInf fun f => le_iInf fun hf =>
      (covHolderNormOf_congr_Ioc _ _ _ ((hUniqH x).2 _ _ (hw x) hf)).le
  exact ⟨by simpa only [heA] using hNv, by simpa only [heH] using hNw⟩

end EndpointNorms

section EndpointFallback

variable {X E : Type*} [mX : MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (#100; C5 interface). Recover a distribution from its tests if it is
already a distribution, with a distribution-valued result on every input. -/
private theorem ordinaryEndpoint_distributionRead_internal (u : X → TestDual E)
    (hum : ∀ φ, Measurable[mX, borel E] (fun x => u x φ)) :
    ∃ v : X → TestDual E, (∀ φ, Measurable[mX, borel E] (fun x => v x φ)) ∧
      (∀ x, IsDistribution (v x)) ∧ (∀ x y, u x = u y → v x = v y) ∧
      ∀ x, IsDistribution (u x) → v x = u x := by
  classical
  borelize E
  obtain ⟨C, w, hC, hm, hreg, hId⟩ :=
    exists_ordinaryTestedPath_reconstruction_internal.{_, 0} (Y := E)
  let p (x : X) : TestedWienerPath E := fun i => inner ℝ (u x i.2.1) i.2.2
  have hp : Measurable p := Measurable.of_eval fun i =>
    (continuous_id.inner continuous_const).measurable.comp (hum i.2.1)
  let v (x : X) := if p x ∈ C then w (p x) 0 else 0
  refine ⟨v, fun φ => ?_, fun x => ?_, fun x y h => ?_, fun x hx => ?_⟩
  · have h : Measurable[mX, borel E]
        (fun x => if p x ∈ C then w (p x) 0 φ else 0) := by
      simpa only [NNReal.coe_zero, Function.comp_def] using
        (((hm 0 φ).comp hp).ite (hC.preimage hp) (measurable_const (a := (0 : E))))
    convert h using 1
    funext x
    by_cases hx : p x ∈ C <;> simp [v, hx]
  · by_cases hx : p x ∈ C
    · simpa only [v, ite_eq_left hx, NNReal.coe_zero] using (hreg (p x) hx).1 0
    · simp only [v, ite_eq_right hx]
      refine ⟨0, 0, fun φ => ?_⟩
      simp
  · have he : p x = p y := by funext i; simp only [p, h]
    simp only [v, he]
  · let W : Unit → ℝ → TestDual E := fun _ _ => u x
    obtain ⟨k, M, hM⟩ := hx
    have hc (φ : testFunctions) : Continuous (fun t : ℝ≥0 => W () (t : ℝ) φ) := by
      change Continuous (fun _ : ℝ≥0 => u x φ)
      exact continuous_const
    have hw (N : ℝ≥0) : ∃ k : ℕ, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ φ : testFunctions,
        ‖W () (t : ℝ) φ‖ ≤ C * cNorm k φ := ⟨k, M, fun _ _ => hM⟩
    obtain ⟨he, hid⟩ := hId W () hw hc
    exact (ite_eq_left he).trans (hid 0)

/-- Internal (#100; C5 interface). A positive free heat slice is continuous by
the summable Fourier bound for distributions. -/
private theorem ordinaryEndpoint_continuous_heat_internal {u : TestDual E} (hu : IsDistribution u)
    {t : ℝ} (ht : 0 < t) : Continuous (heatFlow t u) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  unfold heatFlow
  apply Continuous.const_smul
  apply continuousOn_univ.mp
  refine continuousOn_tsum (fun k => ?_) (hu.summable_heatWeight_mul_norm_add ht) ?_
  · exact (((continuous_testFunction (trigCos k)).smul continuous_const).add
      ((continuous_testFunction (trigSin k)).smul continuous_const)).const_smul _
      |>.continuousOn
  · intro k x _
    have hc : |(freqAngle k x).cos| ≤ 1 :=
      Real.Angle.induction_on (freqAngle k x) fun y => by
        rw [Real.Angle.cos_coe]
        exact Real.abs_cos_le_one y
    have hs : |(freqAngle k x).sin| ≤ 1 :=
      Real.Angle.induction_on (freqAngle k x) fun y => by
        rw [Real.Angle.sin_coe]
        exact Real.abs_sin_le_one y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.exp_pos _).le
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [one_mul] using
      add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

/-- Internal (#100; C5 interface). Testing a continuous heat slice gives its
measurable distributional evaluations. -/
private theorem ordinaryEndpoint_measurableHeatTests_internal [CompleteSpace E] {t : ℝ}
    (w : X → TestDual E) (hwm : ∀ φ, Measurable[mX, borel E] (fun x => w x φ))
    (f : X → C(Torus2, E)) (hf : ∀ x y, f x y = heatFlow t (w x) y) (φ : testFunctions) :
    Measurable[mX, borel E] (fun x => torusContinuousTestDual (f x) φ) := by
  borelize E
  have hm (y : Torus2) : Measurable[mX, borel E] (fun x => f x y) := by
    simp_rw [hf]
    exact measurable_certificateHeatFlow_internal w (fun _ => hwm _) (fun _ => hwm _) t y
  have hj : Measurable[_, borel E] (fun p : X × Torus2 => f p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun y x => f x y) (fun x => (f x).continuous) hm).comp measurable_swap
  have he (x : X) : restartResponseTestDual (f x) = torusContinuousTestDual (f x) :=
    (isRepresentedBy_restartResponseTestDual ((f x).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).testDual_eq
        (isRepresentedBy_torusContinuousTestDual _)
  simp_rw [← he]
  exact measurable_restartResponseTestDual hj φ

/-- Internal (#100; C5 interface). A distribution-valued measured family has a
Borel membership test for the little negative Hölder space. -/
private theorem ordinaryEndpoint_measurableSet_little_internal {κ : ℝ} (hκ : 0 < κ)
    (w : X → TestDual E) (hw : ∀ x, IsDistribution (w x))
    (hwm : ∀ φ, Measurable[mX, borel E] (fun x => w x φ)) :
    MeasurableSet[mX] {x | w x ∈ negHolderSpace (-κ)} := by
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ioc (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr (by positivity), (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  let f (n : ℕ) (x : X) : C(Torus2, E) :=
    ⟨heatFlow (r n) (w x), ordinaryEndpoint_continuous_heat_internal (hw x) (hr n).1⟩
  let F (n : ℕ) (x : X) := torusContinuousTestDual (f n x)
  have hF (n : ℕ) (φ : testFunctions) : Measurable[mX, borel E] (fun x => F n x φ) :=
    ordinaryEndpoint_measurableHeatTests_internal w hwm (f n) (fun _ _ => rfl) φ
  have hα : -κ < 0 := neg_lt_zero.mpr hκ
  let C : Set X := {x | Tendsto (fun n => negHolderNorm (-κ) (F n x - w x)) atTop (𝓝 0)}
  have hM (n : ℕ) : Measurable[mX, borel ℝ≥0∞] (fun x => negHolderNorm (-κ) (F n x - w x)) :=
    measurable_certificateNegHolderNorm_internal hα (fun x => F n x - w x)
      (fun x => (isDistribution_torusContinuousTestDual _).sub (hw x))
      (fun _ => (hF n _).sub (hwm _)) (fun _ => (hF n _).sub (hwm _))
  have hC : MeasurableSet C := measurableSet_tendsto (𝓝 0) hM
  convert hC using 1
  ext x
  constructor
  · intro hwx
    obtain ⟨U, hU, hU₀, g, _, hG⟩ := exists_contNegHolderOn_flatHeatTrace hκ
      (zero_le_one : (0 : ℝ) ≤ 1) le_rfl hwx
    have hr₀ : Tendsto r atTop (𝓝[Icc (0 : ℝ) 1] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => ⟨(hr n).1.le, (hr n).2⟩⟩
    have hEq (n : ℕ) : F n x = U (r n) := by
      have hRep := (hG (r n) (hr n)).2
      have hField : (g (r n) : Torus2 → E) = f n x := funext (hG (r n) (hr n)).1
      rw [hField] at hRep
      exact (isRepresentedBy_torusContinuousTestDual _).testDual_eq hRep
    simpa only [C, mem_ofPred_eq, hEq, ← hU₀, Function.comp_def] using
      (hU.2 0 ⟨le_rfl, zero_le_one⟩).comp hr₀
  · intro hx
    exact mem_negHolderSpace_of_tendsto_negHolderNorm hα
      (fun n => torusContinuousTestDual_mem_negHolderSpace hα (f n x)) (hw x) hx

/-- Internal (#100; C5 interface). An evaluation-measurable family admits a
measurable projection onto little Hölder data, preserving every valid input. -/
theorem ordinaryEndpoint_littleRead_internal {κ : ℝ} (hκ : 0 < κ) (u : X → TestDual E)
    (hum : ∀ φ, Measurable[mX, borel E] (fun x => u x φ)) :
    ∃ v : X → TestDual E, (∀ φ, Measurable[mX, borel E] (fun x => v x φ)) ∧
      (∀ x, v x ∈ negHolderSpace (-κ)) ∧
      (∀ x y, u x = u y → v x = v y) ∧
      ∀ x, u x ∈ negHolderSpace (-κ) → v x = u x := by
  classical
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨w, hwm, hw, hCongr, hId⟩ := ordinaryEndpoint_distributionRead_internal u hum
  let C := {x | w x ∈ negHolderSpace (-κ)}
  have hC : MeasurableSet C := ordinaryEndpoint_measurableSet_little_internal hκ w hw hwm
  let v (x : X) := if x ∈ C then w x else 0
  refine ⟨v, fun φ => ?_, fun x => ?_, fun x y h => ?_, fun x hx => ?_⟩
  · have hm : Measurable[mX, borel E] (fun x => if x ∈ C then w x φ else 0) :=
      (hwm φ).ite hC measurable_const
    convert hm using 1
    funext x
    by_cases hx : x ∈ C <;> simp [v, hx]
  · by_cases hx : x ∈ C
    · change (if x ∈ C then w x else 0) ∈ negHolderSpace (-κ)
      rw [ite_eq_left hx]
      exact hx
    · rw [show v x = 0 from ite_eq_right hx]
      have he : torusContinuousTestDual (0 : C(Torus2, E)) = 0 := map_zero _
      rw [← he]
      exact torusContinuousTestDual_mem_negHolderSpace (neg_lt_zero.mpr hκ) _
  · simp only [v, C, mem_ofPred_eq, hCongr x y h]
  · have he := hId x hx.1
    have hm : x ∈ C := by change w x ∈ negHolderSpace (-κ); rwa [he]
    exact (ite_eq_left hm).trans he

end EndpointFallback

section EndpointPath

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {ϰ a ε δ γ₀ : ℝ}

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "State" => RestartState S ϰ a ε δ γ₀
local notation "Input" => State × TestedWienerPath Noise
local notation "Timed" => ℝ≥0 × Input
local notation "Cap" => stateCap S ϰ a ε δ γ₀

/-- Internal (#100; C5 interface). Subtract the represented smooth term from a
little negative Hölder trace. -/
private theorem ordinaryEndpoint_subtractSmooth_internal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
    {u v : TestDual E} {g : Torus2 → E} (hu : u ∈ negHolderSpace α)
    (hg : ContDiff ℝ ∞ (g ∘ torusProj)) (hv : IsRepresentedBy v g) :
    u - v ∈ negHolderSpace α := by
  obtain ⟨hDu, f, w, hf, hw⟩ := hu
  have hi (j : Torus2 → E) (hj : ContDiff ℝ ∞ (j ∘ torusProj)) : Integrable j :=
    (continuous_of_continuous_comp_torusProj hj.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi := hi g hg
  exact ⟨hDu.sub (hv.isDistribution hgi), fun m => f m - g, fun m => w m - v,
    fun m => ⟨(hf m).1.sub hg, (hf m).2.sub hv (hi _ (hf m).1) hgi⟩,
    by simpa only [sub_sub_sub_cancel_right] using hw⟩

/-- Internal (#100; C5 interface). Choose the prefix path with measurable endpoint
norms, using a causal fallback only for rough coordinates outside the trace class. -/
theorem endpointRoughNormMeasurability_goal_internal {χ ρ : ℝ → ℝ}
    (hκ : 0 < kappaOf ϰ) (hκ' : kappaOf ϰ < 1 / 2)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (d : State → Prepared S) (Bext : State → ℝ → Torus2 → Conn)
    (hp : ∀ b, IsPrepared S ϰ (Cap b) b.val.1 (d b))
    (D : Input → ℝ≥0) (u : Input → StepPath S) (hD : Measurable D)
    (hu : (⟨d, Bext, D, u, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable)
    (hA : Measurable[_, borel Conn] (fun p : Timed × Torus2 => ((u p.1.2).state p.1.1).Aplus p.2))
    (hSmooth : ∀ (p : Input) (t : ℝ≥0),
      ((u p).state t).Aplus = (d p.1).B t + (d p.1).C t ∧
        ((u p).state t).Hplus = (d p.1).H t) :
    ∃ v : Input → StepPath S,
      (⟨d, Bext, D, v, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable ∧
      (∀ (p : Input) (t : ℝ≥0), ((v p).state t).Aplus = ((u p).state t).Aplus ∧
        ((v p).state t).Hplus = ((u p).state t).Hplus) ∧
      (∀ (p : Input) (τ : ℝ≥0) (w : ℝ → TestDual Noise), τ ≤ Cap p.1 →
        IsClosedStep S ϰ τ χ ρ (d p.1) w (u p) → IsClosedStep S ϰ τ χ ρ (d p.1) w (v p)) ∧
      Measurable (fun p : OrdinaryEndpointEnabled_internal D =>
        ordinaryEndpointConnectionNorm_internal S ϰ ε δ γ₀ ((v p).state (D p))) ∧
      Measurable (fun p : OrdinaryEndpointEnabled_internal D =>
        ordinaryEndpointHiggsNorm_internal S ϰ ε δ γ₀ ((v p).state (D p))) := by
  let A (y : Timed) := ((u y.2).state y.1).Aminus
  let H (y : Timed) := ((u y.2).state y.1).Hminus
  obtain ⟨Ar, hArm, hAr, hArc, hArEq⟩ := ordinaryEndpoint_littleRead_internal hκ A
    (fun φ => hu.1 φ _ (Or.inr (Or.inr rfl)))
  obtain ⟨Hr, hHrm, hHr, hHrc, hHrEq⟩ := ordinaryEndpoint_littleRead_internal hκ H
    (fun φ => hu.2.1 φ _ (Or.inr (Or.inr rfl)))
  let v (p : Input) : StepPath S :=
    { u p with state := fun t =>
        { (u p).state t with Aminus := Ar (t.toNNReal, p), Hminus := Hr (t.toNNReal, p) } }
  have hv : (⟨d, Bext, D, v, Prod.fst⟩ : RestartMaps S ϰ a ε δ γ₀).IsPathMeasurable := by
    refine ⟨?_, ?_, ?_⟩
    · intro φ X hX
      rcases hX with rfl | rfl | rfl
      · exact hu.1 φ _ (Or.inl rfl)
      · exact hu.1 φ _ (Or.inr (Or.inl rfl))
      · simpa only [v, Real.toNNReal_coe] using hArm φ
    · intro φ X hX
      rcases hX with rfl | rfl | rfl
      · exact hu.2.1 φ _ (Or.inl rfl)
      · exact hu.2.1 φ _ (Or.inr (Or.inl rfl))
      · simpa only [v, Real.toNNReal_coe] using hHrm φ
    · intro b x y t h
      obtain ⟨h₁, h₂, h₃, h₄, hz⟩ := hu.2.2 b x y t h
      refine ⟨h₁, h₂, h₃, h₄, ?_⟩
      change (u (b, x)).state t = (u (b, y)).state t at hz
      have hAr' := hArc (t, (b, x)) (t, (b, y)) (congrArg Split.Aminus hz)
      have hHr' := hHrc (t, (b, x)) (t, (b, y)) (congrArg Split.Hminus hz)
      simp only [v, Real.toNNReal_coe, hz, hAr', hHr']
  refine ⟨v, hv, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro p τ w hτ hs
    obtain ⟨hI, h0A, h0H, hAc, hHc, hL, hLin, hz⟩ := hs
    refine ⟨hI, h0A, h0H, hAc, hHc, hL, hLin, fun t ht => ?_⟩
    have hcap : t ∈ Ioc 0 (Cap p.1 : ℝ) := ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.mpr hτ)⟩
    obtain ⟨hAs, hHs⟩ := ordinaryPrepared_smoothSlice_internal (hp p.1) hcap
    obtain ⟨heA, heH, hRA, hRH⟩ := hz t ht
    have hAc' := ordinaryEndpoint_subtractSmooth_internal
      (hAc.1 t (Ioc_subset_Icc_self ht)) (heA.symm ▸ hAs) hRA
    have hHc' := ordinaryEndpoint_subtractSmooth_internal
      (hHc.1 t (Ioc_subset_Icc_self ht)) (heH.symm ▸ hHs) hRH
    have hc := Real.coe_toNNReal t ht.1.le
    have hA' := hArEq (t.toNNReal, p) (by simpa only [A, hc, sub_sub_cancel] using hAc')
    have hH' := hHrEq (t.toNNReal, p) (by simpa only [H, hc, sub_sub_cancel] using hHc')
    simpa only [v, hA', hH', A, H, hc] using hz t ht
  · let Q := OrdinaryEndpointEnabled_internal D
    let z (p : Q) := (v p).state (D p)
    have hPack : Measurable (fun p : Q => (D p, p.val)) :=
      (hD.comp measurable_subtype_coe).prodMk measurable_subtype_coe
    have hs (p : Q) : ContDiff ℝ ∞ ((z p).Aplus ∘ torusProj) := by
      have hp' : 0 < D p ∧ D p ≤ Cap p.val.1 := p.property
      have hh := (ordinaryPrepared_smoothSlice_internal (hp p.val.1)
        ⟨NNReal.coe_pos.mpr hp'.1, NNReal.coe_le_coe.mpr hp'.2⟩).1
      change ContDiff ℝ ∞ (((u p).state (D p)).Aplus ∘ torusProj)
      rwa [(hSmooth p (D p)).1]
    exact measurable_ordinaryEndpointRoughNorms_of_little_internal S hκ hκ' hε hε₁ hδ z hs
      (fun y => hA.comp (hPack.prodMk measurable_const))
      (fun p => by simpa only [z, v, Real.toNNReal_coe] using hAr (D p, p.val))
      (fun p => by simpa only [z, v, Real.toNNReal_coe] using hHr (D p, p.val))
      (fun φ => by
        simpa only [z, v, Real.toNNReal_coe, Function.comp_def] using (hArm φ).comp hPack)
      (fun φ => by
        simpa only [z, v, Real.toNNReal_coe, Function.comp_def] using (hHrm φ).comp hPack)

end EndpointPath

end YangMillsGlobal

end
